/-
Ported from public Apache-2.0 `ecdsafail-lean` (`ECDSAAdd/Submission/Entrant/MainT4.lean`,
derived from dadon `64ac5eb0`, jungjipdo `8e2ce1db`, ercumentyildirim `786ace0d`,
kaankolcu `49924f52`, and Toom-4 square proofs) into `ShorECDLP.Submission.Entrant.Toom4`
for `cryptography.consulting`.
-/
import ShorECDLP.Submission.Entrant.Toom4.SemFold
import ShorECDLP.Submission.Entrant.Toom4.SemOuter

set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option autoImplicit false

section
-- Section: W4_Toom4_Sem7b_Base

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_Sem7b`: Toom-4 Section 7 Fold (`FoldFwd`/`FoldRev`) + 9-Stage `coreO24_Toom4` Assembly

Zero `sorry`, zero `axiom`, zero `native_decide`, zero gate-list `decide`, strict `-s 6144 -DwarningAsError=true`.
Explicit collision-free namespace `ECDSAAdd.Entrant.W4_Toom4_Sem7b`.
Proves:
1. Fold helpers: `buildSPos_spec`/`unbuildSPos_spec`, `buildU_spec`/`unbuildU_spec`,
   `carryOut3Bit_spec`, `propKbcLoop_spec`/`propKbcRevLoop_spec`.
2. `toom4FoldFwd_spec` (Steps F1–F4) and `toom4FoldRev_spec` (exact reverse F4–F1).
3. `fold_qprog_roundtrip` (`toom4FoldFwd` + `qprogTqCtrl` + `toom4FoldRev`).
4. Full 9-stage `buildToom4Core` + concrete `coreO24_Toom4` proving
   `W4_Toom4_Outer.CoreToom4Spec coreO24_Toom4` and `W4_Toom4_Outer.squareToom4_oddNC_of`,
   parameterized only by `[Sem56Iface] [Sem7aIface]`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem7b

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

/-! ## Section 0: Shared Interfaces (`Sem56Iface` and verbatim `Sem7aIface`) -/

/-- Exact Section 5–6 specification contract consumed by `W4_Toom4_Sem7b`
    (aligned verbatim with `W4_Toom4_Sem56` + `W4_Toom4_Sem56b`). -/
class Sem56Iface : Prop where
  dec1Kbank_spec
      (reg : List Wire) (binW : Wire) (boutW : Option Wire) (pool : Pool)
      (hcap : reg.length - 1 ≤ pool.length ∨ reg.length ≤ pool.length * (pool.length + 1) / 2 - 1)
      (hnd : (binW :: (reg ++ pool ++ optL boutW)).Nodup)
      (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
      let res := dec1Kbank reg binW boutW pool
      let s' := run res.1 m s
      res.2.length = pool.length ∧
      List.Perm res.2 pool ∧
      s'.phase = s.phase ∧
      (∀ w, w ∉ reg ++ pool ++ optL boutW → s'.basis w = s.basis w) ∧
      regValue reg s'.basis = (2 ^ reg.length + regValue reg s.basis - (s.basis binW).toNat) % 2 ^ reg.length ∧
      (∀ bo, boutW = some bo →
        s'.basis bo = (s.basis bo ^^ (s.basis binW && decide (regValue reg s.basis = 0)))) ∧
      AllZero res.2 s'.basis

  addFlagConstK_spec
      (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Option Wire)
      (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
      (hnd : (flag :: (B ++ cs ++ optL cout)).Nodup)
      (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
      let s' := run (addFlagConstK flag constVal B cs cout) m s
      s'.phase = s.phase ∧
      (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
      regValue B s'.basis =
        (regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0)) % 2 ^ B.length ∧
      (∀ co, cout = some co →
        s'.basis co = (s.basis co ^^ decide (2 ^ B.length ≤
          regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0))))

  subFlagConstK_spec
      (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Option Wire)
      (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
      (hnd : (flag :: (B ++ cs ++ optL cout)).Nodup)
      (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
      let s' := run (subFlagConstK flag constVal B cs cout) m s
      s'.phase = s.phase ∧
      (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
      regValue B s'.basis =
        (2 ^ B.length + regValue B s.basis - (if s.basis flag then constVal % 2 ^ B.length else 0)) % 2 ^ B.length ∧
      (∀ co, cout = some co →
        s'.basis co = (s.basis co ^^ decide (regValue B s.basis <
          (if s.basis flag then constVal % 2 ^ B.length else 0))))

  carryOutFlagConstK_spec
      (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Wire)
      (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
      (hnd : (flag :: cout :: (B ++ cs)).Nodup)
      (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
      let s' := run (carryOutFlagConstK flag constVal B cs cout) m s
      s'.phase = s.phase ∧
      (∀ w, w ≠ cout → s'.basis w = s.basis w) ∧
      s'.basis cout = (s.basis cout ^^ decide (2 ^ B.length ≤
        regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0)))

  qprogTqCtrl_spec
      (G : Wire) (Wlo out : List Wire) (pool : Pool)
      (hW : Wlo.length = 256) (hO : out.length = 256) (hpoolLen : 22 ≤ pool.length)
      (hnd : (G :: (Wlo ++ out ++ pool)).Nodup)
      (s : State) (m : List Bool)
      (hpool : AllZero pool s.basis)
      (hWlt : regValue Wlo s.basis < p) (hOlt : regValue out s.basis < p) :
      let res := qprogTqCtrl G Wlo out pool
      let s' := run res.1 m s
      List.Perm res.2 pool ∧
      s'.phase = s.phase ∧
      regValue out s'.basis =
        p - 1 - ((regValue out s.basis + p - (if s.basis G then regValue Wlo s.basis else 0)) % p) ∧
      AllZero res.2 s'.basis ∧
      ∀ q, q ∉ out ++ pool → s'.basis q = s.basis q

  fusedBhiNorm_spec
      (Wlo : List Wire) (bHi : Wire) (pool : Pool)
      (hW : Wlo.length = 256) (hpoolLen : 36 ≤ pool.length)
      (hnd : (bHi :: (Wlo ++ pool)).Nodup)
      (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
      (hBhi : s.basis bHi = true → regValue Wlo s.basis + secpC < 2 ^ 65) :
      let res := fusedBhiNormFwd Wlo bHi pool
      let s' := run res.1 m s
      23 ≤ res.2.2.length ∧
      (∀ q ∈ res.2.2, q ∈ pool) ∧
      res.2.2.Nodup ∧
      s'.phase = s.phase ∧
      regValue Wlo s'.basis = (regValue Wlo s.basis + (s.basis bHi).toNat * secpC) % p ∧
      AllZero res.2.2 s'.basis ∧
      (∀ q, q ∉ Wlo ++ pool → s'.basis q = s.basis q) ∧
      W4_Toom4_Sem56.FusedNormRevReady Wlo bHi res.2.1 pool res.2.2 (regValue Wlo s.basis) s'

/-- Exact `Sem7a` outer-sandwich contract consumed by `Sem7b`'s 9-stage `buildToom4Core` assembly. -/
class Sem7aIface : Prop where
  outer_stages_spec
      (out M : List Wire) (G : Wire) (pool : Pool)
      (hnd : (out ++ M ++ [G] ++ pool).Nodup)
      (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : 997 ≤ pool.length) :
      let y3_0 := (M.drop 191).headD 0
      let (leavesMakeFull, _, leafRegs, p37) := toom4LeavesMake M pool
      let (pInterpF, iRegs, iKept, p38) := toom4InterpFwd y3_0 leafRegs p37
      let (pCascF, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
      let Whi := slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
                 slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64
      let H   := slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
                 slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128
      Whi.length = 253 ∧
      H.length = 256 ∧
      pool.length - 928 ≤ p39.length ∧
      (out ++ [G] ++ Whi ++ H ++ p39).Nodup ∧
      (∀ q ∈ out, q ∉ pool) ∧
      (∀ (s0 : State) (mF : List Bool),
        W4_Toom4_Sem.AllZero pool s0.basis →
        let s3 := run (leavesMakeFull ++ pInterpF ++ pCascF) mF s0
        s3.phase = s0.phase ∧
        1 + 8 * regValue Whi s3.basis + 2 ^ 256 * regValue H s3.basis =
          (2 * regValue M s0.basis + 1) * (2 * regValue M s0.basis + 1) ∧
        W4_Toom4_Sem.AllZero p39 s3.basis ∧
        (∀ q, q ∉ pool → s3.basis q = s0.basis q) ∧
        (∀ (p42 : Pool) (s5 : State) (mR : List Bool),
          List.Perm p42 p39 →
          W4_Toom4_Sem.AllZero p42 s5.basis →
          (∀ q, q ∉ out ++ p39 → s5.basis q = s3.basis q) →
          let (pCascR, p43) := toom4CascadeRev y3_0 iRegs cSt p42
          let (pInterpR, leafRegsBack, p44) := toom4InterpRev y3_0 iRegs iKept p43
          let (leavesClearFull, _, p45) := toom4LeavesClear M leafRegsBack p44
          let s8 := run (pCascR ++ pInterpR ++ leavesClearFull) mR s5
          s8.phase = s5.phase ∧
          List.Perm p45 pool ∧
          W4_Toom4_Sem.AllZero pool s8.basis ∧
          (∀ q, q ∉ pool → s8.basis q = s5.basis q)))

/-! ## Section 1: Generic Tape, List, Slice, and KBC-Bank Capacity Helpers -/

theorem run_append2 (p1 p2 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2, run (p1 ++ p2) m s = run p2 m2 (run p1 m1 s) :=
  ⟨m.take (measurementCount p1), m.drop (measurementCount p1), run_append p1 p2 m s⟩

theorem run_append3 (p1 p2 p3 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3, run (p1 ++ p2 ++ p3) m s = run p3 m3 (run p2 m2 (run p1 m1 s)) := by
  obtain ⟨m12, m3, h1⟩ := run_append2 (p1 ++ p2) p3 m s
  obtain ⟨m1, m2, h2⟩ := run_append2 p1 p2 m12 s
  exact ⟨m1, m2, m3, by rw [h1, h2]⟩

theorem run_append4 (p1 p2 p3 p4 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4, run (p1 ++ p2 ++ p3 ++ p4) m s =
      run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))) := by
  obtain ⟨m123, m4, h1⟩ := run_append2 (p1 ++ p2 ++ p3) p4 m s
  obtain ⟨m1, m2, m3, h2⟩ := run_append3 p1 p2 p3 m123 s
  exact ⟨m1, m2, m3, m4, by rw [h1, h2]⟩

theorem run_append5 (p1 p2 p3 p4 p5 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5, run (p1 ++ p2 ++ p3 ++ p4 ++ p5) m s =
      run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))) := by
  obtain ⟨m1234, m5, h1⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4) p5 m s
  obtain ⟨m1, m2, m3, m4, h2⟩ := run_append4 p1 p2 p3 p4 m1234 s
  exact ⟨m1, m2, m3, m4, m5, by rw [h1, h2]⟩

theorem run_X_cons (t : Wire) (p : Program) (m : List Bool) (s : State) :
    run (.X t :: p) m s = run p m ⟨s.phase, writeBit s.basis t (!s.basis t)⟩ := rfl

theorem run_CX_cons (c t : Wire) (p : Program) (m : List Bool) (s : State) :
    run (.CX c t :: p) m s = run p m ⟨s.phase, writeBit s.basis t (s.basis t ^^ s.basis c)⟩ := rfl

theorem run_CCX_cons (a b t : Wire) (p : Program) (m : List Bool) (s : State) :
    run (.CCX a b t :: p) m s =
      run p m ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩ := rfl

/-- Count bound for any sublist `l1 ⊆ l2` when `l1.Nodup`. -/
theorem count_le_of_nodup_subset {l1 l2 : List Wire} (hnd : l1.Nodup)
    (hsub : ∀ w ∈ l1, w ∈ l2) (w : Wire) : l1.count w ≤ l2.count w := by
  by_cases hm : w ∈ l1
  · have h1 : l1.count w ≤ 1 := List.nodup_iff_count.mp hnd w
    have h2 : 0 < l2.count w := List.count_pos_iff.mpr (hsub w hm)
    (clear * - h1 h2; omega)
  · rw [List.count_eq_zero.mpr hm]
    exact Nat.zero_le _

/-- Disjointness helper via `List.count` on two lists embedded in a `Nodup` superlist. -/
theorem not_mem_of_nodup_count_two {sup a b : List Wire} {w : Wire} (hnd : sup.Nodup)
    (hcnt : ∀ q, a.count q + b.count q ≤ sup.count q) (hw : w ∈ a) : w ∉ b := by
  intro hwb
  have hc := List.nodup_iff_count.mp hnd w
  have h1 : 0 < a.count w := List.count_pos_iff.mpr hw
  have h2 : 0 < b.count w := List.count_pos_iff.mpr hwb
  have h3 := hcnt w
  (clear * - h1 h2 h3 hc; omega)

theorem mem_of_mem_slice {l : List Wire} {lo hi : Nat} {q : Wire} (hq : q ∈ slice l lo hi) :
    q ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take hq)

/-- Slice replacement of `regValue` when a subslice `[lo, hi)` is modified. -/
theorem regValue_slice_replace (r : List Wire) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ r.length)
    (b1 b2 : BasisState)
    (hframe : ∀ q, q ∉ slice r lo hi → b2 q = b1 q)
    (hnd : r.Nodup) :
    regValue r b2 =
      regValue r b1 % 2 ^ lo +
      regValue (slice r lo hi) b2 * 2 ^ lo +
      (regValue r b1 / 2 ^ hi) * 2 ^ hi := by
  have hsplit1 : r = slice r 0 lo ++ slice r lo hi ++ slice r hi r.length := by
    rw [← slice_split r 0 lo hi (Nat.zero_le lo) hlo,
        ← slice_split r 0 hi r.length (Nat.zero_le hi) hhi, slice_zero_length]
  have hlen1 : (slice r 0 lo).length = lo := by
    rw [slice_length_of_le r 0 lo (Nat.le_trans hlo hhi)]; (clear * -; omega)
  have hlen2 : (slice r lo hi).length = hi - lo := slice_length_of_le r lo hi hhi
  have hnd3 : (slice r 0 lo ++ slice r lo hi ++ slice r hi r.length).Nodup := hsplit1 ▸ hnd
  have hlo_eq : regValue (slice r 0 lo) b2 = regValue (slice r 0 lo) b1 := by
    apply regValue_congr
    intro q hq
    exact hframe q (not_mem_of_nodup_count_two hnd3 (fun w => by
      simp only [List.count_append]; (clear * -; omega)) hq)
  have hhi_eq : regValue (slice r hi r.length) b2 = regValue (slice r hi r.length) b1 := by
    apply regValue_congr
    intro q hq
    exact hframe q (not_mem_of_nodup_count_two hnd3 (fun w => by
      simp only [List.count_append]; (clear * -; omega)) hq)
  have hlo_val : regValue (slice r 0 lo) b1 = regValue r b1 % 2 ^ lo := by
    rw [regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  have hhi_val : regValue (slice r hi r.length) b1 = regValue r b1 / 2 ^ hi := by
    rw [slice_eq_drop r hi r.length (Nat.le_refl _), regValue_drop_eq]
  conv_lhs => rw [hsplit1]
  rw [regValue_append_eq, regValue_append_eq, hlo_eq, hhi_eq, hlo_val, hhi_val,
      List.length_append, hlen1, hlen2]
  have hexp : lo + (hi - lo) = hi := by (clear * - hlo; omega)
  rw [hexp]
  ring

/-- Special case `hi = r.length`: modifying top slice `[lo, r.length)`. -/
theorem regValue_top_slice_replace (r : List Wire) (lo : Nat) (hlo : lo ≤ r.length)
    (b1 b2 : BasisState) (hframe : ∀ q, q ∉ slice r lo r.length → b2 q = b1 q) (hnd : r.Nodup) :
    regValue r b2 = regValue r b1 % 2 ^ lo + regValue (slice r lo r.length) b2 * 2 ^ lo := by
  have h := regValue_slice_replace r lo r.length hlo (Nat.le_refl _) b1 b2 hframe hnd
  have hdiv : regValue r b1 / 2 ^ r.length = 0 := Nat.div_eq_of_lt (regValue_lt r b1)
  rw [hdiv, Nat.zero_mul, Nat.add_zero] at h
  exact h

/-- Special case `lo = 0`: modifying bottom slice `[0, hi)`. -/
theorem regValue_bot_slice_replace (r : List Wire) (hi : Nat) (hhi : hi ≤ r.length)
    (b1 b2 : BasisState) (hframe : ∀ q, q ∉ slice r 0 hi → b2 q = b1 q) (hnd : r.Nodup) :
    regValue r b2 = regValue (slice r 0 hi) b2 + (regValue r b1 / 2 ^ hi) * 2 ^ hi := by
  have h := regValue_slice_replace r 0 hi (Nat.zero_le _) hhi b1 b2 hframe hnd
  simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add] at h
  exact h

theorem kbcCap_mono {a b : Nat} (h : a ≤ b) : kbcCap a ≤ kbcCap b := by
  unfold kbcCap
  have hmul : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have hdiv : a * (a + 1) / 2 ≤ b * (b + 1) / 2 := Nat.div_le_div_right hmul
  (clear * - hmul; omega)

/-- Pure-`Nat` coverage of `k` KBC kept-carry banks starting with `av` pool wires. -/
def kbcCov (av : Nat) : Nat → Nat
  | 0 => av + 1
  | k + 1 => av + kbcCov (av - 1) k

theorem kbcCov_zero (k : Nat) : kbcCov 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [kbcCov] using ih

theorem addKBCAux_kept_le (k : Nat) :
    ∀ (fuel : Nat) (A B : List Wire) (pos : Nat) (cin cout : Option Wire) (pool : Pool),
    B.length - pos ≤ kbcCov pool.length k →
    (addKBCAux fuel A B pos cin cout pool).2.1.length ≤ k := by
  induction k with
  | zero =>
    intro fuel A B pos cin cout pool hcov
    cases fuel with
    | zero => simp [addKBCAux]
    | succ f =>
      unfold addKBCAux
      dsimp only
      split_ifs with h1 h2
      · simp
      · simp
      · simp only [kbcCov] at hcov; (clear * - h2 hcov; omega)
  | succ k ih =>
    intro fuel A B pos cin cout pool hcov
    cases fuel with
    | zero => simp [addKBCAux]
    | succ f =>
      unfold addKBCAux
      dsimp (config := { etaStruct := .none }) only
      split_ifs with h1 h2
      · simp
      · simp
      · have hav : 1 ≤ pool.length := by
          by_contra h0
          have hp0 : pool.length = 0 := by (clear * - h0; omega)
          rw [hp0, kbcCov_zero] at hcov
          (clear * - h2 hcov; omega)
        have ha1 := alloc1_perm pool hav
        rcases hal1 : alloc1 pool with ⟨kc, p1⟩
        rw [hal1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear hal1
        have ha2 := alloc_perm (pool.length - 1) p1 (by (clear * - ha1; omega))
        rcases hal2 : alloc (pool.length - 1) p1 with ⟨cs, p2⟩
        rw [hal2] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear hal2
        have hr := release_perm cs p2
        set p3 := release cs p2
        have hp3 : p3.length = pool.length - 1 := by (clear * - ha1 ha2 hr; omega)
        simp only [kbcCov] at hcov
        have hrem' : B.length - (pos + pool.length) ≤ kbcCov p3.length k := by
          rw [hp3]; (clear * - hcov; omega)
        have hrec := ih f A B (pos + pool.length) (some kc) cout p3 hrem'
        rcases hrc : addKBCAux f A B (pos + pool.length) (some kc) cout p3 with ⟨restP, restK, p4⟩
        rw [hrc] at hrec; dsimp only at hrec ⊢
        simp only [List.length_cons]
        (clear * - hrec; omega)

theorem addKBC_kept_le (k : Nat) (A B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hcov : B.length ≤ kbcCov pool.length k) :
    (addKBC A B cin cout pool).2.1.length ≤ k :=
  addKBCAux_kept_le k B.length A B 0 cin cout pool (by simpa using hcov)

theorem subKBC_kept_le (k : Nat) (A B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hcov : B.length ≤ kbcCov pool.length k) :
    (subKBC A B cin cout pool).2.1.length ≤ k := by
  unfold subKBC
  exact addKBC_kept_le k A B cin cout pool hcov

/-! ## Section 2: Fold Helpers (Kill Test: `buildSPos`/`unbuildSPos`, `buildU`/`unbuildU`, `carryOut3Bit`, `propKbcLoop`/`Rev`) -/

section Mod2Base
private theorem slice_append_split_b (R : List Wire) (a m c : Nat) (ham : a ≤ m) (hmc : m ≤ c) :
    slice R a c = slice R a m ++ slice R m c := by
  simp only [slice]
  have h1 : c - a = (m - a) + (c - m) := by omega
  rw [h1, List.take_add, List.drop_drop, Nat.add_sub_cancel' ham]

private theorem count_slice_split3_b (R : List Wire) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : R.length = c) (w : Wire) :
    R.count w = (slice R 0 a).count w + (slice R a b).count w + (slice R b c).count w := by
  have hfull : slice R 0 c = R := by rw [slice_eq_drop R 0 c (by rw [hc]), List.drop_zero]
  have hs1 := slice_append_split_b R 0 a c (Nat.zero_le _) (Nat.le_trans hab hbc)
  have hs2 := slice_append_split_b R a b c hab hbc
  conv_lhs => rw [← hfull, hs1, hs2]
  rw [List.count_append, List.count_append]; clear * -; omega

private theorem regValue_slice_split_b (R : List Wire) (a m c : Nat) (ham : a ≤ m) (hmc : m ≤ c)
    (hc : c ≤ R.length) (b : BasisState) :
    regValue (slice R a c) b =
      regValue (slice R a m) b + 2 ^ (m - a) * regValue (slice R m c) b := by
  rw [slice_append_split_b R a m c ham hmc, regValue_append,
      slice_length_of_le R a m (Nat.le_trans hmc hc)]

/-! ### Step F2 v2: gate-level effect of `buildBs5` and its 0-T inverse `unbuildBs5_0T` -/

private theorem buildBs5Stage1_run (b1 b2 b4 s0 c0 : Wire) (s : State) (m : List Bool)
    (hnd : [b1, b2, b4, s0, c0].Nodup) (zs0 : s.basis s0 = false) (zc0 : s.basis c0 = false) :
    run (buildBs5_1 b1 b2 b4 s0 c0) m s = ⟨s.phase, writeBit (writeBit (s.basis) s0 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4)) c0 (maj3 (s.basis b1) (s.basis b2) (s.basis b4))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨nb1b2, nb1b4, nb1s0, nb1c0⟩, ⟨nb2b4, nb2s0, nb2c0⟩, ⟨nb4s0, nb4c0⟩, ns0c0⟩ := hnd
  simp only [buildBs5_1, run_X_cons, run_CX_cons, run_CCX_cons, run_nil]
  congr 1
  funext q
  by_cases he : q = s0
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zs0, zc0]
    cases s.basis b1 <;> cases s.basis b2 <;> cases s.basis b4 <;> rfl
  by_cases he : q = c0
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zs0, zc0]
    cases s.basis b1 <;> cases s.basis b2 <;> cases s.basis b4 <;> rfl
  by_cases he : q = b2
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zs0, zc0]
    cases s.basis b1 <;> cases s.basis q <;> cases s.basis b4 <;> rfl
  by_cases he : q = b4
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zs0, zc0]
    cases s.basis b1 <;> cases s.basis b2 <;> cases s.basis q <;> rfl
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false]

private theorem buildBs5Stage2_run (s0 b5 b3 c1 bs0 : Wire) (s : State) (m : List Bool)
    (hnd : [s0, b5, b3, c1, bs0].Nodup) (zc1 : s.basis c1 = false) (zbs0 : s.basis bs0 = false) :
    run (buildBs5_2 s0 b5 b3 c1 bs0) m s = ⟨s.phase, writeBit (writeBit (s.basis) c1 (maj3 (s.basis s0) (s.basis b5) (!s.basis b3))) bs0 (s.basis s0 ^^ s.basis b5 ^^ !s.basis b3)⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨ns0b5, ns0b3, ns0c1, ns0bs0⟩, ⟨nb5b3, nb5c1, nb5bs0⟩, ⟨nb3c1, nb3bs0⟩, nc1bs0⟩ := hnd
  simp only [buildBs5_2, run_X_cons, run_CX_cons, run_CCX_cons, run_nil]
  congr 1
  funext q
  by_cases he : q = c1
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zc1, zbs0]
    cases s.basis s0 <;> cases s.basis b5 <;> cases s.basis b3 <;> rfl
  by_cases he : q = bs0
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zc1, zbs0]
    cases s.basis s0 <;> cases s.basis b5 <;> cases s.basis b3 <;> rfl
  by_cases he : q = b5
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zc1, zbs0]
    cases s.basis s0 <;> cases s.basis q <;> cases s.basis b3 <;> rfl
  by_cases he : q = b3
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zc1, zbs0]
    cases s.basis s0 <;> cases s.basis b5 <;> cases s.basis q <;> rfl
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false]

private theorem buildBs5Stage3_run (c0 c1 bs1 bs2 : Wire) (s : State) (m : List Bool)
    (hnd : [c0, c1, bs1, bs2].Nodup) (zbs1 : s.basis bs1 = false) (zbs2 : s.basis bs2 = false) :
    run (buildBs5_3 c0 c1 bs1 bs2) m s = ⟨s.phase, writeBit (writeBit (s.basis) bs1 (s.basis c0 ^^ s.basis c1)) bs2 (s.basis c0 && s.basis c1)⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨nc0c1, nc0bs1, nc0bs2⟩, ⟨nc1bs1, nc1bs2⟩, nbs1bs2⟩ := hnd
  simp only [buildBs5_3, run_X_cons, run_CX_cons, run_CCX_cons, run_nil]
  congr 1
  funext q
  by_cases he : q = bs1
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zbs1, zbs2]
  by_cases he : q = bs2
  · subst he
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false, zbs1, zbs2]
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne, Bool.false_xor, Bool.xor_false]
/-- Closed-form post-state of the 22-gate `buildBs5` (all 6 targets start at `|0⟩`):
    `s0 = b1⊕b2⊕b4`, `c0 = maj(b1,b2,b4)`, `c1 = maj(s0,b5,¬b3)`, `bs0 = s0⊕b5⊕¬b3`,
    `bs1 = c0⊕c1`, `bs2 = c0∧c1`; every other wire (incl. `b1..b5`) is restored. -/
theorem buildBs5_run (b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1 : Wire)
    (hnd : [b1, b2, b3, b4, b5, bs0, bs1, bs2, s0, c0, c1].Nodup)
    (s : State) (m : List Bool) (h0 : AllZero [bs0, bs1, bs2, s0, c0, c1] s.basis) :
    run (buildBs5 b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1) m s =
      ⟨s.phase,
        writeBit (writeBit (writeBit (writeBit (writeBit (writeBit s.basis
          s0 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4))
          c0 (maj3 (s.basis b1) (s.basis b2) (s.basis b4)))
          c1 (maj3 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) (s.basis b5) (!s.basis b3)))
          bs0 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4 ^^ s.basis b5 ^^ !s.basis b3))
          bs1 (maj3 (s.basis b1) (s.basis b2) (s.basis b4) ^^
               maj3 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) (s.basis b5) (!s.basis b3)))
          bs2 (maj3 (s.basis b1) (s.basis b2) (s.basis b4) &&
               maj3 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) (s.basis b5) (!s.basis b3))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15, h1a, h1b, h1c, h1s, h1d, h1e⟩,
          ⟨h23, h24, h25, h2a, h2b, h2c, h2s, h2d, h2e⟩,
          ⟨h34, h35, h3a, h3b, h3c, h3s, h3d, h3e⟩,
          ⟨h45, h4a, h4b, h4c, h4s, h4d, h4e⟩,
          ⟨h5a, h5b, h5c, h5s, h5d, h5e⟩,
          ⟨hab, hac, has, had, hae⟩, ⟨hbc, hbs, hbd, hbe⟩, ⟨hcs, hcd, hce⟩,
          ⟨hsd, hse⟩, hde⟩ := hnd
  have za : s.basis bs0 = false := h0 bs0 (by simp)
  have zb : s.basis bs1 = false := h0 bs1 (by simp)
  have zc : s.basis bs2 = false := h0 bs2 (by simp)
  have zs : s.basis s0 = false := h0 s0 (by simp)
  have zd : s.basis c0 = false := h0 c0 (by simp)
  have ze : s.basis c1 = false := h0 c1 (by simp)

  have h1 : [b1, b2, b4, s0, c0].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h12,h14,h1s,h1d⟩, ⟨h24,h2s,h2d⟩, ⟨h4s,h4d⟩, hsd⟩
  have h2 : [s0, b5, b3, c1, bs0].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨(Ne.symm h5s),(Ne.symm h3s),hse,(Ne.symm has)⟩, ⟨(Ne.symm h35),h5e,h5a⟩, ⟨h3e,h3a⟩, (Ne.symm hae)⟩
  have h3 : [c0, c1, bs1, bs2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hde,(Ne.symm hbd),(Ne.symm hcd)⟩, ⟨(Ne.symm hbe),(Ne.symm hce)⟩, hbc⟩
  unfold buildBs5
  simp only [run_append]
  rw [buildBs5Stage1_run _ _ _ _ _ _ _ h1 zs zd]
  rw [buildBs5Stage2_run _ _ _ _ _ _ _ h2 (by simp only [writeBit_of_ne _ _ ((Ne.symm hse)), writeBit_of_ne _ _ ((Ne.symm hde)), ze])
    (by simp only [writeBit_of_ne _ _ (has), writeBit_of_ne _ _ (had), za])]
  rw [buildBs5Stage3_run _ _ _ _ _ _ h3
    (by simp only [writeBit_of_ne _ _ ((Ne.symm hab)), writeBit_of_ne _ _ (hbe), writeBit_of_ne _ _ (hbd),
      writeBit_of_ne _ _ (hbs), zb])
    (by simp only [writeBit_of_ne _ _ ((Ne.symm hac)), writeBit_of_ne _ _ (hce), writeBit_of_ne _ _ (hcd),
      writeBit_of_ne _ _ (hcs), zc])]
  simp only [writeBit_self, writeBit_of_ne _ _ (h5d), writeBit_of_ne _ _ (h5s),
    writeBit_of_ne _ _ (h3d), writeBit_of_ne _ _ (h3s), writeBit_of_ne _ _ (hsd),
    writeBit_of_ne _ _ ((Ne.symm had)), writeBit_of_ne _ _ (hde), writeBit_of_ne _ _ ((Ne.symm hae))]

/-- `unbuildBs5_3`: clears `bs1 = c0⊕c1` (2 CX) and `bs2 = c0∧c1` (0-T `measureX`). -/
theorem unbuildBs5_3_run (c0 c1 bs1 bs2 : Wire)
    (hnd : [c0, c1, bs1, bs2].Nodup) (s : State) (m : List Bool)
    (hbs1 : s.basis bs1 = (s.basis c0 ^^ s.basis c1)) (hbs2 : s.basis bs2 = (s.basis c0 && s.basis c1)) :
    run (unbuildBs5_3 c0 c1 bs1 bs2) m s = ⟨s.phase, writeBit (writeBit s.basis bs1 false) bs2 false⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨hde, hd1, hd2⟩, ⟨he1, he2⟩, h12⟩ := hnd
  unfold unbuildBs5_3
  have hsp : ([.CX c1 bs1, .CX c0 bs1, .measureX bs2 [] [.CZ c0 c1]] : Program) =
      ([.CX c1 bs1, .CX c0 bs1] : Program) ++ [.measureX bs2 [] [.CZ c0 c1]] := rfl
  rw [hsp]; obtain ⟨ma, mb, hr⟩ := run_append2 _ _ m s; rw [hr]
  simp only [run_CX_cons, run_nil]
  rw [measureX_and_peel c0 c1 bs2 hd2 he2 _ mb (by
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne]; exact hbs2)]
  congr 1; funext q
  by_cases e1 : q = bs1
  · subst e1
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
    rw [hbs1]; cases s.basis c0 <;> cases s.basis c1 <;> rfl
  by_cases e2 : q = bs2
  · subst e2; simp only [writeBit_self]
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]

/-- `unbuildBs5_2`: clears `bs0 = s0⊕b5⊕¬b3` (3 CX under `X b3`) and `c1 = maj(s0,b5,¬b3)` (0-T). -/
theorem unbuildBs5_2_run (s0 b5 b3 c1 bs0 : Wire)
    (hnd : [s0, b5, b3, c1, bs0].Nodup) (s : State) (m : List Bool)
    (hc1 : s.basis c1 = maj3 (s.basis s0) (s.basis b5) (!s.basis b3))
    (hbs0 : s.basis bs0 = (s.basis s0 ^^ s.basis b5 ^^ !s.basis b3)) :
    run (unbuildBs5_2 s0 b5 b3 c1 bs0) m s = ⟨s.phase, writeBit (writeBit s.basis bs0 false) c1 false⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h05, h03, h0c, h0b⟩, ⟨h53, h5c, h5b⟩, ⟨h3c, h3b⟩, hcb⟩ := hnd
  unfold unbuildBs5_2
  have hsp : ([.X b3, .CX b3 bs0, .CX b5 bs0, .CX s0 bs0,
      .measureX c1 [] [.CZ s0 b5, .CZ s0 b3, .CZ b5 b3], .X b3] : Program) =
      ([.X b3, .CX b3 bs0, .CX b5 bs0, .CX s0 bs0] : Program) ++
        [.measureX c1 [] [.CZ s0 b5, .CZ s0 b3, .CZ b5 b3]] ++ [.X b3] := rfl
  rw [hsp]; obtain ⟨ma, mb, mc, hr⟩ := run_append3 _ _ _ m s; rw [hr]
  simp only [run_X_cons, run_CX_cons, run_nil]
  rw [measureX_maj_peel s0 b5 b3 c1 h0c h5c h3c _ mb (by
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne]; exact hc1)]
  simp only [run_X_cons, run_nil]
  congr 1; funext q
  by_cases e1 : q = bs0
  · subst e1
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
    rw [hbs0]; cases s.basis s0 <;> cases s.basis b5 <;> cases s.basis b3 <;> rfl
  by_cases e2 : q = c1
  · subst e2
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
  by_cases e3 : q = b3
  · subst e3
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne,
      Bool.not_not]
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]

/-- `unbuildBs5_1`: clears `s0 = b1⊕b2⊕b4` (3 CX) and `c0 = maj(b1,b2,b4)` (0-T). -/
theorem unbuildBs5_1_run (b1 b2 b4 s0 c0 : Wire)
    (hnd : [b1, b2, b4, s0, c0].Nodup) (s : State) (m : List Bool)
    (hs0 : s.basis s0 = (s.basis b1 ^^ s.basis b2 ^^ s.basis b4))
    (hc0 : s.basis c0 = maj3 (s.basis b1) (s.basis b2) (s.basis b4)) :
    run (unbuildBs5_1 b1 b2 b4 s0 c0) m s = ⟨s.phase, writeBit (writeBit s.basis s0 false) c0 false⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h12, h14, h1s, h1c⟩, ⟨h24, h2s, h2c⟩, ⟨h4s, h4c⟩, hsc⟩ := hnd
  unfold unbuildBs5_1
  have hsp : ([.CX b4 s0, .CX b2 s0, .CX b1 s0, .measureX c0 [] [.CZ b1 b2, .CZ b1 b4, .CZ b2 b4]] : Program) =
      ([.CX b4 s0, .CX b2 s0, .CX b1 s0] : Program) ++ [.measureX c0 [] [.CZ b1 b2, .CZ b1 b4, .CZ b2 b4]] := rfl
  rw [hsp]; obtain ⟨ma, mb, hr⟩ := run_append2 _ _ m s; rw [hr]
  simp only [run_CX_cons, run_nil]
  rw [measureX_maj_peel b1 b2 b4 c0 h1c h2c h4c _ mb (by
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only
      [writeBit_self, writeBit_of_ne]; exact hc0)]
  congr 1; funext q
  by_cases e1 : q = s0
  · subst e1
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
    rw [hs0]; cases s.basis b1 <;> cases s.basis b2 <;> cases s.basis b4 <;> rfl
  by_cases e2 : q = c0
  · subst e2
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]

end Mod2Base

/-! ### Step F2 v2: `buildSPosV2` / `unbuildSPosV2_0T` -/

def _root_.ECDSAAdd.Entrant.W4_Toom4_Square.SPosV2State.wires (st : SPosV2State) : List Wire :=
  [st.bs0, st.bs1, st.bs2, st.s0, st.c0, st.c1] ++ st.u ++ st.v ++ st.wHi ++ st.sp

/-- Gate-level invariant held by the `buildSPosV2` ancillae (only reads `st.wires`,
    `H[246..256]` and `b1..b5`). -/
def SPosV2Vals (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (st : SPosV2State) (b : BasisState) : Prop :=
  b st.s0 = (b b1 ^^ b b2 ^^ b b4) ∧
  b st.c0 = maj3 (b b1) (b b2) (b b4) ∧
  b st.c1 = maj3 (b st.s0) (b b5) (!b b3) ∧
  b st.bs0 = (b st.s0 ^^ b b5 ^^ !b b3) ∧
  b st.bs1 = (b st.c0 ^^ b st.c1) ∧
  b st.bs2 = (b st.c0 && b st.c1) ∧
  regValue st.u b = (regValue (slice H 246 250) b + regValue [st.bs0, st.bs1, st.bs2] b) % 2 ^ 5 ∧
  regValue st.v b = (regValue st.u b + regValue (slice H 252 256) b) % 2 ^ 6 ∧
  regValue st.wHi b = (regValue (slice H 250 256) b + regValue (slice st.v 4 6) b) % 2 ^ 6 ∧
  regValue st.sp b = (2 ^ 10 + regValue (slice st.v 0 4 ++ st.wHi) b - regValue (slice H 250 256) b) % 2 ^ 10

def spV2Val (h246 bsv : Nat) : Nat :=
  let x := h246 % 16
  let yz := h246 / 16
  let z := h246 / 64
  let u := (x + bsv) % 32
  let v := (u + z) % 64
  let wHi := (yz + v / 16) % 64
  let w := v % 16 + 16 * wHi
  (2 ^ 10 + w - yz) % 2 ^ 10

theorem alloc_eq_of_len (n : Nat) (A R : List Wire) (h : A.length = n) : alloc n (A ++ R) = (A, R) := by
  subst h; simp [alloc]

theorem pool_decomp33 (pool : Pool) (h : 33 ≤ pool.length) :
    ∃ a0 a1 a2 a3 a4 a5 U V Wh Sp R, U.length = 5 ∧ V.length = 6 ∧ Wh.length = 6 ∧ Sp.length = 10 ∧
      pool = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: (U ++ (V ++ (Wh ++ (Sp ++ R)))) := by
  match pool, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest, h =>
    simp only [List.length_cons] at h
    refine ⟨a0, a1, a2, a3, a4, a5, rest.take 5, (rest.drop 5).take 6, ((rest.drop 5).drop 6).take 6,
      (((rest.drop 5).drop 6).drop 6).take 10, (((rest.drop 5).drop 6).drop 6).drop 10,
      by simp; omega, by simp; omega, by simp; omega, by simp; omega, ?_⟩
    simp only [List.take_append_drop]

theorem buildSPosV2_eq (H : List Wire) (b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 : Wire) (U V Wh Sp R : List Wire)
    (hU : U.length = 5) (hV : V.length = 6) (hW : Wh.length = 6) (hS : Sp.length = 10) :
    buildSPosV2 H b1 b2 b3 b4 b5 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: (U ++ (V ++ (Wh ++ (Sp ++ R))))) =
      (buildBs5 b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 ++ addOutOfPlace (slice H 246 250) [a0, a1, a2] U ++
        addOutOfPlace U (slice H 252 256) V ++ addOutOfPlace (slice H 250 256) (slice V 4 6) Wh ++
        (notReg (slice V 0 4 ++ Wh) ++ addOutOfPlace (slice V 0 4 ++ Wh) (slice H 250 256) Sp ++
          notReg (slice V 0 4 ++ Wh) ++ notReg Sp),
       ⟨a0, a1, a2, a3, a4, a5, U, V, Wh, Sp⟩, R) := by
  unfold buildSPosV2
  simp only [alloc3, alloc1]
  rw [alloc_eq_of_len 5 U _ hU, alloc_eq_of_len 6 V _ hV, alloc_eq_of_len 6 Wh _ hW,
    alloc_eq_of_len 10 Sp _ hS]

theorem unbuildSPosV2_eq (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (st : SPosV2State) (pool : Pool) :
    unbuildSPosV2_0T H b1 b2 b3 b4 b5 st pool =
      (notReg st.sp ++ notReg (slice st.v 0 4 ++ st.wHi) ++
          uncomputeAddOop0T (slice st.v 0 4 ++ st.wHi) (slice H 250 256) st.sp ++
          notReg (slice st.v 0 4 ++ st.wHi) ++
        uncomputeAddOop0T (slice H 250 256) (slice st.v 4 6) st.wHi ++
        uncomputeAddOop0T st.u (slice H 252 256) st.v ++
        uncomputeAddOop0T (slice H 246 250) [st.bs0, st.bs1, st.bs2] st.u ++
        (unbuildBs5_3 st.c0 st.c1 st.bs1 st.bs2 ++ unbuildBs5_2 st.s0 b5 b3 st.c1 st.bs0 ++
          unbuildBs5_1 b1 b2 b4 st.s0 st.c0),
       release [st.bs0, st.bs1, st.bs2] (release [st.s0, st.c0, st.c1] (release st.u (release st.v
         (release st.wHi (release st.sp pool)))))) := by
  unfold unbuildSPosV2_0T unbuildBs5_0T
  simp only [List.append_assoc]

theorem bs5_val (x1 x2 x3 x4 x5 : Bool) :
    (x1 ^^ x2 ^^ x4 ^^ x5 ^^ !x3).toNat +
      2 * ((maj3 x1 x2 x4 ^^ maj3 (x1 ^^ x2 ^^ x4) x5 (!x3)).toNat +
        2 * (maj3 x1 x2 x4 && maj3 (x1 ^^ x2 ^^ x4) x5 (!x3)).toNat) =
      x1.toNat + x2.toNat + x4.toNat + x5.toNat + (1 - x3.toNat) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> decide

theorem run_append4' (p1 p2 p3 p4 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4, run (p1 ++ p2 ++ p3 ++ p4) m s = run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))) := by
  obtain ⟨m123, m4, h1⟩ := run_append2 (p1 ++ p2 ++ p3) p4 m s
  obtain ⟨m1, m2, m3, h2⟩ := run_append3 p1 p2 p3 m123 s
  exact ⟨m1, m2, m3, m4, by rw [h1, h2]⟩

theorem run_append5' (p1 p2 p3 p4 p5 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5, run (p1 ++ p2 ++ p3 ++ p4 ++ p5) m s =
      run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))) := by
  obtain ⟨m1234, m5, h1⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4) p5 m s
  obtain ⟨m1, m2, m3, m4, h2⟩ := run_append4' p1 p2 p3 p4 m1234 s
  exact ⟨m1, m2, m3, m4, m5, by rw [h1, h2]⟩

theorem mem_slice_mono {l : List Wire} {lo hi lo' hi' : Nat} {q : Wire}
    (h1 : lo ≤ lo') (h2 : lo' ≤ hi') (h3 : hi' ≤ hi) (hq : q ∈ slice l lo' hi') : q ∈ slice l lo hi := by
  rw [slice_split l lo lo' hi h1 (by omega), slice_split l lo' hi' hi h2 h3]
  exact List.mem_append_right _ (List.mem_append_left _ hq)

theorem SPosV2Vals.congr {H : List Wire} {b1 b2 b3 b4 b5 : Wire} {st : SPosV2State} {b b' : BasisState}
    (h : ∀ q ∈ st.wires ++ slice H 246 256 ++ [b1, b2, b3, b4, b5], b' q = b q)
    (hv : SPosV2Vals H b1 b2 b3 b4 b5 st b) : SPosV2Vals H b1 b2 b3 b4 b5 st b' := by
  have hW : ∀ q ∈ st.wires, b' q = b q := fun q hq => h q (by simp only [List.mem_append]; tauto)
  have hS : ∀ lo hi, 246 ≤ lo → lo ≤ hi → hi ≤ 256 → ∀ q ∈ slice H lo hi, b' q = b q :=
    fun lo hi h1 h2 h3 q hq => h q (List.mem_append_left _ (List.mem_append_right _ (mem_slice_mono h1 h2 h3 hq)))
  have hB : ∀ q ∈ [b1, b2, b3, b4, b5], b' q = b q := fun q hq => h q (List.mem_append_right _ hq)
  have hWl : ∀ r : List Wire, (∀ q ∈ r, q ∈ st.wires) → regValue r b' = regValue r b :=
    fun r hr => (regValue_eq_iff r b' b).mpr (fun q hq => hW q (hr q hq))
  have hSl : ∀ lo hi, 246 ≤ lo → lo ≤ hi → hi ≤ 256 → regValue (slice H lo hi) b' = regValue (slice H lo hi) b :=
    fun lo hi h1 h2 h3 => (regValue_eq_iff _ b' b).mpr (hS lo hi h1 h2 h3)
  have mw : ∀ q, q = st.bs0 ∨ q = st.bs1 ∨ q = st.bs2 ∨ q = st.s0 ∨ q = st.c0 ∨ q = st.c1 ∨
      q ∈ st.u ∨ q ∈ st.v ∨ q ∈ st.wHi ∨ q ∈ st.sp → q ∈ st.wires := fun q hq => by
    simp only [SPosV2State.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hvs : ∀ lo hi, ∀ q ∈ slice st.v lo hi, q ∈ st.wires :=
    fun lo hi q hq => mw q (by
      right; right; right; right; right; right; right; left
      exact List.mem_of_mem_drop (List.mem_of_mem_take hq))
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hW _ (mw _ (by tauto)), hB b1 (by simp), hB b2 (by simp), hB b4 (by simp)]; exact e1
  · rw [hW _ (mw _ (by tauto)), hB b1 (by simp), hB b2 (by simp), hB b4 (by simp)]; exact e2
  · rw [hW _ (mw _ (by tauto)), hW st.s0 (mw _ (by tauto)), hB b5 (by simp), hB b3 (by simp)]; exact e3
  · rw [hW _ (mw _ (by tauto)), hW st.s0 (mw _ (by tauto)), hB b5 (by simp), hB b3 (by simp)]; exact e4
  · rw [hW _ (mw _ (by tauto)), hW st.c0 (mw _ (by tauto)), hW st.c1 (mw _ (by tauto))]; exact e5
  · rw [hW _ (mw _ (by tauto)), hW st.c0 (mw _ (by tauto)), hW st.c1 (mw _ (by tauto))]; exact e6
  · rw [hWl st.u (fun q hq => mw q (by tauto)), hSl 246 250 (by omega) (by omega) (by omega),
      hWl [st.bs0, st.bs1, st.bs2] (fun q hq => mw q (by simp at hq; tauto))]; exact e7
  · rw [hWl st.v (fun q hq => mw q (by tauto)), hWl st.u (fun q hq => mw q (by tauto)),
      hSl 252 256 (by omega) (by omega) (by omega)]; exact e8
  · rw [hWl st.wHi (fun q hq => mw q (by tauto)), hSl 250 256 (by omega) (by omega) (by omega),
      hWl (slice st.v 4 6) (hvs 4 6)]; exact e9
  · rw [hWl st.sp (fun q hq => mw q (by tauto)), hSl 250 256 (by omega) (by omega) (by omega),
      hWl (slice st.v 0 4 ++ st.wHi) (fun q hq => by
        rcases List.mem_append.mp hq with h | h
        · exact hvs 0 4 q h
        · exact mw q (by tauto))]; exact e10

theorem disj_of_count {L l1 l2 : List Wire} (h : L.Nodup) (hle : ∀ w, (l1 ++ l2).count w ≤ L.count w)
    {q : Wire} (hq : q ∈ l1) : q ∉ l2 :=
  List.disjoint_of_nodup_append (nodup_of_count_le h hle) hq


theorem buildSPosV2_spec (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (pool : Pool)
    (hH : H.length = 256) (hpoolLen : 33 ≤ pool.length)
    (hnd : (H ++ [b1, b2, b3, b4, b5] ++ pool).Nodup)
    (s : State) (m : List Bool) (hz : AllZero pool s.basis) :
    let res := buildSPosV2 H b1 b2 b3 b4 b5 pool
    let s1 := run res.1 m s
    res.2.1.wires ++ res.2.2 = pool ∧
    res.2.1.u.length = 5 ∧ res.2.1.v.length = 6 ∧ res.2.1.wHi.length = 6 ∧ res.2.1.sp.length = 10 ∧
    s1.phase = s.phase ∧
    (∀ q, q ∉ res.2.1.wires → s1.basis q = s.basis q) ∧
    SPosV2Vals H b1 b2 b3 b4 b5 res.2.1 s1.basis := by
  obtain ⟨a0, a1, a2, a3, a4, a5, U, V, Wh, Sp, R, hU, hV, hWh, hSp, rfl⟩ := pool_decomp33 pool hpoolLen
  dsimp only
  rw [buildSPosV2_eq H b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 U V Wh Sp R hU hV hWh hSp]
  dsimp only
  refine ⟨by simp [SPosV2State.wires], hU, hV, hWh, hSp, ?_⟩
  simp only [SPosV2State.wires, SPosV2Vals]
  have hx_len : (slice H 246 250).length = 4 := slice_length_of_le H 246 250 (by omega)
  have hyz_len : (slice H 250 256).length = 6 := slice_length_of_le H 250 256 (by omega)
  have hz_len : (slice H 252 256).length = 4 := slice_length_of_le H 252 256 (by omega)
  have hv46_len : (slice V 4 6).length = 2 := slice_length_of_le V 4 6 (by omega)
  have hv04_len : (slice V 0 4).length = 4 := slice_length_of_le V 0 4 (by omega)
  have hw_len : (slice V 0 4 ++ Wh).length = 10 := by simp [hv04_len, hWh]
  -- distinctness of the 11 Bs5 wires
  have hnd11 : [b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5].Nodup := nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hnd11' := hnd11
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd11'
  obtain ⟨⟨h12, h13, h14, h15, h1a, h1b, h1c, h1s, h1d, h1e⟩,
          ⟨h23, h24, h25, h2a, h2b, h2c, h2s, h2d, h2e⟩,
          ⟨h34, h35, h3a, h3b, h3c, h3s, h3d, h3e⟩,
          ⟨h45, h4a, h4b, h4c, h4s, h4d, h4e⟩,
          ⟨h5a, h5b, h5c, h5s, h5d, h5e⟩,
          ⟨hab, hac, has, had, hae⟩, ⟨hbc, hbs, hbd, hbe⟩, ⟨hcs, hcd, hce⟩, ⟨hsd, hse⟩, hde⟩ := hnd11'
  -- run decomposition
  obtain ⟨m1, m2, m3, m4, m5, hrun⟩ := run_append5' (buildBs5 b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5)
    (addOutOfPlace (slice H 246 250) [a0, a1, a2] U) (addOutOfPlace U (slice H 252 256) V)
    (addOutOfPlace (slice H 250 256) (slice V 4 6) Wh)
    (notReg (slice V 0 4 ++ Wh) ++ addOutOfPlace (slice V 0 4 ++ Wh) (slice H 250 256) Sp ++
      notReg (slice V 0 4 ++ Wh) ++ notReg Sp) m s
  rw [hrun]
  have hzA : AllZero [a0, a1, a2, a3, a4, a5] s.basis := fun q hq => hz q (by simp at hq ⊢; tauto)
  -- Step 1
  have hs1 := buildBs5_run b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 hnd11 s m1 hzA
  set s1 := run (buildBs5 b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5) m1 s with hs1_def
  have h1p : s1.phase = s.phase := by rw [hs1]
  have h1fr : ∀ q, q ∉ [a0, a1, a2, a3, a4, a5] → s1.basis q = s.basis q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hq
    rw [hs1]
    simp only [writeBit_of_ne _ _ q0, writeBit_of_ne _ _ q1, writeBit_of_ne _ _ q2, writeBit_of_ne _ _ q3,
      writeBit_of_ne _ _ q4, writeBit_of_ne _ _ q5]
  have hb1_1 : s1.basis b1 = s.basis b1 := h1fr b1 (by simp [h1a, h1b, h1c, h1s, h1d, h1e])
  have hb2_1 : s1.basis b2 = s.basis b2 := h1fr b2 (by simp [h2a, h2b, h2c, h2s, h2d, h2e])
  have hb3_1 : s1.basis b3 = s.basis b3 := h1fr b3 (by simp [h3a, h3b, h3c, h3s, h3d, h3e])
  have hb4_1 : s1.basis b4 = s.basis b4 := h1fr b4 (by simp [h4a, h4b, h4c, h4s, h4d, h4e])
  have hb5_1 : s1.basis b5 = s.basis b5 := h1fr b5 (by simp [h5a, h5b, h5c, h5s, h5d, h5e])
  have hA1 : s1.basis a3 = (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) ∧
      s1.basis a4 = maj3 (s.basis b1) (s.basis b2) (s.basis b4) ∧
      s1.basis a5 = maj3 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) (s.basis b5) (!s.basis b3) ∧
      s1.basis a0 = (s.basis b1 ^^ s.basis b2 ^^ s.basis b4 ^^ s.basis b5 ^^ !s.basis b3) ∧
      s1.basis a1 = (maj3 (s.basis b1) (s.basis b2) (s.basis b4) ^^ maj3 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) (s.basis b5) (!s.basis b3)) ∧
      s1.basis a2 = (maj3 (s.basis b1) (s.basis b2) (s.basis b4) && maj3 (s.basis b1 ^^ s.basis b2 ^^ s.basis b4) (s.basis b5) (!s.basis b3)) := by
    rw [hs1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
  obtain ⟨hA1_3, hA1_4, hA1_5, hA1_0, hA1_1, hA1_2⟩ := hA1
  -- Helper: anything in H / a-wires is outside U, V, Wh, Sp
  have hnA_U : ∀ q ∈ U, q ∉ [a0, a1, a2, a3, a4, a5] := fun q hq => disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
  have hnA_V : ∀ q ∈ V, q ∉ [a0, a1, a2, a3, a4, a5] := fun q hq => disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
  have hnA_W : ∀ q ∈ Wh, q ∉ [a0, a1, a2, a3, a4, a5] := fun q hq => disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
  have hnA_S : ∀ q ∈ Sp, q ∉ [a0, a1, a2, a3, a4, a5] := fun q hq => disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
  have hpoolz : ∀ q, q ∈ U ∨ q ∈ V ∨ q ∈ Wh ∨ q ∈ Sp → s.basis q = false := fun q hq =>
    hz q (by simp only [List.mem_cons, List.mem_append]; tauto)
  -- Step 2: u := x + bs
  have hzU1 : AllZero U s1.basis := fun q hq => by rw [h1fr q (hnA_U q hq)]; exact hpoolz q (Or.inl hq)
  have h2 := addOutOfPlace_spec (slice H 246 250) [a0, a1, a2] U (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hx_len, hU]; omega) (by simp [hU]) s1 m2 hzU1
  dsimp only at h2
  obtain ⟨h2p, h2v, h2fr⟩ := h2
  set s2 := run (addOutOfPlace (slice H 246 250) [a0, a1, a2] U) m2 s1 with hs2_def
  -- Step 3: v := u + z
  have hzV2 : AllZero V s2.basis := fun q hq => by
    rw [h2fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h1fr q (hnA_V q hq)]; exact hpoolz q (Or.inr (Or.inl hq))
  have h3 := addOutOfPlace_spec U (slice H 252 256) V (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hU, hV]; omega) (by rw [hz_len, hV]; omega) s2 m3 hzV2
  dsimp only at h3
  obtain ⟨h3p, h3v, h3fr⟩ := h3
  set s3 := run (addOutOfPlace U (slice H 252 256) V) m3 s2 with hs3_def
  -- Step 4: wHi := yz + v[4..6]
  have hzW3 : AllZero Wh s3.basis := fun q hq => by
    rw [h3fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h2fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h1fr q (hnA_W q hq)]
    exact hpoolz q (Or.inr (Or.inr (Or.inl hq)))
  have h4 := addOutOfPlace_spec (slice H 250 256) (slice V 4 6) Wh (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hyz_len, hWh]) (by rw [hv46_len, hWh]; omega) s3 m4 hzW3
  dsimp only at h4
  obtain ⟨h4p, h4v, h4fr⟩ := h4
  set s4 := run (addOutOfPlace (slice H 250 256) (slice V 4 6) Wh) m4 s3 with hs4_def
  -- Steps 5–8: sp := ~((~w) + yz)
  obtain ⟨n1, n2, n3, n4, hrun'⟩ := run_append4' (notReg (slice V 0 4 ++ Wh))
    (addOutOfPlace (slice V 0 4 ++ Wh) (slice H 250 256) Sp) (notReg (slice V 0 4 ++ Wh)) (notReg Sp) m5 s4
  rw [hrun']
  have hw_nd : (slice V 0 4 ++ Wh).Nodup := nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hSp_nd : Sp.Nodup := nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hs5 := notReg_run (slice V 0 4 ++ Wh) hw_nd s4 n1
  set s5 := run (notReg (slice V 0 4 ++ Wh)) n1 s4 with hs5_def
  have hzS5 : AllZero Sp s5.basis := fun q hq => by
    have hqw : q ∉ slice V 0 4 ++ Wh := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    rw [hs5]; simp only [hqw, ↓reduceIte]
    rw [h4fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h3fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq),
      h2fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h1fr q (hnA_S q hq)]
    exact hpoolz q (Or.inr (Or.inr (Or.inr hq)))
  have h6 := addOutOfPlace_spec (slice V 0 4 ++ Wh) (slice H 250 256) Sp (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hw_len, hSp]) (by rw [hyz_len, hSp]; omega) s5 n2 hzS5
  dsimp only at h6
  obtain ⟨h6p, h6v, h6fr⟩ := h6
  set s6 := run (addOutOfPlace (slice V 0 4 ++ Wh) (slice H 250 256) Sp) n2 s5 with hs6_def
  have hs7 := notReg_run (slice V 0 4 ++ Wh) hw_nd s6 n3
  set s7 := run (notReg (slice V 0 4 ++ Wh)) n3 s6 with hs7_def
  have hs8 := notReg_run Sp hSp_nd s7 n4
  have h8sp := notReg_spec Sp hSp_nd s7 n4
  dsimp only at h8sp
  set s8 := run (notReg Sp) n4 s7 with hs8_def
  -- pointwise summary: outside `Sp`, `s8 = s4`
  have h84 : ∀ q, q ∉ Sp → s8.basis q = s4.basis q := fun q hq => by
    rw [hs8]; simp only [hq, ↓reduceIte]
    rw [hs7]
    by_cases hqw : q ∈ slice V 0 4 ++ Wh
    · simp only [hqw, ↓reduceIte]; rw [h6fr q hq, hs5]; simp only [hqw, ↓reduceIte, Bool.not_not]
    · simp only [hqw, ↓reduceIte]; rw [h6fr q hq, hs5]; simp only [hqw, ↓reduceIte]
  have hp8 : s8.phase = s.phase := by
    rw [hs8]; dsimp only; rw [hs7]; dsimp only; rw [h6p, hs5]; dsimp only; rw [h4p, h3p, h2p, h1p]
  -- frame wrt the touched wires
  have h41 : ∀ q, q ∉ U → q ∉ V → q ∉ Wh → s4.basis q = s1.basis q := fun q h1 h2 h3 => by
    rw [h4fr q h3, h3fr q h2, h2fr q h1]
  have hmemw : ∀ q ∈ slice V 0 4 ++ Wh, q ∈ V ∨ q ∈ Wh := fun q hq => by
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inr h
  have hmemv : ∀ lo hi, ∀ q ∈ slice V lo hi, q ∈ V := fun lo hi q h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  -- H-slice and a-wire facts
  have hHfr : ∀ lo hi, ∀ q ∈ slice H lo hi, s8.basis q = s.basis q := fun lo hi q hq => by
    have hqH : q ∈ H := List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have hU' : q ∉ U := disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH
    have hV' : q ∉ V := disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH
    have hW' : q ∉ Wh := disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH
    have hS' : q ∉ Sp := disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH
    have hA' : q ∉ [a0, a1, a2, a3, a4, a5] := disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH
    rw [h84 q hS', h41 q hU' hV' hW', h1fr q hA']
  have hbfr : ∀ q ∈ [b1, b2, b3, b4, b5], s8.basis q = s.basis q := fun q hq => by
    have hU' : q ∉ U := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hV' : q ∉ V := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hW' : q ∉ Wh := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hS' : q ∉ Sp := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hA' : q ∉ [a0, a1, a2, a3, a4, a5] := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    rw [h84 q hS', h41 q hU' hV' hW', h1fr q hA']
  have hafr : ∀ q ∈ [a0, a1, a2, a3, a4, a5], s8.basis q = s1.basis q := fun q hq => by
    have hU' : q ∉ U := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hV' : q ∉ V := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hW' : q ∉ Wh := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hS' : q ∉ Sp := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    rw [h84 q hS', h41 q hU' hV' hW']
  have rv_eq : ∀ (r : List Wire) (b b' : BasisState), (∀ q ∈ r, b q = b' q) → regValue r b = regValue r b' :=
    fun r b b' h => (regValue_eq_iff r b b').mpr h
  have hU8 : regValue U s8.basis = regValue U s2.basis := rv_eq _ _ _ (fun q hq => by
    have hV' : q ∉ V := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hW' : q ∉ Wh := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hS' : q ∉ Sp := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    rw [h84 q hS', h4fr q hW', h3fr q hV'])
  have hV8 : ∀ q ∈ V, s8.basis q = s3.basis q := fun q hq => by
    have hW' : q ∉ Wh := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    have hS' : q ∉ Sp := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    rw [h84 q hS', h4fr q hW']
  have hW8 : ∀ q ∈ Wh, s8.basis q = s4.basis q := fun q hq => h84 q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)
  have hw8 : regValue (slice V 0 4 ++ Wh) s8.basis = regValue (slice V 0 4 ++ Wh) s4.basis :=
    rv_eq _ _ _ (fun q hq => by
      rcases hmemw q hq with h | h
      · exact h84 q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) h)
      · exact hW8 q h)
  have hbs8 : regValue [a0, a1, a2] s8.basis = regValue [a0, a1, a2] s1.basis :=
    rv_eq _ _ _ (fun q hq => hafr q (by simp at hq ⊢; tauto))
  have hH8 : ∀ lo hi, regValue (slice H lo hi) s8.basis = regValue (slice H lo hi) s.basis :=
    fun lo hi => rv_eq _ _ _ (hHfr lo hi)
  have hH1 : ∀ lo hi, regValue (slice H lo hi) s1.basis = regValue (slice H lo hi) s.basis :=
    fun lo hi => rv_eq _ _ _ (fun q hq => by
      have hqH : q ∈ H := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      exact h1fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH))
  have hH_s3 : ∀ lo hi, regValue (slice H lo hi) s3.basis = regValue (slice H lo hi) s.basis :=
    fun lo hi => rv_eq _ _ _ (fun q hq => by
      have hqH : q ∈ H := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      rw [h3fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH), h2fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH),
        h1fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH)])
  have hH_s5 : regValue (slice H 250 256) s5.basis = regValue (slice H 250 256) s.basis :=
    rv_eq _ _ _ (fun q hq => by
      have hqH : q ∈ H := List.mem_of_mem_drop (List.mem_of_mem_take hq)
      have hqw : q ∉ slice V 0 4 ++ Wh := fun h => by
        rcases hmemw q h with h' | h'
        · exact disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH h'
        · exact disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH h'
      rw [hs5]; simp only [hqw, ↓reduceIte]
      rw [h41 q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH) (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH)
        (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH), h1fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH)])
  have hw5 : regValue (slice V 0 4 ++ Wh) s5.basis = 2 ^ 10 - 1 - regValue (slice V 0 4 ++ Wh) s4.basis := by
    have := notReg_spec (slice V 0 4 ++ Wh) hw_nd s4 n1
    dsimp only at this; rw [this.2.1, hw_len]
  have hS7 : regValue Sp s7.basis = regValue Sp s6.basis := rv_eq _ _ _ (fun q hq => by
    have hqw : q ∉ slice V 0 4 ++ Wh := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
    rw [hs7]; simp only [hqw, ↓reduceIte])
  refine ⟨hp8, ?_, ?_⟩
  · -- frame
    intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨⟨⟨⟨⟨q0, q1, q2, q3, q4, q5⟩, qU⟩, qV⟩, qW⟩, qS⟩ := hq
    rw [h84 q qS, h41 q qU qV qW, h1fr q (by simp [q0, q1, q2, q3, q4, q5])]
  · have hH_s2 : ∀ lo hi, regValue (slice H lo hi) s2.basis = regValue (slice H lo hi) s.basis :=
      fun lo hi => rv_eq _ _ _ (fun q hq => by
        have hqH : q ∈ H := List.mem_of_mem_drop (List.mem_of_mem_take hq)
        rw [h2fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH), h1fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH)])
    have hWlt : regValue (slice V 0 4 ++ Wh) s4.basis < 2 ^ 10 := by
      have := regValue_lt (slice V 0 4 ++ Wh) s4.basis; rwa [hw_len] at this
    have hYlt : regValue (slice H 250 256) s.basis < 2 ^ 6 := by
      have := regValue_lt (slice H 250 256) s.basis; rwa [hyz_len] at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hafr a3 (by simp), hbfr b1 (by simp), hbfr b2 (by simp), hbfr b4 (by simp), hA1_3]
    · rw [hafr a4 (by simp), hbfr b1 (by simp), hbfr b2 (by simp), hbfr b4 (by simp), hA1_4]
    · rw [hafr a5 (by simp), hafr a3 (by simp), hbfr b5 (by simp), hbfr b3 (by simp), hA1_5, hA1_3]
    · rw [hafr a0 (by simp), hafr a3 (by simp), hbfr b5 (by simp), hbfr b3 (by simp), hA1_0, hA1_3]
    · rw [hafr a1 (by simp), hafr a4 (by simp), hafr a5 (by simp), hA1_1, hA1_4, hA1_5]
    · rw [hafr a2 (by simp), hafr a4 (by simp), hafr a5 (by simp), hA1_2, hA1_4, hA1_5]
    · rw [hU8, h2v, hU, hH8, hH1, hbs8]
    · rw [rv_eq V _ _ hV8, h3v, hV, hU8, hH8, hH_s2]
    · rw [rv_eq Wh _ _ hW8, h4v, hWh, hH8, hH_s3, rv_eq (slice V 4 6) _ _ (fun q hq => hV8 q (hmemv 4 6 q hq))]
    · rw [h8sp.2.1, hSp, hS7, h6v, hSp, hw5, hH_s5, hw8, hH8]
      omega

theorem unbuildSPosV2_spec (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (st : SPosV2State) (pool : Pool)
    (hH : H.length = 256) (hUl : st.u.length = 5) (hVl : st.v.length = 6) (hWl : st.wHi.length = 6)
    (hSl : st.sp.length = 10)
    (hnd : (H ++ [b1, b2, b3, b4, b5] ++ st.wires).Nodup)
    (s : State) (m : List Bool) (hv : SPosV2Vals H b1 b2 b3 b4 b5 st s.basis) :
    let r := unbuildSPosV2_0T H b1 b2 b3 b4 b5 st pool
    let s' := run r.1 m s
    List.Perm r.2 (st.wires ++ pool) ∧ s'.phase = s.phase ∧ AllZero st.wires s'.basis ∧
    ∀ q, q ∉ st.wires → s'.basis q = s.basis q := by
  dsimp only
  rw [unbuildSPosV2_eq]
  dsimp only
  refine ⟨List.perm_iff_count.mpr (fun w => by
    simp only [release, SPosV2State.wires, List.count_append, List.count_reverse, count_cons_eq, List.count_nil]; omega), ?_⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, U, V, Wh, Sp⟩ := st
  simp only [SPosV2State.wires, SPosV2Vals] at hv hnd hUl hVl hWl hSl ⊢
  obtain ⟨v3, v4, v5, v0, v1, v2, vU, vV, vW, vS⟩ := hv
  have hx_len : (slice H 246 250).length = 4 := slice_length_of_le H 246 250 (by omega)
  have hyz_len : (slice H 250 256).length = 6 := slice_length_of_le H 250 256 (by omega)
  have hz_len : (slice H 252 256).length = 4 := slice_length_of_le H 252 256 (by omega)
  have hv46_len : (slice V 4 6).length = 2 := slice_length_of_le V 4 6 (by omega)
  have hv04_len : (slice V 0 4).length = 4 := slice_length_of_le V 0 4 (by omega)
  have hw_len : (slice V 0 4 ++ Wh).length = 10 := by simp [hv04_len, hWl]
  have hw_nd : (slice V 0 4 ++ Wh).Nodup := nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hSp_nd : Sp.Nodup := nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hmemw : ∀ q ∈ slice V 0 4 ++ Wh, q ∈ V ∨ q ∈ Wh := fun q hq => by
    rcases List.mem_append.mp hq with h | h
    · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inr h
  have hmemv : ∀ lo hi, ∀ q ∈ slice V lo hi, q ∈ V := fun lo hi q h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  have hmemH : ∀ lo hi, ∀ q ∈ slice H lo hi, q ∈ H := fun lo hi q h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  have rv_eq : ∀ (r : List Wire) (b b' : BasisState), (∀ q ∈ r, b q = b' q) → regValue r b = regValue r b' :=
    fun r b b' h => (regValue_eq_iff r b b').mpr h
  obtain ⟨m1, m2, m3, m4, m5, hrun⟩ := run_append5'
    (notReg Sp ++ notReg (slice V 0 4 ++ Wh) ++ uncomputeAddOop0T (slice V 0 4 ++ Wh) (slice H 250 256) Sp ++
      notReg (slice V 0 4 ++ Wh))
    (uncomputeAddOop0T (slice H 250 256) (slice V 4 6) Wh) (uncomputeAddOop0T U (slice H 252 256) V)
    (uncomputeAddOop0T (slice H 246 250) [a0, a1, a2] U)
    (unbuildBs5_3 a4 a5 a1 a2 ++ unbuildBs5_2 a3 b5 b3 a5 a0 ++ unbuildBs5_1 b1 b2 b4 a3 a4) m s
  rw [hrun]
  obtain ⟨n1, n2, n3, n4, hrun1⟩ := run_append4' (notReg Sp) (notReg (slice V 0 4 ++ Wh))
    (uncomputeAddOop0T (slice V 0 4 ++ Wh) (slice H 250 256) Sp) (notReg (slice V 0 4 ++ Wh)) m1 s
  rw [hrun1]
  -- t1, t2: complement sp and w
  have ht1 := notReg_run Sp hSp_nd s n1
  set t1 := run (notReg Sp) n1 s with ht1_def
  have ht2 := notReg_run (slice V 0 4 ++ Wh) hw_nd t1 n2
  set t2 := run (notReg (slice V 0 4 ++ Wh)) n2 t1 with ht2_def
  have hSw : ∀ q ∈ Sp, q ∉ slice V 0 4 ++ Wh := fun q hq h => by
    rcases hmemw q h with h' | h'
    · exact disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) h' hq
    · exact disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) h' hq
  have hYSp : ∀ q ∈ slice H 250 256, q ∉ Sp := fun q hq => disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) (hmemH _ _ q hq)
  have hYw : ∀ q ∈ slice H 250 256, q ∉ slice V 0 4 ++ Wh := fun q hq h => by
    rcases hmemw q h with h' | h'
    · exact disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) (hmemH _ _ q hq) h'
    · exact disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) (hmemH _ _ q hq) h'
  have hS2 : regValue Sp t2.basis = 2 ^ 10 - 1 - regValue Sp s.basis := by
    rw [rv_eq Sp t2.basis t1.basis (fun q hq => by rw [ht2]; simp only [hSw q hq, ↓reduceIte])]
    have := notReg_spec Sp hSp_nd s n1; dsimp only at this; rw [this.2.1, hSl]
  have hw2 : regValue (slice V 0 4 ++ Wh) t2.basis = 2 ^ 10 - 1 - regValue (slice V 0 4 ++ Wh) s.basis := by
    have := notReg_spec (slice V 0 4 ++ Wh) hw_nd t1 n2; dsimp only at this; rw [this.2.1, hw_len]
    rw [rv_eq _ t1.basis s.basis (fun q hq => by
      rw [ht1]; have : q ∉ Sp := fun h => hSw q h hq
      simp only [this, ↓reduceIte])]
  have hY2 : regValue (slice H 250 256) t2.basis = regValue (slice H 250 256) s.basis :=
    rv_eq _ _ _ (fun q hq => by
      rw [ht2]; simp only [hYw q hq, ↓reduceIte]; rw [ht1]; simp only [hYSp q hq, ↓reduceIte])
  have hWlt : regValue (slice V 0 4 ++ Wh) s.basis < 2 ^ 10 := by
    have := regValue_lt (slice V 0 4 ++ Wh) s.basis; rwa [hw_len] at this
  have hYlt : regValue (slice H 250 256) s.basis < 2 ^ 6 := by
    have := regValue_lt (slice H 250 256) s.basis; rwa [hyz_len] at this
  have h3 := uncomputeAddOop0T_spec (slice V 0 4 ++ Wh) (slice H 250 256) Sp (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hw_len, hSl]) (by rw [hyz_len, hSl]; omega) t2 n3
    (by rw [hS2, hw2, hY2, hSl, vS]; omega)
  dsimp only at h3
  obtain ⟨h3p, h3z, h3fr⟩ := h3
  set t3 := run (uncomputeAddOop0T (slice V 0 4 ++ Wh) (slice H 250 256) Sp) n3 t2 with ht3_def
  have ht4 := notReg_run (slice V 0 4 ++ Wh) hw_nd t3 n4
  set t4 := run (notReg (slice V 0 4 ++ Wh)) n4 t3 with ht4_def
  -- t4 = s outside Sp, and Sp = 0
  have h4s : ∀ q, q ∉ Sp → t4.basis q = s.basis q := fun q hq => by
    rw [ht4]
    by_cases hqw : q ∈ slice V 0 4 ++ Wh
    · simp only [hqw, ↓reduceIte]; rw [h3fr q hq, ht2]; simp only [hqw, ↓reduceIte, Bool.not_not]
      rw [ht1]; simp only [hq, ↓reduceIte]
    · simp only [hqw, ↓reduceIte]; rw [h3fr q hq, ht2]; simp only [hqw, ↓reduceIte]
      rw [ht1]; simp only [hq, ↓reduceIte]
  have h4z : AllZero Sp t4.basis := fun q hq => by
    rw [ht4]; simp only [hSw q hq, ↓reduceIte]; exact h3z q hq
  have h4p : t4.phase = s.phase := by
    rw [ht4]; dsimp only; rw [h3p, ht2]; dsimp only; rw [ht1]
  -- t5: clear wHi
  have hWh4 : ∀ q ∈ Wh, q ∉ Sp := fun q hq => disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
  have h5 := uncomputeAddOop0T_spec (slice H 250 256) (slice V 4 6) Wh (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hyz_len, hWl]) (by rw [hv46_len, hWl]; omega) t4 m2
    (by
      rw [rv_eq Wh _ s.basis (fun q hq => h4s q (hWh4 q hq)), hWl, vW,
        rv_eq (slice H 250 256) t4.basis s.basis (fun q hq => h4s q (hYSp q hq)),
        rv_eq (slice V 4 6) t4.basis s.basis (fun q hq => h4s q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) (hmemv 4 6 q hq)))])
  dsimp only at h5
  obtain ⟨h5p, h5z, h5fr⟩ := h5
  set t5 := run (uncomputeAddOop0T (slice H 250 256) (slice V 4 6) Wh) m2 t4 with ht5_def
  -- t6: clear v
  have h6 := uncomputeAddOop0T_spec U (slice H 252 256) V (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hUl, hVl]; omega) (by rw [hz_len, hVl]; omega) t5 m3
    (by
      rw [rv_eq V _ s.basis (fun q hq => by
            rw [h5fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h4s q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]), hVl, vV,
        rv_eq U t5.basis s.basis (fun q hq => by
            rw [h5fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h4s q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]),
        rv_eq (slice H 252 256) t5.basis s.basis (fun q hq => by
            have hqH := hmemH _ _ q hq
            rw [h5fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH), h4s q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH)])])
  dsimp only at h6
  obtain ⟨h6p, h6z, h6fr⟩ := h6
  set t6 := run (uncomputeAddOop0T U (slice H 252 256) V) m3 t5 with ht6_def
  -- t7: clear u
  have h7 := uncomputeAddOop0T_spec (slice H 246 250) [a0, a1, a2] U (nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
    (by rw [hx_len, hUl]; omega) (by simp [hUl]) t6 m4
    (by
      rw [rv_eq U _ s.basis (fun q hq => by
            rw [h6fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h5fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq),
              h4s q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]), hUl, vU,
        rv_eq [a0, a1, a2] t6.basis s.basis (fun q hq => by
            rw [h6fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h5fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq),
              h4s q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]),
        rv_eq (slice H 246 250) t6.basis s.basis (fun q hq => by
            have hqH := hmemH _ _ q hq
            rw [h6fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH), h5fr q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH),
              h4s q (disj_of_count (l1 := H) hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hqH)])])
  dsimp only at h7
  obtain ⟨h7p, h7z, h7fr⟩ := h7
  set t7 := run (uncomputeAddOop0T (slice H 246 250) [a0, a1, a2] U) m4 t6 with ht7_def
  -- t7 agrees with s outside U, V, Wh, Sp
  have h7s : ∀ q, q ∉ U → q ∉ V → q ∉ Wh → q ∉ Sp → t7.basis q = s.basis q := fun q hU hV hW hS => by
    rw [h7fr q hU, h6fr q hV, h5fr q hW, h4s q hS]
  -- Bs5 unbuild
  have hnd11 : [b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5].Nodup := nodup_of_count_le hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hnd11' := hnd11
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd11'
  obtain ⟨⟨h12, h13, h14, h15, h1a, h1b, h1c, h1s, h1d, h1e⟩,
          ⟨h23, h24, h25, h2a, h2b, h2c, h2s, h2d, h2e⟩,
          ⟨h34, h35, h3a, h3b, h3c, h3s, h3d, h3e⟩,
          ⟨h45, h4a, h4b, h4c, h4s', h4d, h4e⟩,
          ⟨h5a, h5b, h5c, h5s, h5d, h5e⟩,
          ⟨hab, hac, has, had, hae⟩, ⟨hbc, hbs, hbd, hbe⟩, ⟨hcs, hcd, hce⟩, ⟨hsd, hse⟩, hde⟩ := hnd11'
  have h7a : ∀ q ∈ [b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5], t7.basis q = s.basis q := fun q hq =>
    h7s q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq) (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq) (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)
      (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)
  obtain ⟨k1, k2, k3, hrunB⟩ := run_append3 (unbuildBs5_3 a4 a5 a1 a2) (unbuildBs5_2 a3 b5 b3 a5 a0)
    (unbuildBs5_1 b1 b2 b4 a3 a4) m5 t7
  rw [hrunB]
  have hu3 := unbuildBs5_3_run a4 a5 a1 a2 (by simp [hde, Ne.symm hbd, Ne.symm hcd, Ne.symm hbe, Ne.symm hce, hbc]) t7 k1
    (by rw [h7a a1 (by simp), h7a a4 (by simp), h7a a5 (by simp)]; exact v1)
    (by rw [h7a a2 (by simp), h7a a4 (by simp), h7a a5 (by simp)]; exact v2)
  rw [hu3]
  have hu2 := unbuildBs5_2_run a3 b5 b3 a5 a0 (by simp [Ne.symm h5s, Ne.symm h3s, hse, Ne.symm has, Ne.symm h35, h5e, h5a, h3e, h3a, Ne.symm hae]) ⟨t7.phase, writeBit (writeBit t7.basis a1 false) a2 false⟩ k2
    (by
      simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_of_ne]
      rw [h7a a5 (by simp), h7a a3 (by simp), h7a b5 (by simp), h7a b3 (by simp)]; exact v5)
    (by
      simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_of_ne]
      rw [h7a a0 (by simp), h7a a3 (by simp), h7a b5 (by simp), h7a b3 (by simp)]; exact v0)
  rw [hu2]
  have hu1 := unbuildBs5_1_run b1 b2 b4 a3 a4 (by simp [h12, h14, h1s, h1d, h24, h2s, h2d, h4s', h4d, hsd])
    ⟨t7.phase, writeBit (writeBit (writeBit (writeBit t7.basis a1 false) a2 false) a0 false) a5 false⟩ k3
    (by
      simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_of_ne]
      rw [h7a a3 (by simp), h7a b1 (by simp), h7a b2 (by simp), h7a b4 (by simp)]; exact v3)
    (by
      simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_of_ne]
      rw [h7a a4 (by simp), h7a b1 (by simp), h7a b2 (by simp), h7a b4 (by simp)]; exact v4)
  rw [hu1]
  dsimp only
  refine ⟨by rw [h7p, h6p, h5p, h4p], ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((((hq | hq | hq | hq | hq | hq) | hq) | hq) | hq) | hq
    all_goals first
      | (subst hq; simp (disch := first | assumption | exact Ne.symm (by assumption)) only
          [writeBit_self, writeBit_of_ne]; done)
      | (have hqa : q ∉ [a0, a1, a2, a3, a4, a5] := disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hqa
         obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hqa
         simp only [writeBit_of_ne _ _ q0, writeBit_of_ne _ _ q1, writeBit_of_ne _ _ q2, writeBit_of_ne _ _ q3,
           writeBit_of_ne _ _ q4, writeBit_of_ne _ _ q5])
    · exact h7z q hq
    · rw [h7fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]; exact h6z q hq
    · rw [h7fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h6fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]; exact h5z q hq
    · rw [h7fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq), h6fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq),
        h5fr q (disj_of_count hnd (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)) hq)]; exact h4z q hq
  · intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨⟨⟨⟨⟨q0, q1, q2, q3, q4, q5⟩, qU⟩, qV⟩, qW⟩, qS⟩ := hq
    simp only [writeBit_of_ne _ _ q0, writeBit_of_ne _ _ q1, writeBit_of_ne _ _ q2, writeBit_of_ne _ _ q3,
      writeBit_of_ne _ _ q4, writeBit_of_ne _ _ q5]
    exact h7s q qU qV qW qS

theorem buildU_spec (u1 u2 u3 u4 u5 : Wire) (pool : Pool)
    (hpoolLen : 5 ≤ pool.length)
    (hnd : ([u1, u2, u3, u4, u5] ++ pool).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := buildU u1 u2 u3 u4 u5 pool
    let U := res.2.1
    let s' := run res.1 m s
    U.length = 3 ∧
    res.2.2.length = pool.length - 3 ∧
    List.Perm (U ++ res.2.2) pool ∧
    s'.phase = s.phase ∧
    regValue U s'.basis =
      (8 + (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat + (s.basis u5).toNat -
        (s.basis u3).toNat) % 8 ∧
    AllZero res.2.2 s'.basis ∧
    ∀ q, q ∉ U → s'.basis q = s.basis q := by
  unfold buildU
  dsimp (config := { etaStruct := .none }) only
  have ha1 := alloc_perm 3 pool (by (clear * - hpoolLen; omega))
  rcases h1 : alloc 3 pool with ⟨U, p1⟩
  rw [h1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear h1
  rcases hU : U with _ | ⟨U0, _ | ⟨U1, _ | ⟨U2, _ | _⟩⟩⟩ <;> try (simp [hU] at ha1; done)
  subst hU
  dsimp only [List.headD]
  have ha2 := alloc_perm 2 p1 (by (clear * - ha1 hpoolLen; omega))
  rcases h2 : alloc 2 p1 with ⟨cs2, p2⟩
  rw [h2] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear h2
  have hr := release_perm cs2 p2
  have hperm_all : List.Perm ([U0, U1, U2] ++ cs2 ++ p2) pool := by
    rw [List.append_assoc]
    exact (ha2.2.2.append_left [U0, U1, U2]).trans ha1.2.2
  have hnd_all : ([u1, u2, u3, u4, u5] ++ [U0, U1, U2] ++ cs2 ++ p2).Nodup := by
    have hp : List.Perm ([u1, u2, u3, u4, u5] ++ [U0, U1, U2] ++ cs2 ++ p2)
        ([u1, u2, u3, u4, u5] ++ pool) := by
      simpa [List.append_assoc] using hperm_all.append_left [u1, u2, u3, u4, u5]
    exact hp.nodup_iff.mpr hnd
  have hU0 : AllZero [U0, U1, U2] s.basis :=
    AllZero.of_subset (fun w hw => hperm_all.subset (List.mem_append_left _ (List.mem_append_left _ hw))) hpool
  have hcs0 : AllZero cs2 s.basis :=
    AllZero.of_subset (fun w hw => hperm_all.subset (List.mem_append_left _ (List.mem_append_right _ hw))) hpool
  obtain ⟨m1, m2, m3, m4, m5, hrun5⟩ := run_append5 [.CX u1 U0]
    (addGidney [u2] [U0, U1, U2] cs2 none none)
    (addGidney [u4] [U0, U1, U2] cs2 none none)
    (addGidney [u5] [U0, U1, U2] cs2 none none)
    (subGidney [u3] [U0, U1, U2] cs2 none none) m s
  set s1 := run [.CX u1 U0] m1 s
  have hs1_eq : s1 = ⟨s.phase, writeBit s.basis U0 (s.basis U0 ^^ s.basis u1)⟩ := rfl
  have hs1_fr : ∀ q, q ∉ [U0, U1, U2] → s1.basis q = s.basis q := fun q hq => by
    rw [hs1_eq]; exact writeBit_of_ne _ _ (fun h => hq (by simp [h]))
  have hs1_val : regValue [U0, U1, U2] s1.basis = (s.basis u1).toNat := by
    have h01 : U1 ≠ U0 := ne_of_nodup_count hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have h02 : U2 ≠ U0 := ne_of_nodup_count hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    rw [hs1_eq, regValue_cons_eq, regValue_cons_eq, regValue_cons_eq, regValue_nil_eq]
    simp only [writeBit_self, writeBit_of_ne _ _ h01, writeBit_of_ne _ _ h02,
      hU0 U0 (by simp), hU0 U1 (by simp), hU0 U2 (by simp), Bool.false_xor, Bool.toNat_false]
    (clear * -; omega)
  have hcs_not_U : ∀ w ∈ cs2, w ∉ [U0, U1, U2] := fun w hw =>
    not_mem_of_nodup_count_two hnd_all (fun q => by simp only [List.count_append]; (clear * -; omega)) hw
  have hu_not_U : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), x ∉ [U0, U1, U2] := fun x hx =>
    not_mem_of_nodup_count_two hnd_all (fun q => by simp only [List.count_append]; (clear * -; omega)) hx
  have hG2 := addGidney_spec [u2] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha2.1]) s1 m2 (hcs0.congr (fun w hw => hs1_fr w (hcs_not_U w hw)))
  set s2 := run (addGidney [u2] [U0, U1, U2] cs2 none none) m2 s1
  have hG3 := addGidney_spec [u4] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha2.1]) s2 m3
    (hcs0.congr (fun w hw => (hG2.2.2.2 w (by simpa using hcs_not_U w hw)).trans (hs1_fr w (hcs_not_U w hw))))
  set s3 := run (addGidney [u4] [U0, U1, U2] cs2 none none) m3 s2
  have hG4 := addGidney_spec [u5] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha2.1]) s3 m4
    (hcs0.congr (fun w hw => (hG3.2.2.2 w (by simpa using hcs_not_U w hw)).trans
      ((hG2.2.2.2 w (by simpa using hcs_not_U w hw)).trans (hs1_fr w (hcs_not_U w hw)))))
  set s4 := run (addGidney [u5] [U0, U1, U2] cs2 none none) m4 s3
  have hG5 := subGidney_spec [u3] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha2.1]) s4 m5
    (hcs0.congr (fun w hw => (hG4.2.2.2 w (by simpa using hcs_not_U w hw)).trans
      ((hG3.2.2.2 w (by simpa using hcs_not_U w hw)).trans
        ((hG2.2.2.2 w (by simpa using hcs_not_U w hw)).trans (hs1_fr w (hcs_not_U w hw))))))
  set s5 := run (subGidney [u3] [U0, U1, U2] cs2 none none) m5 s4
  have hfr : ∀ q, q ∉ [U0, U1, U2] → s5.basis q = s.basis q := fun q hq => by
    have hq' : q ∉ [U0, U1, U2] ++ optL none := by simpa using hq
    rw [hG5.2.2.2 q hq', hG4.2.2.2 q hq', hG3.2.2.2 q hq', hG2.2.2.2 q hq', hs1_fr q hq]
  have hval : regValue [U0, U1, U2] s5.basis =
      (8 + (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat + (s.basis u5).toNat -
        (s.basis u3).toNat) % 8 := by
    have hu2_eq : s1.basis u2 = s.basis u2 := hs1_fr u2 (hu_not_U u2 (by simp))
    have hu4_eq : s2.basis u4 = s.basis u4 :=
      (hG2.2.2.2 u4 (by simpa using hu_not_U u4 (by simp))).trans (hs1_fr u4 (hu_not_U u4 (by simp)))
    have hu5_eq : s3.basis u5 = s.basis u5 :=
      (hG3.2.2.2 u5 (by simpa using hu_not_U u5 (by simp))).trans
        ((hG2.2.2.2 u5 (by simpa using hu_not_U u5 (by simp))).trans (hs1_fr u5 (hu_not_U u5 (by simp))))
    have hu3_eq : s4.basis u3 = s.basis u3 :=
      (hG4.2.2.2 u3 (by simpa using hu_not_U u3 (by simp))).trans
        ((hG3.2.2.2 u3 (by simpa using hu_not_U u3 (by simp))).trans
          ((hG2.2.2.2 u3 (by simpa using hu_not_U u3 (by simp))).trans (hs1_fr u3 (hu_not_U u3 (by simp)))))
    have hb1 := Bool.toNat_le (s.basis u1); have hb2 := Bool.toNat_le (s.basis u2)
    have hb3 := Bool.toNat_le (s.basis u3); have hb4 := Bool.toNat_le (s.basis u4)
    have hb5 := Bool.toNat_le (s.basis u5)
    have hv2 : regValue [U0, U1, U2] s2.basis = (s.basis u1).toNat + (s.basis u2).toNat := by
      rw [hG2.2.1, hs1_val, regValue_singleton_eq, hu2_eq, optVal_none]; simp only [List.length_cons, List.length_nil]; (clear * - hb1 hb2; omega)
    have hv3 : regValue [U0, U1, U2] s3.basis =
        (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat := by
      rw [hG3.2.1, hv2, regValue_singleton_eq, hu4_eq, optVal_none]; simp only [List.length_cons, List.length_nil]; (clear * - hb1 hb2 hb4; omega)
    have hv4 : regValue [U0, U1, U2] s4.basis =
        (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat + (s.basis u5).toNat := by
      rw [hG4.2.1, hv3, regValue_singleton_eq, hu5_eq, optVal_none]; simp only [List.length_cons, List.length_nil]; (clear * - hb1 hb2 hb4 hb5; omega)
    rw [hG5.2.1, hv4, regValue_singleton_eq, hu3_eq, optVal_none]
    simp only [List.length_cons, List.length_nil]; (clear * -; omega)
  have hperm_out : List.Perm ([U0, U1, U2] ++ release cs2 p2) pool := by
    have hp1 : List.Perm (release cs2 p2) p1 := hr.2.trans ha2.2.2
    exact (hp1.append_left [U0, U1, U2]).trans ha1.2.2
  rw [hrun5]
  refine ⟨rfl, by (clear * - ha1 ha2 hpoolLen hr; omega), hperm_out, by rw [hG5.1, hG4.1, hG3.1, hG2.1]; rfl,
    hval,
    (AllZero.of_subset (fun w hw => hperm_out.subset (List.mem_append_right _ hw)) hpool).congr
      (fun w hw => hfr w (not_mem_of_nodup_append_right
        (hperm_out.nodup_iff.mpr (nodup_of_count_le hnd (fun q => by simp only [List.count_append]; (clear * -; omega)))) hw)),
    hfr⟩

/-- Exact reverse specification of `unbuildU`. -/
theorem unbuildU_spec (u1 u2 u3 u4 u5 : Wire) (U : List Wire) (pool : Pool)
    (hU : U.length = 3) (hpoolLen : 2 ≤ pool.length)
    (hnd : ([u1, u2, u3, u4, u5] ++ U ++ pool).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hUval : regValue U s.basis =
      (8 + (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat + (s.basis u5).toNat -
        (s.basis u3).toNat) % 8) :
    let res := unbuildU u1 u2 u3 u4 u5 U pool
    let s' := run res.1 m s
    res.2.length = pool.length + 3 ∧
    List.Perm res.2 (U ++ pool) ∧
    s'.phase = s.phase ∧
    AllZero res.2 s'.basis ∧
    ∀ q, q ∉ U → s'.basis q = s.basis q := by
  unfold unbuildU
  dsimp (config := { etaStruct := .none }) only
  rcases hUeq : U with _ | ⟨U0, _ | ⟨U1, _ | ⟨U2, _ | _⟩⟩⟩ <;> try (simp [hUeq] at hU; done)
  subst hUeq
  dsimp only [List.headD]
  have ha1 := alloc_perm 2 pool (by (clear * - hpoolLen; omega))
  rcases h1 : alloc 2 pool with ⟨cs2, p1⟩
  rw [h1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear h1
  have hnd_all : ([u1, u2, u3, u4, u5] ++ [U0, U1, U2] ++ cs2 ++ p1).Nodup := by
    have hp : List.Perm ([u1, u2, u3, u4, u5] ++ [U0, U1, U2] ++ cs2 ++ p1)
        ([u1, u2, u3, u4, u5] ++ [U0, U1, U2] ++ pool) := by
      simpa [List.append_assoc] using ha1.2.2.append_left ([u1, u2, u3, u4, u5] ++ [U0, U1, U2])
    exact hp.nodup_iff.mpr hnd
  have hcs0 : AllZero cs2 s.basis :=
    AllZero.of_subset (fun w hw => ha1.2.2.subset (List.mem_append_left _ hw)) hpool
  have hcs_not_U : ∀ w ∈ cs2, w ∉ [U0, U1, U2] := fun w hw =>
    not_mem_of_nodup_count_two hnd_all (fun q => by simp only [List.count_append]; (clear * -; omega)) hw
  have hu_not_U : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), x ∉ [U0, U1, U2] := fun x hx =>
    not_mem_of_nodup_count_two hnd_all (fun q => by simp only [List.count_append]; (clear * -; omega)) hx
  obtain ⟨m1, m2, m3, m4, m5, hrun5⟩ := run_append5
    (addGidney [u3] [U0, U1, U2] cs2 none none)
    (subGidney [u5] [U0, U1, U2] cs2 none none)
    (subGidney [u4] [U0, U1, U2] cs2 none none)
    (subGidney [u2] [U0, U1, U2] cs2 none none)
    [.CX u1 U0] m s
  have hG1 := addGidney_spec [u3] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha1.1]) s m1 hcs0
  set s1 := run (addGidney [u3] [U0, U1, U2] cs2 none none) m1 s
  have hG2 := subGidney_spec [u5] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha1.1]) s1 m2
    (hcs0.congr (fun w hw => hG1.2.2.2 w (by simpa using hcs_not_U w hw)))
  set s2 := run (subGidney [u5] [U0, U1, U2] cs2 none none) m2 s1
  have hG3 := subGidney_spec [u4] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha1.1]) s2 m3
    (hcs0.congr (fun w hw => (hG2.2.2.2 w (by simpa using hcs_not_U w hw)).trans
      (hG1.2.2.2 w (by simpa using hcs_not_U w hw))))
  set s3 := run (subGidney [u4] [U0, U1, U2] cs2 none none) m3 s2
  have hG4 := subGidney_spec [u2] [U0, U1, U2] cs2 none none
    (nodup_of_count_le hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil, optL_none]; (clear * -; omega)))
    (by simp) (by simp) (by simp [ha1.1]) s3 m4
    (hcs0.congr (fun w hw => (hG3.2.2.2 w (by simpa using hcs_not_U w hw)).trans
      ((hG2.2.2.2 w (by simpa using hcs_not_U w hw)).trans
        (hG1.2.2.2 w (by simpa using hcs_not_U w hw)))))
  set s4 := run (subGidney [u2] [U0, U1, U2] cs2 none none) m4 s3
  set s5 := run [.CX u1 U0] m5 s4
  have hs5_basis : s5.basis = writeBit s4.basis U0 (s4.basis U0 ^^ s4.basis u1) := rfl
  have hfr : ∀ q, q ∉ [U0, U1, U2] → s5.basis q = s.basis q := fun q hq => by
    have hq' : q ∉ [U0, U1, U2] ++ optL none := by simpa using hq
    rw [hs5_basis, writeBit_of_ne _ _ (fun h => hq (by simp [h])),
        hG4.2.2.2 q hq', hG3.2.2.2 q hq', hG2.2.2.2 q hq', hG1.2.2.2 q hq']
  have hs4_val : regValue [U0, U1, U2] s4.basis = (s.basis u1).toNat := by
    have hu5_eq : s1.basis u5 = s.basis u5 := hG1.2.2.2 u5 (by simpa using hu_not_U u5 (by simp))
    have hu4_eq : s2.basis u4 = s.basis u4 :=
      (hG2.2.2.2 u4 (by simpa using hu_not_U u4 (by simp))).trans (hG1.2.2.2 u4 (by simpa using hu_not_U u4 (by simp)))
    have hu2_eq : s3.basis u2 = s.basis u2 :=
      (hG3.2.2.2 u2 (by simpa using hu_not_U u2 (by simp))).trans
        ((hG2.2.2.2 u2 (by simpa using hu_not_U u2 (by simp))).trans (hG1.2.2.2 u2 (by simpa using hu_not_U u2 (by simp))))
    have hb1 := Bool.toNat_le (s.basis u1); have hb2 := Bool.toNat_le (s.basis u2)
    have hb3 := Bool.toNat_le (s.basis u3); have hb4 := Bool.toNat_le (s.basis u4)
    have hb5 := Bool.toNat_le (s.basis u5)
    have hv1 : regValue [U0, U1, U2] s1.basis =
        (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat + (s.basis u5).toNat := by
      rw [hG1.2.1, hUval, regValue_singleton_eq, optVal_none]; simp only [List.length_cons, List.length_nil]
      (clear * - hb1 hb2 hb3 hb4 hb5; omega)
    have hv2 : regValue [U0, U1, U2] s2.basis =
        (s.basis u1).toNat + (s.basis u2).toNat + (s.basis u4).toNat := by
      rw [hG2.2.1, hv1, regValue_singleton_eq, hu5_eq, optVal_none]; simp only [List.length_cons, List.length_nil]; (clear * - hb1 hb2 hb4; omega)
    have hv3 : regValue [U0, U1, U2] s3.basis = (s.basis u1).toNat + (s.basis u2).toNat := by
      rw [hG3.2.1, hv2, regValue_singleton_eq, hu4_eq, optVal_none]; simp only [List.length_cons, List.length_nil]; (clear * - hb1 hb2; omega)
    rw [hG4.2.1, hv3, regValue_singleton_eq, hu2_eq, optVal_none]; simp only [List.length_cons, List.length_nil]; (clear * - hb1; omega)
  have hU_zero : AllZero [U0, U1, U2] s5.basis := by
    have hu1_s4 : s4.basis u1 = s.basis u1 := by
      have hq' : u1 ∉ [U0, U1, U2] ++ optL none := by simpa using hu_not_U u1 (by simp)
      rw [hG4.2.2.2 u1 hq', hG3.2.2.2 u1 hq', hG2.2.2.2 u1 hq', hG1.2.2.2 u1 hq']
    have h01 : U1 ≠ U0 := ne_of_nodup_count hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have h02 : U2 ≠ U0 := ne_of_nodup_count hnd_all (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hbits : s4.basis U0 = s.basis u1 ∧ s4.basis U1 = false ∧ s4.basis U2 = false := by
      simp only [regValue_cons_eq, regValue_nil_eq] at hs4_val
      cases h_u1 : s.basis u1 <;> cases h_0 : s4.basis U0 <;> cases h_1 : s4.basis U1 <;>
      cases h_2 : s4.basis U2 <;> simp [h_u1, h_0, h_1, h_2] at hs4_val ⊢
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [hs5_basis]; simp [hu1_s4, hbits.1]
    · rw [hs5_basis, writeBit_of_ne _ _ h01]; exact hbits.2.1
    · rw [hs5_basis, writeBit_of_ne _ _ h02]; exact hbits.2.2
  have hperm_fin : List.Perm (release [U0, U1, U2] (release cs2 p1)) ([U0, U1, U2] ++ pool) := by
    have hp1 : List.Perm (release cs2 p1) pool := (release_perm cs2 p1).2.trans ha1.2.2
    exact (release_perm [U0, U1, U2] _).2.trans (hp1.append_left [U0, U1, U2])
  have hp_not_U : ∀ q ∈ pool, q ∉ [U0, U1, U2] := fun q hq =>
    not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append]; (clear * -; omega)) hq
  rw [hrun5]
  refine ⟨by rw [hperm_fin.length_eq, List.length_append]; simp [Nat.add_comm], hperm_fin,
    by rw [show s5.phase = s4.phase from rfl, hG4.1, hG3.1, hG2.1, hG1.1],
    (hU_zero.append (hpool.congr (fun w hw => hfr w (hp_not_U w hw)))).of_perm hperm_fin,
    hfr⟩

private theorem carryOut3Bit_arith (u0 u1 u2 w0 w1 w2 : Bool) :
    maj3 u2 w2 (maj3 u1 w1 (u0 && w0)) =
      decide (8 ≤ (u0.toNat + 2 * (u1.toNat + 2 * (u2.toNat + 2 * 0))) +
                  (w0.toNat + 2 * (w1.toNat + 2 * (w2.toNat + 2 * 0)))) := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases w0 <;> cases w1 <;> cases w2 <;> decide

/-- Reusable 6-gate majority-XOR block: `co ^= maj3 a b ci`, leaving `a, b, ci` untouched. -/
private theorem maj_xor_block_run (a b ci co : Wire)
    (hab : a ≠ b) (hac : a ≠ ci) (hao : a ≠ co) (hbc : b ≠ ci) (hbo : b ≠ co) (hco : ci ≠ co)
    (s : State) (m : List Bool) :
    run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX ci b] m s =
      ⟨s.phase, writeBit s.basis co (s.basis co ^^ maj3 (s.basis a) (s.basis b) (s.basis ci))⟩ := by
  rw [run_CX_cons, run_CX_cons, run_CCX_cons, run_CX_cons, run_CX_cons, run_CX_cons, run_nil]
  apply State.extensionality
  · rfl
  · funext q
    by_cases hqco : q = co
    · subst hqco
      simp only [writeBit_self, writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm,
        writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
        writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hao.symm,
        writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
        writeBit_of_ne _ _ hbo, writeBit_of_ne _ _ hbo.symm,
        writeBit_of_ne _ _ hco, writeBit_of_ne _ _ hco.symm, maj3]
      cases s.basis q <;> cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
    · by_cases hqa : q = a
      · subst hqa
        simp only [writeBit_self, writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm,
          writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
          writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hao.symm,
          writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
          writeBit_of_ne _ _ hbo, writeBit_of_ne _ _ hbo.symm,
          writeBit_of_ne _ _ hco, writeBit_of_ne _ _ hco.symm]
        cases s.basis q <;> cases s.basis ci <;> rfl
      · by_cases hqb : q = b
        · subst hqb
          simp only [writeBit_self, writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm,
            writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
            writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hao.symm,
            writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
            writeBit_of_ne _ _ hbo, writeBit_of_ne _ _ hbo.symm,
            writeBit_of_ne _ _ hco, writeBit_of_ne _ _ hco.symm]
          cases s.basis q <;> cases s.basis ci <;> rfl
        · simp only [writeBit_of_ne _ _ hqa, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqco]

/-- Exact specification of `carryOut3Bit` (Kill Test item: `measureX_maj_peel'` + `measureX_and_peel'`). -/
theorem carryOut3Bit_spec (U W3 cs2 : List Wire) (cout : Wire)
    (hU : U.length = 3) (hW3 : W3.length = 3) (hcs : cs2.length = 2)
    (hnd : (U ++ W3 ++ cs2 ++ [cout]).Nodup)
    (s : State) (m : List Bool) (hcs0 : AllZero cs2 s.basis) :
    let out := run (carryOut3Bit U W3 cs2 cout) m s
    out.phase = s.phase ∧
    out.basis cout = (s.basis cout ^^ decide (8 ≤ regValue U s.basis + regValue W3 s.basis)) ∧
    ∀ q, q ≠ cout → out.basis q = s.basis q := by
  rcases hUe : U with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | _⟩⟩⟩ <;> try (simp [hUe] at hU; done)
  rcases hWe : W3 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp [hWe] at hW3; done)
  rcases hCe : cs2 with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> try (simp [hCe] at hcs; done)
  subst hUe hWe hCe
  dsimp only [carryOut3Bit]
  have hc0z : s.basis c0 = false := hcs0 c0 (by simp)
  have hc1z : s.basis c1 = false := hcs0 c1 (by simp)
  have hne : ∀ (a b : Wire),
      (∀ w, ([a, b] : List Wire).count w ≤ ([u0, u1, u2] ++ [w0, w1, w2] ++ [c0, c1] ++ [cout]).count w) →
      a ≠ b := fun _ _ h => ne_of_nodup_count hnd h
  have hu0_c0 : u0 ≠ c0 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw0_c0 : w0 ≠ c0 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu0_c1 : u0 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw0_c1 : w0 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu1_c0 : u1 ≠ c0 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw1_c0 : w1 ≠ c0 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu1_c1 : u1 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw1_c1 : w1 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu1_w1 : u1 ≠ w1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc0_c1 : c0 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu2_c0 : u2 ≠ c0 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw2_c0 : w2 ≠ c0 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu2_c1 : u2 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw2_c1 : w2 ≠ c1 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu2_w2 : u2 ≠ w2 := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu2_co : u2 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw2_co : w2 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc1_co : c1 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc0_co : c0 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu1_co : u1 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw1_co : w1 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu0_co : u0 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw0_co : w0 ≠ cout := hne _ _ (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  let p1 : Program := [.CCX u0 w0 c0]
  let p2 : Program := [.CX c0 u1, .CX c0 w1, .CCX u1 w1 c1, .CX c0 c1, .CX c0 u1, .CX c0 w1]
  let p3 : Program := [.CX c1 u2, .CX c1 w2, .CCX u2 w2 cout, .CX c1 cout, .CX c1 u2, .CX c1 w2]
  let p4 : Program := [.measureX c1 [] [.CZ u1 w1, .CZ u1 c0, .CZ w1 c0]]
  let p5 : Program := [.measureX c0 [] [.CZ u0 w0]]
  have hprog :
      [.CCX u0 w0 c0,
       .CX c0 u1, .CX c0 w1, .CCX u1 w1 c1, .CX c0 c1, .CX c0 u1, .CX c0 w1,
       .CX c1 u2, .CX c1 w2, .CCX u2 w2 cout, .CX c1 cout, .CX c1 u2, .CX c1 w2,
       .measureX c1 [] [.CZ u1 w1, .CZ u1 c0, .CZ w1 c0],
       .measureX c0 [] [.CZ u0 w0]] = p1 ++ p2 ++ p3 ++ p4 ++ p5 := rfl
  rw [hprog]
  obtain ⟨m1, m2, m3, m4, m5, hrun5⟩ := run_append5 p1 p2 p3 p4 p5 m s
  rw [hrun5]
  set c0v : Bool := s.basis u0 && s.basis w0
  have hs1 : run p1 m1 s = ⟨s.phase, writeBit s.basis c0 c0v⟩ := by
    simp only [p1, run_CCX, hc0z, Bool.false_xor, c0v]
  rw [hs1]
  set c1v : Bool := maj3 (s.basis u1) (s.basis w1) c0v
  have hp2 : run p2 m2 ⟨s.phase, writeBit s.basis c0 c0v⟩ =
      ⟨s.phase, writeBit (writeBit s.basis c0 c0v) c1 c1v⟩ := by
    rw [maj_xor_block_run u1 w1 c0 c1 hu1_w1 hu1_c0 hu1_c1 hw1_c0 hw1_c1 hc0_c1]
    simp only [writeBit_self, writeBit_of_ne _ _ hu1_c0, writeBit_of_ne _ _ hw1_c0,
      writeBit_of_ne _ _ hc0_c1.symm, hc1z, Bool.false_xor, c1v]
  rw [hp2]
  set cov : Bool := s.basis cout ^^ maj3 (s.basis u2) (s.basis w2) c1v
  have hp3 : run p3 m3 ⟨s.phase, writeBit (writeBit s.basis c0 c0v) c1 c1v⟩ =
      ⟨s.phase, writeBit (writeBit (writeBit s.basis c0 c0v) c1 c1v) cout cov⟩ := by
    rw [maj_xor_block_run u2 w2 c1 cout hu2_w2 hu2_c1 hu2_co hw2_c1 hw2_co hc1_co]
    simp only [writeBit_self, writeBit_of_ne _ _ hu2_c1, writeBit_of_ne _ _ hu2_c0,
      writeBit_of_ne _ _ hw2_c1, writeBit_of_ne _ _ hw2_c0,
      writeBit_of_ne _ _ hc1_co.symm, writeBit_of_ne _ _ hc0_co.symm, cov]
  rw [hp3]
  set s3 : State := ⟨s.phase, writeBit (writeBit (writeBit s.basis c0 c0v) c1 c1v) cout cov⟩
  have hp4 : run p4 m4 s3 = ⟨s.phase, writeBit s3.basis c1 false⟩ := by
    apply measureX_maj_peel' u1 w1 c0 c1 hu1_c1 hw1_c1 hc0_c1 s3 m4
    simp only [s3, writeBit_of_ne _ _ hc1_co, writeBit_self,
      writeBit_of_ne _ _ hu1_co, writeBit_of_ne _ _ hu1_c1, writeBit_of_ne _ _ hu1_c0,
      writeBit_of_ne _ _ hw1_co, writeBit_of_ne _ _ hw1_c1, writeBit_of_ne _ _ hw1_c0,
      writeBit_of_ne _ _ hc0_co, writeBit_of_ne _ _ hc0_c1, c1v]
  rw [hp4]
  set s4 : State := ⟨s.phase, writeBit s3.basis c1 false⟩
  have hp5 : run p5 m5 s4 = ⟨s.phase, writeBit s4.basis c0 false⟩ := by
    apply measureX_and_peel' u0 w0 c0 hu0_c0 hw0_c0 s4 m5
    simp only [s4, s3, writeBit_of_ne _ _ hc0_c1, writeBit_of_ne _ _ hc0_co, writeBit_self,
      writeBit_of_ne _ _ hu0_c1, writeBit_of_ne _ _ hu0_co, writeBit_of_ne _ _ hu0_c0,
      writeBit_of_ne _ _ hw0_c1, writeBit_of_ne _ _ hw0_co, writeBit_of_ne _ _ hw0_c0, c0v]
  rw [hp5]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [s4, s3, writeBit_of_ne _ _ hc0_co.symm, writeBit_of_ne _ _ hc1_co.symm,
      writeBit_self, cov, c1v, c0v, regValue_cons_eq, regValue_nil_eq]
    rw [carryOut3Bit_arith]
  · intro q hq
    by_cases hqc0 : q = c0
    · subst hqc0; simp [hc0z]
    · by_cases hqc1 : q = c1
      · subst hqc1; simp [s4, writeBit_of_ne _ _ hc0_c1.symm, hc1z]
      · simp [s4, s3, writeBit_of_ne _ _ hqc0, writeBit_of_ne _ _ hqc1, writeBit_of_ne _ _ hq]

/-! ### `propKbcLoop` & `propKbcRevLoop` -/

def propBankKept : List PropBank → List Wire
  | [] => []
  | bk :: bks => (if bk.isKept then [bk.bcout] else []) ++ propBankKept bks

theorem propBankKept_length_le (bks : List PropBank) :
    (propBankKept bks).length ≤ bks.length := by
  induction bks with
  | nil => simp [propBankKept]
  | cons bk rest ih =>
    simp only [propBankKept, List.length_append, List.length_cons]
    cases bk.isKept <;> simp <;> (clear * - ih; omega)

theorem propKbcRevLoop_append (Wlo : List Wire) (bks1 bks2 : List PropBank) (pool : Pool) :
    let r1 := propKbcRevLoop Wlo bks1 pool
    let r2 := propKbcRevLoop Wlo bks2 r1.2
    propKbcRevLoop Wlo (bks1 ++ bks2) pool = (r1.1 ++ r2.1, r2.2) := by
  induction bks1 generalizing pool with
  | nil => simp [propKbcRevLoop]
  | cons bk rest ih =>
    simp only [List.cons_append, propKbcRevLoop]
    rw [ih]
    simp [List.append_assoc]

theorem carry_split_add (v1 v2 a d c : Nat) (hv1 : v1 < 2 ^ a) (hc : c ≤ 1) :
    (v1 + c) % 2 ^ a + 2 ^ a * ((v2 + (decide (2 ^ a ≤ v1 + c)).toNat) % 2 ^ d) =
      (v1 + 2 ^ a * v2 + c) % 2 ^ (a + d) ∧
    decide (2 ^ d ≤ v2 + (decide (2 ^ a ≤ v1 + c)).toNat) =
      decide (2 ^ (a + d) ≤ v1 + 2 ^ a * v2 + c) := by
  have hdiv : (decide (2 ^ a ≤ v1 + c)).toNat = (v1 + c) / 2 ^ a := by
    by_cases h : 2 ^ a ≤ v1 + c
    · have heq : v1 + c = 2 ^ a := by (clear * - h hc hv1; omega)
      rw [decide_eq_true h, heq, Nat.div_self (Nat.two_pow_pos a)]; rfl
    · rw [decide_eq_false h, Nat.div_eq_of_lt (by (clear * - h; omega))]; rfl
  rw [hdiv]
  set r := (v1 + c) % 2 ^ a
  set q := v2 + (v1 + c) / 2 ^ a
  have hr_lt : r < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have hsplit1 : v1 + 2 ^ a * v2 + c = r + 2 ^ a * q := by
    have hdm := Nat.mod_add_div (v1 + c) (2 ^ a)
    calc v1 + 2 ^ a * v2 + c = (v1 + c) + 2 ^ a * v2 := by ring
      _ = (r + 2 ^ a * ((v1 + c) / 2 ^ a)) + 2 ^ a * v2 := by rw [hdm]
      _ = r + 2 ^ a * q := by dsimp only [q]; ring
  have hpow : 2 ^ (a + d) = 2 ^ a * 2 ^ d := Nat.pow_add 2 a d
  have hdm2 := Nat.mod_add_div q (2 ^ d)
  have hqmod_lt : q % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hcomb_lt : r + 2 ^ a * (q % 2 ^ d) < 2 ^ (a + d) := by
    rw [hpow]
    have h1 : 2 ^ a * (q % 2 ^ d) + 2 ^ a ≤ 2 ^ a * 2 ^ d := by
      have : q % 2 ^ d + 1 ≤ 2 ^ d := hqmod_lt
      calc 2 ^ a * (q % 2 ^ d) + 2 ^ a = 2 ^ a * (q % 2 ^ d + 1) := by ring
        _ ≤ 2 ^ a * 2 ^ d := Nat.mul_le_mul_left _ this
    (clear * - h1; omega)
  have hrew : v1 + 2 ^ a * v2 + c = (r + 2 ^ a * (q % 2 ^ d)) + 2 ^ (a + d) * (q / 2 ^ d) := by
    rw [hsplit1, hpow]
    calc r + 2 ^ a * q = r + 2 ^ a * (q % 2 ^ d + 2 ^ d * (q / 2 ^ d)) := by rw [hdm2]
      _ = (r + 2 ^ a * (q % 2 ^ d)) + 2 ^ a * 2 ^ d * (q / 2 ^ d) := by ring
  refine ⟨?_, ?_⟩
  · rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcomb_lt]
  · rw [hsplit1, hpow]
    by_cases hqge : 2 ^ d ≤ q
    · have hge : 2 ^ a * 2 ^ d ≤ r + 2 ^ a * q :=
        Nat.le_trans (Nat.mul_le_mul_left (2 ^ a) hqge) (Nat.le_add_left _ _)
      simp [hqge, hge]
    · have hlt : r + 2 ^ a * q < 2 ^ a * 2 ^ d := by
        have h1 : q + 1 ≤ 2 ^ d := by (clear * - hqge; omega)
        have h2 : 2 ^ a * q + 2 ^ a ≤ 2 ^ a * 2 ^ d := by
          calc 2 ^ a * q + 2 ^ a = 2 ^ a * (q + 1) := by ring
            _ ≤ 2 ^ a * 2 ^ d := Nat.mul_le_mul_left _ h1
        (clear * - h2; omega)
      simp [hqge, show ¬ (2 ^ a * 2 ^ d ≤ r + 2 ^ a * q) by (clear * - hlt; omega)]

theorem sub_of_add_mod (v M c : Nat) (hv : v < M) (hc : c ≤ 1) :
    ((v + c) % M + M - c) % M = v ∧
    decide ((v + c) % M < c) = decide (M ≤ v + c) := by
  by_cases h : M ≤ v + c
  · have hv' : v = M - 1 := by (clear * - h hc hv; omega)
    have hc' : c = 1 := by (clear * - h hc hv; omega)
    have hvc : v + c = M := by (clear * - h hc hv; omega)
    rw [hvc, Nat.mod_self, hc', Nat.zero_add, Nat.mod_eq_of_lt (by (clear * - hv; omega))]
    exact ⟨hv'.symm, by simp [show (0 : Nat) < 1 by (clear * -; omega)]⟩
  · have hvc : (v + c) % M = v + c := Nat.mod_eq_of_lt (by (clear * - h; omega))
    rw [hvc]
    have hsub : v + c + M - c = v + M := by (clear * -; omega)
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    simp [show ¬ (v + c < c) by (clear * -; omega), h]

/-- Exact reverse continuation predicate for `propKbcRevLoop`. -/
def PropRevReady (Wlo : List Wire) (propPos finPos : Nat) (curC bHi : Wire)
    (banks : List PropBank) (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ slice Wlo propPos finPos ++ [curC] ++ propBankKept banks, s2.basis q = s1.basis q) →
    (finPos = 256 → s2.basis bHi = s1.basis bHi) →
    let resR := propKbcRevLoop Wlo banks.reverse pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    regValue (slice Wlo propPos finPos) s3.basis = regValue (slice Wlo propPos finPos) s0.basis ∧
    (finPos = 256 → s3.basis bHi = s0.basis bHi) ∧
    ∀ q, q ∉ slice Wlo propPos finPos ++ (if finPos = 256 then [bHi] else []) ++ propBankKept banks →
      s3.basis q = s2.basis q

/-- Simultaneous forward and reverse specification of `propKbcLoop` / `propKbcRevLoop`. -/
theorem propKbcLoop_spec :
    ∀ (n : Nat) (Wlo : List Wire) (propPos : Nat) (curC bHi : Wire) (pool : Pool)
      (hW : Wlo.length = 256) (hpos : propPos < 256) (hpoolLen : n < pool.length)
      (hnd : (Wlo ++ [curC, bHi] ++ pool).Nodup)
      (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis),
      let res := propKbcLoop n Wlo propPos curC bHi pool
      let banks := res.2.1
      let finPos := res.2.2.1
      let finC := res.2.2.2.1
      let pOut := res.2.2.2.2
      let s1 := run res.1 mF s0
      propPos ≤ finPos ∧ finPos ≤ 256 ∧
      pool.length - n ≤ pOut.length ∧
      List.Perm (propBankKept banks ++ pOut) pool ∧
      finC ∈ curC :: propBankKept banks ∧
      (finPos = 256 → banks ≠ []) ∧
      (n = 0 → banks = [] ∧ finPos = propPos ∧ finC = curC ∧ pOut = pool) ∧
      s1.phase = s0.phase ∧
      AllZero pOut s1.basis ∧
      (∀ q, q ∉ slice Wlo propPos finPos ++ (if finPos = 256 then [bHi] else []) ++ propBankKept banks →
        s1.basis q = s0.basis q) ∧
      regValue (slice Wlo propPos finPos) s1.basis =
        (regValue (slice Wlo propPos finPos) s0.basis + (s0.basis curC).toNat) % 2 ^ (finPos - propPos) ∧
      (finPos = 256 →
        s1.basis bHi = (s0.basis bHi ^^
          decide (2 ^ (256 - propPos) ≤ regValue (slice Wlo propPos 256) s0.basis + (s0.basis curC).toNat))) ∧
      (finPos < 256 →
        s1.basis finC =
          decide (2 ^ (finPos - propPos) ≤ regValue (slice Wlo propPos finPos) s0.basis + (s0.basis curC).toNat)) ∧
      PropRevReady Wlo propPos finPos curC bHi banks pool pOut s0 s1 := by
  intro n
  induction n with
  | zero =>
    intro Wlo propPos curC bHi pool hW hpos hpoolLen hnd s0 mF hpool
    unfold propKbcLoop
    dsimp only
    have hslice_nil : slice Wlo propPos propPos = [] := by simp [slice]
    refine ⟨le_refl _, by (clear * - hpos; omega), by (clear * -; omega), by simp [propBankKept], by simp,
      fun h => by (clear * - h hpos; omega), fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, hpool,
      fun _ _ => rfl, by simp [hslice_nil, regValue_nil_eq, Nat.mod_one],
      fun h => by (clear * - h hpos; omega),
      fun _ => by
        simp only [run_nil, hslice_nil, regValue_nil_eq, Nat.sub_self, Nat.pow_zero, Nat.zero_add]
        cases s0.basis curC <;> decide,
      ?_⟩
    intro pRev s2 mR hperm hz2 hagr _
    dsimp only [List.reverse_nil, propKbcRevLoop, run_nil]
    exact ⟨rfl, hperm, hz2, by simp [hslice_nil, regValue_nil_eq], fun h => by (clear * - h hpos; omega), fun _ _ => rfl⟩
  | succ n ih =>
    intro Wlo propPos curC bHi pool hW hpos hpoolLen hnd s0 mF hpool
    unfold propKbcLoop
    dsimp (config := { etaStruct := .none }) only
    by_cases hfit : 256 - propPos - 1 ≤ pool.length
    · simp only [hfit, ↓reduceIte]
      -- Early exit: single bank covering `[propPos, 256)`, `bcout = bHi`, `isKept = false`
      have ha := alloc_perm (256 - propPos - 1) pool (by (clear * - hfit; omega))
      rcases hal : alloc (256 - propPos - 1) pool with ⟨cs, p1⟩
      rw [hal] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear hal
      have hr := release_perm cs p1
      have hp_perm : List.Perm (release cs p1) pool := hr.2.trans ha.2.2
      have hnd_g : (([] : List Wire) ++ slice Wlo propPos 256 ++ cs ++ optL (some curC) ++ optL (some bHi)).Nodup := by
        have h1 : (Wlo ++ [curC, bHi] ++ (cs ++ p1)).Nodup :=
          (ha.2.2.append_left (Wlo ++ [curC, bHi])).nodup_iff.mpr hnd
        exact nodup_of_count_le h1 (fun w => by
          have hz22 := count_slice_le Wlo propPos 256 w
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - hz22; omega))
      have hcs0 : AllZero cs s0.basis :=
        AllZero.of_subset (fun w hw => ha.2.2.subset (List.mem_append_left _ hw)) hpool
      have hG := addGidney_spec [] (slice Wlo propPos 256) cs (some curC) (some bHi) hnd_g
        (by rw [slice_length_of_le Wlo propPos 256 (by (clear * - hW; omega))]; (clear * - hpos; omega))
        (by simp) (by rw [slice_length_of_le Wlo propPos 256 (by (clear * - hW; omega)), ha.1]) s0 mF hcs0
      set s1 := run (addGidney [] (slice Wlo propPos 256) cs (some curC) (some bHi)) mF s0
      have hslen : (slice Wlo propPos 256).length = 256 - propPos := slice_length_of_le Wlo propPos 256 (by (clear * - hW; omega))
      have hp_not_mod : ∀ w ∈ pool, w ∉ slice Wlo propPos 256 ++ [bHi] := fun w hw =>
        not_mem_of_nodup_count_two hnd (fun q => by
          have hz23 := count_slice_le Wlo propPos 256 q
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hz23; omega)) hw
      refine ⟨by (clear * - hpos; omega), le_refl _, by rw [hp_perm.length_eq]; (clear * -; omega),
        by simpa [propBankKept] using hp_perm, by simp, by simp, fun h => by (clear * - h; omega),
        hG.1,
        (hpool.of_perm hp_perm).congr (fun w hw => hG.2.2.2 w (by simpa using hp_not_mod w (hp_perm.subset hw))),
        fun q hq => hG.2.2.2 q (by simpa [propBankKept] using hq),
        by simpa [hslen, regValue_nil_eq] using hG.2.1,
        fun _ => by simpa [hslen, regValue_nil_eq] using hG.2.2.1 bHi rfl,
        fun h => by (clear * - h; omega),
        ?_⟩
      -- Reverse continuation for early exit
      intro pRev s2 mR hpermR hz2 hagr hbhi_eq
      simp only [List.reverse_singleton, propKbcRevLoop, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hpR_perm : List.Perm pRev pool := hpermR.trans hp_perm
      have haR := alloc_perm (256 - propPos - 1) pRev (by rw [hpR_perm.length_eq]; (clear * - hfit; omega))
      rcases halR : alloc (256 - propPos - 1) pRev with ⟨csR, p1R⟩
      rw [halR] at haR; dsimp (config := { etaStruct := .none }) only at haR ⊢; clear halR
      have hrR := release_perm csR p1R
      have hperm_fin : List.Perm (release csR p1R) pool := (hrR.2.trans haR.2.2).trans hpR_perm
      have hnd_r : (([] : List Wire) ++ slice Wlo propPos 256 ++ csR ++ optL (some curC) ++ optL (some bHi)).Nodup := by
        have h1 : (Wlo ++ [curC, bHi] ++ (csR ++ p1R)).Nodup :=
          ((haR.2.2.trans hpR_perm).append_left (Wlo ++ [curC, bHi])).nodup_iff.mpr hnd
        exact nodup_of_count_le h1 (fun w => by
          have hz24 := count_slice_le Wlo propPos 256 w
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - hz24; omega))
      have hcsR0 : AllZero csR s2.basis :=
        AllZero.of_subset (fun w hw => haR.2.2.subset (List.mem_append_left _ hw)) hz2
      have hSub := subGidney_spec [] (slice Wlo propPos 256) csR (some curC) (some bHi) hnd_r
        (by rw [hslen]; (clear * - hpos; omega)) (by simp) (by rw [hslen, haR.1]) s2 mR hcsR0
      have hpos_eq : propPos + (256 - propPos) = 256 := by (clear * - hpos; omega)
      rw [hpos_eq]
      have hs2_sl : regValue (slice Wlo propPos 256) s2.basis =
          (regValue (slice Wlo propPos 256) s0.basis + (s0.basis curC).toNat) % 2 ^ (256 - propPos) := by
        rw [regValue_congr (slice Wlo propPos 256) s2.basis s1.basis (fun q hq => hagr q (by simp [hq]))]
        simpa [hslen, regValue_nil_eq] using hG.2.1
      have hs2_cur : s2.basis curC = s0.basis curC := by
        have h1 : s2.basis curC = s1.basis curC := hagr curC (by simp)
        have hcur_not : curC ∉ slice Wlo propPos 256 ++ [bHi] :=
          not_mem_of_nodup_count_two hnd (fun q => by
            have hz25 := count_slice_le Wlo propPos 256 q
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hz25; omega)) (by simp : curC ∈ [curC])
        exact h1.trans (hG.2.2.2 curC (by simpa using hcur_not))
      have hv_lt : regValue (slice Wlo propPos 256) s0.basis < 2 ^ (256 - propPos) := by
        simpa [hslen] using regValue_lt (slice Wlo propPos 256) s0.basis
      obtain ⟨hundo1, hundo2⟩ := sub_of_add_mod (regValue (slice Wlo propPos 256) s0.basis)
        (2 ^ (256 - propPos)) (s0.basis curC).toNat hv_lt (Bool.toNat_le _)
      refine ⟨hSub.1, hperm_fin,
        (hz2.of_perm (hrR.2.trans haR.2.2)).congr (fun w hw =>
          hSub.2.2.2 w (by simpa using hp_not_mod w (hperm_fin.subset hw))),
        ?_, fun _ => ?_, fun q hq => hSub.2.2.2 q (by simpa [propBankKept] using hq)⟩
      · rw [hSub.2.1, hslen, hs2_sl, regValue_nil_eq, optVal_some, hs2_cur, Nat.zero_add]
        exact hundo1
      · rw [hSub.2.2.1 bHi rfl, hbhi_eq rfl, hs2_sl, regValue_nil_eq, optVal_some, hs2_cur, Nat.zero_add, hundo2]
        have hb1 := hG.2.2.1 bHi rfl
        simp only [hslen, regValue_nil_eq, optVal_some, Nat.add_zero] at hb1
        rw [hb1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp only [hfit, ↓reduceIte]
      -- Recursive bank: `bsz = pool.length ≥ 1`, `propPos + pool.length < 256`
      have hav : 1 ≤ pool.length := by (clear * - hpoolLen; omega)
      have hnext_lt : propPos + pool.length < 256 := by (clear * - hfit; omega)
      have ha1 := alloc1_perm pool hav
      rcases hal1 : alloc1 pool with ⟨kc, p1⟩
      rw [hal1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear hal1
      have ha2 := alloc_perm (pool.length - 1) p1 (by (clear * - ha1; omega))
      rcases hal2 : alloc (pool.length - 1) p1 with ⟨cs, p2⟩
      rw [hal2] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear hal2
      have hr3 := release_perm cs p2
      set p3 := release cs p2
      have hp3_perm : List.Perm p3 p1 := hr3.2.trans ha2.2.2
      have hp3_len : p3.length = pool.length - 1 := by (clear * - ha1 ha2 hr3; omega)
      have hkcp3_perm : List.Perm (kc :: p3) pool := (hp3_perm.cons kc).trans ha1.2
      have hnd_step : (Wlo ++ [curC, bHi] ++ (kc :: cs ++ p2)).Nodup := by
        have hp : List.Perm (kc :: (cs ++ p2)) pool := (ha2.2.2.cons kc).trans ha1.2
        exact (hp.append_left (Wlo ++ [curC, bHi])).nodup_iff.mpr hnd
      have hnd_g1 : (([] : List Wire) ++ slice Wlo propPos (propPos + pool.length) ++ cs ++
          optL (some curC) ++ optL (some kc)).Nodup :=
        nodup_of_count_le hnd_step (fun w => by
          have hz26 := count_slice_le Wlo propPos (propPos + pool.length) w
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - hz26; omega))
      have hcs0 : AllZero cs s0.basis :=
        AllZero.of_subset (fun w hw => ha1.2.subset (List.mem_cons_of_mem kc (ha2.2.2.subset (List.mem_append_left _ hw)))) hpool
      have hkc0 : s0.basis kc = false := hpool kc (ha1.2.subset (by simp))
      have hsl1_len : (slice Wlo propPos (propPos + pool.length)).length = pool.length := by
        rw [slice_length_of_le Wlo propPos (propPos + pool.length) (by (clear * - hW hfit; omega))]; (clear * -; omega)
      obtain ⟨m1, m2, hrun12⟩ := run_append2
        (addGidney [] (slice Wlo propPos (propPos + pool.length)) cs (some curC) (some kc))
        (propKbcLoop n Wlo (propPos + pool.length) kc bHi p3).1 mF s0
      have hG1 := addGidney_spec [] (slice Wlo propPos (propPos + pool.length)) cs (some curC) (some kc) hnd_g1
        (by rw [hsl1_len]; (clear * - hpoolLen; omega)) (by simp) (by rw [hsl1_len, ha2.1]) s0 m1 hcs0
      set sMid := run (addGidney [] (slice Wlo propPos (propPos + pool.length)) cs (some curC) (some kc)) m1 s0
      have hnd_kcp3 : (Wlo ++ [curC, bHi] ++ (kc :: p3)).Nodup :=
        (hkcp3_perm.append_left (Wlo ++ [curC, bHi])).nodup_iff.mpr hnd
      have hnd_ih : (Wlo ++ [kc, bHi] ++ p3).Nodup :=
        nodup_of_count_le hnd_kcp3 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hp3_not_mod1 : ∀ w ∈ p3, w ∉ slice Wlo propPos (propPos + pool.length) ++ [kc] := fun w hw =>
        not_mem_of_nodup_count_two hnd_kcp3 (fun q => by
          have hz27 := count_slice_le Wlo propPos (propPos + pool.length) q
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hz27; omega)) hw
      have hp3_zero_mid : AllZero p3 sMid.basis :=
        (AllZero.of_subset (fun w hw => hkcp3_perm.subset (List.mem_cons_of_mem kc hw)) hpool).congr
          (fun w hw => hG1.2.2.2 w (by simpa using hp3_not_mod1 w hw))
      have hIH := ih Wlo (propPos + pool.length) kc bHi p3 hW hnext_lt (by (clear * - ha2 hpoolLen hr3; omega)) hnd_ih sMid m2 hp3_zero_mid
      rcases hrec : propKbcLoop n Wlo (propPos + pool.length) kc bHi p3 with ⟨restP, restB, finPos, finC, pOut⟩
      rw [hrec] at hIH hrun12; dsimp (config := { etaStruct := .none }) only at hIH hrun12 ⊢
      obtain ⟨hpos_ih, hfin_le, hpOut_ge, hperm_ih, hfinC_mem, hfin256_ne, _,
              hs1_ph, hpOut_zero, hfr_ih, hval_ih, hbhi_ih, hfinC_ih, hrev_ih⟩ := hIH
      set s1 := run restP m2 sMid
      rw [hrun12]
      have hkept_eq : propBankKept (⟨propPos, pool.length, curC, kc, true⟩ :: restB) = kc :: propBankKept restB := by
        simp [propBankKept]
      have hperm_all : List.Perm ((kc :: propBankKept restB) ++ pOut) pool := by
        rw [List.cons_append]
        exact (hperm_ih.cons kc).trans hkcp3_perm
      have hnd_all : (Wlo ++ [curC, bHi] ++ (kc :: propBankKept restB) ++ pOut).Nodup := by
        have hp : List.Perm (Wlo ++ [curC, bHi] ++ (kc :: propBankKept restB) ++ pOut)
            (Wlo ++ [curC, bHi] ++ pool) := by
          simpa [List.append_assoc] using hperm_all.append_left (Wlo ++ [curC, bHi])
        exact hp.nodup_iff.mpr hnd
      have hslice_comb : slice Wlo propPos finPos =
          slice Wlo propPos (propPos + pool.length) ++ slice Wlo (propPos + pool.length) finPos :=
        slice_split Wlo propPos (propPos + pool.length) finPos (by (clear * -; omega)) hpos_ih
      have hsl1_not_mod2 : ∀ w ∈ slice Wlo propPos (propPos + pool.length),
          w ∉ slice Wlo (propPos + pool.length) finPos ++ (if finPos = 256 then [bHi] else []) ++ propBankKept restB := fun w hw =>
        not_mem_of_nodup_count_two hnd_all (fun q => by
          have hs_le := count_slice_le Wlo propPos finPos q
          have hsp := count_slice_split Wlo propPos (propPos + pool.length) finPos (by (clear * -; omega)) hpos_ih q
          split_ifs <;> simp only [List.count_append, count_cons_eq, List.count_nil] at hs_le hsp ⊢ <;> (clear * - hs_le hsp; omega)) hw
      have hsl2_not_mod1 : ∀ w ∈ slice Wlo (propPos + pool.length) finPos,
          w ∉ slice Wlo propPos (propPos + pool.length) ++ [kc] := fun w hw =>
        not_mem_of_nodup_count_two hnd_all (fun q => by
          have hs_le := count_slice_le Wlo propPos finPos q
          have hsp := count_slice_split Wlo propPos (propPos + pool.length) finPos (by (clear * -; omega)) hpos_ih q
          simp only [List.count_append, count_cons_eq, List.count_nil] at hs_le hsp ⊢; (clear * - hs_le hsp; omega)) hw
      have hbhi_not_mod1 : bHi ∉ slice Wlo propPos (propPos + pool.length) ++ [kc] :=
        not_mem_of_nodup_count_two hnd_all (fun q => by
          have hs := count_slice_le Wlo propPos (propPos + pool.length) q
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hs; omega)) (by simp : bHi ∈ [bHi])
      have hkc_mid : sMid.basis kc =
          decide (2 ^ pool.length ≤ regValue (slice Wlo propPos (propPos + pool.length)) s0.basis + (s0.basis curC).toNat) := by
        have h := hG1.2.2.1 kc rfl
        simp only [hsl1_len, regValue_nil_eq, optVal_some, Nat.add_zero, hkc0, Bool.false_xor] at h
        exact h
      have hsl2_mid : regValue (slice Wlo (propPos + pool.length) finPos) sMid.basis =
          regValue (slice Wlo (propPos + pool.length) finPos) s0.basis :=
        regValue_congr _ _ _ (fun q hq => hG1.2.2.2 q (by simpa using hsl2_not_mod1 q hq))
      have hsl1_s1 : regValue (slice Wlo propPos (propPos + pool.length)) s1.basis =
          (regValue (slice Wlo propPos (propPos + pool.length)) s0.basis + (s0.basis curC).toNat) % 2 ^ pool.length := by
        rw [regValue_congr (slice Wlo propPos (propPos + pool.length)) s1.basis sMid.basis
          (fun q hq => hfr_ih q (hsl1_not_mod2 q hq))]
        simpa [hsl1_len, regValue_nil_eq] using hG1.2.1
      have hadd_comb := carry_split_add
        (regValue (slice Wlo propPos (propPos + pool.length)) s0.basis)
        (regValue (slice Wlo (propPos + pool.length) finPos) s0.basis)
        pool.length (finPos - (propPos + pool.length)) (s0.basis curC).toNat
        (by simpa [hsl1_len] using regValue_lt (slice Wlo propPos (propPos + pool.length)) s0.basis)
        (Bool.toNat_le _)
      have hlen_sum : pool.length + (finPos - (propPos + pool.length)) = finPos - propPos := by (clear * - hpos_ih; omega)
      rw [hlen_sum] at hadd_comb
      have hrv0_split : regValue (slice Wlo propPos finPos) s0.basis =
          regValue (slice Wlo propPos (propPos + pool.length)) s0.basis +
          2 ^ pool.length * regValue (slice Wlo (propPos + pool.length) finPos) s0.basis := by
        rw [hslice_comb, regValue_append_eq, hsl1_len]
      have hrv1_val : regValue (slice Wlo propPos finPos) s1.basis =
          (regValue (slice Wlo propPos finPos) s0.basis + (s0.basis curC).toNat) % 2 ^ (finPos - propPos) := by
        rw [hrv0_split, hslice_comb, regValue_append_eq, hsl1_len, hsl1_s1, hval_ih, hsl2_mid, hkc_mid]
        exact hadd_comb.1
      refine ⟨by (clear * - hpos_ih; omega), hfin_le, by (clear * - ha2 hpOut_ge hr3; omega), by rwa [hkept_eq],
        by rw [hkept_eq]; exact List.mem_cons_of_mem curC hfinC_mem,
        by simp, fun h => by (clear * - h; omega),
        hs1_ph.trans hG1.1, hpOut_zero, ?_, hrv1_val, ?_, ?_, ?_⟩
      · intro q hq
        rw [hkept_eq] at hq
        have hq2 : q ∉ slice Wlo (propPos + pool.length) finPos ++
            (if finPos = 256 then [bHi] else []) ++ propBankKept restB := fun hm => hq (by
          rw [hslice_comb]
          rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
            · exact List.mem_append_left _ (List.mem_append_right _ hm)
          · exact List.mem_append_right _ (List.mem_cons_of_mem kc hm))
        have hq1 : q ∉ slice Wlo propPos (propPos + pool.length) ++ optL (some kc) := fun hm => hq (by
          rw [hslice_comb]
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
          · simp only [optL_some, List.mem_singleton] at hm; subst hm
            exact List.mem_append_right _ (by simp))
        exact (hfr_ih q hq2).trans (hG1.2.2.2 q hq1)
      · intro h256
        subst h256
        have hbhi_mid : sMid.basis bHi = s0.basis bHi := hG1.2.2.2 bHi (by simpa using hbhi_not_mod1)
        rw [hbhi_ih rfl, hbhi_mid, hsl2_mid, hkc_mid, hrv0_split]
        exact congrArg (s0.basis bHi ^^ ·) hadd_comb.2
      · intro hlt256
        rw [hfinC_ih hlt256, hsl2_mid, hkc_mid, hrv0_split]
        exact hadd_comb.2
      · -- Reverse continuation for recursive bank
        intro pRev s2 mR hpermR hz2 hagr hbhi_eq
        rw [List.reverse_cons, propKbcRevLoop_append]
        dsimp (config := { etaStruct := .none }) only
        obtain ⟨mR1, mR2, hrunR⟩ := run_append2
          (propKbcRevLoop Wlo restB.reverse pRev).1
          (propKbcRevLoop Wlo [⟨propPos, pool.length, curC, kc, true⟩] (propKbcRevLoop Wlo restB.reverse pRev).2).1
          mR s2
        rw [hrunR]
        have hagr_ih : ∀ q ∈ slice Wlo (propPos + pool.length) finPos ++ [kc] ++ propBankKept restB,
            s2.basis q = s1.basis q := fun q hq => hagr q (by
          rw [hslice_comb, hkept_eq]
          rcases List.mem_append.mp hq with hq | hq
          · rcases List.mem_append.mp hq with hq | hq
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))
            · simp only [List.mem_singleton] at hq; subst hq
              exact List.mem_append_right _ (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem kc hq))
        have hR1 := hrev_ih pRev s2 mR1 hpermR hz2 hagr_ih hbhi_eq
        rcases hrc1 : propKbcRevLoop Wlo restB.reverse pRev with ⟨pBk1, pMid⟩
        rw [hrc1] at hR1 hrunR; dsimp (config := { etaStruct := .none }) only at hR1 hrunR ⊢
        obtain ⟨hsR1_ph, hpMid_perm, hpMid_zero, hsl2_rest, hbhi_rest, hfr_R1⟩ := hR1
        set sMidR := run pBk1 mR1 s2
        simp only [propKbcRevLoop, ↓reduceIte, List.append_nil]
        have haR := alloc_perm (pool.length - 1) pMid (by rw [hpMid_perm.length_eq]; (clear * - ha2 hr3; omega))
        rcases halR : alloc (pool.length - 1) pMid with ⟨csR, pMid1⟩
        rw [halR] at haR; dsimp (config := { etaStruct := .none }) only at haR ⊢; clear halR
        have hnd_r1 : (([] : List Wire) ++ slice Wlo propPos (propPos + pool.length) ++ csR ++
            optL (some curC) ++ optL (some kc)).Nodup := by
          have hp : List.Perm (kc :: (csR ++ pMid1)) pool :=
            ((haR.2.2.trans hpMid_perm).cons kc).trans hkcp3_perm
          have h1 : (Wlo ++ [curC, bHi] ++ (kc :: csR ++ pMid1)).Nodup :=
            (hp.append_left (Wlo ++ [curC, bHi])).nodup_iff.mpr hnd
          exact nodup_of_count_le h1 (fun w => by
            have hz28 := count_slice_le Wlo propPos (propPos + pool.length) w
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - hz28; omega))
        have hcsR0 : AllZero csR sMidR.basis :=
          AllZero.of_subset (fun w hw => haR.2.2.subset (List.mem_append_left _ hw)) hpMid_zero
        have hSub1 := subGidney_spec [] (slice Wlo propPos (propPos + pool.length)) csR
          (some curC) (some kc) hnd_r1 (by rw [hsl1_len]; (clear * - hpoolLen; omega)) (by simp) (by rw [hsl1_len, haR.1])
          sMidR mR2 hcsR0
        set s3 := run (subGidney [] (slice Wlo propPos (propPos + pool.length)) csR (some curC) (some kc)) mR2 sMidR
        have hcur_not_mod2 : curC ∉ slice Wlo (propPos + pool.length) finPos ++
            (if finPos = 256 then [bHi] else []) ++ propBankKept restB :=
          not_mem_of_nodup_count_two hnd_all (fun q => by
            have hs := count_slice_le Wlo (propPos + pool.length) finPos q
            split_ifs <;> simp only [List.count_append, count_cons_eq, List.count_nil] at hs ⊢ <;> (clear * - hs; omega))
            (by simp : curC ∈ [curC])
        have hkc_not_mod2 : kc ∉ slice Wlo (propPos + pool.length) finPos ++
            (if finPos = 256 then [bHi] else []) ++ propBankKept restB :=
          not_mem_of_nodup_count_two hnd_all (fun q => by
            have hs := count_slice_le Wlo (propPos + pool.length) finPos q
            split_ifs <;> simp only [List.count_append, count_cons_eq, List.count_nil] at hs ⊢ <;> (clear * - hs; omega))
            (by simp : kc ∈ [kc])
        have hcur_not_mod1 : curC ∉ slice Wlo propPos (propPos + pool.length) ++ [kc] :=
          not_mem_of_nodup_count_two hnd_all (fun q => by
            have hs := count_slice_le Wlo propPos (propPos + pool.length) q
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hs; omega))
            (by simp : curC ∈ [curC])
        have hsMidR_sl1 : regValue (slice Wlo propPos (propPos + pool.length)) sMidR.basis =
            (regValue (slice Wlo propPos (propPos + pool.length)) s0.basis + (s0.basis curC).toNat) % 2 ^ pool.length := by
          rw [regValue_congr (slice Wlo propPos (propPos + pool.length)) sMidR.basis s1.basis (fun q hq =>
            (hfr_R1 q (hsl1_not_mod2 q hq)).trans (hagr q (by rw [hslice_comb]; simp [hq])))]
          exact hsl1_s1
        have hsMidR_cur : sMidR.basis curC = s0.basis curC := by
          rw [hfr_R1 curC hcur_not_mod2, hagr curC (by simp), hfr_ih curC hcur_not_mod2,
              hG1.2.2.2 curC (by simpa using hcur_not_mod1)]
        have hsMidR_kc : sMidR.basis kc =
            decide (2 ^ pool.length ≤ regValue (slice Wlo propPos (propPos + pool.length)) s0.basis + (s0.basis curC).toNat) := by
          rw [hfr_R1 kc hkc_not_mod2, hagr kc (by rw [hkept_eq]; simp), hfr_ih kc hkc_not_mod2, hkc_mid]
        obtain ⟨hundo1, hundo2⟩ := sub_of_add_mod
          (regValue (slice Wlo propPos (propPos + pool.length)) s0.basis)
          (2 ^ pool.length) (s0.basis curC).toNat
          (by simpa [hsl1_len] using regValue_lt (slice Wlo propPos (propPos + pool.length)) s0.basis)
          (Bool.toNat_le _)
        have hkc_zero3 : s3.basis kc = false := by
          rw [hSub1.2.2.1 kc rfl, hsMidR_kc, hsMidR_sl1, regValue_nil_eq, optVal_some, hsMidR_cur,
              Nat.zero_add, hundo2, Bool.xor_self]
        have hsl1_rest3 : regValue (slice Wlo propPos (propPos + pool.length)) s3.basis =
            regValue (slice Wlo propPos (propPos + pool.length)) s0.basis := by
          rw [hSub1.2.1, hsl1_len, hsMidR_sl1, regValue_nil_eq, optVal_some, hsMidR_cur, Nat.zero_add]
          exact hundo1
        have hsl2_rest3 : regValue (slice Wlo (propPos + pool.length) finPos) s3.basis =
            regValue (slice Wlo (propPos + pool.length) finPos) s0.basis := by
          rw [regValue_congr (slice Wlo (propPos + pool.length) finPos) s3.basis sMidR.basis
            (fun q hq => hSub1.2.2.2 q (by simpa using hsl2_not_mod1 q hq)), hsl2_rest, hsl2_mid]
        have hperm_fin : List.Perm (release1 kc (release csR pMid1)) pool := by
          have hp1 : List.Perm (release csR pMid1) p3 := ((release_perm csR pMid1).2.trans haR.2.2).trans hpMid_perm
          exact ((release1_perm kc _).2.trans (hp1.cons kc)).trans hkcp3_perm
        have hzero_fin : AllZero (release1 kc (release csR pMid1)) s3.basis := by
          have hp_zero3 : AllZero (release csR pMid1) s3.basis := by
            have hp_perm_pMid : List.Perm (release csR pMid1) pMid := (release_perm csR pMid1).2.trans haR.2.2
            exact (hpMid_zero.of_perm hp_perm_pMid).congr (fun w hw =>
              hSub1.2.2.2 w (by simpa using hp3_not_mod1 w (hpMid_perm.subset (hp_perm_pMid.subset hw))))
          exact (AllZero.cons hkc_zero3 hp_zero3).of_perm (release1_perm kc _).2
        refine ⟨hSub1.1.trans hsR1_ph, hperm_fin, hzero_fin,
          by rw [hslice_comb, regValue_append_eq, regValue_append_eq, hsl1_len, hsl1_rest3, hsl2_rest3],
          fun h256 => by
            rw [hSub1.2.2.2 bHi (by simpa using hbhi_not_mod1), hbhi_rest h256,
                hG1.2.2.2 bHi (by simpa using hbhi_not_mod1)],
          fun q hq => by
            rw [hkept_eq] at hq
            have hq2 : q ∉ slice Wlo (propPos + pool.length) finPos ++
                (if finPos = 256 then [bHi] else []) ++ propBankKept restB := fun hm => hq (by
              rw [hslice_comb]
              rcases List.mem_append.mp hm with hm | hm
              · rcases List.mem_append.mp hm with hm | hm
                · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
                · exact List.mem_append_left _ (List.mem_append_right _ hm)
              · exact List.mem_append_right _ (List.mem_cons_of_mem kc hm))
            have hq1 : q ∉ slice Wlo propPos (propPos + pool.length) ++ optL (some kc) := fun hm => hq (by
              rw [hslice_comb]
              rcases List.mem_append.mp hm with hm | hm
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
              · simp only [optL_some, List.mem_singleton] at hm; subst hm
                exact List.mem_append_right _ (by simp))
            exact (hSub1.2.2.2 q hq1).trans (hfr_R1 q hq2)⟩

/-- Standalone reverse theorem `propKbcRevLoop_spec` directly applying `PropRevReady`. -/
theorem propKbcRevLoop_spec (Wlo : List Wire) (propPos finPos : Nat) (curC bHi : Wire)
    (banks : List PropBank) (pIn pOut pRev : Pool) (s0 s1 s2 : State) (mR : List Bool)
    (hReady : PropRevReady Wlo propPos finPos curC bHi banks pIn pOut s0 s1)
    (hperm : List.Perm pRev pOut) (hz2 : AllZero pRev s2.basis)
    (hagr : ∀ q ∈ slice Wlo propPos finPos ++ [curC] ++ propBankKept banks, s2.basis q = s1.basis q)
    (hbhi : finPos = 256 → s2.basis bHi = s1.basis bHi) :
    let resR := propKbcRevLoop Wlo banks.reverse pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    regValue (slice Wlo propPos finPos) s3.basis = regValue (slice Wlo propPos finPos) s0.basis ∧
    (finPos = 256 → s3.basis bHi = s0.basis bHi) ∧
    ∀ q, q ∉ slice Wlo propPos finPos ++ (if finPos = 256 then [bHi] else []) ++ propBankKept banks →
      s3.basis q = s2.basis q :=
  hReady pRev s2 mR hperm hz2 hagr hbhi

/-! ## Section 3A: Reusable Complement Wrappers and Top-Slice KBC Step Lemmas -/

private theorem not_dec1_not_arith (v M : Nat) (c : Bool) (hv : v < M) (hM : 0 < M) :
    M - 1 - (M + (M - 1 - v) - c.toNat) % M = (v + c.toNat) % M ∧
    (c && decide (M - 1 - v = 0)) = decide (M ≤ v + c.toNat) := by
  cases c
  · simp only [Bool.toNat_false, Nat.sub_zero, Nat.add_zero, Bool.false_and]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by (clear * - hv; omega)), Nat.mod_eq_of_lt hv]
    exact ⟨by (clear * - hv; omega), by simp [show ¬ (M ≤ v) by (clear * - hv; omega)]⟩
  · simp only [Bool.toNat_true, Bool.true_and]
    by_cases htop : v = M - 1
    · subst htop
      simp only [Nat.sub_self, decide_true]
      have h1 : M + 0 - 1 = M - 1 := by (clear * -; omega)
      have h2 : M - 1 + 1 = M := by (clear * - hM; omega)
      refine ⟨by rw [h1, Nat.mod_eq_of_lt (by (clear * - hM; omega)), Nat.sub_self, h2, Nat.mod_self],
              by rw [decide_eq_true (by (clear * -; omega))]⟩
    · have hlt : v + 1 < M := by (clear * - htop hv; omega)
      have hne : M - 1 - v ≠ 0 := by (clear * - htop hv; omega)
      have h1 : M + (M - 1 - v) - 1 = (M - 2 - v) + M := by (clear * - htop hv; omega)
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hv; omega)), Nat.mod_eq_of_lt hlt,
          decide_eq_false hne, decide_eq_false (by (clear * - htop hv; omega))]
      exact ⟨by (clear * - htop hv; omega), rfl⟩

/-- Specification of `notReg reg ++ (dec1Kbank reg binW boutW pool).1 ++ notReg reg` (increment by `binW`). -/
theorem not_dec1_not_spec [Sem56Iface] (reg : List Wire) (binW : Wire) (boutW : Option Wire) (pool : Pool)
    (hcap : reg.length - 1 ≤ pool.length ∨ reg.length ≤ pool.length * (pool.length + 1) / 2 - 1)
    (hnd : (binW :: (reg ++ pool ++ optL boutW)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := dec1Kbank reg binW boutW pool
    let s' := run (notReg reg ++ res.1 ++ notReg reg) m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ reg ++ pool ++ optL boutW → s'.basis w = s.basis w) ∧
    regValue reg s'.basis = (regValue reg s.basis + (s.basis binW).toNat) % 2 ^ reg.length ∧
    (∀ bo, boutW = some bo →
      s'.basis bo = (s.basis bo ^^ decide (2 ^ reg.length ≤ regValue reg s.basis + (s.basis binW).toNat))) ∧
    AllZero res.2 s'.basis := by
  dsimp only
  have hRnd : reg.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq]; (clear * -; omega))
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (notReg reg) (dec1Kbank reg binW boutW pool).1 (notReg reg) m s
  rw [hrun3]
  have h1 := notReg_spec reg hRnd s m1
  set s1 := run (notReg reg) m1 s
  have hp_not_reg : ∀ w ∈ pool, w ∉ reg := fun w hw =>
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append, count_cons_eq]; (clear * -; omega)) hw
  have hbin_not_reg : binW ∉ reg :=
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      (by simp : binW ∈ [binW])
  have hpool1 : AllZero pool s1.basis := hpool.congr (fun w hw => h1.2.2 w (hp_not_reg w hw))
  have h2 := Sem56Iface.dec1Kbank_spec reg binW boutW pool hcap hnd s1 m2 hpool1
  set s2 := run (dec1Kbank reg binW boutW pool).1 m2 s1
  have h3 := notReg_spec reg hRnd s2 m3
  set s3 := run (notReg reg) m3 s2
  obtain ⟨ha1, ha2⟩ := not_dec1_not_arith (regValue reg s.basis) (2 ^ reg.length) (s.basis binW)
    (regValue_lt reg s.basis) (Nat.two_pow_pos reg.length)
  have hbin1 : s1.basis binW = s.basis binW := h1.2.2 binW hbin_not_reg
  refine ⟨h2.1, h2.2.1, by rw [h3.1, h2.2.2.1, h1.1], ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hwR : w ∉ reg := fun hm => hw (List.mem_append_left _ (List.mem_append_left _ hm))
    rw [h3.2.2 w hwR, h2.2.2.2.1 w hw, h1.2.2 w hwR]
  · rw [h3.2.1, h2.2.2.2.2.1, h1.2.1, hbin1]
    exact ha1
  · intro bo hbo
    have hbo_not_reg : bo ∉ reg := by
      subst hbo
      exact not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; (clear * -; omega))
        (by simp : bo ∈ [bo])
    rw [h3.2.2 bo hbo_not_reg, h2.2.2.2.2.2.1 bo hbo, h1.2.2 bo hbo_not_reg, hbin1, h1.2.1]
    exact congrArg (s.basis bo ^^ ·) ha2
  · exact h2.2.2.2.2.2.2.congr (fun w hw => h3.2.2 w (hp_not_reg w (h2.2.1.subset hw)))

/-- Specification of `notReg B ++ carryOutFlagConstK flag constVal B cs cout ++ notReg B`
    (toggles `cout` by `B < (if flag then constVal else 0)` when `constVal < 2 ^ B.length`). -/
theorem not_carryOutFlagConstK_not_spec [Sem56Iface]
    (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Wire)
    (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length) (hk : constVal < 2 ^ B.length)
    (hnd : (flag :: cout :: (B ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (notReg B ++ carryOutFlagConstK flag constVal B cs cout ++ notReg B) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ cout → s'.basis w = s.basis w) ∧
    s'.basis cout = (s.basis cout ^^ decide (regValue B s.basis < (if s.basis flag then constVal else 0))) := by
  dsimp only
  have hBnd : B.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq]; (clear * -; omega))
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (notReg B) (carryOutFlagConstK flag constVal B cs cout) (notReg B) m s
  rw [hrun3]
  have h1 := notReg_spec B hBnd s m1
  set s1 := run (notReg B) m1 s
  have hcs_not_B : ∀ w ∈ cs, w ∉ B := fun w hw =>
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append, count_cons_eq]; (clear * -; omega)) hw
  have hf_not_B : flag ∉ B :=
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      (by simp : flag ∈ [flag])
  have hco_not_B : cout ∉ B :=
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      (by simp : cout ∈ [cout])
  have h2 := Sem56Iface.carryOutFlagConstK_spec flag constVal B cs cout hne hcs hnd s1 m2
    (hz.congr (fun w hw => h1.2.2 w (hcs_not_B w hw)))
  set s2 := run (carryOutFlagConstK flag constVal B cs cout) m2 s1
  have h3 := notReg_spec B hBnd s2 m3
  set s3 := run (notReg B) m3 s2
  have hB_back : regValue B s3.basis = regValue B s.basis := by
    have hs2B : regValue B s2.basis = regValue B s1.basis :=
      regValue_congr B s2.basis s1.basis (fun q hq => h2.2.1 q (fun h => hco_not_B (h ▸ hq)))
    rw [h3.2.1, hs2B, h1.2.1]
    have hlt := regValue_lt B s.basis
    (clear * - hlt; omega)
  refine ⟨by rw [h3.1, h2.1, h1.1], ?_, ?_⟩
  · intro w hw
    by_cases hwB : w ∈ B
    · exact (regValue_eq_iff B s3.basis s.basis).mp hB_back w hwB
    · rw [h3.2.2 w hwB, h2.2.1 w hw, h1.2.2 w hwB]
  · rw [h3.2.2 cout hco_not_B, h2.2.2, h1.2.2 cout hco_not_B, h1.2.2 flag hf_not_B,
        h1.2.1, Nat.mod_eq_of_lt hk]
    have hlt := regValue_lt B s.basis
    congr 1
    cases s.basis flag
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [decide_eq_false (by (clear * - hk; omega)), decide_eq_false (by (clear * -; omega))]
    · simp only [↓reduceIte]
      by_cases hc : regValue B s.basis < constVal
      · rw [decide_eq_true (by (clear * - hc; omega)), decide_eq_true hc]
      · rw [decide_eq_false (by (clear * - hc hk; omega)), decide_eq_false hc]

/-- Specification of `notReg W3 ++ carryOut3Bit U W3 cs2 cout ++ notReg W3`
    (toggles `cout` by `regValue W3 < regValue U`, preserving all other wires). -/
theorem not_carryOut3Bit_not_spec (U W3 cs2 : List Wire) (cout : Wire)
    (hU : U.length = 3) (hW3 : W3.length = 3) (hcs : cs2.length = 2)
    (hnd : (U ++ W3 ++ cs2 ++ [cout]).Nodup)
    (s : State) (m : List Bool) (hcs0 : AllZero cs2 s.basis) :
    let s' := run (notReg W3 ++ carryOut3Bit U W3 cs2 cout ++ notReg W3) m s
    s'.phase = s.phase ∧
    s'.basis cout = (s.basis cout ^^ decide (regValue W3 s.basis < regValue U s.basis)) ∧
    ∀ q, q ≠ cout → s'.basis q = s.basis q := by
  dsimp only
  have hWnd : W3.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (notReg W3) (carryOut3Bit U W3 cs2 cout) (notReg W3) m s
  rw [hrun3]
  have h1 := notReg_spec W3 hWnd s m1
  set s1 := run (notReg W3) m1 s
  have hcs_not_W : ∀ w ∈ cs2, w ∉ W3 := fun w hw =>
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append]; (clear * -; omega)) hw
  have hU_not_W : ∀ w ∈ U, w ∉ W3 := fun w hw =>
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append]; (clear * -; omega)) hw
  have hco_not_W : cout ∉ W3 :=
    not_mem_of_nodup_count_two hnd (fun q => by simp only [List.count_append]; (clear * -; omega)) (by simp : cout ∈ [cout])
  have h2 := carryOut3Bit_spec U W3 cs2 cout hU hW3 hcs hnd s1 m2
    (hcs0.congr (fun w hw => h1.2.2 w (hcs_not_W w hw)))
  set s2 := run (carryOut3Bit U W3 cs2 cout) m2 s1
  have h3 := notReg_spec W3 hWnd s2 m3
  set s3 := run (notReg W3) m3 s2
  have hW_back : regValue W3 s3.basis = regValue W3 s.basis := by
    have hs2W : regValue W3 s2.basis = regValue W3 s1.basis :=
      regValue_congr W3 s2.basis s1.basis (fun q hq => h2.2.2 q (fun h => hco_not_W (h ▸ hq)))
    rw [h3.2.1, hs2W, h1.2.1]
    have hlt := regValue_lt W3 s.basis
    (clear * - hlt; omega)
  refine ⟨by rw [h3.1, h2.1, h1.1], ?_, ?_⟩
  · have hUs1 : regValue U s1.basis = regValue U s.basis :=
      regValue_congr U s1.basis s.basis (fun q hq => h1.2.2 q (hU_not_W q hq))
    rw [h3.2.2 cout hco_not_W, h2.2.1, h1.2.2 cout hco_not_W, hUs1, h1.2.1, hW3]
    have hWlt : regValue W3 s.basis < 8 := by simpa [hW3] using regValue_lt W3 s.basis
    congr 1
    by_cases hc : regValue W3 s.basis < regValue U s.basis
    · rw [decide_eq_true (by (clear * - hc; omega)), decide_eq_true hc]
    · rw [decide_eq_false (by (clear * - hWlt hc; omega)), decide_eq_false hc]
  · intro q hq
    by_cases hqW : q ∈ W3
    · exact (regValue_eq_iff W3 s3.basis s.basis).mp hW_back q hqW
    · rw [h3.2.2 q hqW, h2.2.2 q hq, h1.2.2 q hqW]

theorem slice_slice_zero (r : List Wire) (lo hi : Nat) (hlo : lo ≤ hi) :
    slice (slice r 0 hi) lo hi = slice r lo hi := by
  simp only [slice, List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take, Nat.min_self]

/-- Helper: `decide (M ≤ x + y) = (x + y) / M` when `x < M` and `y < M`. -/
theorem decide_le_toNat_eq_div {x y M : Nat} (hx : x < M) (hy : y < M) :
    (decide (M ≤ x + y)).toNat = (x + y) / M := by
  by_cases h : M ≤ x + y
  · rw [decide_eq_true h]
    have h1 : x + y = (x + y - M) + M * 1 := by (clear * - h; omega)
    rw [h1, Nat.add_mul_div_left _ _ (by (clear * - hx; omega)), Nat.div_eq_of_lt (by (clear * - hx hy; omega))]; rfl
  · rw [decide_eq_false h, Nat.div_eq_of_lt (by (clear * - h; omega))]; rfl

/-- Generic top-slice `addKBC` step on `R` (`slice R lo R.length`), returning exact value,
    carry bit as `/ 2 ^ (R.length - lo)`, `AddKbcKept`, `KbcLayout`, and frame. -/
theorem addKBC_top_spec (A R : List Wire) (lo : Nat) (bOut : Wire) (pool : Pool)
    (hlo : lo < R.length) (hA : A.length ≤ R.length - lo)
    (hcap : R.length - lo ≤ kbcCap pool.length)
    (hnd : (A ++ R ++ [bOut] ++ pool).Nodup)
    (s : State) (m : List Bool) (hb0 : s.basis bOut = false) (hpool : AllZero pool s.basis) :
    let res := addKBC A (slice R lo R.length) none (some bOut) pool
    let s' := run res.1 m s
    let a := regValue A s.basis
    let r := regValue R s.basis
    let w := R.length - lo
    s'.phase = s.phase ∧
    regValue R s'.basis = r % 2 ^ lo + (r / 2 ^ lo + a) % 2 ^ w * 2 ^ lo ∧
    (s'.basis bOut).toNat = (r / 2 ^ lo + a) / 2 ^ w ∧
    AddKbcKept a (r / 2 ^ lo) false res.2.1 s'.basis ∧
    KbcLayout 0 w res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    AllZero res.2.2 s'.basis ∧
    ∀ q, q ∉ slice R lo R.length ++ [bOut] ++ keptWires res.2.1 → s'.basis q = s.basis q := by
  dsimp only
  have hslen : (slice R lo R.length).length = R.length - lo := slice_length_of_le R lo R.length (le_refl _)
  have hRnd : R.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hnd_k : (A ++ slice R lo R.length ++ optL none ++ optL (some bOut) ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hz29 := count_slice_le R lo R.length w
      simp only [List.count_append, optL_none, optL_some, List.count_nil]; (clear * - hz29; omega))
  have hK := addKBC_spec A (slice R lo R.length) none (some bOut) pool hnd_k
    (by (clear * - hlo hslen; omega)) (by (clear * - hA hslen; omega)) (by rw [hslen]; exact hcap) s m hpool
  set res := addKBC A (slice R lo R.length) none (some bOut) pool
  set s' := run res.1 m s
  have hRsl : regValue (slice R lo R.length) s.basis = regValue R s.basis / 2 ^ lo := by
    rw [slice_eq_drop R lo R.length (le_refl _), regValue_drop_eq]
  have hR_not_mod_extra : ∀ q ∈ R, q ∉ [bOut] ++ keptWires res.2.1 := fun q hq => by
    have hp : (A ++ R ++ [bOut] ++ (keptWires res.2.1 ++ res.2.2)).Nodup :=
      (hK.2.2.2.2.2.1.append_left (A ++ R ++ [bOut])).nodup_iff.mpr hnd
    exact not_mem_of_nodup_count_two hp (fun w => by simp only [List.count_append]; (clear * -; omega)) hq
  have hR_fr : ∀ q, q ∉ slice R lo R.length → q ∈ R → s'.basis q = s.basis q := fun q hq hqR => by
    apply hK.2.2.2.2.2.2 q
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hq hm
      · exact hR_not_mod_extra q hqR (List.mem_append_left _ hm)
    · exact hR_not_mod_extra q hqR (List.mem_append_right _ hm)
  -- For `regValue_top_slice_replace`, restrict to `b_proj` agreeing with `s'` on `R` and `s` outside `R`
  have hR_new : regValue R s'.basis =
      regValue R s.basis % 2 ^ lo + (regValue R s.basis / 2 ^ lo + regValue A s.basis) % 2 ^ (R.length - lo) * 2 ^ lo := by
    let b' : BasisState := fun q => if q ∈ R then s'.basis q else s.basis q
    have h1 : regValue R s'.basis = regValue R b' := regValue_congr R _ _ (fun q hq => by simp [b', hq])
    have h2 : regValue (slice R lo R.length) b' = regValue (slice R lo R.length) s'.basis :=
      regValue_congr _ _ _ (fun q hq => by simp [b', mem_of_mem_slice hq])
    rw [h1, regValue_top_slice_replace R lo (by (clear * - hlo; omega)) s.basis b'
      (fun q hq => by by_cases hqR : q ∈ R <;> simp [b', hqR, hR_fr q hq]) hRnd, h2]
    have hv := hK.2.1
    simp only [hslen, hRsl, optBit_none, Bool.toNat_false, Nat.add_zero] at hv
    rw [hv]
  have hco : (s'.basis bOut).toNat = (regValue R s.basis / 2 ^ lo + regValue A s.basis) / 2 ^ (R.length - lo) := by
    have hc := hK.2.2.1 bOut rfl
    simp only [hslen, hRsl, optBit_none, Bool.toNat_false, Nat.add_zero, hb0, Bool.false_xor] at hc
    rw [hc]
    have hAlt : regValue A s.basis < 2 ^ (R.length - lo) :=
      Nat.lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hA)
    have hRlt : regValue R s.basis / 2 ^ lo < 2 ^ (R.length - lo) := by
      have := regValue_lt R s.basis
      have hpow : 2 ^ R.length = 2 ^ (R.length - lo) * 2 ^ lo := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by (clear * - hlo; omega))]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact this)
    exact decide_le_toNat_eq_div hRlt hAlt
  have hp'_zero : AllZero res.2.2 s'.basis := by
    have hp : (A ++ R ++ [bOut] ++ (keptWires res.2.1 ++ res.2.2)).Nodup :=
      (hK.2.2.2.2.2.1.append_left (A ++ R ++ [bOut])).nodup_iff.mpr hnd
    exact (AllZero.of_subset (fun w hw => hK.2.2.2.2.2.1.subset (List.mem_append_right _ hw)) hpool).congr
      (fun w hw => hK.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hp (fun q => by
        have hz30 := count_slice_le R lo R.length q
        simp only [List.count_append, optL_some]; (clear * - hz30; omega)) hw))
  refine ⟨hK.1, hR_new, hco, ?_, ?_, hK.2.2.2.2.2.1, hp'_zero, ?_⟩
  · simpa only [hRsl, optBit_none] using hK.2.2.2.1
  · simpa only [hslen] using hK.2.2.2.2.1
  · intro q hq; exact hK.2.2.2.2.2.2 q (by simpa [optL_some] using hq)

/-- Generic top-slice `subKBC` step on `R` (`slice R lo R.length`). -/
theorem subKBC_top_spec (A R : List Wire) (lo : Nat) (bOut : Wire) (pool : Pool)
    (hlo : lo < R.length) (hA : A.length ≤ R.length - lo)
    (hcap : R.length - lo ≤ kbcCap pool.length)
    (hnd : (A ++ R ++ [bOut] ++ pool).Nodup)
    (s : State) (m : List Bool) (hb0 : s.basis bOut = false) (hpool : AllZero pool s.basis) :
    let res := subKBC A (slice R lo R.length) none (some bOut) pool
    let s' := run res.1 m s
    let a := regValue A s.basis
    let r := regValue R s.basis
    let w := R.length - lo
    s'.phase = s.phase ∧
    regValue R s'.basis = r % 2 ^ lo + (2 ^ w + r / 2 ^ lo - a) % 2 ^ w * 2 ^ lo ∧
    (s'.basis bOut).toNat = (if r / 2 ^ lo < a then 1 else 0) ∧
    SubKbcKept a (r / 2 ^ lo) false res.2.1 s'.basis ∧
    KbcLayout 0 w res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    AllZero res.2.2 s'.basis ∧
    ∀ q, q ∉ slice R lo R.length ++ [bOut] ++ keptWires res.2.1 → s'.basis q = s.basis q := by
  dsimp only
  have hslen : (slice R lo R.length).length = R.length - lo := slice_length_of_le R lo R.length (le_refl _)
  have hRnd : R.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hnd_k : (A ++ slice R lo R.length ++ optL none ++ optL (some bOut) ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hz31 := count_slice_le R lo R.length w
      simp only [List.count_append, optL_none, optL_some, List.count_nil]; (clear * - hz31; omega))
  have hK := subKBC_spec A (slice R lo R.length) none (some bOut) pool hnd_k
    (by (clear * - hlo hslen; omega)) (by (clear * - hA hslen; omega)) (by rw [hslen]; exact hcap) s m hpool
  set res := subKBC A (slice R lo R.length) none (some bOut) pool
  set s' := run res.1 m s
  have hRsl : regValue (slice R lo R.length) s.basis = regValue R s.basis / 2 ^ lo := by
    rw [slice_eq_drop R lo R.length (le_refl _), regValue_drop_eq]
  have hR_not_mod_extra : ∀ q ∈ R, q ∉ [bOut] ++ keptWires res.2.1 := fun q hq => by
    have hp : (A ++ R ++ [bOut] ++ (keptWires res.2.1 ++ res.2.2)).Nodup :=
      (hK.2.2.2.2.2.1.append_left (A ++ R ++ [bOut])).nodup_iff.mpr hnd
    exact not_mem_of_nodup_count_two hp (fun w => by simp only [List.count_append]; (clear * -; omega)) hq
  have hR_fr : ∀ q, q ∉ slice R lo R.length → q ∈ R → s'.basis q = s.basis q := fun q hq hqR => by
    apply hK.2.2.2.2.2.2 q
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hq hm
      · exact hR_not_mod_extra q hqR (List.mem_append_left _ hm)
    · exact hR_not_mod_extra q hqR (List.mem_append_right _ hm)
  have hR_new : regValue R s'.basis =
      regValue R s.basis % 2 ^ lo + (2 ^ (R.length - lo) + regValue R s.basis / 2 ^ lo - regValue A s.basis) % 2 ^ (R.length - lo) * 2 ^ lo := by
    let b' : BasisState := fun q => if q ∈ R then s'.basis q else s.basis q
    have h1 : regValue R s'.basis = regValue R b' := regValue_congr R _ _ (fun q hq => by simp [b', hq])
    have h2 : regValue (slice R lo R.length) b' = regValue (slice R lo R.length) s'.basis :=
      regValue_congr _ _ _ (fun q hq => by simp [b', mem_of_mem_slice hq])
    rw [h1, regValue_top_slice_replace R lo (by (clear * - hlo; omega)) s.basis b'
      (fun q hq => by by_cases hqR : q ∈ R <;> simp [b', hqR, hR_fr q hq]) hRnd, h2]
    have hv := hK.2.1
    simp only [hslen, hRsl, optBit_none, Bool.toNat_false, Nat.add_zero] at hv
    rw [hv, Nat.add_comm (regValue R s.basis / 2 ^ lo) (2 ^ (R.length - lo))]
  have hco : (s'.basis bOut).toNat = if regValue R s.basis / 2 ^ lo < regValue A s.basis then 1 else 0 := by
    have hc := hK.2.2.1 bOut rfl
    simp only [hslen, hRsl, optBit_none, Bool.toNat_false, Nat.add_zero, hb0, Bool.false_xor] at hc
    rw [hc]
    by_cases hlt : regValue R s.basis / 2 ^ lo < regValue A s.basis <;> simp [hlt]
  have hp'_zero : AllZero res.2.2 s'.basis := by
    have hp : (A ++ R ++ [bOut] ++ (keptWires res.2.1 ++ res.2.2)).Nodup :=
      (hK.2.2.2.2.2.1.append_left (A ++ R ++ [bOut])).nodup_iff.mpr hnd
    exact (AllZero.of_subset (fun w hw => hK.2.2.2.2.2.1.subset (List.mem_append_right _ hw)) hpool).congr
      (fun w hw => hK.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hp (fun q => by
        have hz32 := count_slice_le R lo R.length q
        simp only [List.count_append, optL_some]; (clear * - hz32; omega)) hw))
  refine ⟨hK.1, hR_new, hco, ?_, ?_, hK.2.2.2.2.2.1, hp'_zero, ?_⟩
  · simpa only [hRsl, optBit_none] using hK.2.2.2.1
  · simpa only [hslen] using hK.2.2.2.2.1
  · intro q hq; exact hK.2.2.2.2.2.2 q (by simpa [optL_some] using hq)

/-- Generic top-slice `addKBCRev` undo step on `R` (`slice R lo R.length`). -/
theorem addKBC_top_rev_spec (A R : List Wire) (lo : Nat) (kept : List BankEntry)
    (bOut : Wire) (pool : Pool)
    (hlo : lo < R.length) (hA : A.length ≤ R.length - lo)
    (avMin : Nat) (hlay : KbcLayout 0 (R.length - lo) avMin kept) (hav : avMin ≤ pool.length)
    (a0 r0 : Nat) (hr0 : r0 < 2 ^ R.length)
    (hnd : (A ++ R ++ [bOut] ++ keptWires kept ++ pool).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hAval : regValue A s.basis = a0)
    (hRval : regValue R s.basis = r0 % 2 ^ lo + (r0 / 2 ^ lo + a0) % 2 ^ (R.length - lo) * 2 ^ lo)
    (hbVal : (s.basis bOut).toNat = (r0 / 2 ^ lo + a0) / 2 ^ (R.length - lo))
    (hKept : AddKbcKept a0 (r0 / 2 ^ lo) false kept s.basis) :
    let res := addKBCRev A (slice R lo R.length) kept none (some bOut) pool
    let s' := run res.1 m s
    s'.phase = s.phase ∧
    regValue R s'.basis = r0 ∧
    s'.basis bOut = false ∧
    AllZero (keptWires kept) s'.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    AllZero res.2 s'.basis ∧
    ∀ q, q ∉ slice R lo R.length ++ [bOut] ++ keptWires kept → s'.basis q = s.basis q := by
  dsimp only
  have hslen : (slice R lo R.length).length = R.length - lo := slice_length_of_le R lo R.length (le_refl _)
  have hRnd : R.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hnd_k : (A ++ slice R lo R.length ++ optL none ++ optL (some bOut) ++ keptWires kept ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hz33 := count_slice_le R lo R.length w
      simp only [List.count_append, optL_none, optL_some, List.count_nil]; (clear * - hz33; omega))
  have hr0_div_lt : r0 / 2 ^ lo < 2 ^ (R.length - lo) := by
    have hpow : 2 ^ R.length = 2 ^ (R.length - lo) * 2 ^ lo := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by (clear * - hlo; omega))]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hr0)
  have ha0_lt : a0 < 2 ^ (R.length - lo) :=
    Nat.lt_of_lt_of_le (hAval ▸ regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hA)
  have hRsl_val : regValue (slice R lo R.length) s.basis = (r0 / 2 ^ lo + a0) % 2 ^ (R.length - lo) := by
    rw [slice_eq_drop R lo R.length (le_refl _), regValue_drop_eq, hRval,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos lo),
        Nat.div_eq_of_lt (Nat.mod_lt r0 (Nat.two_pow_pos lo)), Nat.zero_add]
  have hK := addKBCRev_spec A (slice R lo R.length) kept none (some bOut) pool hnd_k
    (by (clear * - hlo hslen; omega)) (by (clear * - hA hslen; omega)) avMin (by rw [hslen]; exact hlay) hav a0 (r0 / 2 ^ lo) false
    (by rw [hslen]; exact hr0_div_lt) s m hpool hAval
    (by rw [hslen, hRsl_val]; simp only [Bool.toNat_false, Nat.add_zero]) rfl hKept
  set res := addKBCRev A (slice R lo R.length) kept none (some bOut) pool
  set s' := run res.1 m s
  have hR_not_mod_extra : ∀ q ∈ R, q ∉ [bOut] ++ keptWires kept := fun q hq =>
    not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append]; (clear * -; omega)) hq
  have hR_fr : ∀ q, q ∉ slice R lo R.length → q ∈ R → s'.basis q = s.basis q := fun q hq hqR => by
    apply hK.2.2.2.2.2 q
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hq hm
      · exact hR_not_mod_extra q hqR (List.mem_append_left _ hm)
    · exact hR_not_mod_extra q hqR (List.mem_append_right _ hm)
  have hR_rest : regValue R s'.basis = r0 := by
    let b' : BasisState := fun q => if q ∈ R then s'.basis q else s.basis q
    have h1 : regValue R s'.basis = regValue R b' := regValue_congr R _ _ (fun q hq => by simp [b', hq])
    have h2 : regValue (slice R lo R.length) b' = regValue (slice R lo R.length) s'.basis :=
      regValue_congr _ _ _ (fun q hq => by simp [b', mem_of_mem_slice hq])
    rw [h1, regValue_top_slice_replace R lo (by (clear * - hlo; omega)) s.basis b'
      (fun q hq => by by_cases hqR : q ∈ R <;> simp [b', hqR, hR_fr q hq]) hRnd, h2, hK.2.1, hRval]
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mul_comm (r0 / 2 ^ lo) (2 ^ lo)]
    exact Nat.mod_add_div r0 (2 ^ lo)
  have hb_zero : s'.basis bOut = false := by
    have hc := hK.2.2.1 bOut rfl
    simp only [hslen, Bool.toNat_false, Nat.add_zero] at hc
    rw [hc]
    have hdec := decide_le_toNat_eq_div hr0_div_lt ha0_lt
    have heq : s.basis bOut = decide (2 ^ (R.length - lo) ≤ r0 / 2 ^ lo + a0) := by
      have : (s.basis bOut).toNat = (decide (2 ^ (R.length - lo) ≤ r0 / 2 ^ lo + a0)).toNat := by
        rw [hbVal, hdec]
      cases h1 : s.basis bOut <;> cases h2 : decide (2 ^ (R.length - lo) ≤ r0 / 2 ^ lo + a0) <;>
        simp [h1, h2] at this ⊢
    rw [heq, Bool.xor_self]
  have hp_zero : AllZero res.2 s'.basis := by
    have hp_z : AllZero pool s'.basis := hpool.congr (fun w hw => hK.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd
      (fun q => by have hz34 := count_slice_le R lo R.length q; simp only [List.count_append, optL_some]; (clear * - hz34; omega)) hw))
    exact (hK.2.2.2.1.append hp_z).of_perm hK.2.2.2.2.1
  refine ⟨hK.1, hR_rest, hb_zero, hK.2.2.2.1, hK.2.2.2.2.1, hp_zero,
    fun q hq => hK.2.2.2.2.2 q (by simpa [optL_some] using hq)⟩

/-- Generic top-slice `subKBCRev` undo step on `R` (`slice R lo R.length`). -/
theorem subKBC_top_rev_spec (A R : List Wire) (lo : Nat) (kept : List BankEntry)
    (bOut : Wire) (pool : Pool)
    (hlo : lo < R.length) (hA : A.length ≤ R.length - lo)
    (avMin : Nat) (hlay : KbcLayout 0 (R.length - lo) avMin kept) (hav : avMin ≤ pool.length)
    (a0 r0 : Nat) (hr0 : r0 < 2 ^ R.length)
    (hnd : (A ++ R ++ [bOut] ++ keptWires kept ++ pool).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hAval : regValue A s.basis = a0)
    (hRval : regValue R s.basis = r0 % 2 ^ lo + (2 ^ (R.length - lo) + r0 / 2 ^ lo - a0) % 2 ^ (R.length - lo) * 2 ^ lo)
    (hbVal : (s.basis bOut).toNat = if r0 / 2 ^ lo < a0 then 1 else 0)
    (hKept : SubKbcKept a0 (r0 / 2 ^ lo) false kept s.basis) :
    let res := subKBCRev A (slice R lo R.length) kept none (some bOut) pool
    let s' := run res.1 m s
    s'.phase = s.phase ∧
    regValue R s'.basis = r0 ∧
    s'.basis bOut = false ∧
    AllZero (keptWires kept) s'.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    AllZero res.2 s'.basis ∧
    ∀ q, q ∉ slice R lo R.length ++ [bOut] ++ keptWires kept → s'.basis q = s.basis q := by
  dsimp only
  have hslen : (slice R lo R.length).length = R.length - lo := slice_length_of_le R lo R.length (le_refl _)
  have hRnd : R.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hnd_k : (A ++ slice R lo R.length ++ optL none ++ optL (some bOut) ++ keptWires kept ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hz35 := count_slice_le R lo R.length w
      simp only [List.count_append, optL_none, optL_some, List.count_nil]; (clear * - hz35; omega))
  have hr0_div_lt : r0 / 2 ^ lo < 2 ^ (R.length - lo) := by
    have hpow : 2 ^ R.length = 2 ^ (R.length - lo) * 2 ^ lo := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by (clear * - hlo; omega))]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hr0)
  have hRsl_val : regValue (slice R lo R.length) s.basis =
      (r0 / 2 ^ lo + 2 ^ (R.length - lo) - a0) % 2 ^ (R.length - lo) := by
    rw [slice_eq_drop R lo R.length (le_refl _), regValue_drop_eq, hRval,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos lo),
        Nat.div_eq_of_lt (Nat.mod_lt r0 (Nat.two_pow_pos lo)), Nat.zero_add,
        Nat.add_comm (2 ^ (R.length - lo)) (r0 / 2 ^ lo)]
  have hK := subKBCRev_spec A (slice R lo R.length) kept none (some bOut) pool hnd_k
    (by (clear * - hlo hslen; omega)) (by (clear * - hA hslen; omega)) avMin (by rw [hslen]; exact hlay) hav a0 (r0 / 2 ^ lo) false
    (by rw [hslen]; exact hr0_div_lt) s m hpool hAval
    (by rw [hslen, hRsl_val]; simp only [Bool.toNat_false, Nat.add_zero]) rfl hKept
  set res := subKBCRev A (slice R lo R.length) kept none (some bOut) pool
  set s' := run res.1 m s
  have hR_not_mod_extra : ∀ q ∈ R, q ∉ [bOut] ++ keptWires kept := fun q hq =>
    not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append]; (clear * -; omega)) hq
  have hR_fr : ∀ q, q ∉ slice R lo R.length → q ∈ R → s'.basis q = s.basis q := fun q hq hqR => by
    apply hK.2.2.2.2.2 q
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hq hm
      · exact hR_not_mod_extra q hqR (List.mem_append_left _ hm)
    · exact hR_not_mod_extra q hqR (List.mem_append_right _ hm)
  have hR_rest : regValue R s'.basis = r0 := by
    let b' : BasisState := fun q => if q ∈ R then s'.basis q else s.basis q
    have h1 : regValue R s'.basis = regValue R b' := regValue_congr R _ _ (fun q hq => by simp [b', hq])
    have h2 : regValue (slice R lo R.length) b' = regValue (slice R lo R.length) s'.basis :=
      regValue_congr _ _ _ (fun q hq => by simp [b', mem_of_mem_slice hq])
    rw [h1, regValue_top_slice_replace R lo (by (clear * - hlo; omega)) s.basis b'
      (fun q hq => by by_cases hqR : q ∈ R <;> simp [b', hqR, hR_fr q hq]) hRnd, h2, hK.2.1, hRval]
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.mul_comm (r0 / 2 ^ lo) (2 ^ lo)]
    exact Nat.mod_add_div r0 (2 ^ lo)
  have hb_zero : s'.basis bOut = false := by
    have hc := hK.2.2.1 bOut rfl
    simp only [Bool.toNat_false, Nat.add_zero] at hc
    rw [hc]
    have heq : s.basis bOut = decide (r0 / 2 ^ lo < a0) := by
      by_cases hlt : r0 / 2 ^ lo < a0
      · simp only [hlt, ↓reduceIte] at hbVal
        rw [decide_eq_true hlt]
        cases h1 : s.basis bOut <;> simp [h1] at hbVal ⊢
      · simp only [hlt, ↓reduceIte] at hbVal
        rw [decide_eq_false hlt]
        cases h1 : s.basis bOut <;> simp [h1] at hbVal ⊢
    rw [heq, Bool.xor_self]
  have hp_zero : AllZero res.2 s'.basis := by
    have hp_z : AllZero pool s'.basis := hpool.congr (fun w hw => hK.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd
      (fun q => by have hz36 := count_slice_le R lo R.length q; simp only [List.count_append, optL_some]; (clear * - hz36; omega)) hw))
    exact (hK.2.2.2.1.append hp_z).of_perm hK.2.2.2.2.1
  refine ⟨hK.1, hR_rest, hb_zero, hK.2.2.2.1, hK.2.2.2.2.1, hp_zero,
    fun q hq => hK.2.2.2.2.2 q (by simpa [optL_some] using hq)⟩

theorem kbcCov_mono {a b : Nat} (h : a ≤ b) : ∀ k, kbcCov a k ≤ kbcCov b k
  | 0 => by simp only [kbcCov]; (clear * - h; omega)
  | k + 1 => by
    simp only [kbcCov]
    have ih := kbcCov_mono (show a - 1 ≤ b - 1 by (clear * - h; omega)) k
    (clear * - h ih; omega)

/-! ## Section 3B: Fold Sub-Stage F1 (`pf1..pf5` + `[.X w0]`) and F2 (`Q` Construction) -/

attribute [local irreducible] ECDSAAdd.run

structure F1Out where
  w0  : Wire
  w1l : Wire
  w2l : Wire
  b1  : Wire
  b2  : Wire
  b3  : Wire
  b4  : Wire
  b5  : Wire
  kf1 : List BankEntry
  kf2 : List BankEntry
  kf3 : List BankEntry
  kf4 : List BankEntry
  kf5 : List BankEntry

def F1Out.wires (o : F1Out) : List Wire :=
  [o.b1, o.b2, o.b3, o.b4, o.b5, o.w0, o.w1l, o.w2l] ++
  keptWires o.kf1 ++ keptWires o.kf2 ++ keptWires o.kf3 ++ keptWires o.kf4 ++ keptWires o.kf5

def foldF1Fwd (Whi H : List Wire) (pool : Pool) : Program × F1Out × Pool :=
  let (b1, p1) := alloc1 pool
  let (pf1, kf1, p2) := addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p1
  let (b2, p3) := alloc1 p2
  let (pf2, kf2, p4) := addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p3
  let (b3, p5) := alloc1 p4
  let (pf3, kf3, p6) := subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p5
  let (b4, p7) := alloc1 p6
  let (pf4, kf4, p8) := addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p7
  let (w0, w1l, w2l, p9) := alloc3 p8
  let Wlo := w0 :: w1l :: w2l :: Whi
  let (b5, p10) := alloc1 p9
  let (pf5, kf5, p11) := addKBC (slice H 0 256) (slice Wlo 0 256) none (some b5) p10
  (pf1 ++ pf2 ++ pf3 ++ pf4 ++ [.X w0] ++ pf5,
   ⟨w0, w1l, w2l, b1, b2, b3, b4, b5, kf1, kf2, kf3, kf4, kf5⟩, p11)

def foldF1Rev (Whi H : List Wire) (o : F1Out) (pool : Pool) : Program × Pool :=
  let Wlo := o.w0 :: o.w1l :: o.w2l :: Whi
  let (pf5R, p28) := addKBCRev (slice H 0 256) (slice Wlo 0 256) o.kf5 none (some o.b5) pool
  let p29 := release [o.w0, o.w1l, o.w2l] (release1 o.b5 p28)
  let (pf4R, p30) := addKBCRev (slice H 0 252) (slice Whi 1 253) o.kf4 none (some o.b4) p29
  let p31 := release1 o.b4 p30
  let (pf3R, p32) := subKBCRev (slice H 0 250) (slice Whi 3 253) o.kf3 none (some o.b3) p31
  let p33 := release1 o.b3 p32
  let (pf2R, p34) := addKBCRev (slice H 0 246) (slice Whi 7 253) o.kf2 none (some o.b2) p33
  let p35 := release1 o.b2 p34
  let (pf1R, p36) := addKBCRev (slice H 0 224) (slice Whi 29 253) o.kf1 none (some o.b1) p35
  let p37 := release1 o.b1 p36
  (pf5R ++ [.X o.w0] ++ pf4R ++ pf3R ++ pf2R ++ pf1R, p37)

def F1RevReady (Whi H : List Wire) (o : F1Out) (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ Whi ++ H ++ o.wires, s2.basis q = s1.basis q) →
    let resR := foldF1Rev Whi H o pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    regValue Whi s3.basis = regValue Whi s0.basis ∧
    ∀ q, q ∉ Whi ++ pIn → s3.basis q = s2.basis q

/-- Simultaneous forward & reverse specification for Fold Stage F1. -/
theorem foldF1_spec (Whi H : List Wire) (pool : Pool)
    (hWhi : Whi.length = 253) (hH : H.length = 256) (hpoolLen : 75 ≤ pool.length)
    (hnd : (Whi ++ H ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis) :
    let res := foldF1Fwd Whi H pool
    let o := res.2.1
    let p11 := res.2.2
    let Wlo := o.w0 :: o.w1l :: o.w2l :: Whi
    let s1 := run res.1 mF s0
    let vWhi := regValue Whi s0.basis
    let vH := regValue H s0.basis
    let Q_int : Int := ((vH / 2 ^ 224 : Nat) : Int) + ((vH / 2 ^ 246 : Nat) : Int) -
                       ((vH / 2 ^ 250 : Nat) : Int) + ((vH / 2 ^ 252 : Nat) : Int) +
                       ((s1.basis o.b1).toNat : Int) + (s1.basis o.b2).toNat +
                       (s1.basis o.b4).toNat + (s1.basis o.b5).toNat - (s1.basis o.b3).toNat
    50 ≤ p11.length ∧
    List.Perm (o.wires ++ p11) pool ∧
    s1.phase = s0.phase ∧
    AllZero p11 s1.basis ∧
    (∀ q, q ∉ Whi ++ o.wires → s1.basis q = s0.basis q) ∧
    ((1 + 8 * vWhi + secpC * vH : Nat) : Int) = (regValue Wlo s1.basis : Int) + (2 ^ 256 : Int) * Q_int ∧
    0 ≤ Q_int ∧ Q_int ≤ (secpC : Int) ∧
    F1RevReady Whi H o pool p11 s0 s1 := by
  unfold foldF1Fwd
  dsimp (config := { etaStruct := .none }) only
  -- Peel all 11 allocations/KBCs in O(N)
  have ha1 := alloc1_perm pool (by (clear * - hpoolLen; omega))
  rcases hl1 : alloc1 pool with ⟨b1, p1⟩
  rw [hl1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear hl1
  have hk1_le := addKBC_kept_le 3 (slice H 0 224) (slice Whi 29 253) none (some b1) p1
    (by rw [slice_length_of_le Whi 29 253 (by (clear * - hWhi; omega))]; exact Nat.le_trans (by decide : 224 ≤ kbcCov 73 3) (kbcCov_mono (by (clear * - ha1 hpoolLen; omega)) 3))
  rcases hl2 : addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p1 with ⟨pf1, kf1, p2⟩
  rw [hl2] at hk1_le; dsimp (config := { etaStruct := .none }) only at hk1_le ⊢
  -- Step 1 run
  have hnd_p1 : (Whi ++ H ++ (b1 :: p1)).Nodup :=
    (ha1.2.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hb1_0 : s0.basis b1 = false := hpool b1 (ha1.2.subset (by simp))
  have hp1_0 : AllZero p1 s0.basis := AllZero.of_subset (fun w hw => ha1.2.subset (List.mem_cons_of_mem b1 hw)) hpool
  have hH_val : ∀ k, k ≤ 256 → regValue (slice H 0 k) s0.basis = regValue H s0.basis % 2 ^ k := fun k hk => by
    rw [regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  -- Wait: extract m1..m6 after all rcases so run_append matches!
  -- Get permutation/length of p2 from addKBC_spec on s0 (we need p2.length for alloc1 p2!)
  have hK1_len : List.Perm (keptWires kf1 ++ p2) p1 := by
    have h := addKBC_top_spec (slice H 0 224) Whi 29 b1 p1 (by (clear * - hWhi; omega))
      (by rw [slice_length_of_le H 0 224 (by (clear * - hH; omega)), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 224 ≤ kbcCap 73) (kbcCap_mono (by (clear * - ha1 hpoolLen; omega))))
      (nodup_of_count_le hnd_p1 (fun w => by
        have h1 := count_slice_le H 0 224 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
      s0 [] hb1_0 hp1_0
    rw [hWhi, hl2] at h; exact h.2.2.2.2.2.1
  have hp2_len : 71 ≤ p2.length := by
    have := hK1_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha2 := alloc1_perm p2 (by (clear * - hp2_len; omega))
  rcases hl3 : alloc1 p2 with ⟨b2, p3⟩
  rw [hl3] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear hl3
  have hk2_le := addKBC_kept_le 3 (slice H 0 246) (slice Whi 7 253) none (some b2) p3
    (by rw [slice_length_of_le Whi 7 253 (by (clear * - hWhi; omega))]; exact Nat.le_trans (by decide : 246 ≤ kbcCov 69 3) (kbcCov_mono (by (clear * - ha2 hp2_len; omega)) 3))
  rcases hl4 : addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p3 with ⟨pf2, kf2, p4⟩
  rw [hl4] at hk2_le; dsimp (config := { etaStruct := .none }) only at hk2_le ⊢
  have hperm_p3 : List.Perm (b1 :: keptWires kf1 ++ (b2 :: p3)) pool := by
    have h1 : List.Perm (keptWires kf1 ++ (b2 :: p3)) p1 := (ha2.2.append_left _).trans hK1_len
    rw [List.cons_append]; exact (h1.cons b1).trans ha1.2
  have hnd_p3 : (Whi ++ H ++ (b1 :: keptWires kf1 ++ (b2 :: p3))).Nodup :=
    (hperm_p3.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hK2_len : List.Perm (keptWires kf2 ++ p4) p3 := by
    have h := addKBC_top_spec (slice H 0 246) Whi 7 b2 p3 (by (clear * - hWhi; omega))
      (by rw [slice_length_of_le H 0 246 (by (clear * - hH; omega)), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 246 ≤ kbcCap 69) (kbcCap_mono (by (clear * - ha2 hp2_len; omega))))
      (nodup_of_count_le hnd_p3 (fun w => by
        have h1 := count_slice_le H 0 246 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
      ⟨s0.phase, fun _ => false⟩ [] rfl (fun _ _ => rfl)
    rw [hWhi, hl4] at h; exact h.2.2.2.2.2.1
  have hp4_len : 67 ≤ p4.length := by
    have := hK2_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha3 := alloc1_perm p4 (by (clear * - hp4_len; omega))
  rcases hl5 : alloc1 p4 with ⟨b3, p5⟩
  rw [hl5] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear hl5
  have hk3_le := subKBC_kept_le 3 (slice H 0 250) (slice Whi 3 253) none (some b3) p5
    (by rw [slice_length_of_le Whi 3 253 (by (clear * - hWhi; omega))]; exact Nat.le_trans (by decide : 250 ≤ kbcCov 65 3) (kbcCov_mono (by (clear * - ha3 hp4_len; omega)) 3))
  rcases hl6 : subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p5 with ⟨pf3, kf3, p6⟩
  rw [hl6] at hk3_le; dsimp (config := { etaStruct := .none }) only at hk3_le ⊢
  have hperm_p5 : List.Perm ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ p5) pool := by
    have h1 : List.Perm (keptWires kf2 ++ (b3 :: p5)) p3 := (ha3.2.append_left _).trans hK2_len
    have h2 : List.Perm (b1 :: keptWires kf1 ++ (b2 :: (keptWires kf2 ++ (b3 :: p5)))) pool :=
      (((h1.cons b2).append_left _).cons b1).trans (by simpa [List.cons_append] using hperm_p3)
    have h3 : List.Perm ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ p5)
        (b1 :: keptWires kf1 ++ (b2 :: (keptWires kf2 ++ (b3 :: p5)))) :=
      List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
    exact h3.trans h2
  have hnd_p5 : (Whi ++ H ++ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ p5)).Nodup :=
    (hperm_p5.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hK3_len : List.Perm (keptWires kf3 ++ p6) p5 := by
    have h := subKBC_top_spec (slice H 0 250) Whi 3 b3 p5 (by (clear * - hWhi; omega))
      (by rw [slice_length_of_le H 0 250 (by (clear * - hH; omega)), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 250 ≤ kbcCap 65) (kbcCap_mono (by (clear * - ha3 hp4_len; omega))))
      (nodup_of_count_le hnd_p5 (fun w => by
        have h1 := count_slice_le H 0 250 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
      ⟨s0.phase, fun _ => false⟩ [] rfl (fun _ _ => rfl)
    rw [hWhi, hl6] at h; exact h.2.2.2.2.2.1
  have hp6_len : 63 ≤ p6.length := by
    have := hK3_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha4 := alloc1_perm p6 (by (clear * - hp6_len; omega))
  rcases hl7 : alloc1 p6 with ⟨b4, p7⟩
  rw [hl7] at ha4; dsimp (config := { etaStruct := .none }) only at ha4 ⊢; clear hl7
  have hk4_le := addKBC_kept_le 4 (slice H 0 252) (slice Whi 1 253) none (some b4) p7
    (by rw [slice_length_of_le Whi 1 253 (by (clear * - hWhi; omega))]; exact Nat.le_trans (by decide : 252 ≤ kbcCov 61 4) (kbcCov_mono (by (clear * - ha4 hp6_len; omega)) 4))
  rcases hl8 : addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p7 with ⟨pf4, kf4, p8⟩
  rw [hl8] at hk4_le; dsimp (config := { etaStruct := .none }) only at hk4_le ⊢
  have hperm_p7 : List.Perm ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ p7) pool := by
    have h1 : List.Perm (keptWires kf3 ++ (b4 :: p7)) p5 := (ha4.2.append_left _).trans hK3_len
    have h2 : List.Perm ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ (keptWires kf3 ++ (b4 :: p7))) pool :=
      (h1.append_left _).trans hperm_p5
    have h3 : List.Perm ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ p7)
        ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ (keptWires kf3 ++ (b4 :: p7))) :=
      List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
    exact h3.trans h2
  have hnd_p7 : (Whi ++ H ++ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ p7)).Nodup :=
    (hperm_p7.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hK4_len : List.Perm (keptWires kf4 ++ p8) p7 := by
    have h := addKBC_top_spec (slice H 0 252) Whi 1 b4 p7 (by (clear * - hWhi; omega))
      (by rw [slice_length_of_le H 0 252 (by (clear * - hH; omega)), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 252 ≤ kbcCap 61) (kbcCap_mono (by (clear * - ha4 hp6_len; omega))))
      (nodup_of_count_le hnd_p7 (fun w => by
        have h1 := count_slice_le H 0 252 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
      ⟨s0.phase, fun _ => false⟩ [] rfl (fun _ _ => rfl)
    rw [hWhi, hl8] at h; exact h.2.2.2.2.2.1
  have hp8_len : 58 ≤ p8.length := by
    have := hK4_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha5 := alloc3_perm p8 (by (clear * - hp8_len; omega))
  rcases hl9 : alloc3 p8 with ⟨w0, w1l, w2l, p9⟩
  rw [hl9] at ha5; dsimp (config := { etaStruct := .none }) only at ha5 ⊢; clear hl9
  have ha6 := alloc1_perm p9 (by (clear * - ha5 hp8_len; omega))
  rcases hl10 : alloc1 p9 with ⟨b5, p10⟩
  rw [hl10] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear hl10
  set Wlo : List Wire := w0 :: w1l :: w2l :: Whi
  have hWlo_len : Wlo.length = 256 := by simp [Wlo, hWhi]
  have hk5_le := addKBC_kept_le 4 (slice H 0 256) (slice Wlo 0 256) none (some b5) p10
    (by rw [slice_length_of_le Wlo 0 256 (by (clear * - hWlo_len; omega))]; exact Nat.le_trans (by decide : 256 ≤ kbcCov 53 4) (kbcCov_mono (by (clear * - ha5 ha6 hp8_len; omega)) 4))
  rcases hl11 : addKBC (slice H 0 256) (slice Wlo 0 256) none (some b5) p10 with ⟨pf5, kf5, p11⟩
  rw [hl11] at hk5_le; dsimp (config := { etaStruct := .none }) only at hk5_le ⊢
  have hperm_p10 : List.Perm ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
      keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p10) pool := by
    have h0 : List.Perm (w0 :: w1l :: w2l :: b5 :: p10) p8 :=
      ((ha6.2.cons w2l).cons w1l).cons w0 |>.trans ha5.2
    have h1 : List.Perm (keptWires kf4 ++ (w0 :: w1l :: w2l :: b5 :: p10)) p7 :=
      (h0.append_left _).trans hK4_len
    have h2 : List.Perm ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++
        (keptWires kf4 ++ (w0 :: w1l :: w2l :: b5 :: p10))) pool :=
      (h1.append_left _).trans hperm_p7
    have h3 : List.Perm ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
        keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p10)
        ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++
          (keptWires kf4 ++ (w0 :: w1l :: w2l :: b5 :: p10))) :=
      List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
    exact h3.trans h2
  have hnd_p10 : (Whi ++ H ++ ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
      keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p10)).Nodup :=
    (hperm_p10.append_left (Whi ++ H)).nodup_iff.mpr hnd
  -- Split `run (pf1 ++ pf2 ++ pf3 ++ pf4 ++ [.X w0] ++ pf5)` into 6 steps
  obtain ⟨m12345, m6, hrunA⟩ := run_append2 (pf1 ++ pf2 ++ pf3 ++ pf4 ++ [.X w0]) pf5 mF s0
  obtain ⟨m1, m2, m3, m4, m5, hrunB⟩ := run_append5 pf1 pf2 pf3 pf4 [.X w0] m12345 s0
  rw [hrunA, hrunB]
  -- Now run Steps 1..6 sequentially
  have hK1 := addKBC_top_spec (slice H 0 224) Whi 29 b1 p1 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 224 (by rw [hH]; decide), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 224 ≤ kbcCap 73) (kbcCap_mono (by have h := ha1.1; clear * - h hpoolLen; omega)))
    (nodup_of_count_le hnd_p1 (fun w => by
      have h1 := count_slice_le H 0 224 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
    s0 m1 hb1_0 hp1_0
  rw [hWhi, hl2] at hK1; dsimp only at hK1
  set s1 := run pf1 m1 s0
  have hH_s1 : ∀ q ∈ H, s1.basis q = s0.basis q := fun q hq =>
    hK1.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 29 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)
  have hK2 := addKBC_top_spec (slice H 0 246) Whi 7 b2 p3 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 246 (by rw [hH]; decide), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 246 ≤ kbcCap 69) (kbcCap_mono (by have h := ha2.1; clear * - h hp2_len; omega)))
    (nodup_of_count_le hnd_p3 (fun w => by
      have h1 := count_slice_le H 0 246 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
    s1 m2
    (by rw [hK1.2.2.2.2.2.2.2 b2 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 29 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : b2 ∈ [b2]))]
        exact hpool b2 (hperm_p10.subset (by simp)))
    (hK1.2.2.2.2.2.2.1.of_subset (fun w hw => ha2.2.subset (List.mem_cons_of_mem b2 hw)))
  rw [hWhi, hl4] at hK2; dsimp only at hK2
  set s2 := run pf2 m2 s1
  have hH_s2 : ∀ q ∈ H, s2.basis q = s0.basis q := fun q hq =>
    (hK2.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)).trans (hH_s1 q hq)
  have hK3 := subKBC_top_spec (slice H 0 250) Whi 3 b3 p5 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 250 (by rw [hH]; decide), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 250 ≤ kbcCap 65) (kbcCap_mono (by have h := ha3.1; clear * - h hp4_len; omega)))
    (nodup_of_count_le hnd_p5 (fun w => by
      have h1 := count_slice_le H 0 250 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
    s2 m3
    (by rw [hK2.2.2.2.2.2.2.2 b3 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : b3 ∈ [b3])),
          hK1.2.2.2.2.2.2.2 b3 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 29 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : b3 ∈ [b3]))]
        exact hpool b3 (hperm_p10.subset (by simp)))
    (hK2.2.2.2.2.2.2.1.of_subset (fun w hw => ha3.2.subset (List.mem_cons_of_mem b3 hw)))
  rw [hWhi, hl6] at hK3; dsimp only at hK3
  set s3 := run pf3 m3 s2
  have hH_s3 : ∀ q ∈ H, s3.basis q = s0.basis q := fun q hq =>
    (hK3.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 3 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)).trans (hH_s2 q hq)
  have hK4 := addKBC_top_spec (slice H 0 252) Whi 1 b4 p7 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 252 (by rw [hH]; decide), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 252 ≤ kbcCap 61) (kbcCap_mono (by have h := ha4.1; clear * - h hp6_len; omega)))
    (nodup_of_count_le hnd_p7 (fun w => by
      have h1 := count_slice_le H 0 252 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
    s3 m4
    (by rw [hK3.2.2.2.2.2.2.2 b4 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 3 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : b4 ∈ [b4])),
          hK2.2.2.2.2.2.2.2 b4 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : b4 ∈ [b4])),
          hK1.2.2.2.2.2.2.2 b4 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 29 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : b4 ∈ [b4]))]
        exact hpool b4 (hperm_p10.subset (by simp)))
    (hK3.2.2.2.2.2.2.1.of_subset (fun w hw => ha4.2.subset (List.mem_cons_of_mem b4 hw)))
  rw [hWhi, hl8] at hK4; dsimp only at hK4
  set s4 := run pf4 m4 s3
  have hH_s4 : ∀ q ∈ H, s4.basis q = s0.basis q := fun q hq =>
    (hK4.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 1 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)).trans (hH_s3 q hq)
  -- Step 5: [.X w0]
  set s5 := run [.X w0] m5 s4
  have hs5_eq : s5 = ⟨s4.phase, writeBit s4.basis w0 (!s4.basis w0)⟩ := run_X w0 s4 m5
  have hs5_basis : s5.basis = writeBit s4.basis w0 (!s4.basis w0) := congrArg State.basis hs5_eq
  have hp8_zero4 : AllZero p8 s4.basis := hK4.2.2.2.2.2.2.1
  have hw0_s4 : s4.basis w0 = false := hp8_zero4 w0 (ha5.2.subset (by simp))
  have hw1_s4 : s4.basis w1l = false := hp8_zero4 w1l (ha5.2.subset (by simp))
  have hw2_s4 : s4.basis w2l = false := hp8_zero4 w2l (ha5.2.subset (by simp))
  have hb5_s4 : s4.basis b5 = false := hp8_zero4 b5 (ha5.2.subset (by simp [ha6.2.subset (by simp : b5 ∈ b5 :: p10)]))
  have hp10_s4 : AllZero p10 s4.basis :=
    hp8_zero4.of_subset (fun w hw => ha5.2.subset (by simp [ha6.2.subset (List.mem_cons_of_mem b5 hw)]))
  have hw0_ne_b5 : b5 ≠ w0 := ne_of_nodup_count hnd_p10 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hw0_ne_w1 : w1l ≠ w0 := ne_of_nodup_count hnd_p10 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hw0_ne_w2 : w2l ≠ w0 := ne_of_nodup_count hnd_p10 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hw0_not_Whi : ∀ q ∈ Whi, q ≠ w0 := fun q hq h =>
    not_mem_of_nodup_count_two hnd_p10 (b := [w0]) (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq (by simp [h])
  have hw0_not_H : ∀ q ∈ H, q ≠ w0 := fun q hq h =>
    not_mem_of_nodup_count_two hnd_p10 (b := [w0]) (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq (by simp [h])
  have hw0_not_p10 : ∀ q ∈ p10, q ≠ w0 := fun q hq h =>
    not_mem_of_nodup_count_two hnd_p10 (b := [w0]) (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq (by simp [h])
  have hWlo_s5 : regValue Wlo s5.basis = 1 + 8 * regValue Whi s4.basis := by
    simp only [Wlo, regValue_cons_eq, hs5_basis, writeBit_self, hw0_s4, Bool.not_false, Bool.toNat_true,
      writeBit_of_ne _ _ hw0_ne_w1, hw1_s4, writeBit_of_ne _ _ hw0_ne_w2, hw2_s4, Bool.toNat_false]
    have hWhi5 : regValue Whi (writeBit s4.basis w0 true) = regValue Whi s4.basis :=
      regValue_congr Whi _ _ (fun q hq => writeBit_of_ne _ _ (hw0_not_Whi q hq))
    rw [hWhi5]; ring
  -- Step 6: pf5
  have hK5 := addKBC_top_spec (slice H 0 256) Wlo 0 b5 p10 (by rw [hWlo_len]; decide)
    (by rw [slice_length_of_le H 0 256 (by rw [hH]), hWlo_len])
    (by rw [hWlo_len]; exact Nat.le_trans (by decide : 256 ≤ kbcCap 53) (kbcCap_mono (by have h5 := ha5.1; have h6 := ha6.1; clear * - h5 h6 hp8_len; omega)))
    (nodup_of_count_le hnd_p10 (fun w => by
      have h1 := count_slice_le H 0 256 w; simp only [Wlo, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
    s5 m6 (by rw [hs5_basis, writeBit_of_ne _ _ hw0_ne_b5, hb5_s4])
    (hp10_s4.congr (fun w hw => by rw [hs5_basis, writeBit_of_ne _ _ (hw0_not_p10 w hw)]))
  rw [hWlo_len, hl11] at hK5; dsimp only at hK5
  set s6 := run pf5 m6 s5
  -- Overall pool permutation
  set o : F1Out := ⟨w0, w1l, w2l, b1, b2, b3, b4, b5, kf1, kf2, kf3, kf4, kf5⟩
  have hperm_all : List.Perm (o.wires ++ p11) pool := by
    have h1 : List.Perm ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
        keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ (keptWires kf5 ++ p11)) pool :=
      (hK5.2.2.2.2.2.1.append_left _).trans hperm_p10
    simpa only [o, F1Out.wires, List.append_assoc] using h1
  have hnd_all : (Whi ++ H ++ o.wires ++ p11).Nodup := by
    have hp : List.Perm (Whi ++ H ++ o.wires ++ p11) (Whi ++ H ++ pool) := by
      simpa [List.append_assoc] using hperm_all.append_left (Whi ++ H)
    exact hp.nodup_iff.mpr hnd
  have hp11_len : 50 ≤ p11.length := by
    have hle := hK5.2.2.2.2.2.1.length_eq
    rw [List.length_append, keptWires_length] at hle
    have hp10_len : 54 ≤ p10.length := by have h5 := ha5.1; have h6 := ha6.1; clear * - h5 h6 hp8_len; omega
    clear * - hle hk5_le hp10_len; omega
  -- Frame outside Whi ++ o.wires
  have hfr_all : ∀ q, q ∉ Whi ++ o.wires → s6.basis q = s0.basis q := fun q hq => by
    have hq_not : ∀ (sub : List Wire), (∀ w ∈ sub, w ∈ Whi ++ o.wires) → q ∉ sub :=
      fun _ hsub hm => hq (hsub q hm)
    have h6 : s6.basis q = s5.basis q := hK5.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · have hwW := mem_of_mem_slice hw
          simp only [Wlo, List.mem_cons] at hwW
          rcases hwW with rfl | rfl | rfl | hwW
          · simp [o, F1Out.wires]
          · simp [o, F1Out.wires]
          · simp [o, F1Out.wires]
          · exact List.mem_append_left _ hwW
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h5 : s5.basis q = s4.basis q := by
      rw [hs5_basis, writeBit_of_ne _ _ (fun h => hq (by subst h; simp [o, F1Out.wires]))]
    have h4 : s4.basis q = s3.basis q := hK4.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h3 : s3.basis q = s2.basis q := hK3.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h2 : s2.basis q = s1.basis q := hK2.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h1 : s1.basis q = s0.basis q := hK1.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    rw [h6, h5, h4, h3, h2, h1]
  -- Exact b1..b4 values preserved to s6
  have hnot_s2 : ∀ w ∈ ([b1] ++ keptWires kf1), s2.basis w = s1.basis w := fun w hw =>
    hK2.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Whi 7 253 q; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hw)
  have hnot_s3 : ∀ w ∈ ([b1, b2] ++ keptWires kf1 ++ keptWires kf2), s3.basis w = s2.basis w := fun w hw =>
    hK3.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Whi 3 253 q; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hw)
  have hnot_s4 : ∀ w ∈ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3), s4.basis w = s3.basis w := fun w hw =>
    hK4.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Whi 1 253 q; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hw)
  have hnot_s5 : ∀ w ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      s5.basis w = s4.basis w := fun w hw => by
    rw [hs5_basis, writeBit_of_ne _ _ (fun h =>
      not_mem_of_nodup_count_two hnd_all (b := [w0]) (fun q => by
        simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hw (by simp [h]))]
  have hnot_s6 : ∀ w ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      s6.basis w = s5.basis w := fun w hw =>
    hK5.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Wlo 0 256 q
      simp only [Wlo, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; clear * - h1; omega) hw)
  have hb1_6 : s6.basis b1 = s1.basis b1 := by
    rw [hnot_s6 b1 (by simp), hnot_s5 b1 (by simp), hnot_s4 b1 (by simp), hnot_s3 b1 (by simp), hnot_s2 b1 (by simp)]
  have hb2_6 : s6.basis b2 = s2.basis b2 := by
    rw [hnot_s6 b2 (by simp), hnot_s5 b2 (by simp), hnot_s4 b2 (by simp), hnot_s3 b2 (by simp)]
  have hb3_6 : s6.basis b3 = s3.basis b3 := by
    rw [hnot_s6 b3 (by simp), hnot_s5 b3 (by simp), hnot_s4 b3 (by simp)]
  have hb4_6 : s6.basis b4 = s4.basis b4 := by
    rw [hnot_s6 b4 (by simp), hnot_s5 b4 (by simp)]
  -- Connect to `fold_F1_exact`!
  have hH_s5 : regValue (slice H 0 256) s5.basis = regValue H s0.basis := by
    rw [regValue_congr (slice H 0 256) s5.basis s0.basis (fun q hq => by
      have hqH := mem_of_mem_slice hq
      rw [hs5_basis, writeBit_of_ne _ _ (hw0_not_H q hqH), hH_s4 q hqH]),
      slice_eq_drop H 0 256 (by rw [hH]), List.drop_zero]
  have hH224 : regValue (slice H 0 224) s0.basis = regValue H s0.basis % 2 ^ 224 := hH_val 224 (by decide)
  have hH246 : regValue (slice H 0 246) s1.basis = regValue H s0.basis % 2 ^ 246 := by
    rw [regValue_congr _ _ s0.basis (fun q hq => hH_s1 q (mem_of_mem_slice hq))]; exact hH_val 246 (by decide)
  have hH250 : regValue (slice H 0 250) s2.basis = regValue H s0.basis % 2 ^ 250 := by
    rw [regValue_congr _ _ s0.basis (fun q hq => hH_s2 q (mem_of_mem_slice hq))]; exact hH_val 250 (by decide)
  have hH252 : regValue (slice H 0 252) s3.basis = regValue H s0.basis % 2 ^ 252 := by
    rw [regValue_congr _ _ s0.basis (fun q hq => hH_s3 q (mem_of_mem_slice hq))]; exact hH_val 252 (by decide)
  have hF1 := fold_F1_exact
    (Whi := regValue Whi s0.basis) (H := regValue H s0.basis)
    (w1 := regValue Whi s1.basis) (w2 := regValue Whi s2.basis)
    (w3 := regValue Whi s3.basis) (w4 := regValue Whi s4.basis)
    (Wlo_s := regValue Wlo s6.basis)
    (b1 := (s6.basis b1).toNat) (b2 := (s6.basis b2).toNat) (b3 := (s6.basis b3).toNat)
    (b4 := (s6.basis b4).toNat) (b5 := (s6.basis b5).toNat)
    (by simpa [hWhi] using regValue_lt Whi s0.basis)
    (by simpa [hH] using regValue_lt H s0.basis)
    (by rw [hb1_6, hK1.2.2.1, hH224])
    (by rw [hK1.2.1, hH224])
    (by rw [hb2_6, hK2.2.2.1, hH246])
    (by rw [hK2.2.1, hH246])
    (by rw [hb3_6, hK3.2.2.1, hH250])
    (by rw [hK3.2.1, hH250])
    (by rw [hb4_6, hK4.2.2.1, hH252]; simp only [Nat.pow_one])
    (by rw [hK4.2.1, hH252]; simp only [Nat.pow_one])
    (by have hc := hK5.2.2.1; simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, hWlo_s5, hH_s5] at hc; exact hc)
    (by have hv := hK5.2.1; simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.sub_zero, Nat.zero_add, Nat.mul_one, hWlo_s5, hH_s5] at hv; exact hv)
  refine ⟨hp11_len, hperm_all,
    by rw [hK5.1, congrArg State.phase hs5_eq, hK4.1, hK3.1, hK2.1, hK1.1],
    hK5.2.2.2.2.2.2.1, hfr_all,
    hF1.2.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.2.2.2,
    ?_⟩
  -- Reverse continuation `F1RevReady`
  intro pRev sR0 mR hpermR hzR0 hagr
  unfold foldF1Rev
  dsimp (config := { etaStruct := .none }) only
  -- Split `run (pf5R ++ [.X w0] ++ pf4R ++ pf3R ++ pf2R ++ pf1R)`
  rcases hR5 : addKBCRev (slice H 0 256) (slice Wlo 0 256) kf5 none (some b5) pRev with ⟨pf5R, p28⟩
  dsimp (config := { etaStruct := .none }) only
  set p29 := release [w0, w1l, w2l] (release1 b5 p28)
  rcases hR4 : addKBCRev (slice H 0 252) (slice Whi 1 253) kf4 none (some b4) p29 with ⟨pf4R, p30⟩
  dsimp (config := { etaStruct := .none }) only
  set p31 := release1 b4 p30
  rcases hR3 : subKBCRev (slice H 0 250) (slice Whi 3 253) kf3 none (some b3) p31 with ⟨pf3R, p32⟩
  dsimp (config := { etaStruct := .none }) only
  set p33 := release1 b3 p32
  rcases hR2 : addKBCRev (slice H 0 246) (slice Whi 7 253) kf2 none (some b2) p33 with ⟨pf2R, p34⟩
  dsimp (config := { etaStruct := .none }) only
  set p35 := release1 b2 p34
  rcases hR1 : addKBCRev (slice H 0 224) (slice Whi 29 253) kf1 none (some b1) p35 with ⟨pf1R, p36⟩
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨mR54321, mR1, hrA⟩ := run_append2 (pf5R ++ [.X w0] ++ pf4R ++ pf3R ++ pf2R) pf1R mR sR0
  obtain ⟨mR5, mRX, mR4, mR3, mR2, hrB⟩ := run_append5 pf5R [.X w0] pf4R pf3R pf2R mR54321 sR0
  rw [hrA, hrB]
  -- Useful agreement facts from `hagr`
  have hR0_Wlo : regValue Wlo sR0.basis = regValue Wlo s6.basis :=
    regValue_congr Wlo _ _ (fun q hq => hagr q (by
      simp only [Wlo, List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | hq
      · simp [o, F1Out.wires]
      · simp [o, F1Out.wires]
      · simp [o, F1Out.wires]
      · simp [hq]))
  have hR0_H : ∀ q ∈ H, sR0.basis q = s0.basis q := fun q hq =>
    (hagr q (by simp [hq])).trans (hfr_all q (not_mem_of_nodup_count_two hnd_all (fun w => by
      simp only [List.count_append]; clear * -; omega) hq))
  -- Step R5: pf5R
  have hnd_r5 : (slice H 0 256 ++ Wlo ++ [b5] ++ keptWires kf5 ++ pRev).Nodup :=
    ((hpermR.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_all (fun w => by
      have h1 := count_slice_le H 0 256 w
      simp only [Wlo, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega)))
  have hK5R := addKBC_top_rev_spec (slice H 0 256) Wlo 0 kf5 b5 pRev (by rw [hWlo_len]; decide)
    (by rw [slice_length_of_le H 0 256 (by rw [hH]), hWlo_len])
    p11.length (by rw [hWlo_len]; exact hK5.2.2.2.2.1) (by rw [hpermR.length_eq])
    (regValue H s0.basis) (1 + 8 * regValue Whi s4.basis)
    (by rw [hWlo_len, ← hWlo_s5]; exact (hWlo_len ▸ regValue_lt Wlo s5.basis))
    hnd_r5 sR0 mR5 hzR0
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hR0_H q (mem_of_mem_slice hq)),
            slice_eq_drop H 0 256 (by rw [hH]), List.drop_zero])
    (by simp only [hWlo_len, Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.sub_zero, Nat.zero_add, Nat.mul_one]
        rw [hR0_Wlo]; have hv := hK5.2.1
        simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.sub_zero, Nat.zero_add, Nat.mul_one, hWlo_s5, hH_s5] at hv
        exact hv)
    (by rw [hagr b5 (by simp [o, F1Out.wires])]
        have hc := hK5.2.2.1
        simp only [hWlo_len, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hWlo_s5, hH_s5] at hc ⊢; exact hc)
    (by have hk := hK5.2.2.2.1
        simp only [Nat.pow_zero, Nat.div_one, hWlo_s5, hH_s5] at hk ⊢
        exact hk.congr (fun w hw => hagr w (by simp [o, F1Out.wires, hw])))
  rw [hWlo_len, hR5] at hK5R; dsimp only at hK5R
  set sR1 := run pf5R mR5 sR0
  -- Step RX: [.X w0]
  set sR2 := run [.X w0] mRX sR1
  have hsR2_eq : sR2 = ⟨sR1.phase, writeBit sR1.basis w0 (!sR1.basis w0)⟩ := run_X w0 sR1 mRX
  have hsR2_basis : sR2.basis = writeBit sR1.basis w0 (!sR1.basis w0) := congrArg State.basis hsR2_eq
  have hWlo_R1 : regValue Wlo sR1.basis = 1 + 8 * regValue Whi s4.basis := hK5R.2.1
  have hWlo_bits : sR1.basis w0 = true ∧ sR1.basis w1l = false ∧ sR1.basis w2l = false ∧
      regValue Whi sR1.basis = regValue Whi s4.basis := by
    simp only [Wlo, regValue_cons_eq] at hWlo_R1
    cases h0 : sR1.basis w0 <;> cases h1 : sR1.basis w1l <;> cases h2 : sR1.basis w2l <;>
      simp [h0, h1, h2] at hWlo_R1 ⊢ <;> (clear * - hWlo_R1; omega)
  have hWhi_R2 : regValue Whi sR2.basis = regValue Whi s4.basis := by
    rw [regValue_congr Whi _ sR1.basis (fun q hq => by rw [hsR2_basis, writeBit_of_ne _ _ (hw0_not_Whi q hq)]),
        hWlo_bits.2.2.2]
  have hp29_perm : List.Perm p29 ([w0, w1l, w2l, b5] ++ keptWires kf5 ++ p11) := by
    have hp28 : List.Perm p28 (keptWires kf5 ++ p11) := hK5R.2.2.2.2.1.trans (hpermR.append_left _)
    have h1 := (release1_perm b5 p28).2.trans (hp28.cons b5)
    have h2 := (release_perm [w0, w1l, w2l] _).2.trans (h1.append_left [w0, w1l, w2l])
    exact h2.trans (List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
  have hp29_perm_p8 : List.Perm p29 p8 := by
    have h1 : List.Perm ([w0, w1l, w2l, b5] ++ keptWires kf5 ++ p11) (w0 :: w1l :: w2l :: b5 :: p10) := by
      have h5 := hK5.2.2.2.2.2.1
      have ha : List.Perm ([w0, w1l, w2l, b5] ++ (keptWires kf5 ++ p11)) ([w0, w1l, w2l, b5] ++ p10) :=
        h5.append_left _
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha
    exact (hp29_perm.trans h1).trans (((ha6.2.cons w2l).cons w1l).cons w0 |>.trans ha5.2)
  have hp29_zero : AllZero p29 sR2.basis := by
    have hw0_2 : sR2.basis w0 = false := by rw [hsR2_basis, writeBit_self, hWlo_bits.1]; rfl
    have hw1_2 : sR2.basis w1l = false := by rw [hsR2_basis, writeBit_of_ne _ _ hw0_ne_w1, hWlo_bits.2.1]
    have hw2_2 : sR2.basis w2l = false := by rw [hsR2_basis, writeBit_of_ne _ _ hw0_ne_w2, hWlo_bits.2.2.1]
    have hb5_2 : sR2.basis b5 = false := by rw [hsR2_basis, writeBit_of_ne _ _ hw0_ne_b5, hK5R.2.2.1]
    have hp28_2 : AllZero p28 sR2.basis :=
      hK5R.2.2.2.2.2.1.congr (fun w hw => by
        rw [hsR2_basis, writeBit_of_ne _ _ (fun h => by
          rw [h] at hw
          have hm : w0 ∈ keptWires kf5 ++ p11 :=
            (hK5R.2.2.2.2.1.trans (hpermR.append_left _)).subset hw
          exact not_mem_of_nodup_count_two hnd_all (b := [w0]) (fun q => by
            simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hm (by simp : w0 ∈ [w0]))])
    exact ((AllZero.cons hw0_2 (AllZero.cons hw1_2 (AllZero.cons hw2_2 (AllZero.nil _)))).append
      (AllZero.cons hb5_2 hp28_2)).of_perm ((release_perm [w0, w1l, w2l] _).2.trans ((release1_perm b5 p28).2.append_left _))
  -- Frame of R5+RX outside Wlo ++ [b5] ++ keptWires kf5
  have hR2_fr : ∀ q, q ∉ Wlo ++ [b5] ++ keptWires kf5 → sR2.basis q = sR0.basis q := fun q hq => by
    have hq_w0 : q ≠ w0 := fun h => hq (by subst h; simp [Wlo])
    rw [hsR2_basis, writeBit_of_ne _ _ hq_w0]
    exact hK5R.2.2.2.2.2.2 q (fun hm => hq (by
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ (List.mem_append_left _ (mem_of_mem_slice hm))
        · exact List.mem_append_left _ (List.mem_append_right _ hm)
      · exact List.mem_append_right _ hm))
  have hH_R2 : ∀ q ∈ H, sR2.basis q = s0.basis q := fun q hq =>
    (hR2_fr q (not_mem_of_nodup_count_two hnd_all (fun w => by
      simp only [Wlo, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq)).trans (hR0_H q hq)
  have hprev_R2 : ∀ q ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      sR2.basis q = s4.basis q := fun q hq => by
    have hq_o : q ∈ Whi ++ H ++ o.wires := by
      apply List.mem_append_right
      dsimp only [o, F1Out.wires]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with (((((rfl | rfl | rfl | rfl) | h) | h) | h) | h)
      · simp
      · simp
      · simp
      · simp
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    rw [hR2_fr q (not_mem_of_nodup_count_two hnd_all (fun w => by
          simp only [Wlo, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq),
        hagr q hq_o, hnot_s6 q hq, hnot_s5 q hq]
  -- Step R4: pf4R
  have hnd_p8 : (Whi ++ H ++ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ (keptWires kf4 ++ p8))).Nodup := by
    have hp : List.Perm (Whi ++ H ++ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ (keptWires kf4 ++ p8)))
        (Whi ++ H ++ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ p7)) :=
      (hK4.2.2.2.2.2.1.append_left _).append_left _
    exact hp.nodup_iff.mpr hnd_p7
  have hnd_r4 : (slice H 0 252 ++ Whi ++ [b4] ++ keptWires kf4 ++ p29).Nodup :=
    (hp29_perm_p8.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_p8 (fun w => by
      have h1 := count_slice_le H 0 252 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
  have hK4R := addKBC_top_rev_spec (slice H 0 252) Whi 1 kf4 b4 p29 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 252 (by rw [hH]; decide), hWhi])
    p8.length (by rw [hWhi]; exact hK4.2.2.2.2.1) (by rw [hp29_perm_p8.length_eq])
    (regValue H s0.basis % 2 ^ 252) (regValue Whi s3.basis)
    (by rw [hWhi]; exact hF1.2.2.2.2.2.2.2.1)
    hnd_r4 sR2 mR4 hp29_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R2 q (mem_of_mem_slice hq))]; exact hH_val 252 (by decide))
    (by rw [hWhi, hWhi_R2, hK4.2.1, hH252])
    (by rw [hWhi, hprev_R2 b4 (by simp), hK4.2.2.1, hH252])
    (by rw [← hH252]; exact hK4.2.2.2.1.congr (fun w hw => hprev_R2 w (by simp [hw])))
  rw [hWhi, hR4] at hK4R; dsimp only at hK4R
  set sR3 := run pf4R mR4 sR2
  have hp31_perm_p6 : List.Perm p31 p6 := by
    have hp30 : List.Perm p30 p7 := (hK4R.2.2.2.2.1.trans (hp29_perm_p8.append_left _)).trans hK4.2.2.2.2.2.1
    exact ((release1_perm b4 p30).2.trans (hp30.cons b4)).trans ha4.2
  have hp31_zero : AllZero p31 sR3.basis := (AllZero.cons hK4R.2.2.1 hK4R.2.2.2.2.2.1).of_perm (release1_perm b4 p30).2
  have hH_R3 : ∀ q ∈ H, sR3.basis q = s0.basis q := fun q hq =>
    (hK4R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 1 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)).trans (hH_R2 q hq)
  have hprev_R3 : ∀ q ∈ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3),
      sR3.basis q = s3.basis q := fun q hq => by
    have hq2 : q ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with ((((rfl | rfl | rfl) | h) | h) | h)
      · simp
      · simp
      · simp
      · simp [h]
      · simp [h]
      · simp [h]
    rw [hK4R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
          have h1 := count_slice_le Whi 1 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq),
        hprev_R2 q hq2, hnot_s4 q hq]
  -- Step R3: pf3R
  have hnd_p6 : (Whi ++ H ++ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ (keptWires kf3 ++ p6))).Nodup := by
    have hp : List.Perm (Whi ++ H ++ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ (keptWires kf3 ++ p6)))
        (Whi ++ H ++ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ p5)) :=
      (hK3.2.2.2.2.2.1.append_left _).append_left _
    exact hp.nodup_iff.mpr hnd_p5
  have hnd_r3 : (slice H 0 250 ++ Whi ++ [b3] ++ keptWires kf3 ++ p31).Nodup :=
    (hp31_perm_p6.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_p6 (fun w => by
      have h1 := count_slice_le H 0 250 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
  have hK3R := subKBC_top_rev_spec (slice H 0 250) Whi 3 kf3 b3 p31 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 250 (by rw [hH]; decide), hWhi])
    p6.length (by rw [hWhi]; exact hK3.2.2.2.2.1) (by rw [hp31_perm_p6.length_eq])
    (regValue H s0.basis % 2 ^ 250) (regValue Whi s2.basis)
    (by rw [hWhi]; exact hF1.2.2.2.2.2.2.1)
    hnd_r3 sR3 mR3 hp31_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R3 q (mem_of_mem_slice hq))]; exact hH_val 250 (by decide))
    (by rw [hWhi, hK4R.2.1, hK3.2.1, hH250])
    (by rw [hprev_R3 b3 (by simp), hK3.2.2.1, hH250])
    (by rw [← hH250]; exact hK3.2.2.2.1.congr (fun w hw => hprev_R3 w (by simp [hw])))
  rw [hWhi, hR3] at hK3R; dsimp only at hK3R
  set sR4 := run pf3R mR3 sR3
  have hp33_perm_p4 : List.Perm p33 p4 := by
    have hp32 : List.Perm p32 p5 := (hK3R.2.2.2.2.1.trans (hp31_perm_p6.append_left _)).trans hK3.2.2.2.2.2.1
    exact ((release1_perm b3 p32).2.trans (hp32.cons b3)).trans ha3.2
  have hp33_zero : AllZero p33 sR4.basis := (AllZero.cons hK3R.2.2.1 hK3R.2.2.2.2.2.1).of_perm (release1_perm b3 p32).2
  have hH_R4 : ∀ q ∈ H, sR4.basis q = s0.basis q := fun q hq =>
    (hK3R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 3 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)).trans (hH_R3 q hq)
  have hprev_R4 : ∀ q ∈ ([b1, b2] ++ keptWires kf1 ++ keptWires kf2), sR4.basis q = s2.basis q := fun q hq => by
    have hq3 : q ∈ ([b1, b2, b3] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with (((rfl | rfl) | h) | h)
      · simp
      · simp
      · simp [h]
      · simp [h]
    rw [hK3R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
          have h1 := count_slice_le Whi 3 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq),
        hprev_R3 q hq3, hnot_s3 q hq]
  -- Step R2: pf2R
  have hnd_p4 : (Whi ++ H ++ (b1 :: keptWires kf1 ++ (b2 :: (keptWires kf2 ++ p4)))).Nodup := by
    have hp : List.Perm (Whi ++ H ++ (b1 :: keptWires kf1 ++ (b2 :: (keptWires kf2 ++ p4))))
        (Whi ++ H ++ (b1 :: keptWires kf1 ++ (b2 :: p3))) :=
      (((hK2.2.2.2.2.2.1.cons b2).append_left _).cons b1).append_left _
    exact hp.nodup_iff.mpr hnd_p3
  have hnd_r2 : (slice H 0 246 ++ Whi ++ [b2] ++ keptWires kf2 ++ p33).Nodup :=
    (hp33_perm_p4.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_p4 (fun w => by
      have h1 := count_slice_le H 0 246 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
  have hK2R := addKBC_top_rev_spec (slice H 0 246) Whi 7 kf2 b2 p33 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 246 (by rw [hH]; decide), hWhi])
    p4.length (by rw [hWhi]; exact hK2.2.2.2.2.1) (by rw [hp33_perm_p4.length_eq])
    (regValue H s0.basis % 2 ^ 246) (regValue Whi s1.basis)
    (by rw [hWhi]; exact hF1.2.2.2.2.2.1)
    hnd_r2 sR4 mR2 hp33_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R4 q (mem_of_mem_slice hq))]; exact hH_val 246 (by decide))
    (by rw [hWhi, hK3R.2.1, hK2.2.1, hH246])
    (by rw [hWhi, hprev_R4 b2 (by simp), hK2.2.2.1, hH246])
    (by rw [← hH246]; exact hK2.2.2.2.1.congr (fun w hw => hprev_R4 w (by simp [hw])))
  rw [hWhi, hR2] at hK2R; dsimp only at hK2R
  set sR5 := run pf2R mR2 sR4
  have hp35_perm_p2 : List.Perm p35 p2 := by
    have hp34 : List.Perm p34 p3 := (hK2R.2.2.2.2.1.trans (hp33_perm_p4.append_left _)).trans hK2.2.2.2.2.2.1
    exact ((release1_perm b2 p34).2.trans (hp34.cons b2)).trans ha2.2
  have hp35_zero : AllZero p35 sR5.basis := (AllZero.cons hK2R.2.2.1 hK2R.2.2.2.2.2.1).of_perm (release1_perm b2 p34).2
  have hH_R5 : ∀ q ∈ H, sR5.basis q = s0.basis q := fun q hq =>
    (hK2R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 7 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)).trans (hH_R4 q hq)
  have hprev_R5 : ∀ q ∈ ([b1] ++ keptWires kf1), sR5.basis q = s1.basis q := fun q hq => by
    have hq4 : q ∈ ([b1, b2] ++ keptWires kf1 ++ keptWires kf2) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with (rfl | h)
      · simp
      · simp [h]
    rw [hK2R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
          have h1 := count_slice_le Whi 7 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq),
        hprev_R4 q hq4, hnot_s2 q hq]
  -- Step R1: pf1R
  have hnd_p2 : (Whi ++ H ++ (b1 :: (keptWires kf1 ++ p2))).Nodup := by
    have hp : List.Perm (Whi ++ H ++ (b1 :: (keptWires kf1 ++ p2))) (Whi ++ H ++ (b1 :: p1)) :=
      (hK1.2.2.2.2.2.1.cons b1).append_left _
    exact hp.nodup_iff.mpr hnd_p1
  have hnd_r1 : (slice H 0 224 ++ Whi ++ [b1] ++ keptWires kf1 ++ p35).Nodup :=
    (hp35_perm_p2.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_p2 (fun w => by
      have h1 := count_slice_le H 0 224 w; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega))
  have hK1R := addKBC_top_rev_spec (slice H 0 224) Whi 29 kf1 b1 p35 (by rw [hWhi]; decide)
    (by rw [slice_length_of_le H 0 224 (by rw [hH]; decide), hWhi])
    p2.length (by rw [hWhi]; exact hK1.2.2.2.2.1) (by rw [hp35_perm_p2.length_eq])
    (regValue H s0.basis % 2 ^ 224) (regValue Whi s0.basis)
    (by simpa [hWhi] using regValue_lt Whi s0.basis)
    hnd_r1 sR5 mR1 hp35_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R5 q (mem_of_mem_slice hq))]; exact hH_val 224 (by decide))
    (by rw [hWhi, hK2R.2.1, hK1.2.1, hH224])
    (by rw [hWhi, hprev_R5 b1 (by simp), hK1.2.2.1, hH224])
    (by rw [← hH224]; exact hK1.2.2.2.1.congr (fun w hw => hprev_R5 w (by simp [hw])))
  rw [hWhi, hR1] at hK1R; dsimp only at hK1R
  set sR6 := run pf1R mR1 sR5
  have hp37_perm : List.Perm (release1 b1 p36) pool := by
    have hp36 : List.Perm p36 p1 := (hK1R.2.2.2.2.1.trans (hp35_perm_p2.append_left _)).trans hK1.2.2.2.2.2.1
    exact ((release1_perm b1 p36).2.trans (hp36.cons b1)).trans ha1.2
  have hp37_zero : AllZero (release1 b1 p36) sR6.basis :=
    (AllZero.cons hK1R.2.2.1 hK1R.2.2.2.2.2.1).of_perm (release1_perm b1 p36).2
  refine ⟨by rw [hK1R.1, hK2R.1, hK3R.1, hK4R.1, congrArg State.phase hsR2_eq, hK5R.1],
    hp37_perm, hp37_zero, hK1R.2.1, ?_⟩
  intro q hq
  have hq_not_ow : q ∉ Whi ++ o.wires := fun hm => hq (by
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (hperm_all.subset (List.mem_append_left _ hm)))
  have hq_sub : ∀ (sub : List Wire), (∀ w ∈ sub, w ∈ Whi ++ o.wires) → q ∉ sub :=
    fun _ hs hm => hq_not_ow (hs q hm)
  rw [hK1R.2.2.2.2.2.2 q (hq_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
        · simp [o, F1Out.wires, hw])),
      hK2R.2.2.2.2.2.2 q (hq_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
        · simp [o, F1Out.wires, hw])),
      hK3R.2.2.2.2.2.2 q (hq_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
        · simp [o, F1Out.wires, hw])),
      hK4R.2.2.2.2.2.2 q (hq_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
        · simp [o, F1Out.wires, hw])),
      hR2_fr q (hq_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · simp only [Wlo, List.mem_cons] at hw
            rcases hw with rfl | rfl | rfl | hw
            · simp [o, F1Out.wires]
            · simp [o, F1Out.wires]
            · simp [o, F1Out.wires]
            · exact List.mem_append_left _ hw
          · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
        · simp [o, F1Out.wires, hw]))]

end ECDSAAdd.Entrant.W4_Toom4_Sem7b
end

section
-- Section: W4_Toom4_Sem7b_Fold

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_Sem7b_Fold`: Toom-4 Fold Sub-Stages F2, F3a, F3b, F3c (Forward + Reverse)

Zero `sorry`, zero `axiom`, zero `native_decide`, zero gate-list `decide`, strict `-s 6144 -DwarningAsError=true`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem7b

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

attribute [local irreducible] ECDSAAdd.run

/-! ## Section 3C: Pure Modular Undo & Slice Split Helpers -/

theorem add_sub_undo_mod {a b M : Nat} (ha : a < M) (hb : b < M) :
    (M + (a + b) % M - b) % M = a ∧
    decide ((a + b) % M < b) = decide (M ≤ a + b) := by
  by_cases h : M ≤ a + b
  · have hmod : (a + b) % M = a + b - M := by
      have heq : a + b = (a + b - M) + M := by omega
      conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : M + (a + b - M) - b = a := by omega
    rw [h1, Nat.mod_eq_of_lt ha, decide_eq_true (by omega), decide_eq_true h]
    exact ⟨rfl, rfl⟩
  · have hmod : (a + b) % M = a + b := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : M + (a + b) - b = a + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha, decide_eq_false (by omega), decide_eq_false h]
    exact ⟨rfl, rfl⟩

theorem sub_add_undo_mod {a b M : Nat} (ha : a < M) (hb : b < M) :
    ((M + a - b) % M + b) % M = a ∧
    decide (M ≤ (M + a - b) % M + b) = decide (a < b) := by
  by_cases h : a < b
  · have hmod : (M + a - b) % M = M + a - b := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : M + a - b + b = a + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha, decide_eq_true (by omega), decide_eq_true h]
    exact ⟨rfl, rfl⟩
  · have hmod : (M + a - b) % M = a - b := by
      have heq : M + a - b = (a - b) + M := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : a - b + b = a := by omega
    rw [h1, Nat.mod_eq_of_lt ha, decide_eq_false (by omega), decide_eq_false h]
    exact ⟨rfl, rfl⟩

theorem bool_eq_of_toNat_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

theorem dec1_undo_carry {v M : Nat} {c : Bool} (hv : v < M) (hM : 0 < M) :
    (c && decide ((v + c.toNat) % M = 0)) = decide (M ≤ v + c.toNat) := by
  cases c
  · simp only [Bool.toNat_false, Nat.add_zero, Bool.false_and]
    rw [decide_eq_false (by omega)]
  · simp only [Bool.toNat_true, Bool.true_and]
    by_cases h : M ≤ v + 1
    · have heq : v + 1 = M := by omega
      simp [heq, decide_eq_true (le_refl M)]
    · have hlt : v + 1 < M := by omega
      have hne : (v + 1) % M ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp [hne, h]

theorem slice_append_split (R : List Wire) (a m c : Nat) (ham : a ≤ m) (hmc : m ≤ c) :
    slice R a c = slice R a m ++ slice R m c := by
  simp only [slice]
  have h1 : c - a = (m - a) + (c - m) := by omega
  rw [h1, List.take_add, List.drop_drop, Nat.add_sub_cancel' ham]

theorem count_slice_split3 (R : List Wire) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : R.length = c) (w : Wire) :
    R.count w = (slice R 0 a).count w + (slice R a b).count w + (slice R b c).count w := by
  have hfull : slice R 0 c = R := by rw [slice_eq_drop R 0 c (by rw [hc]), List.drop_zero]
  have hs1 := slice_append_split R 0 a c (Nat.zero_le _) (Nat.le_trans hab hbc)
  have hs2 := slice_append_split R a b c hab hbc
  conv_lhs => rw [← hfull, hs1, hs2]
  rw [List.count_append, List.count_append]; clear * -; omega

theorem regValue_slice_split (R : List Wire) (a m c : Nat) (ham : a ≤ m) (hmc : m ≤ c)
    (hc : c ≤ R.length) (b : BasisState) :
    regValue (slice R a c) b =
      regValue (slice R a m) b + 2 ^ (m - a) * regValue (slice R m c) b := by
  rw [slice_append_split R a m c ham hmc, regValue_append,
      slice_length_of_le R a m (Nat.le_trans hmc hc)]

theorem slice_Q_22_33 (H : List Wire) (q32 : Wire) (hH : H.length = 256) :
    slice (slice H 224 256 ++ [q32]) 22 33 = slice H 246 256 ++ [q32] := by
  rw [slice_append_split H 224 246 256 (by decide) (by decide), List.append_assoc]
  have hlen : (slice H 224 246).length = 22 := slice_length_of_le H 224 246 (by rw [hH]; decide)
  have hlen2 : (slice H 246 256 ++ [q32]).length = 11 := by
    rw [List.length_append, slice_length_of_le H 246 256 (by rw [hH])]; rfl
  change List.take 11 (List.drop 22 (slice H 224 246 ++ (slice H 246 256 ++ [q32]))) = slice H 246 256 ++ [q32]
  rw [List.drop_append_of_le_length (by rw [hlen]), List.drop_eq_nil_of_le (by rw [hlen]), List.nil_append]
  exact List.take_of_length_le (by rw [hlen2])

theorem regValue_Q_eq (H : List Wire) (q32 : Wire) (hH : H.length = 256) (b : BasisState) :
    regValue (slice H 224 256 ++ [q32]) b =
      regValue (slice H 224 246) b + 2 ^ 22 * regValue (slice (slice H 224 256 ++ [q32]) 22 33) b := by
  rw [slice_Q_22_33 H q32 hH, slice_append_split H 224 246 256 (by decide) (by decide),
      List.append_assoc, regValue_append, slice_length_of_le H 224 246 (by rw [hH]; decide)]

/-! ## Section 3D: Fold Sub-Stage F2 (`foldF2Fwd` / `foldF2Rev` / `foldF2_spec`) -/

structure F2Out where
  c22p : Wire
  kF2  : Wire
  q32  : Wire

def F2Out.wires (o : F2Out) : List Wire := [o.c22p, o.kF2, o.q32]

def foldF2Fwd (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (pool : Pool) :
    Program × F2Out × Pool :=
  let (pSpB, stSp, p12) := buildSPosV2 H b1 b2 b3 b4 b5 pool
  let (c22p, p13) := alloc1 p12
  -- split at bit 234 (`sp` is 10 bits): the split carry `kF2` stays live until the reverse pass
  let (kF2, p13a) := alloc1 p13
  let (cs9a, p13b) := alloc 9 p13a
  let pAddSpLo := addGidney stSp.sp (slice H 224 234) cs9a none (some kF2)
  let p13c := release cs9a p13b
  let (cs11a, p14) := alloc 11 p13c
  let pAddSpHi := addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p)
  let pAddSp := pAddSpLo ++ pAddSpHi
  let p15 := release cs11a p14
  let (pSpU, p16) := unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p15
  let (q32, p17) := alloc1 p16
  let Q := slice H 224 256 ++ [q32]
  let (cs10, p18) := alloc 10 p17
  let pQhi := addGidney [c22p] (slice Q 22 33) cs10 none none
  let p21 := release cs10 p18
  (pSpB ++ pAddSp ++ pSpU ++ pQhi, ⟨c22p, kF2, q32⟩, p21)

def foldF2Rev (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (o : F2Out) (pool : Pool) :
    Program × Pool :=
  let Q := slice H 224 256 ++ [o.q32]
  let (cs10, p22) := alloc 10 pool
  let pQhiR := subGidney [o.c22p] (slice Q 22 33) cs10 none none
  let p23 := release1 o.q32 (release cs10 p22)
  let (pSpB, stSp, p24) := buildSPosV2 H b1 b2 b3 b4 b5 p23
  let (cs11b, p24a) := alloc 11 p24
  let pSubSpHi := subGidney [] (slice H 234 246) cs11b (some o.kF2) (some o.c22p)
  let p24b := release cs11b p24a
  let (cs9b, p25) := alloc 9 p24b
  let pSubSpLo := subGidney stSp.sp (slice H 224 234) cs9b none (some o.kF2)
  let pSubSp := pSubSpHi ++ pSubSpLo
  let p26 := release1 o.c22p (release1 o.kF2 (release cs9b p25))
  let (pSpU, p27) := unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p26
  (pQhiR ++ pSpB ++ pSubSp ++ pSpU, p27)

def F2RevReady (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (o : F2Out)
    (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ slice H 224 256 ++ [b1, b2, b3, b4, b5] ++ o.wires, s2.basis q = s1.basis q) →
    let resR := foldF2Rev H b1 b2 b3 b4 b5 o pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ slice H 224 256, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ slice H 224 256 ++ o.wires → s3.basis q = s2.basis q

private theorem add_sub_undo_mod' {a b M : Nat} (ha : a < M) (hb : b < M) :
    ((a + b) % M + M - b) % M = a ∧ decide ((a + b) % M < b) = decide (M ≤ a + b) := by
  rw [Nat.add_comm ((a + b) % M) M]; exact add_sub_undo_mod ha hb

theorem SPosV2Vals.sp_val {H : List Wire} {b1 b2 b3 b4 b5 : Wire} {st : SPosV2State} {b : BasisState}
    (hH : H.length = 256) (hVl : st.v.length = 6) (hWl : st.wHi.length = 6)
    (hv : SPosV2Vals H b1 b2 b3 b4 b5 st b) :
    regValue st.sp b = spV2Val (regValue H b / 2 ^ 246)
      ((b b1).toNat + (b b2).toNat + (b b4).toNat + (b b5).toNat + (1 - (b b3).toNat)) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hv
  have hHlt : regValue H b < 2 ^ 256 := by have := regValue_lt H b; rwa [hH] at this
  have hh : regValue H b / 2 ^ 246 < 1024 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hx : regValue (slice H 246 250) b = regValue H b / 2 ^ 246 % 16 := by
    rw [regValue_slice_eq]; norm_num
  have hyz : regValue (slice H 250 256) b = regValue H b / 2 ^ 246 / 16 := by
    rw [regValue_slice_eq, show regValue H b / 2 ^ 250 = regValue H b / 2 ^ 246 / 16 by
      rw [Nat.div_div_eq_div_mul]; norm_num]
    norm_num; omega
  have hz : regValue (slice H 252 256) b = regValue H b / 2 ^ 246 / 64 := by
    rw [regValue_slice_eq, show regValue H b / 2 ^ 252 = regValue H b / 2 ^ 246 / 64 by
      rw [Nat.div_div_eq_div_mul]; norm_num]
    norm_num; omega
  have hbs : regValue [st.bs0, st.bs1, st.bs2] b =
      (b b1).toNat + (b b2).toNat + (b b4).toNat + (b b5).toNat + (1 - (b b3).toNat) := by
    simp only [regValue_cons_eq, regValue_nil_eq]
    rw [e4, e5, e6, e2, e3, e1]
    have := bs5_val (b b1) (b b2) (b b3) (b b4) (b b5)
    simp only [Nat.mul_zero, Nat.add_zero] at this ⊢
    exact this
  have hvlt : regValue st.v b < 64 := by have := regValue_lt st.v b; rw [hVl] at this; simpa using this
  have hv46 : regValue (slice st.v 4 6) b = regValue st.v b / 16 := by
    rw [regValue_slice_eq]; norm_num; omega
  have hw : regValue (slice st.v 0 4 ++ st.wHi) b = regValue st.v b % 16 + 16 * regValue st.wHi b := by
    rw [regValue_append_eq, slice_length_of_le st.v 0 4 (by omega), regValue_slice_eq]; norm_num
  rw [e10, hw, e9, hyz, hv46, e8, e7, hx, hbs, hz]
  unfold spV2Val
  rfl

theorem slice_Q_22_33' (H : List Wire) (q32 : Wire) (hH : H.length = 256) :
    slice (slice H 224 256 ++ [q32]) 22 33 = slice H 246 256 ++ [q32] := by
  rw [slice_split H 224 246 256 (by decide) (by decide), List.append_assoc]
  have hlen : (slice H 224 246).length = 22 := slice_length_of_le H 224 246 (by rw [hH]; decide)
  have hlen2 : (slice H 246 256 ++ [q32]).length = 11 := by
    rw [List.length_append, slice_length_of_le H 246 256 (by rw [hH])]; rfl
  change List.take 11 (List.drop 22 (slice H 224 246 ++ (slice H 246 256 ++ [q32]))) = slice H 246 256 ++ [q32]
  rw [List.drop_append_of_le_length (by rw [hlen]), List.drop_eq_nil_of_le (by rw [hlen]), List.nil_append]
  exact List.take_of_length_le (by rw [hlen2])

theorem regValue_Q_eq' (H : List Wire) (q32 : Wire) (hH : H.length = 256) (b : BasisState) :
    regValue (slice H 224 256 ++ [q32]) b =
      regValue (slice H 224 246) b + 2 ^ 22 * regValue (slice H 246 256 ++ [q32]) b := by
  rw [slice_split H 224 246 256 (by decide) (by decide), List.append_assoc, regValue_append_eq,
    slice_length_of_le H 224 246 (by rw [hH]; decide)]

theorem mem_of_cnt {l1 l2 : List Wire} (h : ∀ w, l1.count w ≤ l2.count w) {q : Wire} (hq : q ∈ l1) : q ∈ l2 :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hq) (h q))

theorem bool_false_of_val {v1 v : Nat} {q : Bool} (h : v1 + 2 ^ 10 * q.toNat = v) (hv : v < 2 ^ 10) : q = false := by
  cases q <;> simp at h ⊢; omega

/-- 10+12 split add of `S` into `H[224..246]` and its reverse. -/
theorem split22_arith (L Hh S : Nat) (hL : L < 2 ^ 10) (hHh : Hh < 2 ^ 12) (hS : S < 2 ^ 10) :
    let k := (decide (2 ^ 10 ≤ L + S)).toNat
    (L + S) % 2 ^ 10 + 2 ^ 10 * ((Hh + k) % 2 ^ 12) = (L + 2 ^ 10 * Hh + S) % 2 ^ 22 ∧
    (decide (2 ^ 12 ≤ Hh + k)).toNat = (L + 2 ^ 10 * Hh + S) / 2 ^ 22 := by
  dsimp only
  by_cases hk : 2 ^ 10 ≤ L + S
  · simp only [hk, decide_true, Bool.toNat_true]
    by_cases hc : 2 ^ 12 ≤ Hh + 1
    · simp only [hc, decide_true, Bool.toNat_true]; omega
    · simp only [hc, decide_false, Bool.toNat_false]; omega
  · simp only [hk, decide_false, Bool.toNat_false, Nat.add_zero]
    have : ¬ 2 ^ 12 ≤ Hh := by omega
    simp only [this, decide_false, Bool.toNat_false]; omega



theorem f2v2_wrap (vH b1 b2 b3 b4 b5 : Nat)
    (hH : vH < 2 ^ 256) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) :
    spV2Val (vH / 2 ^ 246) (b1 + b2 + b4 + b5 + (1 - b3)) < 2 ^ 10 ∧
    vH / 2 ^ 246 + ((vH / 2 ^ 224) % 2 ^ 22 + spV2Val (vH / 2 ^ 246) (b1 + b2 + b4 + b5 + (1 - b3))) / 2 ^ 22 < 2 ^ 11 ∧
    ((((vH / 2 ^ 224) % 2 ^ 22 + spV2Val (vH / 2 ^ 246) (b1 + b2 + b4 + b5 + (1 - b3))) % 2 ^ 22 +
      (vH / 2 ^ 246 + ((vH / 2 ^ 224) % 2 ^ 22 + spV2Val (vH / 2 ^ 246) (b1 + b2 + b4 + b5 + (1 - b3))) / 2 ^ 22) * 2 ^ 22 : Nat) : Int) =
      ((vH / 2 ^ 224 : Nat) : Int) + ((vH / 2 ^ 246 : Nat) : Int) - ((vH / 2 ^ 250 : Nat) : Int) +
        ((vH / 2 ^ 252 : Nat) : Int) + (b1 : Int) + b2 + b4 + b5 - b3 + 1 := by
  have h := fold_F2_v2_arith vH b1 b2 b3 b4 b5 hH hb1 hb2 hb3 hb4 hb5
  dsimp only at h
  obtain ⟨-, -, -, hsp, -, -, hq, hQ⟩ := h
  unfold spV2Val
  dsimp only
  exact ⟨hsp, hq, hQ⟩

theorem foldF2_spec (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (pool : Pool)
    (hH : H.length = 256) (hpoolLen : 46 ≤ pool.length)
    (hnd : (H ++ [b1, b2, b3, b4, b5] ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis) :
    let res := foldF2Fwd H b1 b2 b3 b4 b5 pool
    let o := res.2.1
    let p21 := res.2.2
    let Q := slice H 224 256 ++ [o.q32]
    let s1 := run res.1 mF s0
    p21.length + 3 = pool.length ∧
    List.Perm (o.wires ++ p21) pool ∧
    s1.phase = s0.phase ∧
    AllZero p21 s1.basis ∧
    (∀ q, q ∉ slice H 224 256 ++ o.wires → s1.basis q = s0.basis q) ∧
    ((regValue Q s1.basis : Nat) : Int) =
      ((regValue H s0.basis / 2 ^ 224 : Nat) : Int) +
      ((regValue H s0.basis / 2 ^ 246 : Nat) : Int) -
      ((regValue H s0.basis / 2 ^ 250 : Nat) : Int) +
      ((regValue H s0.basis / 2 ^ 252 : Nat) : Int) +
      ((s0.basis b1).toNat : Int) + (s0.basis b2).toNat +
      (s0.basis b4).toNat + (s0.basis b5).toNat - (s0.basis b3).toNat + 1 ∧
    F2RevReady H b1 b2 b3 b4 b5 o pool p21 s0 s1 := by
  unfold foldF2Fwd
  dsimp only
  obtain ⟨hBw, hBu, hBv, hBwh, hBsp, -, -, -⟩ := buildSPosV2_spec H b1 b2 b3 b4 b5 pool hH (by omega) hnd s0 [] hpool
  rcases h1 : buildSPosV2 H b1 b2 b3 b4 b5 pool with ⟨pSpB, st, p12⟩
  rw [h1] at hBw hBu hBv hBwh hBsp
  dsimp only at hBw hBu hBv hBwh hBsp ⊢
  have hWlen : st.wires.length = 33 := by simp [SPosV2State.wires, hBu, hBv, hBwh, hBsp]
  have hp12_len : 13 ≤ p12.length := by
    have := congrArg List.length hBw; rw [List.length_append, hWlen] at this; omega
  obtain ⟨c22p, kF2, R, rfl⟩ : ∃ a b R, p12 = a :: b :: R := by
    match p12, hp12_len with
    | a :: b :: R, _ => exact ⟨a, b, R, rfl⟩
  have hR_len : 11 ≤ R.length := by simp at hp12_len; omega
  dsimp only [alloc1, alloc]
  set cs9a := R.take 9 with hcs9a
  set p13b := R.drop 9 with hp13b
  set p13c := release cs9a p13b with hp13c
  have hcs9a_len : cs9a.length = 9 := by simp [cs9a]; omega
  have hp13c_len : p13c.length = R.length := by simp [p13c, release, cs9a, p13b]; omega
  set cs11a := p13c.take 11 with hcs11a
  set p14 := p13c.drop 11 with hp14
  set p15 := release cs11a p14 with hp15
  have hcs11a_len : cs11a.length = 11 := by simp [cs11a]; omega
  have hUeq := unbuildSPosV2_eq H b1 b2 b3 b4 b5 st p15
  rcases h4 : unbuildSPosV2_0T H b1 b2 b3 b4 b5 st p15 with ⟨pSpU, p16⟩
  rw [h4] at hUeq
  dsimp only
  have hp16_cnt : ∀ w, p16.count w = st.wires.count w + p15.count w := fun w => by
    have h := congrArg Prod.snd hUeq; dsimp only at h; rw [h]
    simp only [release, SPosV2State.wires, List.count_append, List.count_reverse, count_cons_eq, List.count_nil]
    omega
  have hp16_len : 33 ≤ p16.length := by
    have h := congrArg Prod.snd hUeq; dsimp only at h; rw [h]
    simp [release, hBu, hBv, hBwh, hBsp]; omega
  obtain ⟨q32, p17, rfl⟩ : ∃ a R, p16 = a :: R := by
    match p16, hp16_len with
    | a :: R, _ => exact ⟨a, R, rfl⟩
  dsimp only [alloc1, alloc]
  set cs10 := p17.take 10 with hcs10
  set p18 := p17.drop 10 with hp18
  have hp17_len : 32 ≤ p17.length := by simp at hp16_len; omega
  have hcs10_len : cs10.length = 10 := by simp [cs10]; omega
  -- count bookkeeping
  have K1 : ∀ w, cs9a.count w + p13b.count w = R.count w := count_take_add_drop R 9
  have K2 : ∀ w, p13c.count w = cs9a.count w + p13b.count w := fun w => by
    simp [p13c, release, List.count_append, List.count_reverse]
  have K3 : ∀ w, cs11a.count w + p14.count w = p13c.count w := count_take_add_drop p13c 11
  have K4 : ∀ w, p15.count w = cs11a.count w + p14.count w := fun w => by
    simp [p15, release, List.count_append, List.count_reverse]
  have K5 : ∀ w, (q32 :: p17).count w = st.wires.count w + p15.count w := hp16_cnt
  have K6 : ∀ w, cs10.count w + p18.count w = p17.count w := count_take_add_drop p17 10
  have K7 : ∀ w, (release cs10 p18).count w = cs10.count w + p18.count w := fun w => by
    simp [release, List.count_append, List.count_reverse]
  have KW : ∀ w, pool.count w = st.wires.count w + (c22p :: kF2 :: R).count w := fun w => by
    rw [← hBw, List.count_append]
  have KH : ∀ w, (slice H 224 234).count w + (slice H 234 246).count w + (slice H 246 256).count w ≤ H.count w :=
    fun w => by
      have a1 := count_slice_split H 224 234 246 (by omega) (by omega) w
      have a2 := count_slice_split H 224 246 256 (by omega) (by omega) w
      have a3 := count_slice_le H 224 256 w
      omega
  have KS : ∀ w, st.sp.count w ≤ st.wires.count w := fun w => by
    simp only [SPosV2State.wires, List.count_append]; omega
  set p21 := release cs10 p18 with hp21
  have hnd_st : (H ++ [b1, b2, b3, b4, b5] ++ st.wires).Nodup := nodup_of_count_le hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hmem_pool : ∀ {l : List Wire}, (∀ w, l.count w ≤ pool.count w) → ∀ q ∈ l, s0.basis q = false :=
    fun h q hq => hpool q (mem_of_cnt h hq)
  -- structural results
  have hperm_all : List.Perm ([c22p, kF2, q32] ++ p21) pool := List.perm_iff_count.mpr (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hp21_len : p21.length + 3 = pool.length := by
    have := hperm_all.length_eq; simp at this; omega
  -- run decomposition
  obtain ⟨mB, mLo, mHi, mU, mQ, hrun⟩ := run_append5' pSpB
    (addGidney st.sp (slice H 224 234) cs9a none (some kF2))
    (addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p)) pSpU
    (addGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10 none none) mF s0
  have hprog : pSpB ++ (addGidney st.sp (slice H 224 234) cs9a none (some kF2) ++
      addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p)) ++ pSpU ++
      addGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10 none none =
    pSpB ++ addGidney st.sp (slice H 224 234) cs9a none (some kF2) ++
      addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p) ++ pSpU ++
      addGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10 none none := by
    simp only [List.append_assoc]
  rw [hprog, hrun]
  -- Step A: build
  have hA := buildSPosV2_spec H b1 b2 b3 b4 b5 pool hH (by omega) hnd s0 mB hpool
  rw [h1] at hA; dsimp only at hA
  obtain ⟨-, -, -, -, -, hAp, hAfr, hAv⟩ := hA
  set sa := run pSpB mB s0 with hsa
  have hS_lt : regValue st.sp sa.basis < 2 ^ 10 := by have := regValue_lt st.sp sa.basis; rwa [hBsp] at this
  -- Step B: low 10 bits
  have hz9 : AllZero cs9a sa.basis := fun q hq => by
    rw [hAfr q (disj_of_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)]; exact hmem_pool (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) q hq
  have hkF2_a : sa.basis kF2 = false := by
    rw [hAfr kF2 (disj_of_count (l1 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp))]; exact hmem_pool (l := [kF2]) (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) kF2 (by simp)
  have hLo_len : (slice H 224 234).length = 10 := slice_length_of_le H 224 234 (by omega)
  have hHi_len : (slice H 234 246).length = 12 := slice_length_of_le H 234 246 (by omega)
  have hBs := addGidney_spec st.sp (slice H 224 234) cs9a none (some kF2) (nodup_of_count_le hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)))
    (by rw [hLo_len]; omega) (by rw [hLo_len, hBsp]) (by rw [hLo_len, hcs9a_len]) sa mLo hz9
  dsimp only at hBs
  obtain ⟨hLp, hLv, hLk, hLfr⟩ := hBs
  set sb := run (addGidney st.sp (slice H 224 234) cs9a none (some kF2)) mLo sa with hsb
  -- Step C: high 12 bits
  have hz11 : AllZero cs11a sb.basis := fun q hq => by
    rw [hLfr q (disj_of_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq), hAfr q (disj_of_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)]
    exact hmem_pool (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) q hq
  have hc22p_b : sb.basis c22p = false := by
    rw [hLfr c22p (disj_of_count (l1 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp)),
      hAfr c22p (disj_of_count (l1 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp))]
    exact hmem_pool (l := [c22p]) (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) c22p (by simp)
  have hCs := addGidney_spec [] (slice H 234 246) cs11a (some kF2) (some c22p) (nodup_of_count_le hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)))
    (by rw [hHi_len]; omega) (by simp) (by rw [hHi_len, hcs11a_len]) sb mHi hz11
  dsimp only at hCs
  obtain ⟨hCp, hCv, hCk, hCfr⟩ := hCs
  set sc := run (addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p)) mHi sb with hsc
  -- frames A..C
  have hfrC : ∀ q, q ∉ slice H 224 234 → q ∉ slice H 234 246 → q ≠ kF2 → q ≠ c22p → sc.basis q = sa.basis q :=
    fun q h1 h2 h3 h4 => by
      rw [hCfr q (by simp [h2, h4]), hLfr q (by simp [h1, h3])]
  have hHmem : ∀ lo hi, ∀ q ∈ slice H lo hi, q ∈ H := fun lo hi q h => List.mem_of_mem_drop (List.mem_of_mem_take h)
  have hstC : ∀ q ∈ st.wires ++ slice H 246 256 ++ [b1, b2, b3, b4, b5], sc.basis q = sa.basis q := fun q hq => by
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact hfrC q (disj_of_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq) (disj_of_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
        (fun h => disj_of_count (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h]))
        (fun h => disj_of_count (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h]))
    · exact hfrC q (disj_of_count (l1 := slice H 246 256) (l2 := slice H 224 234) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
        (disj_of_count (l1 := slice H 246 256) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
        (fun h => disj_of_count (l1 := H) (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (hHmem _ _ q hq) (by simp [h]))
        (fun h => disj_of_count (l1 := H) (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (hHmem _ _ q hq) (by simp [h]))
    · exact hfrC q (disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq) (disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
        (fun h => disj_of_count (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h]))
        (fun h => disj_of_count (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h]))
  have hvC : SPosV2Vals H b1 b2 b3 b4 b5 st sc.basis := SPosV2Vals.congr hstC hAv
  -- Step D: unbuild
  have hD := unbuildSPosV2_spec H b1 b2 b3 b4 b5 st p15 hH hBu hBv hBwh hBsp hnd_st sc mU hvC
  rw [h4] at hD; dsimp only at hD
  obtain ⟨-, hDp, hDz, hDfr⟩ := hD
  set sd := run pSpU mU sc with hsd
  -- zero facts at sd for anything in p16 = q32 :: p17
  have hzd : ∀ q ∈ q32 :: p17, sd.basis q = false := fun q hq => by
    by_cases hw : q ∈ st.wires
    · exact hDz q hw
    · have hq15 : q ∈ p15 := by
        have := K5 q; have := List.count_pos_iff.mpr hq
        exact List.count_pos_iff.mp (by
          have h0 : st.wires.count q = 0 := List.count_eq_zero.mpr hw
          omega)
      rw [hDfr q hw]
      rw [hfrC q (disj_of_count (l1 := p15) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq15) (disj_of_count (l1 := p15) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq15)
        (fun h => disj_of_count (l1 := p15) (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq15 (by simp [h]))
        (fun h => disj_of_count (l1 := p15) (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq15 (by simp [h])),
        hAfr q (disj_of_count (l1 := p15) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq15)]
      exact hmem_pool (l := p15) (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) q hq15
  -- Step E: Q hi
  have hQ22 := slice_Q_22_33' H q32 hH
  have hz10 : AllZero cs10 sd.basis := fun q hq => hzd q (List.mem_cons_of_mem _ (mem_of_cnt (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq))
  have hH10_len : (slice H 246 256).length = 10 := slice_length_of_le H 246 256 (by omega)
  have hEs := addGidney_spec [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10 none none
    (by rw [hQ22]; exact nodup_of_count_le hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)))
    (by rw [hQ22]; simp) (by rw [hQ22]; simp [hH10_len]) (by rw [hQ22]; simp [hH10_len, hcs10_len]) sd mQ hz10
  dsimp only at hEs
  obtain ⟨hEp, hEv, -, hEfr⟩ := hEs
  set se := run (addGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10 none none) mQ sd with hse
  rw [hQ22] at hEv hEfr
  have hz21 : AllZero p21 se.basis := by
    intro q hq
    have hq17 : q ∈ p17 := mem_of_cnt (l1 := p21) (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq
    have hqq : q ≠ q32 := fun h => disj_of_count (l1 := [q32]) (l2 := p17) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp [h]) hq17
    rw [hEfr q (by
      simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨disj_of_count (l1 := p21) (l2 := slice H 246 256) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq, hqq⟩)]
    exact hzd q (List.mem_cons_of_mem _ hq17)
  have hfrF : ∀ q, q ∉ slice H 224 256 ++ [c22p, kF2, q32] → se.basis q = s0.basis q := by
    intro q hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨hqH, hqc, hqk, hqq⟩ := hq
    by_cases hqp : q ∈ pool
    · have hq21 : q ∈ p21 := by
        have h2 : q ∈ [c22p, kF2, q32] ++ p21 := hperm_all.symm.subset hqp
        rcases List.mem_append.mp h2 with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h | h
          · exact absurd h hqc
          · exact absurd h hqk
          · exact absurd h hqq
        · exact h
      have hz := hzd q (List.mem_cons_of_mem _ (mem_of_cnt (l1 := p21) (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq21))
      rw [hEfr q (by
        simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨disj_of_count (l1 := pool) (l2 := slice H 246 256) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hqp, hqq⟩), hz, hpool q hqp]
    · have hqw : q ∉ st.wires := fun h => hqp (mem_of_cnt (l1 := st.wires) (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h)
      rw [hEfr q (by
          simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h), hqq⟩),
        hDfr q hqw,
        hfrC q (fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h))
          (fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h)) hqk hqc,
        hAfr q hqw]
  set vH := regValue H s0.basis with hvH
  have rv_eq : ∀ (r : List Wire) (b b' : BasisState), (∀ q ∈ r, b q = b' q) → regValue r b = regValue r b' :=
    fun r b b' h => (regValue_eq_iff r b b').mpr h
  have hHa : ∀ q ∈ H, sa.basis q = s0.basis q := fun q hq => hAfr q (disj_of_count (l1 := H) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
  have hba : ∀ q ∈ [b1, b2, b3, b4, b5], sa.basis q = s0.basis q := fun q hq =>
    hAfr q (disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
  have hS := SPosV2Vals.sp_val hH hBv hBwh hAv
  rw [rv_eq H _ _ hHa, hba b1 (by simp), hba b2 (by simp), hba b3 (by simp), hba b4 (by simp),
    hba b5 (by simp)] at hS
  set S := regValue st.sp sa.basis with hSdef
  have hwrap := f2v2_wrap vH (s0.basis b1).toNat (s0.basis b2).toNat (s0.basis b3).toNat (s0.basis b4).toNat
    (s0.basis b5).toNat (by have := regValue_lt H s0.basis; rwa [hH] at this)
    (Bool.toNat_le _) (Bool.toNat_le _) (Bool.toNat_le _) (Bool.toNat_le _) (Bool.toNat_le _)
  rw [← hS] at hwrap
  obtain ⟨hS_lt', hqHi_lt, hQeq⟩ := hwrap
  -- low/high pieces
  have hL_a : regValue (slice H 224 234) sa.basis = regValue (slice H 224 234) s0.basis :=
    rv_eq _ _ _ (fun q hq => hHa q (hHmem _ _ q hq))
  have hHh_b : regValue (slice H 234 246) sb.basis = regValue (slice H 234 246) s0.basis :=
    rv_eq _ _ _ (fun q hq => by
      rw [hLfr q (by
        simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨disj_of_count (l1 := slice H 234 246) (l2 := slice H 224 234) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
          fun h => disj_of_count (l1 := H) (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (hHmem _ _ q hq) (by simp [h])⟩)]
      exact hHa q (hHmem _ _ q hq))
  set L := regValue (slice H 224 234) s0.basis with hLdef
  set Hh := regValue (slice H 234 246) s0.basis with hHhdef
  have hLlt : L < 2 ^ 10 := by have := regValue_lt (slice H 224 234) s0.basis; rwa [hLo_len] at this
  have hHhlt : Hh < 2 ^ 12 := by have := regValue_lt (slice H 234 246) s0.basis; rwa [hHi_len] at this
  have hkb : sb.basis kF2 = decide (2 ^ 10 ≤ L + S) := by
    rw [hLk kF2 rfl, hkF2_a, Bool.false_xor, hLo_len, hL_a, optVal_none, Nat.add_zero]
  have hnewLo : regValue (slice H 224 234) sb.basis = (L + S) % 2 ^ 10 := by
    rw [hLv, hLo_len, hL_a, optVal_none, Nat.add_zero]
  have hnewHi : regValue (slice H 234 246) sc.basis = (Hh + (decide (2 ^ 10 ≤ L + S)).toNat) % 2 ^ 12 := by
    rw [hCv, hHi_len, hHh_b, optVal_some, hkb]; simp [regValue_nil_eq]
  have hc_c : sc.basis c22p = decide (2 ^ 12 ≤ Hh + (decide (2 ^ 10 ≤ L + S)).toNat) := by
    rw [hCk c22p rfl, hc22p_b, Bool.false_xor, hHi_len, hHh_b, optVal_some, hkb]; simp [regValue_nil_eq]
  have hlo_c : regValue (slice H 224 234) sc.basis = (L + S) % 2 ^ 10 := by
    rw [← hnewLo]
    exact rv_eq _ _ _ (fun q hq => hCfr q (by
      simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨disj_of_count (l1 := slice H 224 234) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
        fun h => disj_of_count (l1 := H) (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (hHmem _ _ q hq) (by simp [h])⟩))
  -- at se: low 22 bits unchanged since sc
  have h22_e : ∀ q ∈ slice H 224 246, se.basis q = sc.basis q := fun q hq => by
    have hqH := hHmem _ _ q hq
    rw [hEfr q (by
        simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun h => ?_, fun h => disj_of_count (l1 := H) (l2 := [q32]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hqH (by simp [h])⟩
        rw [slice_split H 224 234 246 (by omega) (by omega)] at hq
        rcases List.mem_append.mp hq with h' | h'
        · exact disj_of_count (l1 := slice H 224 234) (l2 := slice H 246 256) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h' h
        · exact disj_of_count (l1 := slice H 234 246) (l2 := slice H 246 256) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h' h),
      hDfr q (disj_of_count (l1 := H) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hqH)]
  have h22v : regValue (slice H 224 246) se.basis = (L + S) % 2 ^ 10 + 2 ^ 10 * ((Hh + (decide (2 ^ 10 ≤ L + S)).toNat) % 2 ^ 12) := by
    rw [rv_eq _ _ _ h22_e, slice_split H 224 234 246 (by omega) (by omega), regValue_append_eq, hLo_len, hlo_c, hnewHi]
  -- top 11 bits
  have h246_d : regValue (slice H 246 256) sd.basis = vH / 2 ^ 246 := by
    have : regValue (slice H 246 256) sd.basis = regValue (slice H 246 256) s0.basis :=
      rv_eq _ _ _ (fun q hq => by
        have hqH := hHmem _ _ q hq
        rw [hDfr q (disj_of_count (l1 := H) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hqH)]
        exact (hstC q (by simp [hq])).trans (hHa q hqH))
    rw [this, regValue_slice_eq]
    have hlt : vH < 2 ^ 256 := by have := regValue_lt H s0.basis; rwa [hH] at this
    have : vH / 2 ^ 246 < 2 ^ 10 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    norm_num; omega
  have hq32_d : sd.basis q32 = false := hzd q32 (by simp)
  have hc_d : sd.basis c22p = sc.basis c22p := hDfr c22p (disj_of_count (l1 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp))
  have htop : regValue (slice H 246 256 ++ [q32]) se.basis =
      (vH / 2 ^ 246 + (decide (2 ^ 12 ≤ Hh + (decide (2 ^ 10 ≤ L + S)).toNat)).toNat) % 2 ^ 11 := by
    rw [hEv, regValue_append_eq, regValue_singleton_eq, hq32_d, h246_d, regValue_singleton_eq, hc_d, hc_c,
      optVal_none]
    simp [hH10_len]
  have hsplit := split22_arith L Hh S hLlt hHhlt hS_lt'
  dsimp only at hsplit
  obtain ⟨hs1, hs2⟩ := hsplit
  have hLo22 : L + 2 ^ 10 * Hh = (vH / 2 ^ 224) % 2 ^ 22 := by
    rw [hLdef, hHhdef, regValue_slice_eq, regValue_slice_eq,
      show vH / 2 ^ 234 = vH / 2 ^ 224 / 2 ^ 10 by rw [Nat.div_div_eq_div_mul]; norm_num]
    norm_num; omega
  rw [hLo22] at hs1 hs2
  have hkq : kF2 ≠ q32 := ne_of_nodup_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hcq : c22p ≠ q32 := ne_of_nodup_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hck : c22p ≠ kF2 := ne_of_nodup_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hkH : kF2 ∉ H := not_mem_of_nodup_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hcH : c22p ∉ H := not_mem_of_nodup_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  have hqH' : q32 ∉ H := not_mem_of_nodup_count hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega))
  refine ⟨hp21_len, hperm_all, by rw [hEp, hDp, hCp, hLp, hAp], hz21, hfrF, ?_, ?_⟩
  · rw [regValue_Q_eq' H q32 hH, h22v, htop, hs1, hs2, Nat.mod_eq_of_lt hqHi_lt]
    rw [← hQeq]; push_cast; ring
  · -- F2RevReady
    intro pRev sR0 mR hpermR hzR0 hagr
    unfold foldF2Rev
    dsimp only [alloc, F2Out.wires] at hagr ⊢
    set cs10R := pRev.take 10 with hcs10R
    set p22R := pRev.drop 10 with hp22R
    set p23R := release1 q32 (release cs10R p22R) with hp23R
    have hpRev_len : pRev.length + 3 = pool.length := by rw [hpermR.length_eq]; exact hp21_len
    have hcs10R_len : cs10R.length = 10 := by simp [cs10R]; omega
    have hp23R_len : p23R.length = pRev.length + 1 := by simp [p23R, release1, release, cs10R, p22R]; omega
    have R1 : ∀ w, cs10R.count w + p22R.count w = pRev.count w := count_take_add_drop pRev 10
    have R2 : ∀ w, p23R.count w = [q32].count w + cs10R.count w + p22R.count w := fun w => by
      simp [p23R, release1, release, List.count_append, List.count_reverse, count_cons_eq]; omega
    -- the reverse master list
    have hndR : (H ++ [b1, b2, b3, b4, b5] ++ ([c22p, kF2, q32] ++ pRev)).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have kp := hpermR.count_eq w; have ka := hperm_all.count_eq w
        simp only [List.count_append, count_cons_eq, List.count_nil] at kp ka ⊢; omega)
    have hz23 : ∀ (b : BasisState), True := fun _ => trivial
    obtain ⟨hBw', hBu', hBv', hBwh', hBsp', -, -, -⟩ := buildSPosV2_spec H b1 b2 b3 b4 b5 p23R hH (by omega)
      (nodup_of_count_le hndR (fun w => by
        have r1 := R1 w; have r2 := R2 w
        simp only [List.count_append, count_cons_eq, List.count_nil] at r1 r2 ⊢; omega))
      ⟨sR0.phase, fun _ => false⟩ [] (fun _ _ => rfl)
    rcases h5 : buildSPosV2 H b1 b2 b3 b4 b5 p23R with ⟨pSpB', st', p24⟩
    rw [h5] at hBw' hBu' hBv' hBwh' hBsp'
    dsimp only at hBw' hBu' hBv' hBwh' hBsp' ⊢
    have hW'len : st'.wires.length = 33 := by simp [SPosV2State.wires, hBu', hBv', hBwh', hBsp']
    have hp24_len : p24.length + 33 = p23R.length := by
      have := congrArg List.length hBw'; rw [List.length_append, hW'len] at this; omega
    try dsimp only [alloc]
    set cs11b := p24.take 11 with hcs11b
    set p24a := p24.drop 11 with hp24a
    set p24b := release cs11b p24a with hp24b
    set cs9b := p24b.take 9 with hcs9b
    set p25 := p24b.drop 9 with hp25
    set p26 := release1 c22p (release1 kF2 (release cs9b p25)) with hp26
    have hcs11b_len : cs11b.length = 11 := by simp [cs11b]; omega
    have hp24b_len : p24b.length = p24.length := by simp [p24b, release, cs11b, p24a]; omega
    have hcs9b_len : cs9b.length = 9 := by simp [cs9b]; omega
    have hUeq' := unbuildSPosV2_eq H b1 b2 b3 b4 b5 st' p26
    rcases h6 : unbuildSPosV2_0T H b1 b2 b3 b4 b5 st' p26 with ⟨pSpU', p27⟩
    rw [h6] at hUeq'
    try dsimp only
    have RW : ∀ w, p23R.count w = st'.wires.count w + p24.count w := fun w => by
      rw [← hBw', List.count_append]
    have R3 : ∀ w, cs11b.count w + p24a.count w = p24.count w := count_take_add_drop p24 11
    have R4 : ∀ w, p24b.count w = cs11b.count w + p24a.count w := fun w => by
      simp [p24b, release, List.count_append, List.count_reverse]
    have R5 : ∀ w, cs9b.count w + p25.count w = p24b.count w := count_take_add_drop p24b 9
    have R6 : ∀ w, p26.count w = [c22p].count w + [kF2].count w + cs9b.count w + p25.count w := fun w => by
      simp [p26, release1, release, List.count_append, List.count_reverse, count_cons_eq]; omega
    have R7 : ∀ w, p27.count w = st'.wires.count w + p26.count w := fun w => by
      have h := congrArg Prod.snd hUeq'; dsimp only at h; rw [h]
      simp only [release, SPosV2State.wires, List.count_append, List.count_reverse, count_cons_eq, List.count_nil]
      omega
    have RS : ∀ w, st'.sp.count w ≤ st'.wires.count w := fun w => by
      simp only [SPosV2State.wires, List.count_append]; omega
    have hRprog : subGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10R none none ++ pSpB' ++
        (subGidney [] (slice H 234 246) cs11b (some kF2) (some c22p) ++
          subGidney st'.sp (slice H 224 234) cs9b none (some kF2)) ++ pSpU' =
      subGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10R none none ++ pSpB' ++
        subGidney [] (slice H 234 246) cs11b (some kF2) (some c22p) ++
          subGidney st'.sp (slice H 224 234) cs9b none (some kF2) ++ pSpU' := by
      simp only [List.append_assoc]
    rw [hRprog]
    obtain ⟨n1, n2, n3, n4, n5, hrunR⟩ := run_append5'
      (subGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10R none none) pSpB'
      (subGidney [] (slice H 234 246) cs11b (some kF2) (some c22p))
      (subGidney st'.sp (slice H 224 234) cs9b none (some kF2)) pSpU' mR sR0
    rw [hrunR]
    -- values at sR0 (= se on the kept wires)
    have hag : ∀ q, q ∈ slice H 224 256 ∨ q ∈ [b1, b2, b3, b4, b5] ∨ q = c22p ∨ q = kF2 ∨ q = q32 →
        sR0.basis q = se.basis q := fun q hq => hagr q (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    have hse_k : se.basis kF2 = decide (2 ^ 10 ≤ L + S) := by
      rw [hEfr kF2 (by
          simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hkH (hHmem _ _ _ h), hkq⟩),
        hDfr kF2 (disj_of_count (l1 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp)),
        hCfr kF2 (by
          simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hkH (hHmem _ _ _ h), Ne.symm hck⟩), hkb]
    have hse_c : se.basis c22p = decide (2 ^ 12 ≤ Hh + (decide (2 ^ 10 ≤ L + S)).toNat) := by
      rw [hEfr c22p (by
          simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hcH (hHmem _ _ _ h), hcq⟩),
        hDfr c22p (disj_of_count (l1 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) (by simp)), hc_c]
    set kB := decide (2 ^ 10 ≤ L + S) with hkB
    set cB := decide (2 ^ 12 ≤ Hh + kB.toNat) with hcB
    have hcB_eq : cB.toNat = ((vH / 2 ^ 224) % 2 ^ 22 + S) / 2 ^ 22 := hs2
    -- R1: undo the top 11 bits
    have hQ22 := slice_Q_22_33' H q32 hH
    have hz10R : AllZero cs10R sR0.basis := fun q hq => hzR0 q (mem_of_cnt (l1 := cs10R) (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq)
    have hR1s := subGidney_spec [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10R none none
      (by rw [hQ22]; exact nodup_of_count_le hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)))
      (by rw [hQ22]; simp) (by rw [hQ22]; simp [hH10_len]) (by rw [hQ22]; simp [hH10_len, hcs10R_len]) sR0 n1 hz10R
    dsimp only at hR1s
    obtain ⟨hR1p, hR1v, -, hR1fr⟩ := hR1s
    set r1 := run (subGidney [c22p] (slice (slice H 224 256 ++ [q32]) 22 33) cs10R none none) n1 sR0 with hr1
    rw [hQ22] at hR1v hR1fr
    have htop0 : regValue (slice H 246 256 ++ [q32]) sR0.basis = vH / 2 ^ 246 + cB.toNat := by
      rw [(regValue_eq_iff _ _ _).mpr (fun q hq => hag q (by
        rcases List.mem_append.mp hq with h | h
        · exact Or.inl (mem_slice_mono (by omega) (by omega) (by omega) h)
        · simp at h; tauto)), htop, Nat.mod_eq_of_lt (by rw [← hcB_eq] at hqHi_lt; exact hqHi_lt)]
    have hh246_lt : vH / 2 ^ 246 < 2 ^ 10 := by
      have hlt : vH < 2 ^ 256 := by have := regValue_lt H s0.basis; rwa [hH] at this
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
    have htop1 : regValue (slice H 246 256 ++ [q32]) r1.basis = vH / 2 ^ 246 := by
      rw [hR1v, htop0, regValue_singleton_eq, hag c22p (by tauto), hse_c, optVal_none]
      simp [hH10_len]; omega
    have hq32_1 : r1.basis q32 = false := by
      rw [regValue_append_eq, regValue_singleton_eq, hH10_len] at htop1
      exact bool_false_of_val htop1 hh246_lt
    have h246_1 : regValue (slice H 246 256) r1.basis = vH / 2 ^ 246 := by
      rw [regValue_append_eq, regValue_singleton_eq, hq32_1, hH10_len] at htop1; simpa using htop1
    -- p23R is clean at r1
    have hz23 : ∀ q ∈ p23R, r1.basis q = false := fun q hq => by
      by_cases hqq : q = q32
      · rw [hqq]; exact hq32_1
      · have hqR : q ∈ pRev := by
          have := R2 q; have := R1 q; have hp := List.count_pos_iff.mpr hq
          have : [q32].count q = 0 := by simp [Ne.symm hqq]
          exact List.count_pos_iff.mp (by omega)
        rw [hR1fr q (by
          simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨disj_of_count (l1 := pRev) (l2 := slice H 246 256) hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hqR, hqq⟩)]
        exact hzR0 q hqR
    -- r2: rebuild sp
    have hnd23 : (H ++ [b1, b2, b3, b4, b5] ++ p23R).Nodup := nodup_of_count_le hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega))
    have hR2 := buildSPosV2_spec H b1 b2 b3 b4 b5 p23R hH (by omega) hnd23 r1 n2 hz23
    rw [h5] at hR2; dsimp only at hR2
    obtain ⟨-, -, -, -, -, hR2p, hR2fr, hR2v⟩ := hR2
    set r2 := run pSpB' n2 r1 with hr2
    have hp24_23 : ∀ q ∈ p24, q ∈ p23R := fun q hq => mem_of_cnt (l1 := p24) (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
    have hp24_nw : ∀ q ∈ p24, q ∉ st'.wires := fun q hq => disj_of_count (l1 := p24) (l2 := st'.wires) hnd23 (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
    -- chains back to sR0 for wires outside pRev / H246.. / q32 / st'.wires
    have h21 : ∀ q, q ∉ st'.wires → q ∉ slice H 246 256 → q ≠ q32 → r2.basis q = sR0.basis q := fun q h1 h2 h3 => by
      rw [hR2fr q h1, hR1fr q (by simp [h2, h3])]
    have hHnw' : ∀ q ∈ H, q ∉ st'.wires := fun q hq => disj_of_count (l1 := H) hnd23 (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
    have hcnw' : c22p ∉ st'.wires := fun h => disj_of_count (l1 := [c22p]) (l2 := st'.wires) hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) (by simp) h
    have hknw' : kF2 ∉ st'.wires := fun h => disj_of_count (l1 := [kF2]) (l2 := st'.wires) hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) (by simp) h
    have hc_r2 : r2.basis c22p = cB := by
      rw [h21 c22p hcnw' (fun h => hcH (hHmem _ _ _ h)) hcq, hag c22p (by tauto), hse_c]
    have hk_r2 : r2.basis kF2 = kB := by
      rw [h21 kF2 hknw' (fun h => hkH (hHmem _ _ _ h)) hkq, hag kF2 (by tauto), hse_k]
    have hHlo_r2 : ∀ q ∈ slice H 224 246, r2.basis q = se.basis q := fun q hq => by
      have hqH := hHmem _ _ q hq
      rw [h21 q (hHnw' q hqH) (fun h => by
          rw [slice_split H 224 234 246 (by omega) (by omega)] at hq
          rcases List.mem_append.mp hq with h' | h'
          · exact disj_of_count (l1 := slice H 224 234) (l2 := slice H 246 256) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h' h
          · exact disj_of_count (l1 := slice H 234 246) (l2 := slice H 246 256) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h' h)
        (fun h => hqH' (h ▸ hqH)),
        hag q (Or.inl (mem_slice_mono (by omega) (by omega) (by omega) hq))]
    have hnewHi_e : regValue (slice H 234 246) se.basis = (Hh + kB.toNat) % 2 ^ 12 := by
      rw [← hnewHi]; exact (regValue_eq_iff _ _ _).mpr (fun q hq =>
        h22_e q (mem_slice_mono (by omega) (by omega) (by omega) hq))
    have hnewLo_e : regValue (slice H 224 234) se.basis = (L + S) % 2 ^ 10 := by
      rw [← hlo_c]; exact (regValue_eq_iff _ _ _).mpr (fun q hq =>
        h22_e q (mem_slice_mono (by omega) (by omega) (by omega) hq))
    -- r3: undo high 12 bits
    have hz11R : AllZero cs11b r2.basis := fun q hq => by
      have hq24 : q ∈ p24 := mem_of_cnt (l1 := cs11b) (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
      rw [hR2fr q (hp24_nw q hq24)]; exact hz23 q (hp24_23 q hq24)
    have hR3s := subGidney_spec [] (slice H 234 246) cs11b (some kF2) (some c22p)
      (nodup_of_count_le hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega))) (by rw [hHi_len]; omega) (by simp) (by rw [hHi_len, hcs11b_len]) r2 n3 hz11R
    dsimp only at hR3s
    obtain ⟨hR3p, hR3v, hR3c, hR3fr⟩ := hR3s
    set r3 := run (subGidney [] (slice H 234 246) cs11b (some kF2) (some c22p)) n3 r2 with hr3
    have hHi_r2 : regValue (slice H 234 246) r2.basis = (Hh + kB.toNat) % 2 ^ 12 := by
      rw [← hnewHi_e]; exact (regValue_eq_iff _ _ _).mpr (fun q hq =>
        hHlo_r2 q (mem_slice_mono (by omega) (by omega) (by omega) hq))
    have hHi_r3 : regValue (slice H 234 246) r3.basis = Hh := by
      rw [hR3v, hHi_len, hHi_r2, regValue_nil_eq, optVal_some, hk_r2]
      cases hkb' : kB <;> simp [hkb'] <;> omega
    have hc_r3 : r3.basis c22p = false := by
      rw [hR3c c22p rfl, hc_r2, hHi_r2, regValue_nil_eq, optVal_some, hk_r2, hcB]
      cases hkb' : kB <;> simp [hkb'] <;> omega
    -- r4: undo low 10 bits
    have hS_r3 : regValue st'.sp r3.basis = S := by
      have hv2 : SPosV2Vals H b1 b2 b3 b4 b5 st' r3.basis := SPosV2Vals.congr (fun q hq => by
        simp only [List.mem_append] at hq
        exact hR3fr q (by
          simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          rcases hq with (hq | hq) | hq
          · exact ⟨fun h => hHnw' q (hHmem _ _ _ h) hq, fun h => hcnw' (h ▸ hq)⟩
          · exact ⟨disj_of_count (l1 := slice H 246 256) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
              fun h => hcH (h ▸ hHmem _ _ _ hq)⟩
          · exact ⟨disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
              fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h])⟩)) hR2v
      rw [SPosV2Vals.sp_val hH hBv' hBwh' hv2]
      have hHtop : regValue H r3.basis / 2 ^ 246 = vH / 2 ^ 246 := by
        rw [← regValue_drop_eq, ← slice_eq_drop H 246 256 (by omega)]
        rw [← h246_1]
        exact (regValue_eq_iff _ _ _).mpr (fun q hq => by
          rw [hR3fr q (by
              simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨disj_of_count (l1 := slice H 246 256) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
                fun h => hcH (h ▸ hHmem _ _ _ hq)⟩),
            hR2fr q (hHnw' q (hHmem _ _ _ hq))])
      have hb_r3 : ∀ q ∈ [b1, b2, b3, b4, b5], r3.basis q = s0.basis q := fun q hq => by
        have hq1 : q ∉ slice H 234 246 := disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq
        have hq2 : q ≠ c22p := fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h])
        have hq3 : q ∉ st'.wires := disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd23 (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
        have hq4 : q ∉ slice H 246 256 := disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq
        have hq5 : q ≠ q32 := fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [q32]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h])
        rw [hR3fr q (by simp [hq1, hq2]), h21 q hq3 hq4 hq5, hag q (by tauto)]
        exact hfrF q (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq, fun h => hq2 h,
            fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h]), hq5⟩)
      rw [hHtop, hb_r3 b1 (by simp), hb_r3 b2 (by simp), hb_r3 b3 (by simp), hb_r3 b4 (by simp), hb_r3 b5 (by simp)]
      exact hS.symm
    -- r4: undo low 10 bits
    have hz9R : AllZero cs9b r3.basis := fun q hq => by
      have hq24 : q ∈ p24 := mem_of_cnt (l1 := cs9b) (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
      have hqH : q ∉ slice H 234 246 := disj_of_count (l1 := cs9b) hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq
      have hqc : q ≠ c22p := fun h => disj_of_count (l1 := cs9b) (l2 := [c22p]) hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq (by simp [h])
      rw [hR3fr q (by simp [hqH, hqc]), hR2fr q (hp24_nw q hq24)]; exact hz23 q (hp24_23 q hq24)
    have hR4s := subGidney_spec st'.sp (slice H 224 234) cs9b none (some kF2)
      (nodup_of_count_le hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega))) (by rw [hLo_len]; omega) (by rw [hLo_len, hBsp'])
      (by rw [hLo_len, hcs9b_len]) r3 n4 hz9R
    dsimp only at hR4s
    obtain ⟨hR4p, hR4v, hR4k, hR4fr⟩ := hR4s
    set r4 := run (subGidney st'.sp (slice H 224 234) cs9b none (some kF2)) n4 r3 with hr4
    have hLo_r3 : regValue (slice H 224 234) r3.basis = (L + S) % 2 ^ 10 := by
      rw [← hnewLo_e]; exact (regValue_eq_iff _ _ _).mpr (fun q hq => by
        rw [hR3fr q (by
          simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨disj_of_count (l1 := slice H 224 234) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
            fun h => hcH (h ▸ hHmem _ _ _ hq)⟩)]
        exact hHlo_r2 q (mem_slice_mono (by omega) (by omega) (by omega) hq))
    have hk_r3 : r3.basis kF2 = kB := by
      rw [hR3fr kF2 (by
        simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hkH (hHmem _ _ _ h), Ne.symm hck⟩), hk_r2]
    have hLlt' : L < 2 ^ 10 := hLlt
    have hSlt' : S < 2 ^ 10 := hS_lt'
    have hLo_r4 : regValue (slice H 224 234) r4.basis = L := by
      rw [hR4v, hLo_len, hLo_r3, hS_r3, optVal_none]; omega
    have hk_r4 : r4.basis kF2 = false := by
      rw [hR4k kF2 rfl, hk_r3, hLo_r3, hS_r3, optVal_none, hkB]
      have hiff : (2 ^ 10 ≤ L + S) ↔ (L + S) % 2 ^ 10 < S + 0 := by omega
      simp only [decide_eq_decide.mpr hiff, Bool.xor_self]
    have h42 : ∀ q, q ∉ slice H 224 234 → q ∉ slice H 234 246 → q ≠ kF2 → q ≠ c22p →
        r4.basis q = r2.basis q := fun q a b c d => by
      rw [hR4fr q (by simp [a, c]), hR3fr q (by simp [b, d])]
    have hb_ne : ∀ q ∈ [b1, b2, b3, b4, b5], q ∉ slice H 224 234 ∧ q ∉ slice H 234 246 ∧ q ≠ kF2 ∧ q ≠ c22p :=
      fun q hq => ⟨disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
        disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq,
        fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [kF2]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h]),
        fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [c22p]) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq (by simp [h])⟩
    have hv4 : SPosV2Vals H b1 b2 b3 b4 b5 st' r4.basis := SPosV2Vals.congr (fun q hq => by
      simp only [List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · exact h42 q (fun h => hHnw' q (hHmem _ _ _ h) hq) (fun h => hHnw' q (hHmem _ _ _ h) hq)
          (fun h => hknw' (h ▸ hq)) (fun h => hcnw' (h ▸ hq))
      · exact h42 q (disj_of_count (l1 := slice H 246 256) (l2 := slice H 224 234) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
          (disj_of_count (l1 := slice H 246 256) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) hq)
          (fun h => hkH (h ▸ hHmem _ _ _ hq)) (fun h => hcH (h ▸ hHmem _ _ _ hq))
      · obtain ⟨a, b, c, d⟩ := hb_ne q hq; exact h42 q a b c d) hR2v
    -- r5: unbuild
    have hnd_st' : (H ++ [b1, b2, b3, b4, b5] ++ st'.wires).Nodup := nodup_of_count_le hnd23 (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega))
    have hR5 := unbuildSPosV2_spec H b1 b2 b3 b4 b5 st' p26 hH hBu' hBv' hBwh' hBsp' hnd_st' r4 n5 hv4
    rw [h6] at hR5; dsimp only at hR5
    obtain ⟨-, hR5p, hR5z, hR5fr⟩ := hR5
    set r5 := run pSpU' n5 r4 with hr5
    have hp27c : ∀ w, p27.count w = [c22p, kF2, q32].count w + pRev.count w := by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)
    have hz27 : AllZero p27 r5.basis := fun q hq => by
      by_cases hw : q ∈ st'.wires
      · exact hR5z q hw
      rw [hR5fr q hw]
      by_cases hqc : q = c22p
      · rw [hqc, hR4fr c22p (by
          simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hcH (hHmem _ _ _ h), hck⟩)]; exact hc_r3
      by_cases hqk : q = kF2
      · rw [hqk]; exact hk_r4
      have hq24 : q ∈ p24 := by
        have a1 := R7 q; have a2 := R6 q; have a3 := R5 q; have a4 := R4 q; have a5 := R3 q
        have hp := List.count_pos_iff.mpr hq
        have hw0 : st'.wires.count q = 0 := List.count_eq_zero.mpr hw
        have hc0 : [c22p].count q = 0 := by simp [Ne.symm hqc]
        have hk0 : [kF2].count q = 0 := by simp [Ne.symm hqk]
        exact List.count_pos_iff.mp (by omega)
      have hqH : q ∉ H := fun h => disj_of_count (l1 := p24) (l2 := H) hndR (by (intro q; have k1 := R1 q; have k2 := R2 q; have k3 := R3 q; have k4 := R4 q; have k5 := R5 q; have k6 := R6 q; have k7 := R7 q; have kw := RW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := RS q; have kp := hpermR.count_eq q; have ka := hperm_all.count_eq q; have k21 := K7 q; have k6' := K6 q; have k5' := K5 q; have kW := KW q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks kp ka k21 k6' k5' kW ⊢; omega)) hq24 h
      rw [h42 q (fun h => hqH (hHmem _ _ _ h)) (fun h => hqH (hHmem _ _ _ h)) hqk hqc, hR2fr q (hp24_nw q hq24)]
      exact hz23 q (hp24_23 q hq24)
    have h246_0 : regValue (slice H 246 256) s0.basis = vH / 2 ^ 246 := by
      rw [regValue_slice_eq]; norm_num; omega
    refine ⟨by rw [hR5p, hR4p, hR3p, hR2p, hR1p], ?_, hz27, ?_, ?_⟩
    · exact List.perm_iff_count.mpr (fun w => by
        have a := hp27c w; have b := hperm_all.count_eq w; have c := hpermR.count_eq w
        simp only [List.count_append] at b; omega)
    · intro q hq
      have hqH := hHmem _ _ q hq
      rw [hR5fr q (hHnw' q hqH)]
      rw [slice_split H 224 234 256 (by omega) (by omega), slice_split H 234 246 256 (by omega) (by omega)] at hq
      rcases List.mem_append.mp hq with h | h
      · exact (regValue_eq_iff _ _ _).mp hLo_r4 q h
      rcases List.mem_append.mp h with h | h
      · rw [hR4fr q (by
          simp only [optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨disj_of_count (l1 := slice H 234 246) (l2 := slice H 224 234) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h,
            fun e => hkH (e ▸ hqH)⟩)]
        exact (regValue_eq_iff _ _ _).mp hHi_r3 q h
      · rw [h42 q (disj_of_count (l1 := slice H 246 256) (l2 := slice H 224 234) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h)
            (disj_of_count (l1 := slice H 246 256) (l2 := slice H 234 246) hnd (by (intro q; have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have k6 := K6 q; have k7 := K7 q; have kw := KW q; have kh := KH q; have kh2 := count_slice_le H 224 256 q; have ks := KS q; simp only [List.count_append, count_cons_eq, List.count_nil, optL_none, optL_some, List.append_nil] at k1 k2 k3 k4 k5 k6 k7 kw kh kh2 ks ⊢; omega)) h)
            (fun e => hkH (e ▸ hqH)) (fun e => hcH (e ▸ hqH)), hR2fr q (hHnw' q hqH)]
        exact (regValue_eq_iff _ _ _).mp (h246_1.trans h246_0.symm) q h
    · intro q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      obtain ⟨hqS, hqc, hqk, hqq⟩ := hq
      by_cases hqR : q ∈ pRev
      · have hq27 : q ∈ p27 := List.count_pos_iff.mp (by
          have := hp27c q; have := List.count_pos_iff.mpr hqR; omega)
        rw [hz27 q hq27, hzR0 q hqR]
      · have hw : q ∉ st'.wires := fun h => by
          have a1 := RW q; have a2 := R2 q; have a3 := R1 q
          have hp := List.count_pos_iff.mpr h
          have hr0 : pRev.count q = 0 := List.count_eq_zero.mpr hqR
          have hq0 : [q32].count q = 0 := by simp [Ne.symm hqq]
          omega
        rw [hR5fr q hw, h42 q (fun h => hqS (mem_slice_mono (by omega) (by omega) (by omega) h))
            (fun h => hqS (mem_slice_mono (by omega) (by omega) (by omega) h)) hqk hqc,
          hR2fr q hw, hR1fr q (by
            simp only [optL_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨fun h => hqS (mem_slice_mono (by omega) (by omega) (by omega) h), hqq⟩)]

theorem addV33_arith (W0 Q W1 W2 W3 W4 W5 W6 : Nat) (u1 u2 u3 u4 u5 ufix : Bool)
    (hW0 : W0 < 2 ^ 66) (hQ : Q ≤ secpC + 1) (hW6 : W6 < 2 ^ 66)
    (h1 : W1 + 2 ^ 66 * u1.toNat = W0 + 2 ^ 32 * Q)
    (h2 : W2 + 2 ^ 43 * u2.toNat = W1 + 2 ^ 10 * Q)
    (h3 : W3 + 2 ^ 6  * Q        = W2 + 2 ^ 39 * u3.toNat)
    (h4 : W4 + 2 ^ 37 * u4.toNat = W3 + 2 ^ 4  * Q)
    (h5 : W5 + 2 ^ 33 * u5.toNat = W4 + Q)
    (h6 : W6 + 2 ^ 66 * ufix.toNat =
      W5 + 2 ^ 33 * (u5.toNat + 2 ^ 4 * u4.toNat + u3.toNat * (2 ^ 10 - 2 ^ 6) +
        (u2 ^^ u3).toNat * 2 ^ 10 + ((!u2) && u3).toNat * (2 ^ 33 - 2 ^ 11))) :
    let u66 := u1 ^^ ((!u2) && u3) ^^ ufix
    W0 + secpC * Q = W6 + 2 ^ 66 * u66.toNat := by
  dsimp only
  have hCQ : secpC * Q < 2 ^ 65 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left secpC hQ) (by decide : secpC * (secpC + 1) < 2 ^ 65)
  have hV :
      (u5.toNat : Int) + 2 ^ 4 * u4.toNat + u3.toNat * (2 ^ 10 - 2 ^ 6) +
        (u2 ^^ u3).toNat * 2 ^ 10 + ((!u2) && u3).toNat * (2 ^ 33 - 2 ^ 11) =
      (u5.toNat : Int) + 2 ^ 4 * u4.toNat - 2 ^ 6 * u3.toNat + 2 ^ 10 * u2.toNat +
        ((!u2) && u3).toNat * 2 ^ 33 := by
    cases u2 <;> cases u3 <;> simp <;> ring
  have hZ : (W0 : Int) + secpC * Q = W6 + 2 ^ 66 * ((u1.toNat : Int) + ufix.toNat - ((!u2) && u3).toNat) := by
    have hsecp : (secpC : Int) = 2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1 := by decide
    have h1' : (W1 : Int) + 2 ^ 66 * u1.toNat = W0 + 2 ^ 32 * Q := by exact_mod_cast h1
    have h2' : (W2 : Int) + 2 ^ 43 * u2.toNat = W1 + 2 ^ 10 * Q := by exact_mod_cast h2
    have h3' : (W3 : Int) + 2 ^ 6  * Q        = W2 + 2 ^ 39 * u3.toNat := by exact_mod_cast h3
    have h4' : (W4 : Int) + 2 ^ 37 * u4.toNat = W3 + 2 ^ 4  * Q := by exact_mod_cast h4
    have h5' : (W5 : Int) + 2 ^ 33 * u5.toNat = W4 + Q := by exact_mod_cast h5
    have h6' : (W6 : Int) + 2 ^ 66 * ufix.toNat =
      W5 + 2 ^ 33 * ((u5.toNat : Int) + 2 ^ 4 * u4.toNat + u3.toNat * (2 ^ 10 - 2 ^ 6) +
        (u2 ^^ u3).toNat * 2 ^ 10 + ((!u2) && u3).toNat * (2 ^ 33 - 2 ^ 11)) := by
      have := congrArg (Nat.cast (R := Int)) h6; push_cast at this; exact this
    rw [hV] at h6'; rw [hsecp]; linarith
  have hbit : (u1.toNat : Int) + ufix.toNat - ((!u2) && u3).toNat = (u1 ^^ ((!u2) && u3) ^^ ufix).toNat := by
    have hCQ_Z : (4294968273 : Int) * Q < 2 ^ 65 := by simpa [show (secpC : Int) = 4294968273 by decide] using (by exact_mod_cast hCQ : (secpC : Int) * Q < 2 ^ 65)
    have hW0_Z : (W0 : Int) < 2 ^ 66 := by exact_mod_cast hW0
    have hW6_Z : (W6 : Int) < 2 ^ 66 := by exact_mod_cast hW6
    clear * - hZ hCQ_Z hW0_Z hW6_Z
    cases u1 <;> cases u2 <;> cases u3 <;> cases ufix <;> simp at hZ ⊢ <;> omega
  rw [hbit] at hZ; exact_mod_cast hZ

theorem slice_add_carry_step (r : List Wire) (lo hi : Nat) (a : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ r.length) (hrnd : r.Nodup) (ha : a < 2 ^ (hi - lo))
    (b0 b1 : BasisState)
    (hfr : ∀ q ∈ r, q ∉ slice r lo hi → b1 q = b0 q)
    (hval : regValue (slice r lo hi) b1 = (regValue (slice r lo hi) b0 + a) % 2 ^ (hi - lo)) :
    regValue r b1 + 2 ^ hi * (decide (2 ^ (hi - lo) ≤ regValue (slice r lo hi) b0 + a)).toNat =
      regValue r b0 + 2 ^ lo * a := by
  have hfull : slice r 0 r.length = r := by rw [slice_eq_drop r 0 r.length (le_refl _), List.drop_zero]
  have hsp1 := regValue_slice_split r 0 hi r.length (Nat.zero_le _) hhi (le_refl _)
  have hsp2 := regValue_slice_split r 0 lo hi (Nat.zero_le _) hlo hhi
  have hlo_eq : regValue (slice r 0 lo) b1 = regValue (slice r 0 lo) b0 :=
    regValue_congr (slice r 0 lo) b1 b0 (fun q hq => hfr q (mem_of_mem_slice hq)
      (not_mem_of_nodup_count_two hrnd (fun w => by
        have h := count_slice_split3 r lo hi r.length hlo hhi rfl w; clear * - h; omega) hq))
  have hhi_eq : regValue (slice r hi r.length) b1 = regValue (slice r hi r.length) b0 :=
    regValue_congr (slice r hi r.length) b1 b0 (fun q hq => hfr q (mem_of_mem_slice hq)
      (not_mem_of_nodup_count_two hrnd (fun w => by
        have h := count_slice_split3 r lo hi r.length hlo hhi rfl w; clear * - h; omega) hq))
  have hmid_lt : regValue (slice r lo hi) b0 < 2 ^ (hi - lo) := by
    simpa [slice_length_of_le r lo hi hhi] using regValue_lt (slice r lo hi) b0
  have hdiv : (decide (2 ^ (hi - lo) ≤ regValue (slice r lo hi) b0 + a)).toNat =
      (regValue (slice r lo hi) b0 + a) / 2 ^ (hi - lo) := decide_le_toNat_eq_div hmid_lt ha
  have hdm := Nat.mod_add_div (regValue (slice r lo hi) b0 + a) (2 ^ (hi - lo))
  have hpow : 2 ^ lo * 2 ^ (hi - lo) = 2 ^ hi := by rw [← Nat.pow_add, Nat.add_sub_cancel' hlo]
  have hr0 := hsp1 b0; rw [hfull, hsp2 b0] at hr0; simp only [Nat.sub_zero] at hr0
  have hr1 := hsp1 b1; rw [hfull, hsp2 b1, hlo_eq, hhi_eq, hval] at hr1; simp only [Nat.sub_zero] at hr1
  rw [hr1, hr0, hdiv]
  have hmul : 2 ^ lo * ((regValue (slice r lo hi) b0 + a) % 2 ^ (hi - lo)) +
      2 ^ hi * ((regValue (slice r lo hi) b0 + a) / 2 ^ (hi - lo)) =
      2 ^ lo * (regValue (slice r lo hi) b0 + a) := by
    rw [← hpow, Nat.mul_assoc, ← Nat.mul_add, hdm]
  have hdist : 2 ^ lo * (regValue (slice r lo hi) b0 + a) = 2 ^ lo * regValue (slice r lo hi) b0 + 2 ^ lo * a :=
    Nat.mul_add _ _ _
  clear * - hmul hdist; omega

theorem slice_sub_borrow_step (r : List Wire) (lo hi : Nat) (a : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ r.length) (hrnd : r.Nodup) (ha : a < 2 ^ (hi - lo))
    (b0 b1 : BasisState)
    (hfr : ∀ q ∈ r, q ∉ slice r lo hi → b1 q = b0 q)
    (hval : regValue (slice r lo hi) b1 = (regValue (slice r lo hi) b0 + 2 ^ (hi - lo) - a) % 2 ^ (hi - lo)) :
    regValue r b1 + 2 ^ lo * a =
      regValue r b0 + 2 ^ hi * (decide (regValue (slice r lo hi) b0 < a)).toNat := by
  have hfull : slice r 0 r.length = r := by rw [slice_eq_drop r 0 r.length (le_refl _), List.drop_zero]
  have hsp1 := regValue_slice_split r 0 hi r.length (Nat.zero_le _) hhi (le_refl _)
  have hsp2 := regValue_slice_split r 0 lo hi (Nat.zero_le _) hlo hhi
  have hlo_eq : regValue (slice r 0 lo) b1 = regValue (slice r 0 lo) b0 :=
    regValue_congr (slice r 0 lo) b1 b0 (fun q hq => hfr q (mem_of_mem_slice hq)
      (not_mem_of_nodup_count_two hrnd (fun w => by
        have h := count_slice_split3 r lo hi r.length hlo hhi rfl w; clear * - h; omega) hq))
  have hhi_eq : regValue (slice r hi r.length) b1 = regValue (slice r hi r.length) b0 :=
    regValue_congr (slice r hi r.length) b1 b0 (fun q hq => hfr q (mem_of_mem_slice hq)
      (not_mem_of_nodup_count_two hrnd (fun w => by
        have h := count_slice_split3 r lo hi r.length hlo hhi rfl w; clear * - h; omega) hq))
  have hmid_lt : regValue (slice r lo hi) b0 < 2 ^ (hi - lo) := by
    simpa [slice_length_of_le r lo hi hhi] using regValue_lt (slice r lo hi) b0
  have hpow : 2 ^ lo * 2 ^ (hi - lo) = 2 ^ hi := by rw [← Nat.pow_add, Nat.add_sub_cancel' hlo]
  have hr0 := hsp1 b0; rw [hfull, hsp2 b0] at hr0; simp only [Nat.sub_zero] at hr0
  have hr1 := hsp1 b1; rw [hfull, hsp2 b1, hlo_eq, hhi_eq, hval] at hr1; simp only [Nat.sub_zero] at hr1
  rw [hr1, hr0]
  by_cases hlt : regValue (slice r lo hi) b0 < a
  · rw [decide_eq_true hlt, Bool.toNat_true, Nat.mul_one,
        Nat.mod_eq_of_lt (by clear * - hlt hmid_lt; omega : regValue (slice r lo hi) b0 + 2 ^ (hi - lo) - a < 2 ^ (hi - lo))]
    have h1 : 2 ^ lo * (regValue (slice r lo hi) b0 + 2 ^ (hi - lo) - a) + 2 ^ lo * a =
        2 ^ lo * regValue (slice r lo hi) b0 + 2 ^ hi := by
      rw [← Nat.mul_add, show regValue (slice r lo hi) b0 + 2 ^ (hi - lo) - a + a =
          regValue (slice r lo hi) b0 + 2 ^ (hi - lo) by clear * - ha; omega, Nat.mul_add, hpow]
    clear * - h1; omega
  · rw [decide_eq_false hlt, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    have hmod : (regValue (slice r lo hi) b0 + 2 ^ (hi - lo) - a) % 2 ^ (hi - lo) = regValue (slice r lo hi) b0 - a := by
      rw [Nat.sub_add_comm (Nat.le_of_not_lt hlt),
          Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - hmid_lt hlt; omega)]
    rw [hmod]
    have h1 : 2 ^ lo * (regValue (slice r lo hi) b0 - a) + 2 ^ lo * a = 2 ^ lo * regValue (slice r lo hi) b0 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by clear * - hlt; omega)]
    clear * - h1; omega

private theorem sub_gidney_undo {a b w : Nat} (hb : b < 2 ^ w) (ha : a < 2 ^ w) :
    ((b + 2 ^ w - a) % 2 ^ w + a) % 2 ^ w = b ∧
    decide (2 ^ w ≤ (b + 2 ^ w - a) % 2 ^ w + a) = decide (b < a) := by
  by_cases h : b < a
  · have hm : (b + 2 ^ w - a) % 2 ^ w = b + 2 ^ w - a := Nat.mod_eq_of_lt (by omega)
    rw [hm, show b + 2 ^ w - a + a = b + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb,
        decide_eq_true h, decide_eq_true (by omega)]; exact ⟨rfl, rfl⟩
  · have hm : (b + 2 ^ w - a) % 2 ^ w = b - a := by
      rw [show b + 2 ^ w - a = (b - a) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show b - a + a = b by omega, Nat.mod_eq_of_lt hb,
        decide_eq_false h, decide_eq_false (by omega)]; exact ⟨rfl, rfl⟩

private theorem state_eq' {s1 s2 : State} (hp : s1.phase = s2.phase) (hb : ∀ w, s1.basis w = s2.basis w) :
    s1 = s2 := by cases s1; cases s2; congr 1; funext w; exact hb w

theorem measureX_peel' (co : Wire) (cs : List Correction) (s : State) (m : List Bool)
    (hco : s.basis co = corrEval cs (writeBit s.basis co false)) :
    run [.measureX co [] cs] m s = ⟨s.phase, writeBit s.basis co false⟩ := by
  simp only [run, measureAndCorrect]
  cases m.headD false
  · apply state_eq'
    · simp [correct]
    · intro w; simp [correct, writeBit]
  · simp only [↓reduceIte, Bool.true_and]
    rw [correct_eq_corrEval cs ⟨s.phase ^^ s.basis co, writeBit s.basis co false⟩]
    apply state_eq'
    · dsimp only; rw [← hco, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · intro w; rfl

theorem f3a_pPre_run (u1 u2 u3 neg u66 : Wire)
    (hnd : [u1, u2, u3, neg, u66].Nodup) (s : State) (m : List Bool)
    (hneg0 : s.basis neg = false) (hu660 : s.basis u66 = false) :
    let s' := run [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2] m s
    s'.phase = s.phase ∧
    s'.basis u2 = (s.basis u2 ^^ s.basis u3) ∧
    s'.basis neg = ((!s.basis u2) && s.basis u3) ∧
    s'.basis u66 = (s.basis u1 ^^ ((!s.basis u2) && s.basis u3)) ∧
    ∀ q, q ∉ [u2, neg, u66] → s'.basis q = s.basis q := by
  have h12 : u1 ≠ u2 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h13 : u1 ≠ u3 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h1n : u1 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h16 : u1 ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h23 : u2 ≠ u3 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h2n : u2 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h26 : u2 ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h3n : u3 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h36 : u3 ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have hn6 : neg ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  refine ⟨by simp [run], ?_, ?_, ?_, ?_⟩
  · simp only [run, writeBit_self, writeBit_of_ne _ _ h2n, writeBit_of_ne _ _ h26,
      writeBit_of_ne _ _ h23.symm, writeBit_of_ne _ _ h3n, writeBit_of_ne _ _ h36]
    cases s.basis u2 <;> cases s.basis u3 <;> rfl
  · simp only [run, writeBit_self, writeBit_of_ne _ _ h2n.symm, writeBit_of_ne _ _ hn6,
      writeBit_of_ne _ _ h26, writeBit_of_ne _ _ h36, writeBit_of_ne _ _ h23.symm, hneg0]
    cases s.basis u2 <;> cases s.basis u3 <;> rfl
  · simp only [run, writeBit_self, writeBit_of_ne _ _ h26.symm, writeBit_of_ne _ _ hn6.symm,
      writeBit_of_ne _ _ hn6, writeBit_of_ne _ _ h2n.symm, writeBit_of_ne _ _ h26, writeBit_of_ne _ _ h36,
      writeBit_of_ne _ _ h23.symm, writeBit_of_ne _ _ h16, hneg0, hu660]
    cases s.basis u1 <;> cases s.basis u2 <;> cases s.basis u3 <;> rfl
  · intro q hq
    have hq2 : q ≠ u2 := fun h => hq (by simp [h])
    have hqn : q ≠ neg := fun h => hq (by simp [h])
    have hq6 : q ≠ u66 := fun h => hq (by simp [h])
    simp only [run, writeBit_of_ne _ _ hq2, writeBit_of_ne _ _ hqn, writeBit_of_ne _ _ hq6]

theorem f3a_pPost_run (u2 u3 neg : Wire)
    (hnd : [u2, u3, neg].Nodup) (s : State) (m : List Bool)
    (hneg : s.basis neg = ((!(s.basis u2 ^^ s.basis u3)) && s.basis u3)) :
    let s' := run [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] m s
    s'.phase = s.phase ∧
    s'.basis u2 = (s.basis u2 ^^ s.basis u3) ∧
    s'.basis neg = false ∧
    ∀ q, q ∉ [u2, neg] → s'.basis q = s.basis q := by
  have h23 : u2 ≠ u3 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h2n : u2 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h3n : u3 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have hrun1 : run [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] m s =
      run [.measureX neg [] [.Z u3, .CZ u2 u3]] m (State.mk s.phase (writeBit s.basis u2 (s.basis u2 ^^ s.basis u3))) := by simp only [run]
  rw [hrun1, measureX_peel' neg [.Z u3, .CZ u2 u3]]
  · refine ⟨rfl, ?_, writeBit_self _ _ _, fun q hq => ?_⟩
    · simp only [writeBit_of_ne _ _ h2n, writeBit_self]
    · have hq2 : q ≠ u2 := fun h => hq (by simp [h])
      have hqn : q ≠ neg := fun h => hq (by simp [h])
      simp only [writeBit_of_ne _ _ hqn, writeBit_of_ne _ _ hq2]
  · simp only [corrEval, writeBit_of_ne _ _ h3n, writeBit_of_ne _ _ h2n, writeBit_of_ne _ _ h23.symm,
      writeBit_of_ne _ _ h2n.symm, writeBit_self, hneg]
    cases s.basis u2 <;> cases s.basis u3 <;> rfl

theorem f3a_pPreR_run (u2 u3 neg : Wire)
    (hnd : [u2, u3, neg].Nodup) (s : State) (m : List Bool)
    (hneg0 : s.basis neg = false) :
    let s' := run [.X u2, .CCX u2 u3 neg, .X u2, .CX u3 u2] m s
    s'.phase = s.phase ∧
    s'.basis u2 = (s.basis u2 ^^ s.basis u3) ∧
    s'.basis neg = ((!s.basis u2) && s.basis u3) ∧
    ∀ q, q ∉ [u2, neg] → s'.basis q = s.basis q := by
  have h23 : u2 ≠ u3 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h2n : u2 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h3n : u3 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  refine ⟨by simp [run], ?_, ?_, ?_⟩
  · simp only [run, writeBit_self, writeBit_of_ne _ _ h2n, writeBit_of_ne _ _ h23.symm, writeBit_of_ne _ _ h3n]
    cases s.basis u2 <;> cases s.basis u3 <;> rfl
  · simp only [run, writeBit_self, writeBit_of_ne _ _ h2n.symm, writeBit_of_ne _ _ h23.symm, hneg0]
    cases s.basis u2 <;> cases s.basis u3 <;> rfl
  · intro q hq
    have hq2 : q ≠ u2 := fun h => hq (by simp [h])
    have hqn : q ≠ neg := fun h => hq (by simp [h])
    simp only [run, writeBit_of_ne _ _ hq2, writeBit_of_ne _ _ hqn]

theorem f3a_pPostR_run (u1 u2 u3 neg u66 : Wire)
    (hnd : [u1, u2, u3, neg, u66].Nodup) (s : State) (m : List Bool)
    (hneg : s.basis neg = ((!(s.basis u2 ^^ s.basis u3)) && s.basis u3))
    (hu66 : s.basis u66 = (s.basis u1 ^^ s.basis neg)) :
    let s' := run [.CX u3 u2, .CX neg u66, .CX u1 u66, .measureX neg [] [.Z u3, .CZ u2 u3]] m s
    s'.phase = s.phase ∧
    s'.basis u2 = (s.basis u2 ^^ s.basis u3) ∧
    s'.basis u66 = false ∧
    s'.basis neg = false ∧
    ∀ q, q ∉ [u2, neg, u66] → s'.basis q = s.basis q := by
  have h12 : u1 ≠ u2 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h13 : u1 ≠ u3 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h1n : u1 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h16 : u1 ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h23 : u2 ≠ u3 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h2n : u2 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h26 : u2 ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h3n : u3 ≠ neg := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have h36 : u3 ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have hn6 : neg ≠ u66 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have hrun1 : run [.CX u3 u2, .CX neg u66, .CX u1 u66, .measureX neg [] [.Z u3, .CZ u2 u3]] m s =
      run [.measureX neg [] [.Z u3, .CZ u2 u3]] m (run [.CX u3 u2, .CX neg u66, .CX u1 u66] [] s) := by simp only [run]
  rw [hrun1]
  set s1 := run [.CX u3 u2, .CX neg u66, .CX u1 u66] [] s
  have hs1_2 : s1.basis u2 = (s.basis u2 ^^ s.basis u3) := by simp only [s1, run, writeBit_self, writeBit_of_ne _ _ h26]
  have hs1_3 : s1.basis u3 = s.basis u3 := by simp only [s1, run, writeBit_of_ne _ _ h23.symm, writeBit_of_ne _ _ h36]
  have hs1_n : s1.basis neg = s.basis neg := by simp only [s1, run, writeBit_of_ne _ _ h2n.symm, writeBit_of_ne _ _ hn6]
  have hs1_6 : s1.basis u66 = false := by
    simp only [s1, run, writeBit_self, writeBit_of_ne _ _ h26.symm, writeBit_of_ne _ _ h12,
      writeBit_of_ne _ _ h16, writeBit_of_ne _ _ h2n.symm, hu66]
    cases s.basis u1 <;> cases s.basis neg <;> rfl
  have hs1_fr : ∀ q, q ∉ [u2, u66] → s1.basis q = s.basis q := fun q hq => by
    have hq2 : q ≠ u2 := fun h => hq (by simp [h])
    have hq6 : q ≠ u66 := fun h => hq (by simp [h])
    simp only [s1, run, writeBit_of_ne _ _ hq2, writeBit_of_ne _ _ hq6]
  rw [measureX_peel' neg [.Z u3, .CZ u2 u3] s1 m (by
    simp only [corrEval, writeBit_of_ne _ _ h3n, writeBit_of_ne _ _ h2n, hs1_3, hs1_2, hs1_n, hneg]
    cases s.basis u2 <;> cases s.basis u3 <;> rfl)]
  refine ⟨by simp only [s1, run], by simp [writeBit_of_ne _ _ h2n, hs1_2], by simp [writeBit_of_ne _ _ hn6.symm, hs1_6],
    writeBit_self _ _ _, fun q hq => ?_⟩
  have hqn : q ≠ neg := fun h => hq (by simp [h])
  have hq26 : q ∉ [u2, u66] := fun hm => hq (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with rfl | rfl <;> simp)
  simp only [writeBit_of_ne _ _ hqn, hs1_fr q hq26]

/-! ## Mod 3: `foldF3a_spec` -/

structure F3aOut where
  u1  : Wire
  u2  : Wire
  u3  : Wire
  u4  : Wire
  u5  : Wire
  bHi : Wire
  u66 : Wire

def F3aOut.keptCore (o : F3aOut) : List Wire := [o.u1, o.u2, o.u3, o.u4, o.u5]
def F3aOut.wires (o : F3aOut) : List Wire := [o.u1, o.u2, o.u3, o.u4, o.u5, o.bHi, o.u66]

def foldF3aFwd (Wlo Q : List Wire) (pool : Pool) : Program × F3aOut × Pool :=
  let (u1, u2, u3, u4, u5, p23) := alloc5 pool
  let (bHi, u66, p24) := alloc2 p23
  let (cs33, p25) := alloc 33 p24
  let cs32 := cs33.take 32
  let (neg, p26) := alloc1 p25
  let pu1 := addGidney Q (slice Wlo 32 66) cs33 none (some u1)
  let pu2 := addGidney Q (slice Wlo 10 43) cs32 none (some u2)
  let pu3 := subGidney Q (slice Wlo 6 39)  cs32 none (some u3)
  let pu4 := addGidney Q (slice Wlo 4 37)  cs32 none (some u4)
  let pu5 := addGidney Q (slice Wlo 0 33)  cs32 none (some u5)
  let pPre := [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2]
  let pAddV := addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66)
  let pPost := [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]]
  let p27 := release cs33 (release1 neg p26)
  (pu1 ++ pu2 ++ pu3 ++ pu4 ++ pu5 ++ pPre ++ pAddV ++ pPost,
   ⟨u1, u2, u3, u4, u5, bHi, u66⟩, p27)

def foldF3aRev (Wlo Q : List Wire) (o : F3aOut) (pool : Pool) : Program × Pool :=
  let (cs33, p10) := alloc 33 pool
  let cs32 := cs33.take 32
  let (neg, p11) := alloc1 p10
  let pPreR := [.X o.u2, .CCX o.u2 o.u3 neg, .X o.u2, .CX o.u3 o.u2]
  let pSubV := subGidneyOpt (v33OptWires o.u2 o.u3 o.u4 o.u5 neg) (slice Wlo 33 66) cs32 none (some o.u66)
  let pPostR := [.CX o.u3 o.u2, .CX neg o.u66, .CX o.u1 o.u66, .measureX neg [] [.Z o.u3, .CZ o.u2 o.u3]]
  let pu5R := subGidney Q (slice Wlo 0 33)  cs32 none (some o.u5)
  let pu4R := subGidney Q (slice Wlo 4 37)  cs32 none (some o.u4)
  let pu3R := addGidney Q (slice Wlo 6 39)  cs32 none (some o.u3)
  let pu2R := subGidney Q (slice Wlo 10 43) cs32 none (some o.u2)
  let pu1R := subGidney Q (slice Wlo 32 66) cs33 none (some o.u1)
  let p12 := release [o.u1, o.u2, o.u3, o.u4, o.u5, o.bHi, o.u66] (release cs33 (release1 neg p11))
  (pPreR ++ pSubV ++ pPostR ++ pu5R ++ pu4R ++ pu3R ++ pu2R ++ pu1R, p12)

def F3aRevReady (Wlo Q : List Wire) (o : F3aOut) (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    s2.basis o.bHi = false →
    (∀ q ∈ slice Wlo 0 66 ++ Q ++ o.keptCore ++ [o.u66], s2.basis q = s1.basis q) →
    let resR := foldF3aRev Wlo Q o pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ slice Wlo 0 66, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ slice Wlo 0 66 ++ o.wires → s3.basis q = s2.basis q

private theorem slice_of_slice66 (Wlo : List Wire) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ 66) :
    slice (slice Wlo 0 66) lo hi = slice Wlo lo hi := by
  simp only [slice, List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take]
  rw [Nat.min_eq_left (by omega)]

private theorem run_append8 (p1 p2 p3 p4 p5 p6 p7 p8 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8,
      run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8) m s =
        run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))))) := by
  obtain ⟨ma, mb, h1⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4 ++ p5) (p6 ++ p7 ++ p8) m s
  obtain ⟨m1, m2, m3, m4, m5, h2⟩ := run_append5 p1 p2 p3 p4 p5 ma s
  obtain ⟨m6, m7, m8, h3⟩ := run_append3 p6 p7 p8 mb (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))
  refine ⟨m1, m2, m3, m4, m5, m6, m7, m8, ?_⟩
  rw [show p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 = (p1 ++ p2 ++ p3 ++ p4 ++ p5) ++ (p6 ++ p7 ++ p8) by simp [List.append_assoc],
      h1, h2, h3]

-- Parameterized by already-verified `addGidneyOpt_spec` and `subGidneyOpt_spec` (in scope inside MainT4.lean!)
attribute [local irreducible] addGidney subGidney addGidneyOpt subGidneyOpt

theorem foldF3a_spec
    (Wlo Q : List Wire) (pool : Pool)
    (hWlo : Wlo.length = 256) (hQ : Q.length = 33) (hpoolLen : 47 ≤ pool.length)
    (hnd : (Wlo ++ Q ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis)
    (hQle : regValue Q s0.basis ≤ secpC + 1) :
    let res := foldF3aFwd Wlo Q pool
    let o := res.2.1
    let p27 := res.2.2
    let s1 := run res.1 mF s0
    40 ≤ p27.length ∧
    List.Perm (o.wires ++ p27) pool ∧
    s1.phase = s0.phase ∧
    AllZero p27 s1.basis ∧
    (∀ q, q ∉ slice Wlo 0 66 ++ o.wires → s1.basis q = s0.basis q) ∧
    s1.basis o.bHi = false ∧
    regValue Wlo s0.basis % 2 ^ 66 + secpC * regValue Q s0.basis =
      regValue (slice Wlo 0 66) s1.basis + 2 ^ 66 * (s1.basis o.u66).toNat ∧
    F3aRevReady Wlo Q o pool p27 s0 s1 := by
  unfold foldF3aFwd
  dsimp (config := { etaStruct := .none }) only
  set W66 := slice Wlo 0 66
  have hW66_len : W66.length = 66 := slice_length_of_le Wlo 0 66 (by omega)
  have hW66_nd : W66.Nodup := nodup_of_count_le hnd (fun w => by
    have hc := count_slice_le Wlo 0 66 w; simp only [W66, List.count_append]; clear * - hc; omega)
  have hQ_lt33 : regValue Q s0.basis < 2 ^ 33 := by simpa [hQ] using regValue_lt Q s0.basis
  have hQ_lt34 : regValue Q s0.basis < 2 ^ 34 := Nat.lt_trans hQ_lt33 (by decide)
  -- Peel allocations
  have ha1 := alloc5_perm pool (by omega)
  rcases hl1 : alloc5 pool with ⟨u1, u2, u3, u4, u5, p23⟩
  rw [hl1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear hl1
  have ha2 := alloc2_perm p23 (by have := ha1.1; omega)
  rcases hl2 : alloc2 p23 with ⟨bHi, u66, p24⟩
  rw [hl2] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear hl2
  have ha3 := alloc_perm 33 p24 (by have := ha2.1; have := ha1.1; omega)
  rcases hl3 : alloc 33 p24 with ⟨cs33, p25⟩
  rw [hl3] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear hl3
  set cs32 := cs33.take 32
  have hcs32_len : cs32.length = 32 := by simp [cs32, ha3.1]
  have ha4 := alloc1_perm p25 (by have := ha3.2.1; have := ha2.1; have := ha1.1; omega)
  rcases hl4 : alloc1 p25 with ⟨neg, p26⟩
  rw [hl4] at ha4; dsimp (config := { etaStruct := .none }) only at ha4 ⊢; clear hl4
  set o : F3aOut := ⟨u1, u2, u3, u4, u5, bHi, u66⟩
  set p27 := release cs33 (release1 neg p26)
  have hp27_perm : List.Perm p27 p24 :=
    ((release_perm cs33 _).2.trans (((release1_perm neg p26).2.trans ha4.2).append_left cs33)).trans ha3.2.2
  have hp27_len : 40 ≤ p27.length := by rw [hp27_perm.length_eq]; have := ha2.1; have := ha1.1; omega
  have hperm_all : List.Perm (o.wires ++ p27) pool := by
    have h0 : List.Perm ([u1, u2, u3, u4, u5] ++ (bHi :: u66 :: p27)) pool :=
      (((hp27_perm.cons u66).cons bHi).trans ha2.2.2).append_left [u1, u2, u3, u4, u5] |>.trans ha1.2
    simpa only [o, F3aOut.wires, List.cons_append, List.nil_append] using h0
  have hperm_cs : List.Perm (o.wires ++ cs33 ++ [neg] ++ p26) pool := by
    have h0 : List.Perm (cs33 ++ (neg :: p26)) p24 := (ha4.2.append_left cs33).trans ha3.2.2
    have h1 : List.Perm (bHi :: u66 :: (cs33 ++ (neg :: p26))) p23 := ((h0.cons u66).cons bHi).trans ha2.2.2
    have h2 : List.Perm ([u1, u2, u3, u4, u5] ++ (bHi :: u66 :: (cs33 ++ (neg :: p26)))) pool :=
      (h1.append_left _).trans ha1.2
    simpa only [o, F3aOut.wires, List.append_assoc, List.cons_append, List.nil_append] using h2
  have hnd_all : (Wlo ++ Q ++ o.wires ++ cs33 ++ [neg] ++ p26).Nodup := by
    simpa only [List.append_assoc] using (hperm_cs.append_left (Wlo ++ Q)).nodup_iff.mpr hnd
  have hnd_p27 : (Wlo ++ Q ++ o.wires ++ p27).Nodup := by
    simpa only [List.append_assoc] using (hperm_all.append_left (Wlo ++ Q)).nodup_iff.mpr hnd
  -- Slice lengths
  have hS1 : (slice Wlo 32 66).length = 34 := slice_length_of_le Wlo 32 66 (by omega)
  have hS2 : (slice Wlo 10 43).length = 33 := slice_length_of_le Wlo 10 43 (by omega)
  have hS3 : (slice Wlo 6 39).length = 33 := slice_length_of_le Wlo 6 39 (by omega)
  have hS4 : (slice Wlo 4 37).length = 33 := slice_length_of_le Wlo 4 37 (by omega)
  have hS5 : (slice Wlo 0 33).length = 33 := slice_length_of_le Wlo 0 33 (by omega)
  have hS6 : (slice Wlo 33 66).length = 33 := slice_length_of_le Wlo 33 66 (by omega)
  -- Initial all-zero facts
  have h0_o : AllZero o.wires s0.basis := fun w hw => hpool w (hperm_all.subset (List.mem_append_left _ hw))
  have h0_cs33 : AllZero cs33 s0.basis := fun w hw => hpool w (hperm_cs.subset (by simp [hw]))
  have h0_neg : s0.basis neg = false := hpool neg (hperm_cs.subset (by simp))
  -- Split 8-stage forward run
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hrunF⟩ := run_append8
    (addGidney Q (slice Wlo 32 66) cs33 none (some u1))
    (addGidney Q (slice Wlo 10 43) cs32 none (some u2))
    (subGidney Q (slice Wlo 6 39) cs32 none (some u3))
    (addGidney Q (slice Wlo 4 37) cs32 none (some u4))
    (addGidney Q (slice Wlo 0 33) cs32 none (some u5))
    [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2]
    (addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66))
    [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] mF s0
  rw [hrunF]
  -- Helper: wires disjoint from any slice of Wlo + subset of o.wires
  have hdisj_W : ∀ a b, ∀ q ∈ cs33 ++ [neg] ++ Q, q ∉ slice Wlo a b := fun a b q hq =>
    not_mem_of_nodup_count_two hnd_all (fun w => by
      have hc := count_slice_le Wlo a b w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq
  -- Step 1: pu1
  have h1 := addGidney_spec Q (slice Wlo 32 66) cs33 none (some u1)
    (nodup_of_count_le hnd_all (fun w => by
      have hc := count_slice_le Wlo 32 66 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc; omega))
    (by omega) (by omega) (by rw [hS1, ha3.1]) s0 m1 h0_cs33
  set s1 := run (addGidney Q (slice Wlo 32 66) cs33 none (some u1)) m1 s0; clear_value s1
  have hfr1 : ∀ q, q ∉ slice Wlo 32 66 ++ [u1] → s1.basis q = s0.basis q := fun q hq => h1.2.2.2 q (by simpa [optL_some] using hq)
  have hQ1 : regValue Q s1.basis = regValue Q s0.basis := regValue_congr Q s1.basis s0.basis (fun q hq => hfr1 q (not_mem_of_nodup_count_two hnd_all (fun w => by
    have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  have hcs32_1 : AllZero cs32 s1.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr1 w (not_mem_of_nodup_count_two hnd_all (fun x => by
      have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), h0_cs33 w hwm]
  have hEq1 : regValue W66 s1.basis + 2 ^ 66 * (s1.basis u1).toNat = regValue W66 s0.basis + 2 ^ 32 * regValue Q s0.basis := by
    have hu1 : s1.basis u1 = decide (2 ^ 34 ≤ regValue (slice Wlo 32 66) s0.basis + regValue Q s0.basis) := by
      have hc := h1.2.2.1 u1 rfl
      rw [hS1, optVal_none, Nat.add_zero, h0_o u1 (by simp [o, F3aOut.wires]), Bool.false_xor] at hc; exact hc
    rw [hu1, ← slice_of_slice66 Wlo 32 66 (by decide) (by decide)]
    exact slice_add_carry_step W66 32 66 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt34 s0.basis s1.basis
      (fun q hq hqn => hfr1 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66 Wlo 32 66 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by
            have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u1])))
      (by rw [slice_of_slice66 Wlo 32 66 (by decide) (by decide), h1.2.1, hS1, optVal_none, Nat.add_zero])
  -- Step 2: pu2
  have h2 := addGidney_spec Q (slice Wlo 10 43) cs32 none (some u2)
    (nodup_of_count_le hnd_all (fun w => by
      have hc1 := count_slice_le Wlo 10 43 w; have hc2 := count_take_le cs33 32 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s1 m2 hcs32_1
  set s2 := run (addGidney Q (slice Wlo 10 43) cs32 none (some u2)) m2 s1; clear_value s2
  have hfr2 : ∀ q, q ∉ slice Wlo 10 43 ++ [u2] → s2.basis q = s1.basis q := fun q hq => h2.2.2.2 q (by simpa [optL_some] using hq)
  have hQ2 : regValue Q s2.basis = regValue Q s0.basis := (regValue_congr Q s2.basis s1.basis (fun q hq => hfr2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
    have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ1
  have hcs32_2 : AllZero cs32 s2.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr2 w (not_mem_of_nodup_count_two hnd_all (fun x => by
      have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_1 w hw]
  have hu2_0 : s1.basis u2 = false := by
    rw [hfr1 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by
      have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2]))]
    exact h0_o u2 (by simp [o, F3aOut.wires])
  have hEq2 : regValue W66 s2.basis + 2 ^ 43 * (s2.basis u2).toNat = regValue W66 s1.basis + 2 ^ 10 * regValue Q s0.basis := by
    have hu2 : s2.basis u2 = decide (2 ^ 33 ≤ regValue (slice Wlo 10 43) s1.basis + regValue Q s0.basis) := by
      have hc := h2.2.2.1 u2 rfl
      rw [hS2, hQ1, optVal_none, Nat.add_zero, hu2_0, Bool.false_xor] at hc; exact hc
    rw [hu2, ← slice_of_slice66 Wlo 10 43 (by decide) (by decide)]
    exact slice_add_carry_step W66 10 43 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s1.basis s2.basis
      (fun q hq hqn => hfr2 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66 Wlo 10 43 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by
            have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u2])))
      (by rw [slice_of_slice66 Wlo 10 43 (by decide) (by decide), h2.2.1, hS2, hQ1, optVal_none, Nat.add_zero])
  -- Step 3: pu3
  have h3 := subGidney_spec Q (slice Wlo 6 39) cs32 none (some u3)
    (nodup_of_count_le hnd_all (fun w => by
      have hc1 := count_slice_le Wlo 6 39 w; have hc2 := count_take_le cs33 32 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s2 m3 hcs32_2
  set s3 := run (subGidney Q (slice Wlo 6 39) cs32 none (some u3)) m3 s2; clear_value s3
  have hfr3 : ∀ q, q ∉ slice Wlo 6 39 ++ [u3] → s3.basis q = s2.basis q := fun q hq => h3.2.2.2 q (by simpa [optL_some] using hq)
  have hQ3 : regValue Q s3.basis = regValue Q s0.basis := (regValue_congr Q s3.basis s2.basis (fun q hq => hfr3 q (not_mem_of_nodup_count_two hnd_all (fun w => by
    have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ2
  have hcs32_3 : AllZero cs32 s3.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr3 w (not_mem_of_nodup_count_two hnd_all (fun x => by
      have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_2 w hw]
  have hu3_0 : s2.basis u3 = false := by
    rw [hfr2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        hfr1 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3]))]
    exact h0_o u3 (by simp [o, F3aOut.wires])
  have hEq3 : regValue W66 s3.basis + 2 ^ 6 * regValue Q s0.basis = regValue W66 s2.basis + 2 ^ 39 * (s3.basis u3).toNat := by
    have hu3 : s3.basis u3 = decide (regValue (slice Wlo 6 39) s2.basis < regValue Q s0.basis) := by
      have hc := h3.2.2.1 u3 rfl
      rw [hQ2, optVal_none, Nat.add_zero, hu3_0, Bool.false_xor] at hc; exact hc
    rw [hu3, ← slice_of_slice66 Wlo 6 39 (by decide) (by decide)]
    exact slice_sub_borrow_step W66 6 39 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s2.basis s3.basis
      (fun q hq hqn => hfr3 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66 Wlo 6 39 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by
            have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u3])))
      (by rw [slice_of_slice66 Wlo 6 39 (by decide) (by decide), h3.2.1, hS3, hQ2, optVal_none, Nat.add_zero])
  -- Step 4: pu4
  have h4 := addGidney_spec Q (slice Wlo 4 37) cs32 none (some u4)
    (nodup_of_count_le hnd_all (fun w => by
      have hc1 := count_slice_le Wlo 4 37 w; have hc2 := count_take_le cs33 32 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s3 m4 hcs32_3
  set s4 := run (addGidney Q (slice Wlo 4 37) cs32 none (some u4)) m4 s3; clear_value s4
  have hfr4 : ∀ q, q ∉ slice Wlo 4 37 ++ [u4] → s4.basis q = s3.basis q := fun q hq => h4.2.2.2 q (by simpa [optL_some] using hq)
  have hQ4 : regValue Q s4.basis = regValue Q s0.basis := (regValue_congr Q s4.basis s3.basis (fun q hq => hfr4 q (not_mem_of_nodup_count_two hnd_all (fun w => by
    have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ3
  have hcs32_4 : AllZero cs32 s4.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr4 w (not_mem_of_nodup_count_two hnd_all (fun x => by
      have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_3 w hw]
  have hu4_0 : s3.basis u4 = false := by
    rw [hfr3 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
        hfr2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
        hfr1 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4]))]
    exact h0_o u4 (by simp [o, F3aOut.wires])
  have hEq4 : regValue W66 s4.basis + 2 ^ 37 * (s4.basis u4).toNat = regValue W66 s3.basis + 2 ^ 4 * regValue Q s0.basis := by
    have hu4 : s4.basis u4 = decide (2 ^ 33 ≤ regValue (slice Wlo 4 37) s3.basis + regValue Q s0.basis) := by
      have hc := h4.2.2.1 u4 rfl
      rw [hS4, hQ3, optVal_none, Nat.add_zero, hu4_0, Bool.false_xor] at hc; exact hc
    rw [hu4, ← slice_of_slice66 Wlo 4 37 (by decide) (by decide)]
    exact slice_add_carry_step W66 4 37 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s3.basis s4.basis
      (fun q hq hqn => hfr4 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66 Wlo 4 37 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by
            have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u4])))
      (by rw [slice_of_slice66 Wlo 4 37 (by decide) (by decide), h4.2.1, hS4, hQ3, optVal_none, Nat.add_zero])
  -- Step 5: pu5
  have h5 := addGidney_spec Q (slice Wlo 0 33) cs32 none (some u5)
    (nodup_of_count_le hnd_all (fun w => by
      have hc1 := count_slice_le Wlo 0 33 w; have hc2 := count_take_le cs33 32 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s4 m5 hcs32_4
  set s5 := run (addGidney Q (slice Wlo 0 33) cs32 none (some u5)) m5 s4; clear_value s5
  have hfr5 : ∀ q, q ∉ slice Wlo 0 33 ++ [u5] → s5.basis q = s4.basis q := fun q hq => h5.2.2.2 q (by simpa [optL_some] using hq)
  have hcs32_5 : AllZero cs32 s5.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr5 w (not_mem_of_nodup_count_two hnd_all (fun x => by
      have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_4 w hw]
  have hu5_0 : s4.basis u5 = false := by
    rw [hfr4 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
        hfr3 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
        hfr2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
        hfr1 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5]))]
    exact h0_o u5 (by simp [o, F3aOut.wires])
  have hEq5 : regValue W66 s5.basis + 2 ^ 33 * (s5.basis u5).toNat = regValue W66 s4.basis + regValue Q s0.basis := by
    have hu5 : s5.basis u5 = decide (2 ^ 33 ≤ regValue (slice Wlo 0 33) s4.basis + regValue Q s0.basis) := by
      have hc := h5.2.2.1 u5 rfl
      rw [hS5, hQ4, optVal_none, Nat.add_zero, hu5_0, Bool.false_xor] at hc; exact hc
    rw [hu5, ← slice_of_slice66 Wlo 0 33 (by decide) (by decide)]
    simpa only [Nat.pow_zero, Nat.one_mul] using
      slice_add_carry_step W66 0 33 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s4.basis s5.basis
        (fun q hq hqn => hfr5 q (fun hm => by
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hqeq
          · exact hqn (by rw [slice_of_slice66 Wlo 0 33 (by decide) (by decide)]; exact hm)
          · exact not_mem_of_nodup_count_two hnd_all (fun w => by
              have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u5])))
        (by rw [slice_of_slice66 Wlo 0 33 (by decide) (by decide), h5.2.1, hS5, hQ4, optVal_none, Nat.add_zero])
  -- Combined frame for Steps 1..5 outside `W66 ++ [u1..u5]`
  have hfr15 : ∀ q, q ∉ W66 ++ [u1, u2, u3, u4, u5] → s5.basis q = s0.basis q := fun q hq => by
    have hqsub : ∀ a b, a ≤ b → b ≤ 66 → q ∉ slice Wlo a b := fun a b hab hle hm => hq (List.mem_append_left _ (by
      have h1 : slice Wlo a b = slice W66 a b := (slice_of_slice66 Wlo a b hab hle).symm
      rw [h1] at hm; exact mem_of_mem_slice hm))
    rw [hfr5 q (by simp [hqsub 0 33 (by decide) (by decide), show q ≠ u5 from fun h => hq (by subst h; simp)]),
        hfr4 q (by simp [hqsub 4 37 (by decide) (by decide), show q ≠ u4 from fun h => hq (by subst h; simp)]),
        hfr3 q (by simp [hqsub 6 39 (by decide) (by decide), show q ≠ u3 from fun h => hq (by subst h; simp)]),
        hfr2 q (by simp [hqsub 10 43 (by decide) (by decide), show q ≠ u2 from fun h => hq (by subst h; simp)]),
        hfr1 q (by simp [hqsub 32 66 (by decide) (by decide), show q ≠ u1 from fun h => hq (by subst h; simp)])]
  -- Track u1..u5 values at s5
  have hu1_s5 : s5.basis u1 = s1.basis u1 := by
    rw [hfr5 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
        hfr4 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
        hfr3 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
        hfr2 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1]))]
  have hu2_s5 : s5.basis u2 = s2.basis u2 := by
    rw [hfr5 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
        hfr4 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
        hfr3 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2]))]
  have hu3_s5 : s5.basis u3 = s3.basis u3 := by
    rw [hfr5 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        hfr4 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3]))]
  have hu4_s5 : s5.basis u4 = s4.basis u4 :=
    hfr5 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4]))
  have hneg_s5 : s5.basis neg = false := by
    rw [hfr15 neg (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : neg ∈ [neg])), h0_neg]
  have hu66_s5 : s5.basis u66 = false := by
    rw [hfr15 u66 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])), h0_o u66 (by simp [o, F3aOut.wires])]
  -- Step 6: pPre
  have h6 := f3a_pPre_run u1 u2 u3 neg u66
    (nodup_of_count_le hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    s5 m6 hneg_s5 hu66_s5
  set s6 := run [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2] m6 s5; clear_value s6
  have hcs32_6 : AllZero cs32 s6.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [h6.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun x => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hwm), hcs32_5 w hw]
  -- Step 7: pAddV (`addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66)`)
  have h7 := addGidneyOpt_spec (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66)
    (nodup_of_count_le hnd_all (fun w => by
      have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33 32 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (fun a ha => not_mem_of_nodup_count_two hnd_all (fun w => by
      have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33 32 w
      simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega)
      (v33OptWires_mem u2 u3 u4 u5 neg a ha))
    (by omega) (by rw [v33OptWires_len, hS6]) (by omega) s6 m7 hcs32_6
  set s7 := run (addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66)) m7 s6; clear_value s7
  have hfr7 : ∀ q, q ∉ slice Wlo 33 66 ++ [u66] → s7.basis q = s6.basis q := fun q hq => h7.2.2.2 q (by simpa [optL_some] using hq)
  -- Step 8: pPost
  have hu2_s7 : s7.basis u2 = (s5.basis u2 ^^ s5.basis u3) := by
    rw [hfr7 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])), h6.2.1]
  have hu3_s7 : s7.basis u3 = s5.basis u3 := by
    rw [hfr7 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        h6.2.2.2.2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3]))]
  have hneg_s7 : s7.basis neg = ((!s5.basis u2) && s5.basis u3) := by
    rw [hfr7 neg (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : neg ∈ [neg])), h6.2.2.1]
  have h8 := f3a_pPost_run u2 u3 neg
    (nodup_of_count_le hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    s7 m8 (by rw [hneg_s7, hu2_s7, hu3_s7]; cases s5.basis u2 <;> cases s5.basis u3 <;> rfl)
  set s8 := run [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] m8 s7; clear_value s8
  -- Forward arithmetic equation via `addV33_arith`!
  have hV_s6 : regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis =
      (s5.basis u5).toNat + 2 ^ 4 * (s5.basis u4).toNat + (s5.basis u3).toNat * (2 ^ 10 - 2 ^ 6) +
      (s5.basis u2 ^^ s5.basis u3).toNat * 2 ^ 10 + ((!s5.basis u2) && s5.basis u3).toNat * (2 ^ 33 - 2 ^ 11) := by
    rw [regValueOpt_v33, h6.2.1, h6.2.2.1,
        h6.2.2.2.2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
        h6.2.2.2.2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
        h6.2.2.2.2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3]))]
  have hW66_s6 : regValue W66 s6.basis = regValue W66 s5.basis :=
    regValue_congr W66 s6.basis s5.basis (fun q hq => h6.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  have hW66_s8 : regValue W66 s8.basis = regValue W66 s7.basis :=
    regValue_congr W66 s8.basis s7.basis (fun q hq => h8.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  set ufix := decide (2 ^ 33 ≤ regValue (slice Wlo 33 66) s6.basis + regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis)
  have hEq6 : regValue W66 s8.basis + 2 ^ 66 * ufix.toNat =
      regValue W66 s5.basis + 2 ^ 33 *
        ((s5.basis u5).toNat + 2 ^ 4 * (s5.basis u4).toNat + (s5.basis u3).toNat * (2 ^ 10 - 2 ^ 6) +
         (s5.basis u2 ^^ s5.basis u3).toNat * 2 ^ 10 + ((!s5.basis u2) && s5.basis u3).toNat * (2 ^ 33 - 2 ^ 11)) := by
    rw [hW66_s8, ← hW66_s6, ← hV_s6]
    have hVlt : regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis < 2 ^ 33 := by
      simpa [v33OptWires_len] using regValueOpt_lt (v33OptWires u2 u3 u4 u5 neg) s6.basis
    have hs := slice_add_carry_step W66 33 66 (regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis)
      (by decide) (by omega) hW66_nd hVlt s6.basis s7.basis
      (fun q hq hqn => hfr7 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66 Wlo 33 66 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by
            have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u66])))
      (by rw [slice_of_slice66 Wlo 33 66 (by decide) (by decide), h7.2.1, hS6, optVal_none, Nat.add_zero])
    rw [slice_of_slice66 Wlo 33 66 (by decide) (by decide)] at hs
    exact hs
  have hu66_s8 : s8.basis u66 = (s5.basis u1 ^^ ((!s5.basis u2) && s5.basis u3) ^^ ufix) := by
    rw [h8.2.2.2 u66 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u66 ∈ [u66])),
        h7.2.2.1 u66 rfl, h6.2.2.2.1, hS6, optVal_none, Nat.add_zero]
  have hMain : regValue Wlo s0.basis % 2 ^ 66 + secpC * regValue Q s0.basis =
      regValue W66 s8.basis + 2 ^ 66 * (s8.basis u66).toNat := by
    have hW0_eq : regValue Wlo s0.basis % 2 ^ 66 = regValue W66 s0.basis := by rw [regValue_slice_eq]; simp
    rw [hW0_eq, hu66_s8]
    rw [← hu1_s5] at hEq1; rw [← hu2_s5] at hEq2; rw [← hu3_s5] at hEq3; rw [← hu4_s5] at hEq4
    exact addV33_arith (regValue W66 s0.basis) (regValue Q s0.basis)
      (regValue W66 s1.basis) (regValue W66 s2.basis) (regValue W66 s3.basis)
      (regValue W66 s4.basis) (regValue W66 s5.basis) (regValue W66 s8.basis)
      (s5.basis u1) (s5.basis u2) (s5.basis u3) (s5.basis u4) (s5.basis u5) ufix
      (by simpa [hW66_len] using regValue_lt W66 s0.basis) hQle
      (by simpa [hW66_len] using regValue_lt W66 s8.basis) hEq1 hEq2 hEq3 hEq4 hEq5 hEq6
  -- Frame outside `W66 ++ o.wires`
  have hfr_all : ∀ q, q ∉ W66 ++ o.wires → s8.basis q = s0.basis q := fun q hq => by
    by_cases hqn : q = neg
    · subst hqn; rw [h8.2.2.1, h0_neg]
    · have hq2 : q ≠ u2 := fun h => hq (by subst h; simp [o, F3aOut.wires])
      have hq66 : q ≠ u66 := fun h => hq (by subst h; simp [o, F3aOut.wires])
      have hq33 : q ∉ slice Wlo 33 66 := fun hm => hq (List.mem_append_left _ (by
        rw [← slice_of_slice66 Wlo 33 66 (by decide) (by decide)] at hm; exact mem_of_mem_slice hm))
      rw [h8.2.2.2 q (by simp [hq2, hqn]), hfr7 q (by simp [hq33, hq66]), h6.2.2.2.2 q (by simp [hq2, hqn, hq66]),
          hfr15 q (fun hm => hq (by simp only [o, F3aOut.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with hm | rfl | rfl | rfl | rfl | rfl <;> simp [*]))]
  have hp27_0 : AllZero p27 s8.basis := fun w hw => by
    rw [hfr_all w (not_mem_of_nodup_count_two hnd_p27 (fun q => by
      have hc := count_slice_le Wlo 0 66 q; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw)]
    exact hpool w (hperm_all.subset (List.mem_append_right _ hw))
  have hbHi_s8 : s8.basis bHi = false := by
    have hnb : bHi ∉ slice Wlo 33 66 ++ [u66] := not_mem_of_nodup_count_two hnd_all (fun w => by
      have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])
    rw [h8.2.2.2 bHi (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])),
        hfr7 bHi hnb,
        h6.2.2.2.2 bHi (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])),
        hfr15 bHi (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
        h0_o bHi (by simp [o, F3aOut.wires])]
  refine ⟨hp27_len, hperm_all, by rw [h8.1, h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1],
    hp27_0, hfr_all, hbHi_s8, hMain, ?_⟩
  -- Reverse: F3aRevReady
  intro pRev sR0 mR hpermR hzR0 hbHiR0 hagr
  unfold foldF3aRev
  dsimp (config := { etaStruct := .none }) only
  have hpRev_len : 40 ≤ pRev.length := by rw [hpermR.length_eq]; exact hp27_len
  have hra1 := alloc_perm 33 pRev (by omega)
  rcases hr1 : alloc 33 pRev with ⟨cs33R, p10R⟩
  rw [hr1] at hra1; dsimp (config := { etaStruct := .none }) only at hra1 ⊢; clear hr1
  set cs32R := cs33R.take 32
  have hcs32R_len : cs32R.length = 32 := by simp [cs32R, hra1.1]
  have hra2 := alloc1_perm p10R (by have := hra1.2.1; omega)
  rcases hr2 : alloc1 p10R with ⟨negR, p11R⟩
  rw [hr2] at hra2; dsimp (config := { etaStruct := .none }) only at hra2 ⊢; clear hr2
  set p12R := release [u1, u2, u3, u4, u5, bHi, u66] (release cs33R (release1 negR p11R))
  have hp12R_perm : List.Perm p12R pool := by
    have h0 : List.Perm (release cs33R (release1 negR p11R)) pRev :=
      ((release_perm cs33R _).2.trans (((release1_perm negR p11R).2.trans hra2.2).append_left cs33R)).trans hra1.2.2
    exact ((release_perm o.wires _).2.trans (h0.append_left o.wires)).trans ((hpermR.append_left o.wires).trans hperm_all)
  have hnd_rAll : (Wlo ++ Q ++ o.wires ++ cs33R ++ [negR] ++ p11R).Nodup := by
    have h0 : List.Perm (cs33R ++ [negR] ++ p11R) p27 := by
      have ha : List.Perm (cs33R ++ (negR :: p11R)) pRev := (hra2.2.append_left cs33R).trans hra1.2.2
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha.trans hpermR
    simpa only [List.append_assoc] using (h0.append_left (Wlo ++ Q ++ o.wires)).nodup_iff.mpr hnd_p27
  -- Split 8-stage reverse run
  obtain ⟨mR1, mR2, mR3, mR4, mR5, mR6, mR7, mR8, hrunR⟩ := run_append8
    [.X u2, .CCX u2 u3 negR, .X u2, .CX u3 u2]
    (subGidneyOpt (v33OptWires u2 u3 u4 u5 negR) (slice Wlo 33 66) cs32R none (some u66))
    [.CX u3 u2, .CX negR u66, .CX u1 u66, .measureX negR [] [.Z u3, .CZ u2 u3]]
    (subGidney Q (slice Wlo 0 33) cs32R none (some u5))
    (subGidney Q (slice Wlo 4 37) cs32R none (some u4))
    (addGidney Q (slice Wlo 6 39) cs32R none (some u3))
    (subGidney Q (slice Wlo 10 43) cs32R none (some u2))
    (subGidney Q (slice Wlo 32 66) cs33R none (some u1)) mR sR0
  rw [hrunR]
  -- Initial basis agreements at sR0
  have hnegR_0 : sR0.basis negR = false := hzR0 negR (hra1.2.2.subset (List.mem_append_right _ (hra2.2.subset (by simp))))
  have hcs33R_0 : AllZero cs33R sR0.basis := fun w hw => hzR0 w (hra1.2.2.subset (List.mem_append_left _ hw))
  have hcs32R_0 : AllZero cs32R sR0.basis := fun w hw => hcs33R_0 w (List.mem_of_mem_take hw)
  -- Track u1..u5 at s8 (= s5!)
  have hu_s8 : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), s8.basis x = s5.basis x := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    · rw [h, h8.2.2.2 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])),
          hfr7 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          h6.2.2.2.2 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1]))]
    · rw [h, h8.2.1, hu2_s7, hu3_s7, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [h, h8.2.2.2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])), hu3_s7]
    · rw [h, h8.2.2.2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
          hfr7 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
          h6.2.2.2.2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4]))]
    · rw [h, h8.2.2.2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
          hfr7 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
          h6.2.2.2.2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5]))]
  have hu_R0 : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), sR0.basis x = s5.basis x := fun x hx =>
    (hagr x (by simp only [o, F3aOut.keptCore, List.mem_append]; left; right; exact hx)).trans (hu_s8 x hx)
  have hQ_R0 : regValue Q sR0.basis = regValue Q s0.basis := by
    rw [regValue_congr Q sR0.basis s8.basis (fun q hq => hagr q (by simp [hq])),
        regValue_congr Q s8.basis s0.basis (fun q hq => hfr_all q (not_mem_of_nodup_count_two hnd_all (fun w => by
          have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))]
  -- R1: pPreR
  have hR1 := f3a_pPreR_run u2 u3 negR
    (nodup_of_count_le hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    sR0 mR1 hnegR_0
  set sR1 := run [.X u2, .CCX u2 u3 negR, .X u2, .CX u3 u2] mR1 sR0; clear_value sR1
  have hcs32R_1 : AllZero cs32R sR1.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hR1.2.2.2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hwm), hcs33R_0 w hwm]
  -- R2: pSubV
  have hR2 := subGidneyOpt_spec (v33OptWires u2 u3 u4 u5 negR) (slice Wlo 33 66) cs32R none (some u66)
    (nodup_of_count_le hnd_rAll (fun w => by
      have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33R 32 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (fun a ha => not_mem_of_nodup_count_two hnd_rAll (fun w => by
      have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33R 32 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega)
      (v33OptWires_mem u2 u3 u4 u5 negR a ha))
    (by omega) (by rw [v33OptWires_len, hS6]) (by omega) sR1 mR2 hcs32R_1
  set sR2 := run (subGidneyOpt (v33OptWires u2 u3 u4 u5 negR) (slice Wlo 33 66) cs32R none (some u66)) mR2 sR1; clear_value sR2
  have hfrR2 : ∀ q, q ∉ slice Wlo 33 66 ++ [u66] → sR2.basis q = sR1.basis q := fun q hq => hR2.2.2.2 q (by simpa [optL_some] using hq)
  have hVR1_eq : regValueOpt (v33OptWires u2 u3 u4 u5 negR) sR1.basis = regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis := by
    rw [regValueOpt_v33, hV_s6, hR1.2.1, hR1.2.2.1,
        hR1.2.2.2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
        hR1.2.2.2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
        hR1.2.2.2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])),
        hu_R0 u5 (by simp), hu_R0 u4 (by simp), hu_R0 u3 (by simp), hu_R0 u2 (by simp)]
  have hW33_R1 : regValue (slice Wlo 33 66) sR1.basis =
      (regValue (slice Wlo 33 66) s6.basis + regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis) % 2 ^ 33 := by
    have hagr33 : regValue (slice Wlo 33 66) sR1.basis = regValue (slice Wlo 33 66) s7.basis :=
      regValue_congr (slice Wlo 33 66) sR1.basis s7.basis (fun q hq => by
        have hq66 : q ∈ W66 := by rw [← slice_of_slice66 Wlo 33 66 (by decide) (by decide)] at hq; exact mem_of_mem_slice hq
        rw [hR1.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66),
            hagr q (by simp only [List.mem_append]; left; left; left; exact hq66),
            h8.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66)])
    rw [hagr33, h7.2.1, hS6, optVal_none, Nat.add_zero]
  have hundoV := add_sub_undo_mod' (M := 2 ^ 33)
    (by rw [← hS6]; exact regValue_lt (slice Wlo 33 66) s6.basis)
    (by rw [← v33OptWires_len u2 u3 u4 u5 neg]; exact regValueOpt_lt (v33OptWires u2 u3 u4 u5 neg) s6.basis)
  have hW33_R2 : regValue (slice Wlo 33 66) sR2.basis = regValue (slice Wlo 33 66) s5.basis := by
    rw [hR2.2.1, hS6, hW33_R1, hVR1_eq, optVal_none, Nat.add_zero, hundoV.1]
    exact regValue_congr (slice Wlo 33 66) s6.basis s5.basis (fun q hq =>
      h6.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  have hu66_R2 : sR2.basis u66 = (sR2.basis u1 ^^ sR2.basis negR) := by
    have hu66R1 : sR1.basis u66 = (s5.basis u1 ^^ ((!s5.basis u2) && s5.basis u3) ^^ ufix) := by
      rw [hR1.2.2.2 u66 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u66 ∈ [u66])),
          hagr u66 (by simp only [o, List.mem_append, List.mem_singleton, or_true]), hu66_s8]
    have hu1R2 : sR2.basis u1 = s5.basis u1 := by
      rw [hfrR2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hR1.2.2.2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])), hu_R0 u1 (by simp)]
    have hnegR2 : sR2.basis negR = ((!s5.basis u2) && s5.basis u3) := by
      rw [hfrR2 negR (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : negR ∈ [negR])),
          hR1.2.2.1, hu_R0 u2 (by simp), hu_R0 u3 (by simp)]
    rw [hR2.2.2.1 u66 rfl, hu66R1, hW33_R1, hVR1_eq, optVal_none, Nat.add_zero, hundoV.2]
    dsimp only [ufix]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hu1R2, hnegR2]
  -- R3: pPostR
  have hu2_R2 : sR2.basis u2 = (s5.basis u2 ^^ s5.basis u3) := by
    rw [hfrR2 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
        hR1.2.1, hu_R0 u2 (by simp), hu_R0 u3 (by simp)]
  have hu3_R2 : sR2.basis u3 = s5.basis u3 := by
    rw [hfrR2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        hR1.2.2.2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])), hu_R0 u3 (by simp)]
  have hnegR_R2 : sR2.basis negR = ((!s5.basis u2) && s5.basis u3) := by
    rw [hfrR2 negR (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : negR ∈ [negR])),
        hR1.2.2.1, hu_R0 u2 (by simp), hu_R0 u3 (by simp)]
  have hR3 := f3a_pPostR_run u1 u2 u3 negR u66
    (nodup_of_count_le hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    sR2 mR3 (by rw [hnegR_R2, hu2_R2, hu3_R2]; cases s5.basis u2 <;> cases s5.basis u3 <;> rfl) hu66_R2
  set sR3 := run [.CX u3 u2, .CX negR u66, .CX u1 u66, .measureX negR [] [.Z u3, .CZ u2 u3]] mR3 sR2; clear_value sR3
  -- Key invariant at sR3: W66 matches s5, u1..u5 match s5, u66 = false, negR = false, cs33R = 0!
  have hW66_R3 : ∀ q ∈ W66, sR3.basis q = s5.basis q := fun q hq => by
    rw [hR3.2.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq)]
    have hsp : W66 = slice Wlo 0 33 ++ slice Wlo 33 66 := slice_append_split Wlo 0 33 66 (by decide) (by decide)
    rw [hsp, List.mem_append] at hq
    rcases hq with hq | hq
    · have hq66 : q ∈ W66 := by rw [hsp]; exact List.mem_append_left _ hq
      have hq_not33 : q ∉ slice Wlo 33 66 ++ [u66] := not_mem_of_nodup_count_two hnd_all (fun w => by
        have hc := count_slice_le Wlo 0 66 w
        have hsp' : (slice Wlo 0 66).count w = (slice Wlo 0 33).count w + (slice Wlo 33 66).count w := by
          rw [← List.count_append, ← hsp]
        simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc hsp'; omega) hq
      rw [hfrR2 q hq_not33,
          hR1.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66),
          hagr q (by simp only [List.mem_append]; left; left; left; exact hq66),
          h8.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66),
          hfr7 q hq_not33,
          h6.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66)]
    · exact (regValue_eq_iff (slice Wlo 33 66) sR2.basis s5.basis).mp hW33_R2 q hq
  have hQ_R3 : regValue Q sR3.basis = regValue Q s0.basis := by
    rw [regValue_congr Q sR3.basis sR0.basis (fun q hq => by
      rw [hR3.2.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq),
          hfrR2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq),
          hR1.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq)]), hQ_R0]
  have hcs33R_3 : AllZero cs33R sR3.basis := fun w hw => by
    rw [hR3.2.2.2.2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hw),
        hfrR2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 33 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw),
        hR1.2.2.2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hw), hcs33R_0 w hw]
  have hcs32R_3 : AllZero cs32R sR3.basis := fun w hw => hcs33R_3 w (List.mem_of_mem_take hw)
  have hu_R3 : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), sR3.basis x = s5.basis x := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    · rw [h, hR3.2.2.2.2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])),
          hfrR2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hR1.2.2.2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])), hu_R0 u1 (by simp)]
    · rw [h, hR3.2.1, hu2_R2, hu3_R2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [h, hR3.2.2.2.2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])), hu3_R2]
    · rw [h, hR3.2.2.2.2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
          hfrR2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
          hR1.2.2.2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])), hu_R0 u4 (by simp)]
    · rw [h, hR3.2.2.2.2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
          hfrR2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
          hR1.2.2.2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])), hu_R0 u5 (by simp)]
  -- R4: pu5R (`subGidney Q (slice Wlo 0 33) cs32R none (some u5)`) -> restores W66 to s4, u5 = false!
  have hR4 := subGidney_spec Q (slice Wlo 0 33) cs32R none (some u5)
    (nodup_of_count_le hnd_rAll (fun w => by
      have hc1 := count_slice_le Wlo 0 33 w; have hc2 := count_take_le cs33R 32 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR3 mR4 hcs32R_3
  set sR4 := run (subGidney Q (slice Wlo 0 33) cs32R none (some u5)) mR4 sR3; clear_value sR4
  have hfrR4 : ∀ q, q ∉ slice Wlo 0 33 ++ [u5] → sR4.basis q = sR3.basis q := fun q hq => hR4.2.2.2 q (by simpa [optL_some] using hq)
  have hW66_R4 : ∀ q ∈ W66, sR4.basis q = s4.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 0 33
    · have hundo := add_sub_undo_mod' (by simpa [hS5] using regValue_lt (slice Wlo 0 33) s4.basis) hQ_lt33
      have hv : regValue (slice Wlo 0 33) sR4.basis = regValue (slice Wlo 0 33) s4.basis := by
        rw [hR4.2.1, hS5, hQ_R3, regValue_congr (slice Wlo 0 33) sR3.basis s5.basis (fun x hx => hW66_R3 x (by rw [← slice_of_slice66 Wlo 0 33 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h5.2.1, hS5, hQ4, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 0 33) sR4.basis s4.basis).mp hv q hqsl
    · have hqnu5 : q ≠ u5 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u5])
      rw [hfrR4 q (by simp [hqsl, hqnu5]), hW66_R3 q hq, hfr5 q (by simp [hqsl, hqnu5])]
  have hu5_R4 : sR4.basis u5 = false := by
    have hundo := add_sub_undo_mod (by simpa [hS5] using regValue_lt (slice Wlo 0 33) s4.basis) hQ_lt33
    have hc := hR4.2.2.1 u5 rfl
    have hc5 := h5.2.2.1 u5 rfl
    rw [hS5, hQ4, optVal_none, Nat.add_zero, hu5_0, Bool.false_xor] at hc5
    rw [hu_R3 u5 (by simp), hc5, hQ_R3, regValue_congr (slice Wlo 0 33) sR3.basis s5.basis (fun x hx => hW66_R3 x (by rw [← slice_of_slice66 Wlo 0 33 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h5.2.1, hS5, hQ4, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2, Bool.xor_self] at hc
    exact hc
  -- R5: pu4R -> restores W66 to s3, u4 = false!
  have hQ_R4 : regValue Q sR4.basis = regValue Q s0.basis := (regValue_congr Q sR4.basis sR3.basis (fun q hq => hfrR4 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R3
  have hcs33R_4 : AllZero cs33R sR4.basis := fun w hw => by rw [hfrR4 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_3 w hw]
  have hR5 := subGidney_spec Q (slice Wlo 4 37) cs32R none (some u4)
    (nodup_of_count_le hnd_rAll (fun w => by
      have hc1 := count_slice_le Wlo 4 37 w; have hc2 := count_take_le cs33R 32 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR4 mR5 (fun w hw => hcs33R_4 w (List.mem_of_mem_take hw))
  set sR5 := run (subGidney Q (slice Wlo 4 37) cs32R none (some u4)) mR5 sR4; clear_value sR5
  have hfrR5 : ∀ q, q ∉ slice Wlo 4 37 ++ [u4] → sR5.basis q = sR4.basis q := fun q hq => hR5.2.2.2 q (by simpa [optL_some] using hq)
  have hW66_R5 : ∀ q ∈ W66, sR5.basis q = s3.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 4 37
    · have hundo := add_sub_undo_mod' (by simpa [hS4] using regValue_lt (slice Wlo 4 37) s3.basis) hQ_lt33
      have hv : regValue (slice Wlo 4 37) sR5.basis = regValue (slice Wlo 4 37) s3.basis := by
        rw [hR5.2.1, hS4, hQ_R4, regValue_congr (slice Wlo 4 37) sR4.basis s4.basis (fun x hx => hW66_R4 x (by rw [← slice_of_slice66 Wlo 4 37 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h4.2.1, hS4, hQ3, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 4 37) sR5.basis s3.basis).mp hv q hqsl
    · have hqnu4 : q ≠ u4 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u4])
      rw [hfrR5 q (by simp [hqsl, hqnu4]), hW66_R4 q hq, hfr4 q (by simp [hqsl, hqnu4])]
  have hu4_R5 : sR5.basis u4 = false := by
    have hundo := add_sub_undo_mod (by simpa [hS4] using regValue_lt (slice Wlo 4 37) s3.basis) hQ_lt33
    have hc := hR5.2.2.1 u4 rfl; have hc4 := h4.2.2.1 u4 rfl
    rw [hS4, hQ3, optVal_none, Nat.add_zero, hu4_0, Bool.false_xor] at hc4
    have hu4R4 : sR4.basis u4 = s4.basis u4 := by
      rw [hfrR4 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
          hu_R3 u4 (by simp), hu4_s5]
    rw [hu4R4, hc4, hQ_R4, regValue_congr (slice Wlo 4 37) sR4.basis s4.basis (fun x hx => hW66_R4 x (by rw [← slice_of_slice66 Wlo 4 37 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h4.2.1, hS4, hQ3, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2, Bool.xor_self] at hc
    exact hc
  -- R6: pu3R (`addGidney Q (slice Wlo 6 39) cs32R none (some u3)`) -> restores W66 to s2, u3 = false!
  have hQ_R5 : regValue Q sR5.basis = regValue Q s0.basis := (regValue_congr Q sR5.basis sR4.basis (fun q hq => hfrR5 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R4
  have hcs33R_5 : AllZero cs33R sR5.basis := fun w hw => by rw [hfrR5 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_4 w hw]
  have hR6 := addGidney_spec Q (slice Wlo 6 39) cs32R none (some u3)
    (nodup_of_count_le hnd_rAll (fun w => by
      have hc1 := count_slice_le Wlo 6 39 w; have hc2 := count_take_le cs33R 32 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR5 mR6 (fun w hw => hcs33R_5 w (List.mem_of_mem_take hw))
  set sR6 := run (addGidney Q (slice Wlo 6 39) cs32R none (some u3)) mR6 sR5; clear_value sR6
  have hfrR6 : ∀ q, q ∉ slice Wlo 6 39 ++ [u3] → sR6.basis q = sR5.basis q := fun q hq => hR6.2.2.2 q (by simpa [optL_some] using hq)
  have hW66_R6 : ∀ q ∈ W66, sR6.basis q = s2.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 6 39
    · have hundo := sub_gidney_undo (by simpa [hS3] using regValue_lt (slice Wlo 6 39) s2.basis) hQ_lt33
      have hv : regValue (slice Wlo 6 39) sR6.basis = regValue (slice Wlo 6 39) s2.basis := by
        rw [hR6.2.1, hS3, hQ_R5, regValue_congr (slice Wlo 6 39) sR5.basis s3.basis (fun x hx => hW66_R5 x (by rw [← slice_of_slice66 Wlo 6 39 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h3.2.1, hS3, hQ2, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 6 39) sR6.basis s2.basis).mp hv q hqsl
    · have hqnu3 : q ≠ u3 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u3])
      rw [hfrR6 q (by simp [hqsl, hqnu3]), hW66_R5 q hq, hfr3 q (by simp [hqsl, hqnu3])]
  have hu3_R6 : sR6.basis u3 = false := by
    have hundo := sub_gidney_undo (by simpa [hS3] using regValue_lt (slice Wlo 6 39) s2.basis) hQ_lt33
    have hc := hR6.2.2.1 u3 rfl; have hc3 := h3.2.2.1 u3 rfl
    rw [hQ2, optVal_none, Nat.add_zero, hu3_0, Bool.false_xor] at hc3
    have hu3R5 : sR5.basis u3 = s3.basis u3 := by
      rw [hfrR5 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
          hfrR4 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
          hu_R3 u3 (by simp), hu3_s5]
    rw [hu3R5, hc3, hS3, hQ_R5, regValue_congr (slice Wlo 6 39) sR5.basis s3.basis (fun x hx => hW66_R5 x (by rw [← slice_of_slice66 Wlo 6 39 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h3.2.1, hS3, hQ2, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2, Bool.xor_self] at hc
    exact hc
  -- R7: pu2R -> restores W66 to s1, u2 = false!
  have hQ_R6 : regValue Q sR6.basis = regValue Q s0.basis := (regValue_congr Q sR6.basis sR5.basis (fun q hq => hfrR6 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R5
  have hcs33R_6 : AllZero cs33R sR6.basis := fun w hw => by rw [hfrR6 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_5 w hw]
  have hR7 := subGidney_spec Q (slice Wlo 10 43) cs32R none (some u2)
    (nodup_of_count_le hnd_rAll (fun w => by
      have hc1 := count_slice_le Wlo 10 43 w; have hc2 := count_take_le cs33R 32 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR6 mR7 (fun w hw => hcs33R_6 w (List.mem_of_mem_take hw))
  set sR7 := run (subGidney Q (slice Wlo 10 43) cs32R none (some u2)) mR7 sR6; clear_value sR7
  have hfrR7 : ∀ q, q ∉ slice Wlo 10 43 ++ [u2] → sR7.basis q = sR6.basis q := fun q hq => hR7.2.2.2 q (by simpa [optL_some] using hq)
  have hW66_R7 : ∀ q ∈ W66, sR7.basis q = s1.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 10 43
    · have hundo := add_sub_undo_mod' (by simpa [hS2] using regValue_lt (slice Wlo 10 43) s1.basis) hQ_lt33
      have hv : regValue (slice Wlo 10 43) sR7.basis = regValue (slice Wlo 10 43) s1.basis := by
        rw [hR7.2.1, hS2, hQ_R6, regValue_congr (slice Wlo 10 43) sR6.basis s2.basis (fun x hx => hW66_R6 x (by rw [← slice_of_slice66 Wlo 10 43 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h2.2.1, hS2, hQ1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 10 43) sR7.basis s1.basis).mp hv q hqsl
    · have hqnu2 : q ≠ u2 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u2])
      rw [hfrR7 q (by simp [hqsl, hqnu2]), hW66_R6 q hq, hfr2 q (by simp [hqsl, hqnu2])]
  have hu2_R7 : sR7.basis u2 = false := by
    have hundo := add_sub_undo_mod (by simpa [hS2] using regValue_lt (slice Wlo 10 43) s1.basis) hQ_lt33
    have hc := hR7.2.2.1 u2 rfl; have hc2 := h2.2.2.1 u2 rfl
    rw [hS2, hQ1, optVal_none, Nat.add_zero, hu2_0, Bool.false_xor] at hc2
    have hu2R6 : sR6.basis u2 = s2.basis u2 := by
      rw [hfrR6 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
          hfrR5 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
          hfrR4 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
          hu_R3 u2 (by simp), hu2_s5]
    rw [hu2R6, hc2, hQ_R6, regValue_congr (slice Wlo 10 43) sR6.basis s2.basis (fun x hx => hW66_R6 x (by rw [← slice_of_slice66 Wlo 10 43 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h2.2.1, hS2, hQ1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2, Bool.xor_self] at hc
    exact hc
  -- R8: pu1R -> restores W66 to s0, u1 = false!
  have hQ_R7 : regValue Q sR7.basis = regValue Q s0.basis := (regValue_congr Q sR7.basis sR6.basis (fun q hq => hfrR7 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R6
  have hcs33R_7 : AllZero cs33R sR7.basis := fun w hw => by rw [hfrR7 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_6 w hw]
  have hR8 := subGidney_spec Q (slice Wlo 32 66) cs33R none (some u1)
    (nodup_of_count_le hnd_rAll (fun w => by
      have hc := count_slice_le Wlo 32 66 w
      simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, optL_some, List.count_nil]; clear * - hc; omega))
    (by omega) (by omega) (by rw [hS1, hra1.1]) sR7 mR8 hcs33R_7
  set sR8 := run (subGidney Q (slice Wlo 32 66) cs33R none (some u1)) mR8 sR7; clear_value sR8
  have hfrR8 : ∀ q, q ∉ slice Wlo 32 66 ++ [u1] → sR8.basis q = sR7.basis q := fun q hq => hR8.2.2.2 q (by simpa [optL_some] using hq)
  have hW66_R8 : ∀ q ∈ W66, sR8.basis q = s0.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 32 66
    · have hundo := add_sub_undo_mod' (by simpa [hS1] using regValue_lt (slice Wlo 32 66) s0.basis) hQ_lt34
      have hv : regValue (slice Wlo 32 66) sR8.basis = regValue (slice Wlo 32 66) s0.basis := by
        rw [hR8.2.1, hS1, hQ_R7, regValue_congr (slice Wlo 32 66) sR7.basis s1.basis (fun x hx => hW66_R7 x (by rw [← slice_of_slice66 Wlo 32 66 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h1.2.1, hS1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 32 66) sR8.basis s0.basis).mp hv q hqsl
    · have hqnu1 : q ≠ u1 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u1])
      rw [hfrR8 q (by simp [hqsl, hqnu1]), hW66_R7 q hq, hfr1 q (by simp [hqsl, hqnu1])]
  have hu1_R8 : sR8.basis u1 = false := by
    have hundo := add_sub_undo_mod (by simpa [hS1] using regValue_lt (slice Wlo 32 66) s0.basis) hQ_lt34
    have hc := hR8.2.2.1 u1 rfl; have hc1 := h1.2.2.1 u1 rfl
    rw [hS1, optVal_none, Nat.add_zero, h0_o u1 (by simp [o, F3aOut.wires]), Bool.false_xor] at hc1
    have hu1R7 : sR7.basis u1 = s1.basis u1 := by
      rw [hfrR7 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hfrR6 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hfrR5 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hfrR4 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hu_R3 u1 (by simp), hu1_s5]
    rw [hu1R7, hc1, hQ_R7, regValue_congr (slice Wlo 32 66) sR7.basis s1.basis (fun x hx => hW66_R7 x (by rw [← slice_of_slice66 Wlo 32 66 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h1.2.1, hS1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2, Bool.xor_self] at hc
    exact hc
  -- Combined reverse frame outside `W66 ++ o.wires`
  have hfrR_all : ∀ q, q ∉ W66 ++ o.wires → sR8.basis q = sR0.basis q := fun q hq => by
    have hqsub : ∀ a b, a ≤ b → b ≤ 66 → q ∉ slice Wlo a b := fun a b hab hle hm => hq (List.mem_append_left _ (by
      have h1 : slice Wlo a b = slice W66 a b := (slice_of_slice66 Wlo a b hab hle).symm
      rw [h1] at hm; exact mem_of_mem_slice hm))
    have hq1 : q ≠ u1 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq2 : q ≠ u2 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq3 : q ≠ u3 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq4 : q ≠ u4 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq5 : q ≠ u5 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq66 : q ≠ u66 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    rw [hfrR8 q (by simp [hqsub 32 66 (by decide) (by decide), hq1]),
        hfrR7 q (by simp [hqsub 10 43 (by decide) (by decide), hq2]),
        hfrR6 q (by simp [hqsub 6 39 (by decide) (by decide), hq3]),
        hfrR5 q (by simp [hqsub 4 37 (by decide) (by decide), hq4]),
        hfrR4 q (by simp [hqsub 0 33 (by decide) (by decide), hq5])]
    by_cases hqn : q = negR
    · subst hqn; rw [hR3.2.2.2.1, hnegR_0]
    · rw [hR3.2.2.2.2 q (by simp [hq2, hqn, hq66]), hfrR2 q (by simp [hqsub 33 66 (by decide) (by decide), hq66]),
          hR1.2.2.2 q (by simp [hq2, hqn])]
  -- AllZero on p12R = release o.wires (release cs33R (release1 negR p11R))
  have hp12R_0 : AllZero p12R sR8.basis := fun w hw => by
    have hwm := (release_perm o.wires _).2.subset hw
    rcases List.mem_append.mp hwm with hwo | hwp
    · simp only [o, F3aOut.wires, List.mem_cons, List.not_mem_nil, or_false] at hwo
      rcases hwo with h | h | h | h | h | h | h
      · rw [h]; exact hu1_R8
      · rw [h, hfrR8 u2 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])), hu2_R7]
      · rw [h, hfrR8 u3 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
            hfrR7 u3 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])), hu3_R6]
      · rw [h, hfrR8 u4 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
            hfrR7 u4 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
            hfrR6 u4 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])), hu4_R5]
      · rw [h, hfrR8 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
            hfrR7 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
            hfrR6 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
            hfrR5 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])), hu5_R4]
      · rw [h, hfrR8 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR7 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR6 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR5 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR4 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hR3.2.2.2.2 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])),
            hfrR2 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 33 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hR1.2.2.2 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])), hbHiR0]
      · rw [h, hfrR8 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR7 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR6 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR5 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR4 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])), hR3.2.2.1]
    · have hwRev : w ∈ pRev :=
        (((release_perm cs33R _).2.trans (((release1_perm negR p11R).2.trans hra2.2).append_left cs33R)).trans hra1.2.2).subset hwp
      rw [hfrR_all w (not_mem_of_nodup_count_two ((hpermR.append_left _).nodup_iff.mpr hnd_p27) (fun x => by
        have hc := count_slice_le Wlo 0 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwRev), hzR0 w hwRev]
  exact ⟨by rw [hR8.1, hR7.1, hR6.1, hR5.1, hR4.1, hR3.1, hR2.1, hR1.1],
    hp12R_perm, hp12R_0, hW66_R8, hfrR_all⟩
end ECDSAAdd.Entrant.W4_Toom4_Sem7b
end

section
-- Section: W4_Toom4_Sem7b_Fold2

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_Sem7b_Fold2`: Toom-4 Fold Sub-Stages F3b & F3c (Forward + Reverse)

Zero `sorry`, zero `axiom`, zero `native_decide`, zero gate-list `decide`, strict `-s 6144 -DwarningAsError=true`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem7b

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

attribute [local irreducible] ECDSAAdd.run

/-! ## Section 3F: Fold Sub-Stage F3b (`foldF3bFwd` / `foldF3bRev` / `foldF3b_spec`) -/

structure F3bOut where
  kPropBanks : List PropBank
  propPos    : Nat
  curPropC   : Wire

def F3bOut.wires (o : F3bOut) : List Wire :=
  propBankKept o.kPropBanks

def foldF3bFwd (Wlo : List Wire) (bHi u66 : Wire) (propBanks : Nat) (pool : Pool) :
    Program × F3bOut × Pool :=
  let (pProp1, kPropBanks, propPos, curPropC, p34) := propKbcLoop propBanks Wlo 66 u66 bHi pool
  let (pProp2, p35) :=
    if propPos < 256 then
      let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
      (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
    else ([], p34)
  (pProp1 ++ pProp2, ⟨kPropBanks, propPos, curPropC⟩, p35)

def foldF3bRev (Wlo : List Wire) (bHi : Wire) (o : F3bOut) (pool : Pool) : Program × Pool :=
  let (pDec, p8a) :=
    if o.propPos < 256 then dec1Kbank (slice Wlo o.propPos 256) o.curPropC (some bHi) pool
    else ([], pool)
  let (pBkR, p8b) := propKbcRevLoop Wlo o.kPropBanks.reverse p8a
  (pDec ++ pBkR, p8b)

def F3bRevReady (Wlo : List Wire) (bHi u66 : Wire)
    (o : F3bOut) (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ slice Wlo 66 256 ++ [bHi, u66] ++ o.wires, s2.basis q = s1.basis q) →
    let resR := foldF3bRev Wlo bHi o pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    s3.basis bHi = false ∧
    (∀ q ∈ slice Wlo 66 256, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ slice Wlo 66 256 ++ [bHi] ++ o.wires → s3.basis q = s2.basis q

private theorem dec1_cap_190 {n p : Nat} (hn : n ≤ 190) (hp : 35 ≤ p) :
    n - 1 ≤ p ∨ n ≤ p * (p + 1) / 2 - 1 := by
  right
  have h1 : 35 * 36 ≤ p * (p + 1) := Nat.mul_le_mul hp (by omega)
  have h2 : 35 * 36 / 2 ≤ p * (p + 1) / 2 := Nat.div_le_div_right h1
  clear * - hn h2; omega

theorem foldF3b_spec [Sem56Iface] (Wlo : List Wire) (bHi u66 : Wire)
    (propBanks : Nat) (pool : Pool)
    (hWlo : Wlo.length = 256) (hpb : propBanks ≤ 4) (hpoolLen : 40 ≤ pool.length)
    (hnd : (Wlo ++ [bHi, u66] ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis)
    (hbHi0 : s0.basis bHi = false) :
    let res := foldF3bFwd Wlo bHi u66 propBanks pool
    let o := res.2.1
    let p35 := res.2.2
    let s1 := run res.1 mF s0
    36 ≤ p35.length ∧
    List.Perm (o.wires ++ p35) pool ∧
    s1.phase = s0.phase ∧
    AllZero p35 s1.basis ∧
    (∀ q, q ∉ slice Wlo 66 256 ++ [bHi] ++ o.wires → s1.basis q = s0.basis q) ∧
    regValue (slice Wlo 66 256) s1.basis = (regValue (slice Wlo 66 256) s0.basis + (s0.basis u66).toNat) % 2 ^ 190 ∧
    s1.basis bHi = decide (2 ^ 190 ≤ regValue (slice Wlo 66 256) s0.basis + (s0.basis u66).toNat) ∧
    F3bRevReady Wlo bHi u66 o pool p35 s0 s1 := by
  unfold foldF3bFwd
  dsimp (config := { etaStruct := .none }) only
  have hnd_prop : (Wlo ++ [u66, bHi] ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hP_meta := propKbcLoop_spec propBanks Wlo 66 u66 bHi pool hWlo (by decide)
    (by clear * - hpb hpoolLen; omega) hnd_prop s0 [] hpool
  rcases hP : propKbcLoop propBanks Wlo 66 u66 bHi pool with ⟨pProp1, kPropBanks, propPos, curPropC, p34⟩
  rw [hP] at hP_meta; dsimp (config := { etaStruct := .none }) only at hP_meta ⊢
  have hpos_ge : 66 ≤ propPos := hP_meta.1
  have hpos_le : propPos ≤ 256 := hP_meta.2.1
  have hp34_len : 36 ≤ p34.length := by have h := hP_meta.2.2.1; clear * - h hpb hpoolLen; omega
  have hperm_p34 : List.Perm (propBankKept kPropBanks ++ p34) pool := hP_meta.2.2.2.1
  have hcur_mem : curPropC ∈ u66 :: propBankKept kPropBanks := hP_meta.2.2.2.2.1
  have hnd_p34 : (Wlo ++ [bHi, u66] ++ propBankKept kPropBanks ++ p34).Nodup := by
    have hp : List.Perm (Wlo ++ [bHi, u66] ++ propBankKept kPropBanks ++ p34)
        (Wlo ++ [bHi, u66] ++ pool) := by
      simpa only [List.append_assoc] using hperm_p34.append_left (Wlo ++ [bHi, u66])
    exact hp.nodup_iff.mpr hnd
  have hnd_dec_of : propPos < 256 → (curPropC :: (slice Wlo propPos 256 ++ p34 ++ optL (some bHi))).Nodup := fun _ =>
    nodup_of_count_le hnd_p34 (fun w => by
      have h1 := count_slice_le Wlo propPos 256 w
      have h2 : ([curPropC] : List Wire).count w ≤ (u66 :: propBankKept kPropBanks).count w :=
        count_le_of_nodup_subset (List.nodup_singleton curPropC) (fun _ hx => by simp at hx; subst hx; exact hcur_mem) w
      simp only [List.count_append, count_cons_eq, optL_some, List.count_nil] at h2 ⊢; clear * - h1 h2; omega)
  by_cases hlt : propPos < 256
  · -- Sub-branch 1: `propPos < 256` (`propKbcLoop` + `not_dec1_not`)
    simp only [hlt, ↓reduceIte]
    rcases hd : dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34 with ⟨pd, p35⟩
    dsimp (config := { etaStruct := .none }) only
    obtain ⟨m1, m2, hrunF⟩ := run_append2 pProp1 (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256)) mF s0
    rw [hrunF]
    have hP1 := propKbcLoop_spec propBanks Wlo 66 u66 bHi pool hWlo (by decide)
      (by clear * - hpb hpoolLen; omega) hnd_prop s0 m1 hpool
    rw [hP] at hP1; dsimp only at hP1
    set s1 := run pProp1 m1 s0; clear_value s1
    have hD := not_dec1_not_spec (slice Wlo propPos 256) curPropC (some bHi) p34
      (dec1_cap_190 (by rw [slice_length_of_le Wlo propPos 256 (by rw [hWlo])]; clear * - hpos_ge; omega) (Nat.le_trans (by decide) hp34_len))
      (hnd_dec_of hlt) s1 m2 hP1.2.2.2.2.2.2.2.2.1
    rw [hd] at hD; dsimp only at hD
    set s2 := run (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256)) m2 s1; clear_value s2
    have hp35_len : 36 ≤ p35.length := by rw [hD.1]; exact hp34_len
    have hperm_all : List.Perm ((F3bOut.mk kPropBanks propPos curPropC).wires ++ p35) pool :=
      (hD.2.1.append_left _).trans hperm_p34
    have hne_256 : propPos ≠ 256 := Nat.ne_of_lt hlt
    have hW_p256_s1 : ∀ q ∈ slice Wlo propPos 256, s1.basis q = s0.basis q := fun q hq =>
      hP1.2.2.2.2.2.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd_p34 (fun w => by
        have h3 := count_slice_split3 Wlo 66 propPos 256 hpos_ge hpos_le hWlo w
        have hlo : (slice Wlo 66 propPos).count w + (slice Wlo propPos 256).count w ≤ Wlo.count w := by
          clear * - h3; omega
        simp only [hne_256, ↓reduceIte, List.count_append, List.count_nil]; clear * - hlo; omega) hq)
    have hW_66p_s2 : ∀ q ∈ slice Wlo 66 propPos, s2.basis q = s1.basis q := fun q hq =>
      hD.2.2.2.1 q (not_mem_of_nodup_count_two hnd_p34 (fun w => by
        have h3 := count_slice_split3 Wlo 66 propPos 256 hpos_ge hpos_le hWlo w
        simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h3; omega) hq)
    have hbHi_s1 : s1.basis bHi = false := by
      rw [hP1.2.2.2.2.2.2.2.2.2.1 bHi (not_mem_of_nodup_count_two hnd_p34 (fun w => by
        have h1 := count_slice_le Wlo 66 propPos w
        simp only [hne_256, ↓reduceIte, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : bHi ∈ [bHi])), hbHi0]
    have hcur_s1 : s1.basis curPropC = decide (2 ^ (propPos - 66) ≤ regValue (slice Wlo 66 propPos) s0.basis + (s0.basis u66).toNat) :=
      hP1.2.2.2.2.2.2.2.2.2.2.2.2.1 hlt
    have hsplit_W := regValue_slice_split Wlo 66 propPos 256 hpos_ge hpos_le (by rw [hWlo])
    have hcomb := carry_split_add (regValue (slice Wlo 66 propPos) s0.basis) (regValue (slice Wlo propPos 256) s0.basis)
      (propPos - 66) (256 - propPos) (s0.basis u66).toNat
      (by simpa [slice_length_of_le Wlo 66 propPos (Nat.le_trans hpos_le (by rw [hWlo]))] using regValue_lt (slice Wlo 66 propPos) s0.basis)
      (Bool.toNat_le _)
    have hadd_len : (propPos - 66) + (256 - propPos) = 190 := by clear * - hpos_ge hpos_le; omega
    have hW66_s2 : regValue (slice Wlo 66 256) s2.basis = (regValue (slice Wlo 66 256) s0.basis + (s0.basis u66).toNat) % 2 ^ 190 := by
      rw [hsplit_W s2.basis, hsplit_W s0.basis,
          regValue_congr (slice Wlo 66 propPos) s2.basis s1.basis hW_66p_s2,
          hP1.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.1,
          slice_length_of_le Wlo propPos 256 (by rw [hWlo]),
          regValue_congr (slice Wlo propPos 256) s1.basis s0.basis hW_p256_s1, hcur_s1, ← hadd_len]
      exact hcomb.1
    have hbHi_s2 : s2.basis bHi = decide (2 ^ 190 ≤ regValue (slice Wlo 66 256) s0.basis + (s0.basis u66).toNat) := by
      rw [hD.2.2.2.2.2.1 bHi rfl, hbHi_s1, Bool.false_xor,
          slice_length_of_le Wlo propPos 256 (by rw [hWlo]),
          regValue_congr (slice Wlo propPos 256) s1.basis s0.basis hW_p256_s1, hcur_s1,
          hsplit_W s0.basis, ← hadd_len]
      exact hcomb.2
    have hfr_all : ∀ q, q ∉ slice Wlo 66 256 ++ [bHi] ++ (F3bOut.mk kPropBanks propPos curPropC).wires → s2.basis q = s0.basis q := fun q hq => by
      simp only [F3bOut.wires] at hq
      by_cases hq34 : q ∈ p34
      · have hq_p35 : q ∈ p35 := hD.2.1.symm.subset hq34
        have hq_pool : q ∈ pool := hperm_p34.subset (List.mem_append_right _ hq34)
        rw [hD.2.2.2.2.2.2 q hq_p35, hpool q hq_pool]
      · have hq_p256 : q ∉ slice Wlo propPos 256 := fun hm => hq (by
          apply List.mem_append_left; apply List.mem_append_left
          rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le]; exact List.mem_append_right _ hm)
        have hq_66p : q ∉ slice Wlo 66 propPos := fun hm => hq (by
          apply List.mem_append_left; apply List.mem_append_left
          rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le]; exact List.mem_append_left _ hm)
        have hq_D : q ∉ slice Wlo propPos 256 ++ p34 ++ optL (some bHi) := fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · exact hq_p256 hm
            · exact hq34 hm
          · simp only [optL_some, List.mem_singleton] at hm; subst hm; exact hq (by simp)
        have hq_P : q ∉ slice Wlo 66 propPos ++ (if propPos = 256 then [bHi] else []) ++ propBankKept kPropBanks := by
          simp only [hne_256, ↓reduceIte, List.append_nil]
          intro hm; rcases List.mem_append.mp hm with hm | hm
          · exact hq_66p hm
          · exact hq (List.mem_append_right _ hm)
        rw [hD.2.2.2.1 q hq_D, hP1.2.2.2.2.2.2.2.2.2.1 q hq_P]
    refine ⟨hp35_len, hperm_all, by rw [hD.2.2.1, hP1.2.2.2.2.2.2.2.1], hD.2.2.2.2.2.2,
      hfr_all, hW66_s2, hbHi_s2, ?_⟩
    -- Reverse for Sub-branch 1 (`propPos < 256`)
    intro pRev sR0 mR hpermR hzR0 hagr
    unfold foldF3bRev
    simp only [hlt, ↓reduceIte]
    have hperm_pRev34 : List.Perm pRev p34 := hpermR.trans hD.2.1
    have hpRev_len : 36 ≤ pRev.length := by rw [hperm_pRev34.length_eq]; exact hp34_len
    rcases hr1 : dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) pRev with ⟨pDec, p8a⟩
    dsimp (config := { etaStruct := .none }) only
    rcases hr2 : propKbcRevLoop Wlo kPropBanks.reverse p8a with ⟨pBkR, p8b⟩
    dsimp (config := { etaStruct := .none }) only
    obtain ⟨mR1, mR2, hrunR⟩ := run_append2 pDec pBkR mR sR0
    rw [hrunR]
    have hnd_r1 : (curPropC :: (slice Wlo propPos 256 ++ pRev ++ optL (some bHi))).Nodup := by
      have hp : List.Perm (curPropC :: (slice Wlo propPos 256 ++ pRev ++ optL (some bHi)))
          (curPropC :: (slice Wlo propPos 256 ++ p34 ++ optL (some bHi))) :=
        ((hperm_pRev34.append_left _).append_right _).cons curPropC
      exact hp.nodup_iff.mpr (hnd_dec_of hlt)
    have hDecR := Sem56Iface.dec1Kbank_spec (slice Wlo propPos 256) curPropC (some bHi) pRev
      (dec1_cap_190 (by rw [slice_length_of_le Wlo propPos 256 (by rw [hWlo])]; clear * - hpos_ge; omega) (Nat.le_trans (by decide) hpRev_len))
      hnd_r1 sR0 mR1 hzR0
    rw [hr1] at hDecR; dsimp only at hDecR
    set sR1 := run pDec mR1 sR0; clear_value sR1
    have hcur_R0 : sR0.basis curPropC = s1.basis curPropC := by
      have hm : curPropC ∈ slice Wlo 66 256 ++ [bHi, u66] ++ (F3bOut.mk kPropBanks propPos curPropC).wires := by
        simp only [F3bOut.wires]
        rcases List.mem_cons.mp hcur_mem with rfl | hm
        · simp
        · exact List.mem_append_right _ hm
      rw [hagr curPropC hm, hD.2.2.2.1 curPropC (List.nodup_cons.mp (hnd_dec_of hlt)).1]
    have hW_p256_R0 : regValue (slice Wlo propPos 256) sR0.basis =
        (regValue (slice Wlo propPos 256) s0.basis + (s1.basis curPropC).toNat) % 2 ^ (256 - propPos) := by
      rw [regValue_congr (slice Wlo propPos 256) sR0.basis s2.basis (fun q hq => hagr q (by
            apply List.mem_append_left; apply List.mem_append_left
            rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le]; exact List.mem_append_right _ hq)),
          hD.2.2.2.2.1, slice_length_of_le Wlo propPos 256 (by rw [hWlo]),
          regValue_congr (slice Wlo propPos 256) s1.basis s0.basis hW_p256_s1]
    have hW_p256_lt : regValue (slice Wlo propPos 256) s0.basis < 2 ^ (256 - propPos) := by
      simpa [slice_length_of_le Wlo propPos 256 (by rw [hWlo])] using regValue_lt (slice Wlo propPos 256) s0.basis
    have hW_p256_R1 : regValue (slice Wlo propPos 256) sR1.basis = regValue (slice Wlo propPos 256) s0.basis := by
      have hv := hDecR.2.2.2.2.1
      rw [slice_length_of_le Wlo propPos 256 (by rw [hWlo]), hW_p256_R0, hcur_R0] at hv
      rw [hv]
      exact (add_sub_undo_mod hW_p256_lt (Nat.lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by clear * - hlt; omega)))).1
    have hbHi_R1 : sR1.basis bHi = false := by
      have hc := hDecR.2.2.2.2.2.1 bHi rfl
      have hbR0 : sR0.basis bHi = decide (2 ^ (256 - propPos) ≤ regValue (slice Wlo propPos 256) s0.basis + (s1.basis curPropC).toNat) := by
        rw [hagr bHi (by simp), hD.2.2.2.2.2.1 bHi rfl, hbHi_s1, Bool.false_xor,
            slice_length_of_le Wlo propPos 256 (by rw [hWlo]),
            regValue_congr (slice Wlo propPos 256) s1.basis s0.basis hW_p256_s1]
      rw [hbR0, hcur_R0, hW_p256_R0, dec1_undo_carry hW_p256_lt (Nat.two_pow_pos _), Bool.xor_self] at hc
      exact hc
    have hR1_s1 : ∀ q ∈ slice Wlo 66 propPos ++ [u66] ++ propBankKept kPropBanks, sR1.basis q = s1.basis q := fun q hq => by
      have hq_not_D : q ∉ slice Wlo propPos 256 ++ pRev ++ optL (some bHi) :=
        not_mem_of_nodup_count_two ((hperm_pRev34.append_left _).nodup_iff.mpr hnd_p34) (fun w => by
          have h3 := count_slice_split3 Wlo 66 propPos 256 hpos_ge hpos_le hWlo w
          simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h3; omega) hq
      have hq_not_D34 : q ∉ slice Wlo propPos 256 ++ p34 ++ optL (some bHi) :=
        not_mem_of_nodup_count_two hnd_p34 (fun w => by
          have h3 := count_slice_split3 Wlo 66 propPos 256 hpos_ge hpos_le hWlo w
          simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h3; omega) hq
      have hq_agr : q ∈ slice Wlo 66 256 ++ [bHi, u66] ++ (F3bOut.mk kPropBanks propPos curPropC).wires := by
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · apply List.mem_append_left; apply List.mem_append_left
            rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le]; exact List.mem_append_left _ hq
          · simp only [List.mem_singleton] at hq; subst hq; simp
        · exact List.mem_append_right _ hq
      rw [hDecR.2.2.2.1 q hq_not_D, hagr q hq_agr, hD.2.2.2.1 q hq_not_D34]
    have hBkR := hP1.2.2.2.2.2.2.2.2.2.2.2.2.2 p8a sR1 mR2 (hDecR.2.1.trans hperm_pRev34) hDecR.2.2.2.2.2.2
      hR1_s1 (fun h => False.elim (hne_256 h))
    rw [hr2] at hBkR; dsimp only at hBkR
    set sR2 := run pBkR mR2 sR1; clear_value sR2
    have hBkR_fr : ∀ q, q ∉ slice Wlo 66 propPos ++ propBankKept kPropBanks → sR2.basis q = sR1.basis q := fun q hq =>
      hBkR.2.2.2.2.2 q (by simpa only [hne_256, ↓reduceIte, List.append_nil] using hq)
    have hbHi_R2 : sR2.basis bHi = false := by
      rw [hBkR_fr bHi (not_mem_of_nodup_count_two hnd_p34 (fun w => by
        have h1 := count_slice_le Wlo 66 propPos w
        simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) (by simp : bHi ∈ [bHi])), hbHi_R1]
    have hW_restored : ∀ q ∈ slice Wlo 66 256, sR2.basis q = s0.basis q := fun q hq => by
      rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact (regValue_eq_iff (slice Wlo 66 propPos) sR2.basis s0.basis).mp hBkR.2.2.2.1 q hq
      · rw [hBkR_fr q (not_mem_of_nodup_count_two hnd_p34 (fun w => by
              have h3 := count_slice_split3 Wlo 66 propPos 256 hpos_ge hpos_le hWlo w
              simp only [List.count_append]; clear * - h3; omega) hq)]
        exact (regValue_eq_iff (slice Wlo propPos 256) sR1.basis s0.basis).mp hW_p256_R1 q hq
    refine ⟨by rw [hBkR.1, hDecR.2.2.1], hBkR.2.1, hBkR.2.2.1, hbHi_R2, hW_restored, ?_⟩
    intro q hq
    simp only [F3bOut.wires] at hq
    by_cases hqp : q ∈ pRev
    · have hq_p8b : q ∈ p8b := hBkR.2.1.symm.subset (hperm_p34.subset (List.mem_append_right _ (hperm_pRev34.subset hqp)))
      rw [hBkR.2.2.1 q hq_p8b, hzR0 q hqp]
    · have hq_66p : q ∉ slice Wlo 66 propPos := fun hm => hq (by
        apply List.mem_append_left; apply List.mem_append_left
        rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le]; exact List.mem_append_left _ hm)
      have hq_p256 : q ∉ slice Wlo propPos 256 := fun hm => hq (by
        apply List.mem_append_left; apply List.mem_append_left
        rw [slice_append_split Wlo 66 propPos 256 hpos_ge hpos_le]; exact List.mem_append_right _ hm)
      have hq_bk : q ∉ propBankKept kPropBanks := fun hm => hq (List.mem_append_right _ hm)
      have hq_bHi : q ≠ bHi := fun h => hq (by subst h; simp)
      rw [hBkR_fr q (by simp [hq_66p, hq_bk]),
          hDecR.2.2.2.1 q (by simp [optL_some, hq_p256, hqp, hq_bHi])]
  · -- Sub-branch 2: `propPos = 256` (`propKbcLoop` already reached 256!)
    have hpos_eq : propPos = 256 := by clear * - hpos_le hlt; omega
    simp only [hlt, ↓reduceIte, List.append_nil]
    have hP1 := propKbcLoop_spec propBanks Wlo 66 u66 bHi pool hWlo (by decide)
      (by clear * - hpb hpoolLen; omega) hnd_prop s0 mF hpool
    rw [hP] at hP1; dsimp only at hP1
    set s1 := run pProp1 mF s0; clear_value s1
    have hW66_s1 : regValue (slice Wlo 66 256) s1.basis = (regValue (slice Wlo 66 256) s0.basis + (s0.basis u66).toNat) % 2 ^ 190 := by
      have hv := hP1.2.2.2.2.2.2.2.2.2.2.1; rw [hpos_eq] at hv; exact hv
    have hbHi_s1 : s1.basis bHi = decide (2 ^ 190 ≤ regValue (slice Wlo 66 256) s0.basis + (s0.basis u66).toNat) := by
      have hc := hP1.2.2.2.2.2.2.2.2.2.2.2.1 hpos_eq; rw [hbHi0, Bool.false_xor] at hc; exact hc
    have hfr_all : ∀ q, q ∉ slice Wlo 66 256 ++ [bHi] ++ (F3bOut.mk kPropBanks propPos curPropC).wires → s1.basis q = s0.basis q := fun q hq =>
      hP1.2.2.2.2.2.2.2.2.2.1 q (by
        rw [hpos_eq]; simp only [F3bOut.wires, ↓reduceIte] at hq ⊢
        intro hm; rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hq (List.mem_append_left _ (List.mem_append_left _ hm))
          · simp only [List.mem_singleton] at hm; subst hm; exact hq (by simp)
        · exact hq (List.mem_append_right _ hm))
    refine ⟨hp34_len, hperm_p34, hP1.2.2.2.2.2.2.2.1, hP1.2.2.2.2.2.2.2.2.1, hfr_all, hW66_s1, hbHi_s1, ?_⟩
    -- Reverse for Sub-branch 2 (`propPos = 256`)
    intro pRev sR0 mR hpermR hzR0 hagr
    unfold foldF3bRev
    simp only [hlt, ↓reduceIte, List.nil_append]
    rcases hr2 : propKbcRevLoop Wlo kPropBanks.reverse pRev with ⟨pBkR, p8b⟩
    dsimp (config := { etaStruct := .none }) only
    have hR0_agr : ∀ q ∈ slice Wlo 66 propPos ++ [u66] ++ propBankKept kPropBanks, sR0.basis q = s1.basis q := fun q hq => by
      rw [hpos_eq] at hq
      apply hagr q
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_left _ hq)
        · simp only [List.mem_singleton] at hq; subst hq; simp
      · exact List.mem_append_right _ hq
    have hBkR := hP1.2.2.2.2.2.2.2.2.2.2.2.2.2 pRev sR0 mR hpermR hzR0 hR0_agr (fun _ => hagr bHi (by simp))
    rw [hr2] at hBkR; dsimp only at hBkR
    set sR1 := run pBkR mR sR0; clear_value sR1
    have hW_rest : ∀ q ∈ slice Wlo 66 256, sR1.basis q = s0.basis q := fun q hq => by
      have hv := hBkR.2.2.2.1; rw [hpos_eq] at hv
      exact (regValue_eq_iff (slice Wlo 66 256) sR1.basis s0.basis).mp hv q hq
    refine ⟨hBkR.1, hBkR.2.1, hBkR.2.2.1, (hBkR.2.2.2.2.1 hpos_eq).trans hbHi0, hW_rest, ?_⟩
    intro q hq
    simp only [F3bOut.wires] at hq
    exact hBkR.2.2.2.2.2 q (by
      rw [hpos_eq]; simp only [↓reduceIte]
      intro hm; rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hq (List.mem_append_left _ (List.mem_append_left _ hm))
        · simp only [List.mem_singleton] at hm; subst hm; exact hq (by simp)
      · exact hq (List.mem_append_right _ hm))

def foldF3cFwd (Wlo : List Wire) (bHi : Wire) (pool : Pool) : Program × Wire × Pool :=
  let (kbh32, p37) := alloc1 pool
  let (cs31, p38) := alloc 31 p37
  let pBh1 := addFlagConstK bHi 977 (slice Wlo 0 32) cs31 (some kbh32)
  let p39 := release cs31 p38
  let (cs32, p40) := alloc 32 p39
  let pBh2 := addGidney [bHi] (slice Wlo 32 65) cs32 (some kbh32) none
  let p41 := release cs32 p40
  (pBh1 ++ pBh2, kbh32, p41)

def foldF3cRev (Wlo : List Wire) (bHi kbh32 : Wire) (pool : Pool) : Program × Pool :=
  let (cs32, p1) := alloc 32 pool
  let pBh2R := subGidney [bHi] (slice Wlo 32 65) cs32 (some kbh32) none
  let p2 := release cs32 p1
  let (cs31, p3) := alloc 31 p2
  let pBh1R := subFlagConstK bHi 977 (slice Wlo 0 32) cs31 (some kbh32)
  let p4 := release1 kbh32 (release cs31 p3)
  (pBh2R ++ pBh1R, p4)

def F3cRevReady (Wlo : List Wire) (bHi kbh32 : Wire) (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ slice Wlo 0 65 ++ [bHi, kbh32], s2.basis q = s1.basis q) →
    let resR := foldF3cRev Wlo bHi kbh32 pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ slice Wlo 0 65, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ slice Wlo 0 65 ++ [kbh32] → s3.basis q = s2.basis q

private theorem f3c_arith_fwd (w0 w1 wHi : Nat) (b : Bool)
    (hw0 : w0 < 2 ^ 32) (hw1 : w1 < 2 ^ 33)
    (hb : b = true → w0 + 2 ^ 32 * w1 + 2 ^ 65 * wHi < 2 ^ 65 ∧ w0 + 2 ^ 32 * w1 + 2 ^ 65 * wHi + (2 ^ 32 + 977) < 2 ^ 65) :
    let c := if b then 977 else 0
    let k := decide (2 ^ 32 ≤ w0 + c)
    ((w0 + c) % 2 ^ 32 + 2 ^ 32 * ((w1 + b.toNat + k.toNat) % 2 ^ 33)) + 2 ^ 65 * wHi =
      (w0 + 2 ^ 32 * w1 + 2 ^ 65 * wHi) + b.toNat * (2 ^ 32 + 977) := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.toNat_false, Nat.zero_mul]
    rw [decide_eq_false (by omega), Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hw0, Nat.mod_eq_of_lt hw1]
  · simp only [↓reduceIte, Bool.toNat_true, Nat.one_mul]
    obtain ⟨h1, h2⟩ := hb rfl
    have hwHi : wHi = 0 := by omega
    subst hwHi
    by_cases hge : 2 ^ 32 ≤ w0 + 977
    · simp only [hge, decide_true, Bool.toNat_true]
      have hm0 : (w0 + 977) % 2 ^ 32 = w0 + 977 - 2 ^ 32 := by omega
      have hm1 : (w1 + 1 + 1) % 2 ^ 33 = w1 + 2 := by
        apply Nat.mod_eq_of_lt; omega
      rw [hm0, hm1]; omega
    · simp only [hge, decide_false, Bool.toNat_false, Nat.add_zero]
      have hm0 : (w0 + 977) % 2 ^ 32 = w0 + 977 := Nat.mod_eq_of_lt (by omega)
      have hm1 : (w1 + 1) % 2 ^ 33 = w1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm0, hm1]; omega

private theorem f3c_arith_rev_hi (w1 : Nat) (b k : Bool) (hw1 : w1 < 2 ^ 33) :
    (((w1 + b.toNat + k.toNat) % 2 ^ 33) + 2 ^ 33 - (b.toNat + k.toNat)) % 2 ^ 33 = w1 := by
  have hbk : b.toNat + k.toNat ≤ 2 := by
    have h1 := Bool.toNat_le b; have h2 := Bool.toNat_le k; omega
  by_cases hge : 2 ^ 33 ≤ w1 + b.toNat + k.toNat
  · have hm : (w1 + b.toNat + k.toNat) % 2 ^ 33 = w1 + b.toNat + k.toNat - 2 ^ 33 := by omega
    rw [hm]; omega
  · have hm : (w1 + b.toNat + k.toNat) % 2 ^ 33 = w1 + b.toNat + k.toNat := by omega
    rw [hm]
    have hrew : w1 + b.toNat + k.toNat + 2 ^ 33 - (b.toNat + k.toNat) = w1 + 2 ^ 33 * 1 := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw1]

private theorem f3c_arith_rev_lo (w0 : Nat) (b : Bool) (hw0 : w0 < 2 ^ 32) :
    let c := if b then 977 else 0
    (((w0 + c) % 2 ^ 32) + 2 ^ 32 - c) % 2 ^ 32 = w0 ∧
    (decide (2 ^ 32 ≤ w0 + c) ^^ decide ((w0 + c) % 2 ^ 32 < c)) = false := by
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.sub_zero, Nat.mod_eq_of_lt hw0]
    refine ⟨by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hw0], ?_⟩
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  · simp only [↓reduceIte]
    by_cases hge : 2 ^ 32 ≤ w0 + 977
    · have hm : (w0 + 977) % 2 ^ 32 = w0 + 977 - 2 ^ 32 := by omega
      have hlt : w0 + 977 - 2 ^ 32 < 977 := by omega
      rw [hm]
      exact ⟨by rw [show w0 + 977 - 2 ^ 32 + 2 ^ 32 - 977 = w0 by omega, Nat.mod_eq_of_lt hw0],
        by simp only [hge, hlt, decide_true, Bool.xor_self]⟩
    · have hm : (w0 + 977) % 2 ^ 32 = w0 + 977 := Nat.mod_eq_of_lt (by omega)
      have hnlt : ¬ (w0 + 977 < 977) := by omega
      rw [hm]
      have hrew : w0 + 977 + 2 ^ 32 - 977 = w0 + 2 ^ 32 * 1 := by omega
      exact ⟨by rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw0],
        by simp only [hge, hnlt, decide_false, Bool.xor_self]⟩

theorem foldF3c_spec [Sem56Iface] (Wlo : List Wire) (bHi : Wire) (pool : Pool)
    (hWlo : Wlo.length = 256) (hpoolLen : 35 ≤ pool.length)
    (hnd : (Wlo ++ [bHi] ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis)
    (hbHi_imp : s0.basis bHi = true → regValue Wlo s0.basis < 2 ^ 65 ∧ regValue Wlo s0.basis + secpC < 2 ^ 65) :
    let res := foldF3cFwd Wlo bHi pool
    let kbh32 := res.2.1
    let p41 := res.2.2
    let s1 := run res.1 mF s0
    34 ≤ p41.length ∧
    List.Perm (kbh32 :: p41) pool ∧
    s1.phase = s0.phase ∧
    AllZero p41 s1.basis ∧
    regValue Wlo s1.basis = regValue Wlo s0.basis + (s0.basis bHi).toNat * secpC ∧
    (∀ q, q ∉ slice Wlo 0 65 ++ [kbh32] → s1.basis q = s0.basis q) ∧
    F3cRevReady Wlo bHi kbh32 pool p41 s0 s1 := by
  unfold foldF3cFwd
  dsimp (config := { etaStruct := .none }) only
  have ha1 := alloc1_perm pool (by omega)
  rcases h1 : alloc1 pool with ⟨kbh32, p37⟩
  rw [h1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear h1
  have hp37_len : 34 ≤ p37.length := by have h := ha1.1; omega
  have ha2 := alloc_perm 31 p37 (by omega)
  rcases h2 : alloc 31 p37 with ⟨cs31, p38⟩
  rw [h2] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear h2
  set p39 := release cs31 p38
  have hp39_perm : List.Perm p39 p37 := (release_perm cs31 p38).2.trans ha2.2.2
  have hp39_len : 34 ≤ p39.length := by rw [hp39_perm.length_eq]; exact hp37_len
  have ha3 := alloc_perm 32 p39 (by omega)
  rcases h3 : alloc 32 p39 with ⟨cs32, p40⟩
  rw [h3] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear h3
  set p41 := release cs32 p40
  have hp41_perm : List.Perm p41 p37 := ((release_perm cs32 p40).2.trans ha3.2.2).trans hp39_perm
  have hp41_len : 34 ≤ p41.length := by rw [hp41_perm.length_eq]; exact hp37_len
  have hperm_all : List.Perm (kbh32 :: p41) pool := (hp41_perm.cons kbh32).trans ha1.2
  have hnd_p37 : (Wlo ++ [bHi, kbh32] ++ p37).Nodup := by
    have hp : List.Perm (Wlo ++ [bHi, kbh32] ++ p37) (Wlo ++ [bHi] ++ pool) := by
      have := ha1.2.append_left (Wlo ++ [bHi])
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
    exact hp.nodup_iff.mpr hnd
  have hnd_cs31 : (Wlo ++ [bHi, kbh32] ++ cs31 ++ p38).Nodup := by
    have hp : List.Perm (Wlo ++ [bHi, kbh32] ++ cs31 ++ p38) (Wlo ++ [bHi, kbh32] ++ p37) := by
      simpa only [List.append_assoc] using ha2.2.2.append_left (Wlo ++ [bHi, kbh32])
    exact hp.nodup_iff.mpr hnd_p37
  have hnd_cs32 : (Wlo ++ [bHi, kbh32] ++ cs32 ++ p40).Nodup := by
    have hp : List.Perm (Wlo ++ [bHi, kbh32] ++ cs32 ++ p40) (Wlo ++ [bHi, kbh32] ++ p37) := by
      simpa only [List.append_assoc] using (ha3.2.2.trans hp39_perm).append_left (Wlo ++ [bHi, kbh32])
    exact hp.nodup_iff.mpr hnd_p37
  have hS032 : (slice Wlo 0 32).length = 32 := slice_length_of_le Wlo 0 32 (by omega)
  have hS3265 : (slice Wlo 32 65).length = 33 := slice_length_of_le Wlo 32 65 (by omega)
  have hS065 : (slice Wlo 0 65).length = 65 := slice_length_of_le Wlo 0 65 (by omega)
  have hsplit065 : slice Wlo 0 65 = slice Wlo 0 32 ++ slice Wlo 32 65 :=
    slice_append_split Wlo 0 32 65 (by decide) (by decide)
  obtain ⟨m1, m2, hrunF⟩ := run_append2
    (addFlagConstK bHi 977 (slice Wlo 0 32) cs31 (some kbh32))
    (addGidney [bHi] (slice Wlo 32 65) cs32 (some kbh32) none) mF s0
  rw [hrunF]
  -- Step 1: addFlagConstK
  have hcs31_0 : AllZero cs31 s0.basis := fun w hw => hpool w (ha1.2.subset (List.mem_cons_of_mem _ (ha2.2.2.subset (List.mem_append_left _ hw))))
  have hkbh_0 : s0.basis kbh32 = false := hpool kbh32 (ha1.2.subset (by simp))
  have hBh1 := Sem56Iface.addFlagConstK_spec bHi 977 (slice Wlo 0 32) cs31 (some kbh32)
    (by omega) (by rw [hS032, ha2.1])
    (nodup_of_count_le hnd_cs31 (fun w => by
      have h := count_slice_le Wlo 0 32 w
      simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h; omega))
    s0 m1 hcs31_0
  set s1 := run (addFlagConstK bHi 977 (slice Wlo 0 32) cs31 (some kbh32)) m1 s0
  have hbHi_s1 : s1.basis bHi = s0.basis bHi :=
    hBh1.2.1 bHi (not_mem_of_nodup_count_two hnd_p37 (fun w => by
      have h := count_slice_le Wlo 0 32 w
      simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h; omega) (by simp : bHi ∈ [bHi]))
  have hcs32_s1 : AllZero cs32 s1.basis := fun w hw => by
    rw [hBh1.2.1 w (not_mem_of_nodup_count_two hnd_cs32 (fun q => by
      have h := count_slice_le Wlo 0 32 q
      simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h; omega) hw)]
    exact hpool w (ha1.2.subset (List.mem_cons_of_mem _ (hp39_perm.subset (ha3.2.2.subset (List.mem_append_left _ hw)))))
  -- Step 2: addGidney
  have hBh2 := addGidney_spec [bHi] (slice Wlo 32 65) cs32 (some kbh32) none
    (nodup_of_count_le hnd_cs32 (fun w => by
      have h := count_slice_le Wlo 32 65 w
      simp only [List.count_append, count_cons_eq, optL_some, optL_none, List.count_nil]; clear * - h; omega))
    (by omega) (by simp [hS3265]) (by rw [hS3265, ha3.1])
    s1 m2 hcs32_s1
  set s2 := run (addGidney [bHi] (slice Wlo 32 65) cs32 (some kbh32) none) m2 s1
  have hfr_all : ∀ q, q ∉ slice Wlo 0 65 ++ [kbh32] → s2.basis q = s0.basis q := fun q hq => by
    have hq32 : q ∉ slice Wlo 0 32 ++ optL (some kbh32) := fun hm => hq (by
      rw [hsplit065]; simp only [optL_some, List.mem_append, List.mem_singleton] at hm ⊢; tauto)
    have hq65 : q ∉ slice Wlo 32 65 ++ optL none := fun hm => hq (by
      rw [hsplit065]; simp only [optL_none, List.append_nil, List.mem_append] at hm ⊢; tauto)
    rw [hBh2.2.2.2 q hq65, hBh1.2.1 q hq32]
  have hp41_0 : AllZero p41 s2.basis := fun w hw => by
    rw [hfr_all w (not_mem_of_nodup_count_two ((hp41_perm.append_left _).nodup_iff.mpr hnd_p37) (fun q => by
      have h := count_slice_le Wlo 0 65 q
      simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h; omega) hw)]
    exact hpool w (hperm_all.subset (List.mem_cons_of_mem _ hw))
  have hW_nd : Wlo.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append])
  have hkbh_not_W : kbh32 ∉ Wlo :=
    not_mem_of_nodup_count_two hnd_p37 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : kbh32 ∈ [kbh32])
  have hkbh_not_3265 : kbh32 ∉ slice Wlo 32 65 := fun hm => hkbh_not_W (mem_of_mem_slice hm)
  have hW0_32_s2 : regValue (slice Wlo 0 32) s2.basis = regValue (slice Wlo 0 32) s1.basis :=
    regValue_congr (slice Wlo 0 32) s2.basis s1.basis (fun q hq => hBh2.2.2.2 q (by
      simp only [optL_none, List.append_nil]
      exact not_mem_of_nodup_count_two hW_nd (fun w => by
        have h1 := count_slice_le Wlo 0 65 w; rw [hsplit065, List.count_append] at h1; clear * - h1; omega) hq))
  have hW32_65_s1 : regValue (slice Wlo 32 65) s1.basis = regValue (slice Wlo 32 65) s0.basis :=
    regValue_congr (slice Wlo 32 65) s1.basis s0.basis (fun q hq => hBh1.2.1 q (by
      simp only [optL_some]
      exact not_mem_of_nodup_count_two hnd_p37 (fun w => by
        have h1 := count_slice_le Wlo 0 65 w; rw [hsplit065, List.count_append] at h1
        simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq))
  have h977_mod : 977 % 2 ^ 32 = 977 := by decide
  have hkbh_s1 : s1.basis kbh32 = decide (2 ^ 32 ≤ regValue (slice Wlo 0 32) s0.basis + if s0.basis bHi then 977 else 0) := by
    have h := hBh1.2.2.2 kbh32 rfl
    rw [hS032, h977_mod, hkbh_0, Bool.false_xor] at h; exact h
  have hkbh_s2 : s2.basis kbh32 = s1.basis kbh32 :=
    hBh2.2.2.2 kbh32 (by simp [optL_none, hkbh_not_3265])
  have hWlo_s0_decomp : regValue Wlo s0.basis =
      regValue (slice Wlo 0 32) s0.basis + 2 ^ 32 * regValue (slice Wlo 32 65) s0.basis + 2 ^ 65 * (regValue Wlo s0.basis / 2 ^ 65) := by
    have hdm := Nat.mod_add_div (regValue Wlo s0.basis) (2 ^ 65)
    have hmod : regValue Wlo s0.basis % 2 ^ 65 = regValue (slice Wlo 0 65) s0.basis := by
      rw [regValue_slice_eq]; simp
    rw [hsplit065, regValue_append_eq, hS032] at hmod; omega
  have hW0_lt : regValue (slice Wlo 0 32) s0.basis < 2 ^ 32 := by
    simpa [hS032] using regValue_lt (slice Wlo 0 32) s0.basis
  have hW1_lt : regValue (slice Wlo 32 65) s0.basis < 2 ^ 33 := by
    simpa [hS3265] using regValue_lt (slice Wlo 32 65) s0.basis
  have hWlo_eq : regValue Wlo s2.basis = regValue Wlo s0.basis + (s0.basis bHi).toNat * secpC := by
    have hfull : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by omega), List.drop_zero]
    have hsp := regValue_slice_split Wlo 0 65 256 (by decide) (by decide) (by omega) s2.basis
    rw [hfull] at hsp
    set wHi := regValue Wlo s0.basis / 2 ^ 65
    have h65_256_eq : regValue (slice Wlo 65 256) s2.basis = wHi := by
      rw [regValue_congr (slice Wlo 65 256) s2.basis s0.basis (fun q hq => hfr_all q (fun hm => by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact not_mem_of_nodup_count_two hW_nd (fun w => by
                have h := count_slice_split3 Wlo 0 65 256 (by decide) (by decide) hWlo w
                have h00 : (slice Wlo 0 0).count w = 0 := by simp [slice]
                clear * - h h00; omega) hq hm
            · exact hkbh_not_W (mem_of_mem_slice hq))),
          slice_eq_drop Wlo 65 256 (by omega), regValue_drop_eq]
    rw [hsp, h65_256_eq, hsplit065, regValue_append_eq, hS032, hW0_32_s2, hBh1.2.2.1, hS032, h977_mod, hBh2.2.1,
        hS3265, hW32_65_s1, regValue_singleton_eq, hbHi_s1, optVal_some, hkbh_s1, hWlo_s0_decomp]
    simp only [Nat.sub_zero]
    have hsecp : secpC = 2 ^ 32 + 977 := rfl
    rw [hsecp]
    exact f3c_arith_fwd (regValue (slice Wlo 0 32) s0.basis) (regValue (slice Wlo 32 65) s0.basis)
      wHi (s0.basis bHi) hW0_lt hW1_lt (fun hb => by
        rw [← hWlo_s0_decomp]; exact hbHi_imp hb)
  refine ⟨hp41_len, hperm_all, by rw [hBh2.1, hBh1.1], hp41_0, hWlo_eq, hfr_all, ?_⟩
  -- Reverse: F3cRevReady
  intro pRev sR0 mR hpermR hzR0 hagr
  unfold foldF3cRev
  dsimp (config := { etaStruct := .none }) only
  have hpRev_len : 34 ≤ pRev.length := by rw [hpermR.length_eq]; exact hp41_len
  have hra1 := alloc_perm 32 pRev (by omega)
  rcases hr1 : alloc 32 pRev with ⟨cs32R, p1R⟩
  rw [hr1] at hra1; dsimp (config := { etaStruct := .none }) only at hra1 ⊢; clear hr1
  set p2R := release cs32R p1R
  have hp2R_perm : List.Perm p2R pRev := (release_perm cs32R p1R).2.trans hra1.2.2
  have hp2R_len : 34 ≤ p2R.length := by rw [hp2R_perm.length_eq]; exact hpRev_len
  have hra2 := alloc_perm 31 p2R (by omega)
  rcases hr2 : alloc 31 p2R with ⟨cs31R, p3R⟩
  rw [hr2] at hra2; dsimp (config := { etaStruct := .none }) only at hra2 ⊢; clear hr2
  set p4R := release1 kbh32 (release cs31R p3R)
  have hp4R_perm : List.Perm p4R pool :=
    ((release1_perm kbh32 _).2.trans ((((release_perm cs31R p3R).2.trans hra2.2.2).trans (hp2R_perm.trans hpermR)).cons kbh32)).trans hperm_all
  have hnd_r1 : (Wlo ++ [bHi, kbh32] ++ cs32R ++ p1R).Nodup := by
    have h0 : List.Perm (cs32R ++ p1R) p37 := (hra1.2.2.trans hpermR).trans hp41_perm
    have hp : List.Perm (Wlo ++ [bHi, kbh32] ++ cs32R ++ p1R) (Wlo ++ [bHi, kbh32] ++ p37) := by
      simpa only [List.append_assoc] using h0.append_left (Wlo ++ [bHi, kbh32])
    exact hp.nodup_iff.mpr hnd_p37
  have hnd_r2 : (Wlo ++ [bHi, kbh32] ++ cs31R ++ p3R).Nodup := by
    have h0 : List.Perm (cs31R ++ p3R) p37 := ((hra2.2.2.trans hp2R_perm).trans hpermR).trans hp41_perm
    have hp : List.Perm (Wlo ++ [bHi, kbh32] ++ cs31R ++ p3R) (Wlo ++ [bHi, kbh32] ++ p37) := by
      simpa only [List.append_assoc] using h0.append_left (Wlo ++ [bHi, kbh32])
    exact hp.nodup_iff.mpr hnd_p37
  obtain ⟨mR1, mR2, hrunR⟩ := run_append2
    (subGidney [bHi] (slice Wlo 32 65) cs32R (some kbh32) none)
    (subFlagConstK bHi 977 (slice Wlo 0 32) cs31R (some kbh32)) mR sR0
  rw [hrunR]
  -- R1: subGidney
  have hcs32R_0 : AllZero cs32R sR0.basis := fun w hw => hzR0 w (hra1.2.2.subset (List.mem_append_left _ hw))
  have hR1 := subGidney_spec [bHi] (slice Wlo 32 65) cs32R (some kbh32) none
    (nodup_of_count_le hnd_r1 (fun w => by
      have h := count_slice_le Wlo 32 65 w
      simp only [List.count_append, count_cons_eq, optL_some, optL_none, List.count_nil]; clear * - h; omega))
    (by omega) (by simp [hS3265]) (by rw [hS3265, hra1.1])
    sR0 mR1 hcs32R_0
  set sR1 := run (subGidney [bHi] (slice Wlo 32 65) cs32R (some kbh32) none) mR1 sR0
  have hcs31R_R1 : AllZero cs31R sR1.basis := fun w hw => by
    rw [hR1.2.2.2 w (not_mem_of_nodup_count_two hnd_r2 (fun q => by
      have h := count_slice_le Wlo 32 65 q
      simp only [List.count_append, count_cons_eq, optL_none, List.count_nil]; clear * - h; omega) hw)]
    exact hzR0 w (hp2R_perm.subset (hra2.2.2.subset (List.mem_append_left _ hw)))
  -- R2: subFlagConstK
  have hR2 := Sem56Iface.subFlagConstK_spec bHi 977 (slice Wlo 0 32) cs31R (some kbh32)
    (by omega) (by rw [hS032, hra2.1])
    (nodup_of_count_le hnd_r2 (fun w => by
      have h := count_slice_le Wlo 0 32 w
      simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; clear * - h; omega))
    sR1 mR2 hcs31R_R1
  set sR2 := run (subFlagConstK bHi 977 (slice Wlo 0 32) cs31R (some kbh32)) mR2 sR1
  have hfrR : ∀ q, q ∉ slice Wlo 0 65 ++ [kbh32] → sR2.basis q = sR0.basis q := fun q hq => by
    have hq32 : q ∉ slice Wlo 0 32 ++ optL (some kbh32) := fun hm => hq (by
      rw [hsplit065]; simp only [optL_some, List.mem_append, List.mem_singleton] at hm ⊢; tauto)
    have hq65 : q ∉ slice Wlo 32 65 ++ optL none := fun hm => hq (by
      rw [hsplit065]; simp only [optL_none, List.append_nil, List.mem_append] at hm ⊢; tauto)
    rw [hR2.2.1 q hq32, hR1.2.2.2 q hq65]
  have hbHi_R0 : sR0.basis bHi = s0.basis bHi := by
    rw [hagr bHi (by simp), hBh2.2.2.2 bHi (not_mem_of_nodup_count_two hnd_p37 (fun w => by
      have h := count_slice_le Wlo 32 65 w; simp only [List.count_append, count_cons_eq, optL_none, List.count_nil]; clear * - h; omega) (by simp : bHi ∈ [bHi])), hbHi_s1]
  have hbHi_R1 : sR1.basis bHi = s0.basis bHi := by
    rw [hR1.2.2.2 bHi (not_mem_of_nodup_count_two hnd_p37 (fun w => by
      have h := count_slice_le Wlo 32 65 w; simp only [List.count_append, count_cons_eq, optL_none, List.count_nil]; clear * - h; omega) (by simp : bHi ∈ [bHi])), hbHi_R0]
  have hkbh_R0 : sR0.basis kbh32 = s1.basis kbh32 := by rw [hagr kbh32 (by simp), hkbh_s2]
  have hkbh_R1 : sR1.basis kbh32 = s1.basis kbh32 := by rw [hR1.2.2.2 kbh32 (by simp [optL_none, hkbh_not_3265]), hkbh_R0]
  have hW0_32_R1 : regValue (slice Wlo 0 32) sR1.basis = (regValue (slice Wlo 0 32) s0.basis + if s0.basis bHi then 977 else 0) % 2 ^ 32 := by
    have hagr32 : regValue (slice Wlo 0 32) sR1.basis = regValue (slice Wlo 0 32) s2.basis :=
      regValue_congr (slice Wlo 0 32) sR1.basis s2.basis (fun q hq => by
        rw [hR1.2.2.2 q (by
          simp only [optL_none, List.append_nil]
          exact not_mem_of_nodup_count_two hW_nd (fun w => by
            have h1 := count_slice_le Wlo 0 65 w; rw [hsplit065, List.count_append] at h1; clear * - h1; omega) hq)]
        exact hagr q (by rw [hsplit065]; simp [hq]))
    rw [hagr32, hW0_32_s2, hBh1.2.2.1, hS032, h977_mod]
  have hW32_65_R0 : regValue (slice Wlo 32 65) sR0.basis =
      (regValue (slice Wlo 32 65) s0.basis + (s0.basis bHi).toNat + (s1.basis kbh32).toNat) % 2 ^ 33 := by
    have hagr65 : regValue (slice Wlo 32 65) sR0.basis = regValue (slice Wlo 32 65) s2.basis :=
      regValue_congr (slice Wlo 32 65) sR0.basis s2.basis (fun q hq => hagr q (by rw [hsplit065]; simp [hq]))
    rw [hagr65, hBh2.2.1, hS3265, hW32_65_s1, regValue_singleton_eq, hbHi_s1, optVal_some]
  have hW32_65_R2 : regValue (slice Wlo 32 65) sR2.basis = regValue (slice Wlo 32 65) s0.basis := by
    have heq : regValue (slice Wlo 32 65) sR2.basis = regValue (slice Wlo 32 65) sR1.basis :=
      regValue_congr (slice Wlo 32 65) sR2.basis sR1.basis (fun q hq => hR2.2.1 q (by
        simp only [optL_some]
        exact not_mem_of_nodup_count_two hnd_p37 (fun w => by
          have h1 := count_slice_le Wlo 0 65 w; rw [hsplit065, List.count_append] at h1
          simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq))
    rw [heq, hR1.2.1, hS3265, hW32_65_R0, regValue_singleton_eq, hbHi_R0, optVal_some, hkbh_R0]
    exact f3c_arith_rev_hi (regValue (slice Wlo 32 65) s0.basis) (s0.basis bHi) (s1.basis kbh32) hW1_lt
  have hrev_lo := f3c_arith_rev_lo (regValue (slice Wlo 0 32) s0.basis) (s0.basis bHi) hW0_lt
  have hW0_32_R2 : regValue (slice Wlo 0 32) sR2.basis = regValue (slice Wlo 0 32) s0.basis := by
    rw [hR2.2.2.1, hS032, h977_mod, hW0_32_R1, hbHi_R1, Nat.add_comm (2 ^ 32)]; exact hrev_lo.1
  have hkbh_R2 : sR2.basis kbh32 = false := by
    have h := hR2.2.2.2 kbh32 rfl
    rw [hS032, h977_mod, hkbh_R1, hkbh_s1, hW0_32_R1, hbHi_R1] at h
    rw [h]; exact hrev_lo.2
  have hW0_65_R2 : ∀ q ∈ slice Wlo 0 65, sR2.basis q = s0.basis q := fun q hq => by
    rw [hsplit065, List.mem_append] at hq
    rcases hq with hq | hq
    · exact (regValue_eq_iff (slice Wlo 0 32) sR2.basis s0.basis).mp hW0_32_R2 q hq
    · exact (regValue_eq_iff (slice Wlo 32 65) sR2.basis s0.basis).mp hW32_65_R2 q hq
  have hp4R_0 : AllZero p4R sR2.basis := fun w hw => by
    have hwm : w = kbh32 ∨ w ∈ pRev := by
      have h := (release1_perm kbh32 _).2.subset hw
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (hp2R_perm.subset (hra2.2.2.subset ((release_perm cs31R p3R).2.subset h)))
    rcases hwm with rfl | hwp
    · exact hkbh_R2
    · rw [hfrR w (not_mem_of_nodup_count_two (((hpermR.trans hp41_perm).append_left _).nodup_iff.mpr hnd_p37) (fun q => by
        have h := count_slice_le Wlo 0 65 q; simp only [List.count_append, count_cons_eq, List.count_nil]; clear * - h; omega) hwp)]
      exact hzR0 w hwp
  exact ⟨by rw [hR2.1, hR1.1], hp4R_perm, hp4R_0, hW0_65_R2, hfrR⟩
end ECDSAAdd.Entrant.W4_Toom4_Sem7b
end

section
-- Section: W4_Toom4_Sem7b
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Sem7b`: Complete Section 7 Fold (`FoldFwd`/`FoldRev`), `fold_qprog_roundtrip`,
  9-Stage `buildToom4Core`, `coreO24_Toom4_spec`, and `squareToom4_oddNC`

Zero `sorry`, zero `axiom`, zero `native_decide`, zero gate-list `decide`, zero `generalize` over `run`,
strict `-s 6144 -DwarningAsError=true`.
Exports everything in `namespace ECDSAAdd.Entrant.W4_Toom4_Sem7b` (transitively importing
`W4_Toom4_Sem7b_Base`, `W4_Toom4_Sem7b_Fold`, `W4_Toom4_Sem7b_Fold2`).
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem7b

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

attribute [local irreducible]
  ECDSAAdd.run
  addKBC addKBCRev subKBC subKBCRev addGidney subGidney addGidneyOpt subGidneyOpt notReg
  buildSPosV2 unbuildSPosV2_0T buildU unbuildU carryOut3Bit propKbcLoop propKbcRevLoop
  dec1Kbank addFlagConstK subFlagConstK carryOutFlagConstK fusedBhiNormFwd fusedBhiNormRev
  alloc alloc1 alloc2 alloc3 alloc5 release release1
  qprogTqCtrl toom4LeavesMake toom4LeavesClear toom4InterpFwd toom4InterpRev
  toom4CascadeFwd toom4CascadeRev

/-! ## Section 4: Structural Decomposition of `toom4FoldFwd` and `toom4FoldRev` -/

theorem toom4FoldFwd_decomp (I : InterpRegs) (C : CascadeState) (propBanks : Nat)
    (keepBlocks : Bool) (pool : Pool) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
               slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let (p1, o1, pool1) := foldF1Fwd Whi H pool
    let Wlo := o1.w0 :: o1.w1l :: o1.w2l :: Whi
    let (p2, o2, pool2) := foldF2Fwd H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 pool1
    let Q := slice H 224 256 ++ [o2.q32]
    let (p3a, o3a, pool3a) := foldF3aFwd Wlo Q pool2
    let (p3b, o3b, pool3b) := foldF3bFwd Wlo o3a.bHi o3a.u66 propBanks pool3a
    let (p4, normSt, pool4) := fusedBhiNormFwd Wlo o3a.bHi pool3b
    let F : FoldState :=
      ⟨Whi, Wlo, H, Q, o1.w0, o1.w1l, o1.w2l, o1.b1, o1.b2, o1.b3, o1.b4, o1.b5,
       o1.kf1, o1.kf2, o1.kf3, o1.kf4, o1.kf5,
       o2.c22p, o2.kF2, o2.q32,
       o3a.u1, o3a.u2, o3a.u3, o3a.u4, o3a.u5, o3a.bHi, o3a.u66,
       propBanks, o3b.kPropBanks, o3b.propPos, o3b.curPropC, normSt⟩
    toom4FoldFwd I C propBanks keepBlocks pool = (p1 ++ p2 ++ p3a ++ p3b ++ p4, F, pool4) := by
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  unfold toom4FoldFwd foldF1Fwd foldF2Fwd foldF3aFwd foldF3bFwd
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 pool) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨b1, p1⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p1) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf1, kf1, p2⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p2) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨b2, p3⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p3) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf2, kf2, p4⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p4) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨b3, p5⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p5) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf3, kf3, p6⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p6) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨b4, p7⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p7) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf4, kf4, p8⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc3 p8) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨w0, w1l, w2l, p9⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  set Wlo := w0 :: w1l :: w2l :: Whi
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p9) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨b5, p10⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBC (slice H 0 256) (slice Wlo 0 256) none (some b5) p10) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf5, kf5, p11⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (buildSPosV2 H b1 b2 b3 b4 b5 p11) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pSpB, stSp, p12⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p12) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨c22p, p13⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p13) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨kF2, p13a⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 9 p13a) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs9a, p13b⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 11 (release cs9a p13b)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs11a, p14⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp (release cs11a p14)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pSpU, p16⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p16) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨q32, p17⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  set Q := slice H 224 256 ++ [q32]
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 10 p17) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs10, p18⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc5 (release cs10 p18)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨u1, u2, u3, u4, u5, p23⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc2 p23) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨bHi, u66, p24⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 33 p24) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs33, p25⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p25) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨neg, p26⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (propKbcLoop propBanks Wlo 66 u66 bHi (release cs33 (release1 neg p26))) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pProp1, kPropBanks, propPos, curPropC, p34⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (if propPos < 256 then
          let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
          (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
        else ([], p34)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pProp2, p35⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (fusedBhiNormFwd Wlo bHi p35) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pNorm, normSt, p44⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  refine Prod.ext ?_ rfl
  simp only [H, Wlo, Q, List.append_assoc]

theorem toom4FoldRev_decomp (F : FoldState) (pool : Pool)
    (hWlo : F.W_lo = F.w0 :: F.w1_l :: F.w2_l :: F.W_hi253)
    (hQ : F.Q = slice F.H 224 256 ++ [F.q32]) :
    let o1 : F1Out := ⟨F.w0, F.w1_l, F.w2_l, F.b1, F.b2, F.b3, F.b4, F.b5, F.kf1, F.kf2, F.kf3, F.kf4, F.kf5⟩
    let o2 : F2Out := ⟨F.c22p, F.kF2, F.q32⟩
    let o3a : F3aOut := ⟨F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66⟩
    let o3b : F3bOut := ⟨F.kPropBanks, F.propPos, F.curPropC⟩
    let (p4R, p5) := fusedBhiNormRev F.W_lo F.bHi F.normSt pool
    let (p3bR, p9) := foldF3bRev F.W_lo F.bHi o3b p5
    let (p3aR, p19) := foldF3aRev F.W_lo F.Q o3a p9
    let (p2R, p27) := foldF2Rev F.H F.b1 F.b2 F.b3 F.b4 F.b5 o2 p19
    let (p1R, p37) := foldF1Rev F.W_hi253 F.H o1 p27
    toom4FoldRev F pool = (p4R ++ p3bR ++ p3aR ++ p2R ++ p1R, p37) := by
  unfold toom4FoldRev foldF3bRev foldF3aRev foldF2Rev foldF1Rev
  simp only []
  (obtain ⟨_r, _h⟩ : ∃ z, (fusedBhiNormRev F.W_lo F.bHi F.normSt pool) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pNormR, p1⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (if F.propPos < 256 then dec1Kbank (slice F.W_lo F.propPos 256) F.curPropC (some F.bHi) p1 else ([], p1)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pDec, p8a⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (propKbcRevLoop F.W_lo F.kPropBanks.reverse p8a) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pBkR, p9⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 33 p9) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs33, p10⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc1 p10) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨neg, p11⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 10 (release [F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] (release cs33 (release1 neg p11)))) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs10, p22⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (buildSPosV2 F.H F.b1 F.b2 F.b3 F.b4 F.b5 (release1 F.q32 (release cs10 p22))) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pSpB, stSp, p24⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 11 p24) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs11b, p24a⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (alloc 9 (release cs11b p24a)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨cs9b, p25⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (unbuildSPosV2_0T F.H F.b1 F.b2 F.b3 F.b4 F.b5 stSp (release1 F.c22p (release1 F.kF2 (release cs9b p25)))) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pSpU, p27⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  rw [← hWlo, ← hQ]
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBCRev (slice F.H 0 256) (slice F.W_lo 0 256) F.kf5 none (some F.b5) p27) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf5R, p28⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBCRev (slice F.H 0 252) (slice F.W_hi253 1 253) F.kf4 none (some F.b4) (release [F.w0, F.w1_l, F.w2_l] (release1 F.b5 p28))) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf4R, p30⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (subKBCRev (slice F.H 0 250) (slice F.W_hi253 3 253) F.kf3 none (some F.b3) (release1 F.b4 p30)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf3R, p32⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBCRev (slice F.H 0 246) (slice F.W_hi253 7 253) F.kf2 none (some F.b2) (release1 F.b3 p32)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf2R, p34⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  (obtain ⟨_r, _h⟩ : ∃ z, (addKBCRev (slice F.H 0 224) (slice F.W_hi253 29 253) F.kf1 none (some F.b1) (release1 F.b2 p34)) = z := ⟨_, rfl⟩; rw [_h]; rcases _r with ⟨pf1R, p36⟩; dsimp (config := { etaStruct := .none }) only; clear _h)
  refine Prod.ext ?_ rfl
  simp only [List.append_assoc]
/-! ## Section 5: `toom4FoldFwd_spec` & `toom4FoldRev_spec` -/

attribute [local irreducible]
  foldF1Fwd foldF2Fwd foldF3aFwd foldF3bFwd foldF3cFwd
  foldF1Rev foldF2Rev foldF3aRev foldF3bRev foldF3cRev

private theorem fold_F3_combine_tail {Wlo_s Q w5 U : Nat}
    (hW : Wlo_s < 2 ^ 256) (hQ : Q ≤ secpC + 1) (hw5 : w5 < 2 ^ 66) (hU : U ≤ 1)
    (hEq66 : Wlo_s % 2 ^ 66 + secpC * Q = w5 + 2 ^ 66 * U) :
    let mid := Wlo_s / 2 ^ 66 + U
    let bHi := mid / 2 ^ 190
    let Wlo_s2 := w5 + (mid % 2 ^ 190) * 2 ^ 66
    Wlo_s + secpC * Q = Wlo_s2 + 2 ^ 256 * bHi ∧
    bHi ≤ 1 ∧ Wlo_s2 < 2 ^ 256 ∧
    (bHi = 1 → Wlo_s2 < 2 ^ 65 ∧ Wlo_s2 + secpC < 2 ^ 65) ∧
    Wlo_s2 + bHi * secpC < 2 ^ 256 := by
  dsimp only
  have hCQ : secpC * Q < 2 ^ 65 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left secpC hQ) (by decide : secpC * (secpC + 1) < 2 ^ 65)
  have hCQ_add : secpC * Q + secpC < 2 ^ 65 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left secpC hQ) secpC)
      (by decide : secpC * (secpC + 1) + secpC < 2 ^ 65)
  have hWdiv : Wlo_s / 2 ^ 66 < 2 ^ 190 := by
    have : Wlo_s < 2 ^ 190 * 2 ^ 66 := by rw [show (2 : Nat) ^ 190 * 2 ^ 66 = 2 ^ 256 by decide]; exact hW
    exact Nat.div_lt_of_lt_mul this
  have hmid_lt : Wlo_s / 2 ^ 66 + U < 2 * 2 ^ 190 := by clear * - hWdiv hU; omega
  have hbHi : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 ≤ 1 := by
    have h1 : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 < 2 := Nat.div_lt_of_lt_mul hmid_lt
    clear * - h1; omega
  have hWlo_s2 : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < 2 ^ 256 := by
    have hm : (Wlo_s / 2 ^ 66 + U) % 2 ^ 190 < 2 ^ 190 := Nat.mod_lt _ (Nat.two_pow_pos 190)
    have hpow : 2 ^ 190 * 2 ^ 66 = 2 ^ 256 := by decide
    have h1 : ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190 + 1) * 2 ^ 66 ≤ 2 ^ 190 * 2 ^ 66 :=
      Nat.mul_le_mul_right _ hm
    clear * - hw5 h1 hpow; omega
  have hEq256 : Wlo_s + secpC * Q =
      (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + 2 ^ 256 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by
    have hWs := Nat.mod_add_div Wlo_s (2 ^ 66)
    have hms := Nat.mod_add_div (Wlo_s / 2 ^ 66 + U) (2 ^ 190)
    have h256 : 2 ^ 66 * 2 ^ 190 = 2 ^ 256 := by decide
    calc Wlo_s + secpC * Q
        = (Wlo_s % 2 ^ 66 + 2 ^ 66 * (Wlo_s / 2 ^ 66)) + secpC * Q := by rw [hWs]
      _ = (Wlo_s % 2 ^ 66 + secpC * Q) + 2 ^ 66 * (Wlo_s / 2 ^ 66) := by ring
      _ = (w5 + 2 ^ 66 * U) + 2 ^ 66 * (Wlo_s / 2 ^ 66) := by rw [hEq66]
      _ = w5 + 2 ^ 66 * (Wlo_s / 2 ^ 66 + U) := by ring
      _ = w5 + 2 ^ 66 * ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190 + 2 ^ 190 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190)) := by rw [hms]
      _ = (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + (2 ^ 66 * 2 ^ 190) * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by ring
      _ = (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + 2 ^ 256 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by rw [h256]
  have himp : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 = 1 →
      w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < 2 ^ 65 ∧
      w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 + secpC < 2 ^ 65 := fun hb1 => by
    rw [hb1, Nat.mul_one] at hEq256
    have hlt : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < secpC * Q := by clear * - hEq256 hW; omega
    exact ⟨Nat.lt_trans hlt hCQ, by clear * - hlt hCQ_add; omega⟩
  have hlt3 : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 + (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 * secpC < 2 ^ 256 := by
    by_cases hb1 : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 = 1
    · rw [hb1, Nat.one_mul]; exact Nat.lt_trans (himp hb1).2 (by decide)
    · have hb0 : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 = 0 := by clear * - hbHi hb1; omega
      rw [hb0, Nat.zero_mul, Nat.add_zero]; exact hWlo_s2
  exact ⟨hEq256, hbHi, hWlo_s2, himp, hlt3⟩

/-- Exact reverse continuation predicate for `toom4FoldRev` following `toom4FoldFwd`. -/
def FoldRevReady (I : InterpRegs) (C : CascadeState) (F : FoldState) (pIn pOut : Pool)
    (s0 s1 : State) : Prop :=
  let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ Whi ++ H ++ pIn, q ∉ pOut → s2.basis q = s1.basis q) →
    let resR := toom4FoldRev F pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ Whi ++ H, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ Whi ++ H ++ pIn → s3.basis q = s2.basis q

section FoldSpecSec
attribute [local irreducible] toom4FoldFwd toom4FoldRev

/-- Complete forward + reverse continuation specification of `toom4FoldFwd` (Steps F1–F4). -/
theorem toom4FoldFwd_spec [Sem56Iface]
    (I : InterpRegs) (C : CascadeState)
    (propBanks : Nat) (keepBlocks : Bool) (pool : Pool)
    (hWhi : (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64).length = 253)
    (hH : (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
           slice I.c5Hi 0 63 ++ slice C.c6 0 128).length = 256)
    (hpb : propBanks ≤ 4) (hpoolLen : 75 ≤ pool.length)
    (hnd : ((slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64) ++
            (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128) ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
               slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let res := toom4FoldFwd I C propBanks keepBlocks pool
    let F := res.2.1
    let p40 := res.2.2
    let s1 := run res.1 mF s0
    F.W_lo.length = 256 ∧
    23 ≤ p40.length ∧
    (∀ q ∈ F.W_lo, q ∈ Whi ++ pool) ∧
    (∀ q ∈ p40, q ∈ pool) ∧
    (F.W_lo ++ p40).Nodup ∧
    s1.phase = s0.phase ∧
    regValue F.W_lo s1.basis = (1 + 8 * regValue Whi s0.basis + 2 ^ 256 * regValue H s0.basis + secpC) % p ∧
    AllZero p40 s1.basis ∧
    (∀ q, q ∉ Whi ++ H ++ pool → s1.basis q = s0.basis q) ∧
    FoldRevReady I C F pool p40 s0 s1 := by
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  have hdec := toom4FoldFwd_decomp I C propBanks keepBlocks pool
  dsimp (config := { etaStruct := .none }) only at hdec
  rcases hf1 : foldF1Fwd Whi H pool with ⟨p1, o1, pool1⟩
  rw [hf1] at hdec; dsimp (config := { etaStruct := .none }) only at hdec
  set Wlo := o1.w0 :: o1.w1l :: o1.w2l :: Whi
  rcases hf2 : foldF2Fwd H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 pool1 with ⟨p2, o2, pool2⟩
  rw [hf2] at hdec; dsimp (config := { etaStruct := .none }) only at hdec
  set Q := slice H 224 256 ++ [o2.q32]
  rcases hf3a : foldF3aFwd Wlo Q pool2 with ⟨p3a, o3a, pool3a⟩
  rw [hf3a] at hdec; dsimp (config := { etaStruct := .none }) only at hdec
  rcases hf3b : foldF3bFwd Wlo o3a.bHi o3a.u66 propBanks pool3a with ⟨p3b, o3b, pool3b⟩
  rw [hf3b] at hdec; dsimp (config := { etaStruct := .none }) only at hdec
  rcases hf4 : fusedBhiNormFwd Wlo o3a.bHi pool3b with ⟨p4, normSt, pool4⟩
  rw [hf4] at hdec; dsimp (config := { etaStruct := .none }) only at hdec
  set F : FoldState :=
    ⟨Whi, Wlo, H, Q, o1.w0, o1.w1l, o1.w2l, o1.b1, o1.b2, o1.b3, o1.b4, o1.b5,
     o1.kf1, o1.kf2, o1.kf3, o1.kf4, o1.kf5,
     o2.c22p, o2.kF2, o2.q32,
     o3a.u1, o3a.u2, o3a.u3, o3a.u4, o3a.u5, o3a.bHi, o3a.u66,
     propBanks, o3b.kPropBanks, o3b.propPos, o3b.curPropC, normSt⟩
  dsimp (config := { etaStruct := .none }) only
  rw [hdec]
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨m1, m2, m3a, m3b, m4, hrunB⟩ := run_append5 p1 p2 p3a p3b p4 mF s0
  rw [hrunB]
  -- Stage 1: F1
  have hF1 := foldF1_spec Whi H pool hWhi hH hpoolLen hnd s0 m1 hpool
  rw [hf1] at hF1; dsimp only at hF1
  set s1 := run p1 m1 s0
  have hWlo_len : Wlo.length = 256 := by simp [Wlo, hWhi]
  have hnd1 : (Whi ++ H ++ o1.wires ++ pool1).Nodup := by
    have hp : List.Perm (Whi ++ H ++ o1.wires ++ pool1) (Whi ++ H ++ pool) := by
      simpa only [List.append_assoc] using hF1.2.1.append_left (Whi ++ H)
    exact hp.nodup_iff.mpr hnd
  have hH_s1 : ∀ q ∈ H, s1.basis q = s0.basis q := fun q hq =>
    hF1.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd1 (fun w => by simp only [List.count_append]; clear * -; omega) hq)
  have hH_val_s1 : regValue H s1.basis = regValue H s0.basis := regValue_congr H _ _ hH_s1
  -- Stage 2: F2
  have hnd_f2 : (H ++ [o1.b1, o1.b2, o1.b3, o1.b4, o1.b5] ++ pool1).Nodup :=
    nodup_of_count_le hnd1 (fun w => by
      simp only [F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hF2 := foldF2_spec H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 pool1 hH (by have := hF1.1; omega) hnd_f2 s1 m2 hF1.2.2.2.1
  rw [hf2] at hF2; dsimp only at hF2
  set s2 := run p2 m2 s1
  have hnd2 : (Whi ++ H ++ o1.wires ++ o2.wires ++ pool2).Nodup := by
    have hp : List.Perm (Whi ++ H ++ o1.wires ++ o2.wires ++ pool2) (Whi ++ H ++ o1.wires ++ pool1) := by
      simpa only [List.append_assoc] using hF2.2.1.append_left (Whi ++ H ++ o1.wires)
    exact hp.nodup_iff.mpr hnd1
  have hQ_len : Q.length = 33 := by
    rw [List.length_append, slice_length_of_le H 224 256 (by rw [hH])]; rfl
  have hWlo_s2 : ∀ q ∈ Wlo, s2.basis q = s1.basis q := fun q hq =>
    hF2.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd2 (fun w => by
      have h1 := count_slice_le H 224 256 w
      simp only [Wlo, F1Out.wires, F2Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega) hq)
  have hWlo_val_s2 : regValue Wlo s2.basis = regValue Wlo s1.basis := regValue_congr Wlo _ _ hWlo_s2
  have hQ_pos : 1 ≤ regValue Q s2.basis := by
    have h1 := hF1.2.2.2.2.2.2.1; have h2 := hF2.2.2.2.2.2.1
    rw [hH_val_s1] at h2
    have : (1 : Int) ≤ (regValue Q s2.basis : Int) := by rw [h2]; linarith
    exact_mod_cast this
  have hQ_eq_F1 : 1 + 8 * regValue Whi s0.basis + secpC * regValue H s0.basis =
      regValue Wlo s1.basis + 2 ^ 256 * (regValue Q s2.basis - 1) := by
    have h1 := hF1.2.2.2.2.2.1; have h2 := hF2.2.2.2.2.2.1
    rw [hH_val_s1] at h2
    have key : ((1 + 8 * regValue Whi s0.basis + secpC * regValue H s0.basis : Nat) : Int) =
        ((regValue Wlo s1.basis + 2 ^ 256 * (regValue Q s2.basis - 1) : Nat) : Int) := by
      rw [h1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hQ_pos, h2]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
    exact_mod_cast key
  have hQ_le_c : regValue Q s2.basis ≤ secpC + 1 := by
    have h1 := hF1.2.2.2.2.2.2.2.1; have h2 := hF2.2.2.2.2.2.1
    rw [hH_val_s1] at h2
    have : ((regValue Q s2.basis : Nat) : Int) ≤ (secpC : Int) + 1 := by rw [h2]; linarith
    exact_mod_cast this
  -- Stage 3a: F3a
  have hnd_f3a : (Wlo ++ Q ++ pool2).Nodup :=
    nodup_of_count_le hnd2 (fun w => by
      have h1 := count_slice_le H 224 256 w
      simp only [Wlo, Q, F1Out.wires, F2Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega)
  have hF3a := foldF3a_spec Wlo Q pool2 hWlo_len hQ_len (by have := hF2.1; have := hF1.1; omega) hnd_f3a s2 m3a hF2.2.2.2.1 hQ_le_c
  rw [hf3a] at hF3a; dsimp only at hF3a
  set s3a := run p3a m3a s2
  have hnd3a : (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ pool3a).Nodup := by
    have hp : List.Perm (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ pool3a)
        (Whi ++ H ++ o1.wires ++ o2.wires ++ pool2) := by
      simpa only [List.append_assoc] using hF3a.2.1.append_left (Whi ++ H ++ o1.wires ++ o2.wires)
    exact hp.nodup_iff.mpr hnd2
  -- Stage 3b: F3b
  have hnd_f3b : (Wlo ++ [o3a.bHi, o3a.u66] ++ pool3a).Nodup :=
    nodup_of_count_le hnd3a (fun w => by
      simp only [Wlo, F1Out.wires, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hF3b := foldF3b_spec Wlo o3a.bHi o3a.u66 propBanks pool3a hWlo_len hpb hF3a.1 hnd_f3b s3a m3b
    hF3a.2.2.2.1 hF3a.2.2.2.2.2.1
  rw [hf3b] at hF3b; dsimp only at hF3b
  set s3b := run p3b m3b s3a
  have hnd3b : (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b).Nodup := by
    have hp : List.Perm (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b)
        (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ pool3a) := by
      simpa only [List.append_assoc] using hF3b.2.1.append_left (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires)
    exact hp.nodup_iff.mpr hnd3a
  -- Arithmetic combination of F3a + F3b!
  set Uval := (s3a.basis o3a.u66).toNat
  set Wlo_s := regValue Wlo s2.basis
  set w5 := regValue (slice Wlo 0 66) s3a.basis
  have hWlo_s_lt : Wlo_s < 2 ^ 256 := by simpa [Wlo_s, hWlo_len] using regValue_lt Wlo s2.basis
  have hw5_lt : w5 < 2 ^ 66 := by
    simpa [w5, slice_length_of_le Wlo 0 66 (by rw [hWlo_len]; decide)] using regValue_lt (slice Wlo 0 66) s3a.basis
  have hU_le : Uval ≤ 1 := Bool.toNat_le _
  have hW66_s3a : regValue (slice Wlo 66 256) s3a.basis = regValue (slice Wlo 66 256) s2.basis :=
    regValue_congr (slice Wlo 66 256) s3a.basis s2.basis (fun q hq => hF3a.2.2.2.2.1 q
      (not_mem_of_nodup_count_two hnd3a (fun w => by
        have hsp : Wlo.count w = (slice Wlo 0 66).count w + (slice Wlo 66 256).count w := by
          have h1 := slice_append_split Wlo 0 66 256 (by decide) (by decide)
          have h2 : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
          rw [h2] at h1; rw [← List.count_append, ← h1]
        have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by
          simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
        simp only [List.count_append]; clear * - hsp hWlo_c; omega) hq))
  have hW0_66_s3b : ∀ q ∈ slice Wlo 0 66, s3b.basis q = s3a.basis q := fun q hq =>
    hF3b.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd3b (fun w => by
      have hsp : Wlo.count w = (slice Wlo 0 66).count w + (slice Wlo 66 256).count w := by
        have h1 := slice_append_split Wlo 0 66 256 (by decide) (by decide)
        have h2 : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
        rw [h2] at h1; rw [← List.count_append, ← h1]
      have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by
        simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
      have hb_c : ([o3a.bHi] : List Wire).count w ≤ o3a.wires.count w := by
        simp only [F3aOut.wires, count_cons_eq, List.count_nil]; clear * -; omega
      simp only [List.count_append]; clear * - hsp hWlo_c hb_c; omega) hq)
  have hWdiv66 : regValue (slice Wlo 66 256) s2.basis = Wlo_s / 2 ^ 66 := by
    rw [slice_eq_drop Wlo 66 256 (by rw [hWlo_len]), regValue_drop_eq]
  have hW66_256_s3b : regValue (slice Wlo 66 256) s3b.basis = (Wlo_s / 2 ^ 66 + Uval) % 2 ^ 190 := by
    rw [hF3b.2.2.2.2.2.1, hW66_s3a, hWdiv66]
  have hbHi_s3b : (s3b.basis o3a.bHi).toNat = (Wlo_s / 2 ^ 66 + Uval) / 2 ^ 190 := by
    rw [hF3b.2.2.2.2.2.2.1, hW66_s3a, hWdiv66]
    have hdiv_lt : Wlo_s / 2 ^ 66 < 2 ^ 190 := by
      have : Wlo_s < 2 ^ 190 * 2 ^ 66 := by rw [show (2 : Nat) ^ 190 * 2 ^ 66 = 2 ^ 256 by decide]; exact hWlo_s_lt
      exact Nat.div_lt_of_lt_mul this
    exact decide_le_toNat_eq_div hdiv_lt (Nat.lt_of_le_of_lt hU_le (by decide))
  have hWlo_s3b : regValue Wlo s3b.basis = w5 + ((Wlo_s / 2 ^ 66 + Uval) % 2 ^ 190) * 2 ^ 66 := by
    have hfull : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
    have hsp := regValue_slice_split Wlo 0 66 256 (by decide) (by decide) (by rw [hWlo_len]) s3b.basis
    rw [hfull] at hsp
    rw [hsp, regValue_congr (slice Wlo 0 66) s3b.basis s3a.basis hW0_66_s3b, hW66_256_s3b, Nat.mul_comm]
  have hTail := fold_F3_combine_tail hWlo_s_lt hQ_le_c hw5_lt hU_le hF3a.2.2.2.2.2.2.1
  -- Stage 4: F4 (`fusedBhiNorm`)
  have hnd_f4 : (o3a.bHi :: (Wlo ++ pool3b)).Nodup :=
    nodup_of_count_le hnd3b (fun w => by
      simp only [Wlo, F1Out.wires, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hF4 := Sem56Iface.fusedBhiNorm_spec Wlo o3a.bHi pool3b hWlo_len hF3b.1 hnd_f4 s3b m4 hF3b.2.2.2.1
    (fun hb => by rw [hWlo_s3b]; exact (hTail.2.2.2.1 (by rw [← hbHi_s3b, hb]; rfl)).2)
  rw [hf4] at hF4; dsimp only at hF4
  set s4 := run p4 m4 s3b
  -- Pool subset & nodup facts
  have hperm_pool3b_sub : ∀ q ∈ pool3b, q ∈ pool := fun q hq =>
    hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _
      (hF3a.2.1.subset (List.mem_append_right _ (hF3b.2.1.subset (List.mem_append_right _ hq)))))))
  have hp4_sub : ∀ q ∈ pool4, q ∈ pool := fun q hq => hperm_pool3b_sub q (hF4.2.1 q hq)
  have hWlo_sub : ∀ q ∈ Wlo, q ∈ Whi ++ pool := fun q hq => by
    simp only [Wlo, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact List.mem_append_right _ (hF1.2.1.subset (by simp [F1Out.wires]))
    · exact List.mem_append_right _ (hF1.2.1.subset (by simp [F1Out.wires]))
    · exact List.mem_append_right _ (hF1.2.1.subset (by simp [F1Out.wires]))
    · exact List.mem_append_left _ hq
  have hWlo_p4_nd : (Wlo ++ pool4).Nodup :=
    nodup_of_count_le (List.nodup_cons.mp hnd_f4).2 (fun w => by
      have h1 := count_le_of_nodup_subset hF4.2.2.1 hF4.2.1 w
      simp only [List.count_append]; clear * - h1; omega)
  have hWlo_s4 : regValue Wlo s4.basis = (1 + 8 * regValue Whi s0.basis + 2 ^ 256 * regValue H s0.basis + secpC) % p := by
    rw [hF4.2.2.2.2.1, hWlo_s3b, hbHi_s3b]
    exact fold_end_to_end_v2_mod_p (regValue Whi s0.basis) (regValue H s0.basis) Wlo_s (regValue Q s2.basis - 1)
      (w5 + ((Wlo_s / 2 ^ 66 + Uval) % 2 ^ 190) * 2 ^ 66) ((Wlo_s / 2 ^ 66 + Uval) / 2 ^ 190)
      (by rw [hWlo_val_s2]; exact hQ_eq_F1) (by rw [Nat.sub_add_cancel hQ_pos]; exact hTail.1)
  have hfr_all : ∀ q, q ∉ Whi ++ H ++ pool → s4.basis q = s0.basis q := fun q hq => by
    have hq_Wlo : q ∉ Wlo := fun hm => hq (by
      rcases List.mem_append.mp (hWlo_sub q hm) with hm | hm
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_right _ hm)
    have hq_p3b : q ∉ pool3b := fun hm => hq (List.mem_append_right _ (hperm_pool3b_sub q hm))
    have hq_o1 : q ∉ o1.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_left _ hm)))
    have hq_o2 : q ∉ o2.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_left _ hm)))))
    have hq_o3a : q ∉ o3a.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_left _ hm)))))))
    have hq_o3b : q ∉ o3b.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_right _ (hF3b.2.1.subset (List.mem_append_left _ hm)))))))))
    have hq_H : q ∉ H := fun hm => hq (List.mem_append_left _ (List.mem_append_right _ hm))
    have hq_Whi : q ∉ Whi := fun hm => hq (List.mem_append_left _ (List.mem_append_left _ hm))
    have hq_Wlo_sl : ∀ a b, q ∉ slice Wlo a b := fun a b hm => hq_Wlo (mem_of_mem_slice hm)
    have hq_H_sl : ∀ a b, q ∉ slice H a b := fun a b hm => hq_H (mem_of_mem_slice hm)
    rw [hF4.2.2.2.2.2.2.1 q (by simp [hq_Wlo, hq_p3b]),
        hF3b.2.2.2.2.1 q (by simp [hq_Wlo_sl 66 256,
          show q ≠ o3a.bHi from fun h => hq_o3a (by subst h; simp [F3aOut.wires]), hq_o3b]),
        hF3a.2.2.2.2.1 q (by simp [hq_Wlo_sl 0 66, hq_o3a]),
        hF2.2.2.2.2.1 q (by simp [hq_H_sl 224 256, hq_o2]),
        hF1.2.2.2.2.1 q (by simp [hq_Whi, hq_o1])]
  refine ⟨hWlo_len, hF4.1, hWlo_sub, hp4_sub, hWlo_p4_nd,
    by rw [hF4.2.2.2.1, hF3b.2.2.1, hF3a.2.2.1, hF2.2.2.1, hF1.2.2.1],
    hWlo_s4, hF4.2.2.2.2.2.1, hfr_all, ?_⟩
  -- Reverse continuation `FoldRevReady`!
  intro pRev sR0 mR hpermR hzR0 hagr
  have hdecR := toom4FoldRev_decomp F pRev rfl rfl
  dsimp (config := { etaStruct := .none }) only at hdecR
  rcases hr4 : fusedBhiNormRev Wlo o3a.bHi normSt pRev with ⟨p4R, pR5⟩
  rw [hr4] at hdecR; dsimp (config := { etaStruct := .none }) only at hdecR
  rcases hr3b : foldF3bRev Wlo o3a.bHi o3b pR5 with ⟨p3bR, pR9⟩
  rw [hr3b] at hdecR; dsimp (config := { etaStruct := .none }) only at hdecR
  rcases hr3a : foldF3aRev Wlo Q o3a pR9 with ⟨p3aR, pR19⟩
  rw [hr3a] at hdecR; dsimp (config := { etaStruct := .none }) only at hdecR
  rcases hr2 : foldF2Rev H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 o2 pR19 with ⟨p2R, pR27⟩
  rw [hr2] at hdecR; dsimp (config := { etaStruct := .none }) only at hdecR
  rcases hr1 : foldF1Rev Whi H o1 pR27 with ⟨p1R, pR37⟩
  rw [hr1] at hdecR; dsimp (config := { etaStruct := .none }) only at hdecR
  rw [hdecR]
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨mR4, mR3b, mR3a, mR2, mR1, hrRunB⟩ := run_append5 p4R p3bR p3aR p2R p1R mR sR0
  rw [hrRunB]
  have hR0_all : ∀ q ∈ Whi ++ H ++ pool, sR0.basis q = s4.basis q := fun q hq => by
    by_cases hq4 : q ∈ pool4
    · rw [hzR0 q (hpermR.symm.subset hq4), hF4.2.2.2.2.2.1 q hq4]
    · exact hagr q hq hq4
  have hperm_3b_all : List.Perm (Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b) (Whi ++ H ++ pool) := by
    have h1 : List.Perm (o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b) pool := by
      have ha : List.Perm (o3b.wires ++ pool3b) pool3a := hF3b.2.1
      have hb : List.Perm (o3a.wires ++ (o3b.wires ++ pool3b)) pool2 :=
        (ha.append_left o3a.wires).trans hF3a.2.1
      have hc : List.Perm (o2.wires ++ (o3a.wires ++ (o3b.wires ++ pool3b))) pool1 :=
        (hb.append_left o2.wires).trans hF2.2.1
      have hd : List.Perm (o1.wires ++ (o2.wires ++ (o3a.wires ++ (o3b.wires ++ pool3b)))) pool :=
        (hc.append_left o1.wires).trans hF1.2.1
      simpa only [List.append_assoc] using hd
    simpa only [List.append_assoc] using h1.append_left (Whi ++ H)
  have hbHi_pool : o3a.bHi ∈ pool :=
    hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _
      (hF3a.2.1.subset (List.mem_append_left _ (by simp [F3aOut.wires]))))))
  -- Step R4 (fused reverse)
  have hR4 := hF4.2.2.2.2.2.2.2 pRev sR0 mR4 hpermR hzR0
    (hR0_all _ (List.mem_append_right _ hbHi_pool))
    (fun q hq => hR0_all q (by
      rcases List.mem_append.mp (hWlo_sub q hq) with hm | hm
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_right _ hm))
    (fun q hq _ => hR0_all q (List.mem_append_right _ (hperm_pool3b_sub q hq)))
  rw [hr4] at hR4; dsimp only at hR4
  set sR2 := run p4R mR4 sR0
  have hR2_s3b : ∀ q ∈ Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires,
      sR2.basis q = s3b.basis q := fun q hq => by
    by_cases hqW : q ∈ Wlo
    · exact (regValue_eq_iff Wlo sR2.basis s3b.basis).mp hR4.2.2.2.1 q hqW
    · have hq_not : q ∉ Wlo ++ pool3b := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hqW hm
        · exact not_mem_of_nodup_count_two hnd3b (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      rw [hR4.2.2.2.2 q hq_not, hR0_all q (hperm_3b_all.subset (List.mem_append_left _ hq)),
        hF4.2.2.2.2.2.2.1 q hq_not]
  -- Step R3b
  have hR3b := hF3b.2.2.2.2.2.2.2 pR5 sR2 mR3b hR4.2.1 hR4.2.2.1 (fun q hq => hR2_s3b q (by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · have hqW := mem_of_mem_slice hq
        simp only [Wlo, List.mem_cons] at hqW
        rcases hqW with rfl | rfl | rfl | hqW
        · simp [F1Out.wires]
        · simp [F1Out.wires]
        · simp [F1Out.wires]
        · simp [hqW]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [F3aOut.wires]
    · simp [hq]))
  rw [hr3b] at hR3b; dsimp only at hR3b
  set sR3 := run p3bR mR3b sR2
  have hR3_s3a : ∀ q ∈ slice Wlo 0 66 ++ Q ++ o3a.keptCore ++ [o3a.u66], sR3.basis q = s3a.basis q := fun q hq => by
    have hq_not_3b : q ∉ slice Wlo 66 256 ++ [o3a.bHi] ++ o3b.wires :=
      not_mem_of_nodup_count_two hnd3b (fun w => by
        have hsp : Wlo.count w = (slice Wlo 0 66).count w + (slice Wlo 66 256).count w := by
          have h1 := slice_append_split Wlo 0 66 256 (by decide) (by decide)
          have h2 : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
          rw [h2] at h1; rw [← List.count_append, ← h1]
        have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by
          simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
        have hQ_c : Q.count w ≤ H.count w + o2.wires.count w := by
          have h1 := count_slice_le H 224 256 w
          simp only [Q, F2Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - h1; omega
        have h3a_c : o3a.keptCore.count w + ([o3a.u66] : List Wire).count w + ([o3a.bHi] : List Wire).count w = o3a.wires.count w := by
          simp only [F3aOut.keptCore, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
        simp only [List.count_append] at h3a_c ⊢; clear * - hsp hWlo_c hQ_c h3a_c; omega) hq
    have hq_in2 : q ∈ Whi ++ H ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires := by
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · have hqW := mem_of_mem_slice hq
            simp only [Wlo, List.mem_cons] at hqW
            rcases hqW with rfl | rfl | rfl | hqW
            · simp [F1Out.wires]
            · simp [F1Out.wires]
            · simp [F1Out.wires]
            · simp [hqW]
          · rcases List.mem_append.mp hq with hq | hq
            · simp [mem_of_mem_slice hq]
            · simp only [List.mem_singleton] at hq; subst hq; simp [F2Out.wires]
        · simp only [F3aOut.keptCore, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [F3aOut.wires]
      · simp only [List.mem_singleton] at hq; subst hq; simp [F3aOut.wires]
    rw [hR3b.2.2.2.2.2 q hq_not_3b, hR2_s3b q hq_in2, hF3b.2.2.2.2.1 q hq_not_3b]
  -- Step R3a
  have hR3a := hF3a.2.2.2.2.2.2.2 pR9 sR3 mR3a hR3b.2.1 hR3b.2.2.1 hR3b.2.2.2.1 hR3_s3a
  rw [hr3a] at hR3a; dsimp only at hR3a
  set sR4 := run p3aR mR3a sR3
  have hR4_s2 : ∀ q ∈ Whi ++ H ++ o1.wires ++ o2.wires, sR4.basis q = s2.basis q := fun q hq => by
    by_cases hqW : q ∈ Wlo
    · by_cases hq66 : q ∈ slice Wlo 0 66
      · exact hR3a.2.2.2.1 q hq66
      · have hq_66_256 : q ∈ slice Wlo 66 256 := by
          have hfull : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
          rw [← hfull, slice_append_split Wlo 0 66 256 (by decide) (by decide)] at hqW
          rcases List.mem_append.mp hqW with hm | hm
          · exact False.elim (hq66 hm)
          · exact hm
        have hq_not_3a : q ∉ slice Wlo 0 66 ++ o3a.wires := fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hq66 hm
          · exact not_mem_of_nodup_count_two hnd3a (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
        rw [hR3a.2.2.2.2 q hq_not_3a, hR3b.2.2.2.2.1 q hq_66_256, hF3a.2.2.2.2.1 q hq_not_3a]
    · have hq_not_3a : q ∉ slice Wlo 0 66 ++ o3a.wires := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hqW (mem_of_mem_slice hm)
        · exact not_mem_of_nodup_count_two hnd3a (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      have hq_not_3b : q ∉ slice Wlo 66 256 ++ [o3a.bHi] ++ o3b.wires := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hqW (mem_of_mem_slice hm)
          · exact not_mem_of_nodup_count_two hnd3a (fun w => by
              simp only [F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq hm
        · exact not_mem_of_nodup_count_two hnd3b (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      rw [hR3a.2.2.2.2 q hq_not_3a, hR3b.2.2.2.2.2 q hq_not_3b,
          hR2_s3b q (List.mem_append_left _ (List.mem_append_left _ hq)),
          hF3b.2.2.2.2.1 q hq_not_3b, hF3a.2.2.2.2.1 q hq_not_3a]
  -- Step R2
  have hR2 := hF2.2.2.2.2.2.2 pR19 sR4 mR2 hR3a.2.1 hR3a.2.2.1 (fun q hq => hR4_s2 q (by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · simp [mem_of_mem_slice hq]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [F1Out.wires]
    · simp [hq]))
  rw [hr2] at hR2; dsimp only at hR2
  set sR5 := run p2R mR2 sR4
  have hR5_s1 : ∀ q ∈ Whi ++ H ++ o1.wires, sR5.basis q = s1.basis q := fun q hq => by
    by_cases hq224 : q ∈ slice H 224 256
    · exact hR2.2.2.2.1 q hq224
    · have hq_not_f2 : q ∉ slice H 224 256 ++ o2.wires := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hq224 hm
        · exact not_mem_of_nodup_count_two hnd2 (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      rw [hR2.2.2.2.2 q hq_not_f2, hR4_s2 q (List.mem_append_left _ hq), hF2.2.2.2.2.1 q hq_not_f2]
  -- Step R1
  have hR1 := hF1.2.2.2.2.2.2.2.2 pR27 sR5 mR1 hR2.2.1 hR2.2.2.1 hR5_s1
  rw [hr1] at hR1; dsimp only at hR1
  set sR6 := run p1R mR1 sR5
  have hWhiH_rest : ∀ q ∈ Whi ++ H, sR6.basis q = s0.basis q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact (regValue_eq_iff Whi sR6.basis s0.basis).mp hR1.2.2.2.1 q hq
    · rw [hR1.2.2.2.2 q (not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append]; clear * -; omega) hq),
          hR5_s1 q (by simp [hq]), hH_s1 q hq]
  refine ⟨by rw [hR1.1, hR2.1, hR3a.1, hR3b.1, hR4.1], hR1.2.1, hR1.2.2.1, hWhiH_rest, ?_⟩
  intro q hq
  have hq_Wlo : q ∉ Wlo := fun hm => hq (by
    rcases List.mem_append.mp (hWlo_sub q hm) with hm | hm
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
    · exact List.mem_append_right _ hm)
  have hq_Whi : q ∉ Whi := fun hm => hq (List.mem_append_left _ (List.mem_append_left _ hm))
  have hq_H : q ∉ H := fun hm => hq (List.mem_append_left _ (List.mem_append_right _ hm))
  have hq_pool : q ∉ pool := fun hm => hq (List.mem_append_right _ hm)
  have hq_o2 : q ∉ o2.wires := fun hm => hq_pool (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_left _ hm))))
  have hq_o3a : q ∉ o3a.wires := fun hm => hq_pool (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_left _ hm))))))
  have hq_bHi : q ≠ o3a.bHi := fun h => hq_o3a (by subst h; simp [F3aOut.wires])
  have hq_o3b : q ∉ o3b.wires := fun hm => hq_pool (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_right _ (hF3b.2.1.subset (List.mem_append_left _ hm))))))))
  have hq_p3b : q ∉ pool3b := fun hm => hq_pool (hperm_pool3b_sub q hm)
  have hq_Wlo_sl : ∀ a b, q ∉ slice Wlo a b := fun a b hm => hq_Wlo (mem_of_mem_slice hm)
  have hq_H_sl : ∀ a b, q ∉ slice H a b := fun a b hm => hq_H (mem_of_mem_slice hm)
  rw [hR1.2.2.2.2 q (by simp [hq_Whi, hq_pool]),
      hR2.2.2.2.2 q (by simp [hq_H_sl 224 256, hq_o2]),
      hR3a.2.2.2.2 q (by simp [hq_Wlo_sl 0 66, hq_o3a]),
      hR3b.2.2.2.2.2 q (by simp [hq_Wlo_sl 66 256, hq_bHi, hq_o3b]),
      hR4.2.2.2.2 q (by simp [hq_Wlo, hq_p3b])]
end FoldSpecSec

/-- Standalone reverse theorem `toom4FoldRev_spec` directly applying `FoldRevReady`. -/
theorem toom4FoldRev_spec (I : InterpRegs) (C : CascadeState) (F : FoldState)
    (pIn pOut pRev : Pool) (s0 s1 s2 : State) (mR : List Bool)
    (hReady : FoldRevReady I C F pIn pOut s0 s1)
    (hperm : List.Perm pRev pOut) (hz : AllZero pRev s2.basis)
    (hagr : ∀ q ∈ (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
                   slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64) ++
                  (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
                   slice I.c5Hi 0 63 ++ slice C.c6 0 128) ++ pIn,
            q ∉ pOut → s2.basis q = s1.basis q) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
               slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let resR := toom4FoldRev F pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ Whi ++ H, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ Whi ++ H ++ pIn → s3.basis q = s2.basis q :=
  hReady pRev s2 mR hperm hz hagr

/-! ## Section 6: `fold_qprog_roundtrip` (`toom4FoldFwd` + `qprogTqCtrl` + `toom4FoldRev`) -/

attribute [local irreducible] W4_Toom4_Square.toom4FoldFwd W4_Toom4_Square.toom4FoldRev

/-- Exact sandwich specification of `toom4FoldFwd ++ qprogTqCtrl ++ toom4FoldRev`. -/
theorem fold_qprog_roundtrip [Sem56Iface] (I : InterpRegs) (C : CascadeState)
    (out : List Wire) (G : Wire) (propBanks : Nat) (keepBlocks : Bool) (pool : Pool)
    (hout : out.length = 256)
    (hWhi : (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64).length = 253)
    (hH : (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
           slice I.c5Hi 0 63 ++ slice C.c6 0 128).length = 256)
    (hpb : propBanks ≤ 4) (hpoolLen : 75 ≤ pool.length)
    (hnd : (out ++ [G] ++
            (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64) ++
            (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128) ++ pool).Nodup)
    (s0 : State) (m : List Bool) (hpool : AllZero pool s0.basis)
    (hXlt : regValue out s0.basis < p) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
               slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let (pFoldF, fSt, p40) := toom4FoldFwd I C propBanks keepBlocks pool
    let (pQp, p41) := qprogTqCtrl G fSt.W_lo out p40
    let (pFoldR, p42) := toom4FoldRev fSt p41
    let sEnd := run (pFoldF ++ pQp ++ pFoldR) m s0
    sEnd.phase = s0.phase ∧
    List.Perm p42 pool ∧
    AllZero p42 sEnd.basis ∧
    regValue out sEnd.basis =
      p - 1 - ((regValue out s0.basis + p -
        (if s0.basis G then (1 + 8 * regValue Whi s0.basis + 2 ^ 256 * regValue H s0.basis + secpC) % p else 0)) % p) ∧
    ∀ q, q ∉ out ++ pool → sEnd.basis q = s0.basis q := by
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  dsimp (config := { etaStruct := .none }) only
  rcases hfF : toom4FoldFwd I C propBanks keepBlocks pool with ⟨pFoldF, fSt, p40⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hfQ : qprogTqCtrl G fSt.W_lo out p40 with ⟨pQp, p41⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hfR : toom4FoldRev fSt p41 with ⟨pFoldR, p42⟩
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 pFoldF pQp pFoldR m s0
  rw [hrun3]
  -- Step 1: `toom4FoldFwd`
  have hnd_fold : (Whi ++ H ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)
  have hFF := toom4FoldFwd_spec I C propBanks keepBlocks pool hWhi hH hpb hpoolLen hnd_fold s0 m1 hpool
  rw [hfF] at hFF; dsimp only at hFF
  obtain ⟨s1, hs1⟩ : ∃ z, run pFoldF m1 s0 = z := ⟨_, rfl⟩
  rw [hs1] at hFF ⊢
  -- Step 2: `qprogTqCtrl`
  have hnd_qp : (G :: (fSt.W_lo ++ out ++ p40)).Nodup := by
    have h1 : (fSt.W_lo ++ p40).Nodup := hFF.2.2.2.2.1
    have hsub : ∀ q ∈ fSt.W_lo ++ p40, q ∈ Whi ++ pool := fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hFF.2.2.1 q hq
      · exact List.mem_append_right _ (hFF.2.2.2.1 q hq)
    exact nodup_of_count_le hnd (fun w => by
      have hc := count_le_of_nodup_subset h1 hsub w
      simp only [List.count_append, count_cons_eq, List.count_nil] at hc ⊢; clear * - hc; omega)
  have hout_s1 : ∀ q ∈ out, s1.basis q = s0.basis q := fun q hq =>
    hFF.2.2.2.2.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd (fun w => by simp only [Whi, H, List.count_append]; clear * -; omega) hq)
  have hG_s1 : s1.basis G = s0.basis G :=
    hFF.2.2.2.2.2.2.2.2.1 G (not_mem_of_nodup_count_two hnd (fun w => by
      simp only [Whi, H, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : G ∈ [G]))
  have hWlt_s1 : regValue fSt.W_lo s1.basis < p := by
    rw [hFF.2.2.2.2.2.2.1]; exact Nat.mod_lt _ (by decide : 0 < p)
  have hOlt_s1 : regValue out s1.basis < p := by rw [regValue_congr out _ _ hout_s1]; exact hXlt
  have hQp := Sem56Iface.qprogTqCtrl_spec G fSt.W_lo out p40 hFF.1 hout (Nat.le_trans (by decide) hFF.2.1) hnd_qp s1 m2
    hFF.2.2.2.2.2.2.2.1 hWlt_s1 hOlt_s1
  rw [hfQ] at hQp; dsimp only at hQp
  obtain ⟨s2, hs2⟩ : ∃ z, run pQp m2 s1 = z := ⟨_, rfl⟩
  rw [hs2] at hQp ⊢
  -- Step 3: `toom4FoldRev`
  have hR_agr : ∀ q ∈ Whi ++ H ++ pool, q ∉ p40 → s2.basis q = s1.basis q := fun q hq hqp40 =>
    hQp.2.2.2.2 q (fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append]; clear * -; omega) hm hq
      · exact hqp40 hm)
  have hFR := toom4FoldRev_spec I C fSt pool p40 p41 s0 s1 s2 m3 hFF.2.2.2.2.2.2.2.2.2 hQp.1 hQp.2.2.2.1 hR_agr
  rw [hfR] at hFR; dsimp only at hFR
  obtain ⟨s3, hs3⟩ : ∃ z, run pFoldR m3 s2 = z := ⟨_, rfl⟩
  rw [hs3] at hFR ⊢
  have hout_s3 : regValue out s3.basis = regValue out s2.basis :=
    regValue_congr out s3.basis s2.basis (fun q hq =>
      hFR.2.2.2.2 q (not_mem_of_nodup_count_two hnd (fun w => by simp only [Whi, H, List.count_append]; clear * -; omega) hq))
  refine ⟨by rw [hFR.1, hQp.2.1, hFF.2.2.2.2.2.1], hFR.2.1, hFR.2.2.1, ?_, ?_⟩
  · rw [hout_s3, hQp.2.2.1, regValue_congr out _ _ hout_s1, hG_s1, hFF.2.2.2.2.2.2.1]
  · intro q hq
    by_cases hqWH : q ∈ Whi ++ H
    · exact hFR.2.2.2.1 q hqWH
    · have hq_out : q ∉ out := fun hm => hq (List.mem_append_left _ hm)
      have hq_pool : q ∉ pool := fun hm => hq (List.mem_append_right _ hm)
      have hq_p40 : q ∉ p40 := fun hm => hq_pool (hFF.2.2.2.1 q hm)
      have hq_WHP : q ∉ Whi ++ H ++ pool := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hqWH hm
        · exact hq_pool hm
      rw [hFR.2.2.2.2 q hq_WHP, hQp.2.2.2.2 q (by simp [hq_out, hq_p40]), hFF.2.2.2.2.2.2.2.2.1 q hq_WHP]

/-! ## Section 7: Full 9-Stage `buildToom4Core`, `coreO24_Toom4_spec`, and `squareToom4_oddNC` -/

/-- Generic 9-stage Hoare specification of `buildToom4Core` parameterized ONLY by `[Sem56Iface] [Sem7aIface]`. -/
theorem buildToom4Core_spec [Sem56Iface] [Sem7aIface]
    (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat) (keepBlocks : Bool)
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255)
    (hpb : propBanks ≤ 4) (hpoolLen : 1003 ≤ pool.length)
    (s0 : State) (m : List Bool)
    (hpool : AllZero pool s0.basis)
    (hXlt : regValue out s0.basis < p) :
    let res := buildToom4Core out M G pool propBanks keepBlocks
    let sEnd := run res.1 m s0
    sEnd.phase = s0.phase ∧
    List.Perm res.2 pool ∧
    AllZero pool sEnd.basis ∧
    regValue out sEnd.basis =
      p - 1 - ((regValue out s0.basis + p -
        (if s0.basis G then ((2 * regValue M s0.basis + 1) * (2 * regValue M s0.basis + 1) + secpC) % p else 0)) % p) ∧
    ∀ q, q ∉ out → sEnd.basis q = s0.basis q := by
  unfold buildToom4Core buildToom4CoreParts
  dsimp (config := { etaStruct := .none }) only
  set y3_0 := (M.drop 191).headD 0
  have hOut := Sem7aIface.outer_stages_spec out M G pool hnd hout hM (by clear * - hpoolLen; omega)
  dsimp (config := { etaStruct := .none }) only at hOut
  rcases hLM : toom4LeavesMake M pool with ⟨leavesMakeFull, leafProgs, leafRegs, p37⟩
  rw [hLM] at hOut; dsimp (config := { etaStruct := .none }) only at hOut ⊢
  rcases hIF : toom4InterpFwd y3_0 leafRegs p37 with ⟨pInterpF, iRegs, iKept, p38⟩
  rw [hIF] at hOut; dsimp (config := { etaStruct := .none }) only at hOut ⊢
  rcases hCF : toom4CascadeFwd y3_0 iRegs p38 with ⟨pCascF, cSt, p39⟩
  rw [hCF] at hOut; dsimp (config := { etaStruct := .none }) only at hOut ⊢
  rcases hFF : toom4FoldFwd iRegs cSt propBanks keepBlocks p39 with ⟨pFoldF, fSt, p40⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hQp : qprogTqCtrl G fSt.W_lo out p40 with ⟨pQp, p41⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hFR : toom4FoldRev fSt p41 with ⟨pFoldR, p42⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hCR : toom4CascadeRev y3_0 iRegs cSt p42 with ⟨pCascR, p43⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hIR : toom4InterpRev y3_0 iRegs iKept p43 with ⟨pInterpR, leafRegsBack, p44⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hLC : toom4LeavesClear M leafRegsBack p44 with ⟨leavesClearFull, clearProgs, p45⟩
  dsimp (config := { etaStruct := .none }) only
  -- Regroup the 9-stage program into 3 super-stages: OuterFwd ++ FoldQprogFoldRev ++ OuterRev
  have hprg_eq :
      (leavesMakeFull ++ pInterpF ++ pCascF ++ pFoldF ++ pQp ++ pFoldR ++ pCascR ++ pInterpR ++ leavesClearFull) =
      (leavesMakeFull ++ pInterpF ++ pCascF) ++ (pFoldF ++ pQp ++ pFoldR) ++ (pCascR ++ pInterpR ++ leavesClearFull) := by
    simp only [List.append_assoc]
  rw [hprg_eq]
  obtain ⟨mOuterF, mMid, mOuterR, hrun3⟩ := run_append3
    (leavesMakeFull ++ pInterpF ++ pCascF) (pFoldF ++ pQp ++ pFoldR) (pCascR ++ pInterpR ++ leavesClearFull) m s0
  rw [hrun3]
  -- Super-stage 1: Outer forward (`LeavesMake ++ InterpFwd ++ CascadeFwd`)
  have hS3 := hOut.2.2.2.2.2 s0 mOuterF hpool
  obtain ⟨s3, hs3⟩ : ∃ z, run (leavesMakeFull ++ pInterpF ++ pCascF) mOuterF s0 = z := ⟨_, rfl⟩
  rw [hs3] at hS3 ⊢
  -- Super-stage 2: Middle (`toom4FoldFwd ++ qprogTqCtrl ++ toom4FoldRev`)
  have hout_s3 : ∀ q ∈ out, s3.basis q = s0.basis q := fun q hq => hS3.2.2.2.1 q (hOut.2.2.2.2.1 q hq)
  have hG_not_pool : G ∉ pool :=
    not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : G ∈ [G])
  have hG_s3 : s3.basis G = s0.basis G := hS3.2.2.2.1 G hG_not_pool
  have hXlt_s3 : regValue out s3.basis < p := by rw [regValue_congr out _ _ hout_s3]; exact hXlt
  have hp39_len : 75 ≤ p39.length := by have h := hOut.2.2.1; clear * - h hpoolLen; omega
  have hMid := fold_qprog_roundtrip iRegs cSt out G propBanks keepBlocks p39 hout hOut.1 hOut.2.1 hpb hp39_len
    hOut.2.2.2.1 s3 mMid hS3.2.2.1 hXlt_s3
  dsimp (config := { etaStruct := .none }) only at hMid
  rw [hFF] at hMid; dsimp (config := { etaStruct := .none }) only at hMid
  rw [hQp] at hMid; dsimp (config := { etaStruct := .none }) only at hMid
  rw [hFR] at hMid; dsimp (config := { etaStruct := .none }) only at hMid
  obtain ⟨s5, hs5⟩ : ∃ z, run (pFoldF ++ pQp ++ pFoldR) mMid s3 = z := ⟨_, rfl⟩
  rw [hs5] at hMid ⊢
  -- Super-stage 3: Outer reverse (`CascadeRev ++ InterpRev ++ LeavesClear`)
  have hS8 := hS3.2.2.2.2 p42 s5 mOuterR hMid.2.1 hMid.2.2.1 hMid.2.2.2.2
  rw [hCR] at hS8; dsimp (config := { etaStruct := .none }) only at hS8
  rw [hIR] at hS8; dsimp (config := { etaStruct := .none }) only at hS8
  rw [hLC] at hS8; dsimp (config := { etaStruct := .none }) only at hS8
  obtain ⟨s8, hs8⟩ : ∃ z, run (pCascR ++ pInterpR ++ leavesClearFull) mOuterR s5 = z := ⟨_, rfl⟩
  rw [hs8] at hS8 ⊢
  have hout_s8 : regValue out s8.basis = regValue out s5.basis :=
    regValue_congr out s8.basis s5.basis (fun q hq => hS8.2.2.2 q (hOut.2.2.2.2.1 q hq))
  refine ⟨by rw [hS8.1, hMid.1, hS3.1], hS8.2.1, hS8.2.2.1, ?_, ?_⟩
  · rw [hout_s8, hMid.2.2.2.1, regValue_congr out _ _ hout_s3, hG_s3, hS3.2.1]
  · intro q hq
    by_cases hqp : q ∈ pool
    · rw [hS8.2.2.1 q hqp, hpool q hqp]
    · have hs5_s3 : s5.basis q = s3.basis q := by
        by_cases hq39 : q ∈ p39
        · rw [hMid.2.2.1 q (hMid.2.1.symm.subset hq39), hS3.2.2.1 q hq39]
        · exact hMid.2.2.2.2 q (by simp [hq, hq39])
      rw [hS8.2.2.2 q hqp, hs5_s3, hS3.2.2.2.1 q hqp]


end ECDSAAdd.Entrant.W4_Toom4_Sem7b
end

section
-- Section: W4_Toom4_IfaceGlue
/-! Toom-4 interface glue: the two Sem7 interface instances, filled BY NAME (no sorry).
`Sem56Iface`: instance block bridging W4_Toom4_Sem56 fields (6/6 fields from
W4_Toom4_Sem56e and friends). `Sem7aIface` (Sem7b_Base's class) from Sem7a's `outer_stages_spec` (4413a15; Sem7a states
the same field in its own class `W4_Toom4_Sem7a.Sem7aIface`, a distinct constant, so we bridge by the theorem). -/
namespace ECDSAAdd.Entrant.W4_Toom4_Sem56
open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

/-- The Sem7b `Sem56Iface.carryOutFlagConstK_spec` field, word for word. -/
theorem iface_carryOutFlagConstK_spec
    (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Wire)
    (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (hnd : (flag :: cout :: (B ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (carryOutFlagConstK flag constVal B cs cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ cout → s'.basis w = s.basis w) ∧
    s'.basis cout = (s.basis cout ^^ decide (2 ^ B.length ≤
      regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0))) :=
  carryOutFlagConstK_spec flag constVal B cs cout hne hcs
    (nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))) s m hz

/-- The Sem7b `Sem56Iface.dec1Kbank_spec` field, word for word. -/
theorem iface_dec1Kbank_spec
    (reg : List Wire) (binW : Wire) (boutW : Option Wire) (pool : Pool)
    (hcap : reg.length - 1 ≤ pool.length ∨ reg.length ≤ pool.length * (pool.length + 1) / 2 - 1)
    (hnd : (binW :: (reg ++ pool ++ optL boutW)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := dec1Kbank reg binW boutW pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ reg ++ pool ++ optL boutW → s'.basis w = s.basis w) ∧
    regValue reg s'.basis = (2 ^ reg.length + regValue reg s.basis - (s.basis binW).toNat) % 2 ^ reg.length ∧
    (∀ bo, boutW = some bo →
      s'.basis bo = (s.basis bo ^^ (s.basis binW && decide (regValue reg s.basis = 0)))) ∧
    AllZero res.2 s'.basis :=
  dec1Kbank_spec reg binW boutW pool
    (by
      unfold dec1Fits
      rcases hcap with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    hnd s m hpool

end ECDSAAdd.Entrant.W4_Toom4_Sem56

namespace ECDSAAdd.Entrant.W4_Toom4_Sem7b
instance sem56Iface_real : Sem56Iface where
  dec1Kbank_spec          := W4_Toom4_Sem56.iface_dec1Kbank_spec
  addFlagConstK_spec      := W4_Toom4_Sem56.addFlagConstK_spec
  subFlagConstK_spec      := W4_Toom4_Sem56.subFlagConstK_spec
  carryOutFlagConstK_spec := W4_Toom4_Sem56.iface_carryOutFlagConstK_spec
  qprogTqCtrl_spec        := W4_Toom4_Sem56.qprogTqCtrl_spec
  fusedBhiNorm_spec       := W4_Toom4_Sem56.fusedBhiNorm_spec
-- Sem7aIface: peel the six stage calls in both statements to opaque tuples, so the two modules'
-- pattern-let matchers reduce by iota on both sides (no defeq crawl through the stage definitions).
section
attribute [local irreducible] W4_Toom4_Square.toom4LeavesMake W4_Toom4_Square.toom4InterpFwd
  W4_Toom4_Square.toom4CascadeFwd W4_Toom4_Square.toom4CascadeRev W4_Toom4_Square.toom4InterpRev
  W4_Toom4_Square.toom4LeavesClear ECDSAAdd.run
instance sem7aIface_real : Sem7aIface := ⟨by
  intro out M G pool hnd hout hM hpoolLen
  have h := W4_Toom4_Sem7a.outer_stages_spec out M G pool hnd hout hM hpoolLen
  dsimp (config := { etaStruct := .none }) only at h ⊢
  obtain ⟨z1, hz1⟩ : ∃ z, W4_Toom4_Square.toom4LeavesMake M pool = z := ⟨_, rfl⟩
  rw [hz1] at h ⊢
  obtain ⟨leavesMakeFull, mkProgs, leafRegs, p37⟩ := z1
  dsimp (config := { etaStruct := .none }) only at h ⊢
  obtain ⟨z2, hz2⟩ : ∃ z, W4_Toom4_Square.toom4InterpFwd ((M.drop 191).headD 0) leafRegs p37 = z := ⟨_, rfl⟩
  rw [hz2] at h ⊢
  obtain ⟨pInterpF, iRegs, iKept, p38⟩ := z2
  dsimp (config := { etaStruct := .none }) only at h ⊢
  obtain ⟨z3, hz3⟩ : ∃ z, W4_Toom4_Square.toom4CascadeFwd ((M.drop 191).headD 0) iRegs p38 = z := ⟨_, rfl⟩
  rw [hz3] at h ⊢
  obtain ⟨pCascF, cSt, p39⟩ := z3
  dsimp (config := { etaStruct := .none }) only at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun s0 mF hz0 => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h6 s0 mF hz0
  refine ⟨g1, g2, g3, g4, fun p42 s5 mR hp hz5 hfr => ?_⟩
  have k := g5 p42 s5 mR hp hz5 hfr
  obtain ⟨z4, hz4⟩ : ∃ z, W4_Toom4_Square.toom4CascadeRev ((M.drop 191).headD 0) iRegs cSt p42 = z :=
    ⟨_, rfl⟩
  rw [hz4] at k ⊢
  obtain ⟨pCascR, p43⟩ := z4
  dsimp (config := { etaStruct := .none }) only at k ⊢
  obtain ⟨z5, hz5'⟩ : ∃ z, W4_Toom4_Square.toom4InterpRev ((M.drop 191).headD 0) iRegs iKept p43 = z :=
    ⟨_, rfl⟩
  rw [hz5'] at k ⊢
  obtain ⟨pInterpR, leafRegsBack, p44⟩ := z5
  dsimp (config := { etaStruct := .none }) only at k ⊢
  obtain ⟨z6, hz6⟩ : ∃ z, W4_Toom4_Square.toom4LeavesClear M leafRegsBack p44 = z := ⟨_, rfl⟩
  rw [hz6] at k ⊢
  obtain ⟨leavesClearFull, clProgs, p45⟩ := z6
  dsimp (config := { etaStruct := .none }) only at k ⊢
  exact k⟩
end
end ECDSAAdd.Entrant.W4_Toom4_Sem7b
end
