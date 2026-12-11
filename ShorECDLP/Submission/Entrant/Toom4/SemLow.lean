/-
Ported from public Apache-2.0 `ecdsafail-lean` (`ECDSAAdd/Submission/Entrant/MainT4.lean`,
derived from dadon `64ac5eb0`, jungjipdo `8e2ce1db`, ercumentyildirim `786ace0d`,
kaankolcu `49924f52`, and Toom-4 square proofs) into `ShorECDLP.Submission.Entrant.Toom4`
for `cryptography.consulting`.
-/
import ShorECDLP.Submission.Entrant.Toom4.Defs

set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option autoImplicit false

section
-- Section: W4_Toom4_Sem12

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_Sem12`: Zero-Sorry Hoare / State-Run Specifications for Sections 1 & 2 of `W4_Toom4_Square`

Proves phase-preserving (`∀ m : List Bool`) and frame-preserving `run` specifications for:
- Section 1: `notReg`, `copyReg`, `fanOut`, `xorWhenFalse`.
- Section 2: `addGidney`, `subGidney`, `addKBC`/`addKBCRev`, `subKBC`/`subKBCRev`,
  `rsubKBC`/`rsubKBCRev`, `addOutOfPlace`/`uncomputeAddOop0T`,
  `addShiftedOop`/`uncomputeAddShiftedOop0T`, `borrowChainFwd`/`borrowChainRev0T`,
  `absDiffOop`/`uncomputeAbsDiffOop0T`, `oddAbsDiffHalfMake`/`oddAbsDiffHalfClear`.

Zero `sorry`, zero `decide +kernel`, zero `native_decide`, strict `-DwarningAsError=true -s 6144` clean.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic W4_Toom4_Square

/-! ### Fast Tape-Splitting & Modular Arithmetic Helpers -/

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

private theorem mod_mul_div_eq (a b c : Nat) (hb : 0 < b) :
    (a % (b * c)) / b = (a / b) % c := by
  rw [Nat.mod_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt a hb), Nat.zero_add]

private theorem sub_add_mod_cancel (a b c M : Nat) (ha : a < M) (hb : b < M) (hc : c ≤ 1) :
    ((b + a + c) % M + M - (a + c)) % M = b ∧
    decide ((b + a + c) % M < a + c) = decide (M ≤ b + a + c) := by
  by_cases hge : M ≤ b + a + c
  · have hmod : (b + a + c) % M = b + a + c - M := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by (clear * - ha hb hc; omega))]
    rw [hmod]
    refine ⟨?_, ?_⟩
    · rw [show b + a + c - M + M - (a + c) = b by (clear * - hge; omega), Nat.mod_eq_of_lt hb]
    · simp only [hge, decide_true]; exact decide_eq_true (by (clear * - hb hge; omega))
  · have hmod : (b + a + c) % M = b + a + c := Nat.mod_eq_of_lt (by (clear * - hge; omega))
    rw [hmod]
    refine ⟨?_, ?_⟩
    · rw [show b + a + c + M - (a + c) = b + M by (clear * -; omega), Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    · simp only [hge, decide_false]; exact decide_eq_false (by (clear * -; omega))

private theorem complement_add_complement (a b c M : Nat) (ha : a < M) (hb : b < M) (hc : c ≤ 1) :
    M - 1 - ((M - 1 - b + a + c) % M) = (b + M - (a + c)) % M ∧
    decide (M ≤ M - 1 - b + a + c) = decide (b < a + c) := by
  by_cases hlt : b < a + c
  · have hge : M ≤ M - 1 - b + a + c := by (clear * - hlt; omega)
    have hmod : (M - 1 - b + a + c) % M = M - 1 - b + a + c - M := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by (clear * - ha hc; omega))]
    rw [hmod, Nat.mod_eq_of_lt (by (clear * - ha hlt; omega))]
    exact ⟨by (clear * - hb hlt; omega), by simp [hge, hlt]⟩
  · have hmod : (M - 1 - b + a + c) % M = M - 1 - b + a + c := Nat.mod_eq_of_lt (by (clear * - hb hlt; omega))
    have hmod2 : (b + M - (a + c)) % M = b - (a + c) := by
      rw [show b + M - (a + c) = (b - (a + c)) + M by (clear * - hlt; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hb; omega))]
    rw [hmod, hmod2]
    exact ⟨by (clear * - hb; omega), by simp [show ¬ (M ≤ M - 1 - b + a + c) by (clear * - hb hlt; omega), hlt]⟩

private theorem complement_sub_eq_add (a b c M : Nat) (ha : a < M) (hb : b < M) (hc : c ≤ 1) :
    M - 1 - ((b + M - (a + c)) % M) = (M - 1 - b + a + c) % M := by
  have h := (complement_add_complement a b c M ha hb hc).1
  have hlt : (M - 1 - b + a + c) % M < M := Nat.mod_lt _ (by (clear * - ha; omega))
  (clear * - h hlt; omega)

private theorem slice_lo_val (A : List Wire) (pos bsz hi : Nat) (h1 : pos + bsz ≤ hi) (b : BasisState) :
    regValue (slice A pos (pos + bsz)) b = regValue (slice A pos hi) b % 2 ^ bsz := by
  rw [slice_split A pos (pos + bsz) hi (by (clear * -; omega)) h1, regValue_append_eq]
  have hAlen : (slice A pos (pos + bsz)).length ≤ bsz := by rw [slice_length]; (clear * -; omega)
  have hlt : regValue (slice A pos (pos + bsz)) b < 2 ^ bsz :=
    Nat.lt_of_lt_of_le (regValue_lt _ _) (Nat.pow_le_pow_right (by (clear * -; omega)) hAlen)
  by_cases hle : pos + bsz ≤ A.length
  · rw [slice_length_of_le A pos (pos + bsz) hle, show pos + bsz - pos = bsz by (clear * -; omega),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have he : slice A (pos + bsz) hi = [] := by
      unfold slice; rw [List.drop_eq_nil_of_le (by (clear * - hle; omega)), List.take_nil]
    rw [he, regValue_nil_eq, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlt]

private theorem slice_hi_val (A : List Wire) (pos bsz hi : Nat) (h1 : pos + bsz ≤ hi) (b : BasisState) :
    regValue (slice A (pos + bsz) hi) b = regValue (slice A pos hi) b / 2 ^ bsz := by
  rw [slice_split A pos (pos + bsz) hi (by (clear * -; omega)) h1, regValue_append_eq]
  have hAlen : (slice A pos (pos + bsz)).length ≤ bsz := by rw [slice_length]; (clear * -; omega)
  have hlt : regValue (slice A pos (pos + bsz)) b < 2 ^ bsz :=
    Nat.lt_of_lt_of_le (regValue_lt _ _) (Nat.pow_le_pow_right (by (clear * -; omega)) hAlen)
  by_cases hle : pos + bsz ≤ A.length
  · rw [slice_length_of_le A pos (pos + bsz) hle, show pos + bsz - pos = bsz by (clear * -; omega),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos bsz), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have he : slice A (pos + bsz) hi = [] := by
      unfold slice; rw [List.drop_eq_nil_of_le (by (clear * - hle; omega)), List.take_nil]
    rw [he, regValue_nil_eq, Nat.mul_zero, Nat.add_zero, Nat.div_eq_of_lt hlt]

/-- Read bit `i` of register `r` (`false` if `i ≥ r.length`). -/
def bitAt (r : List Wire) (i : Nat) (b : BasisState) : Bool :=
  if h : i < r.length then b r[i] else false

theorem bitAt_eq_decide (r : List Wire) (i : Nat) (b : BasisState) :
    bitAt r i b = decide ((regValue r b / 2 ^ i) % 2 = 1) := by
  unfold bitAt
  split
  · rename_i h
    exact regValue_getElem_eq r i h b
  · rename_i h
    have hle : r.length ≤ i := by (clear * - h; omega)
    have hlt : regValue r b < 2 ^ i :=
      Nat.lt_of_lt_of_le (regValue_lt r b) (Nat.pow_le_pow_right (by (clear * -; omega)) hle)
    rw [Nat.div_eq_of_lt hlt]
    rfl

theorem bitAt_zero_cons (w : Wire) (ws : List Wire) (b : BasisState) :
    bitAt (w :: ws) 0 b = b w := rfl

theorem bitAt_succ_cons (w : Wire) (ws : List Wire) (i : Nat) (b : BasisState) :
    bitAt (w :: ws) (i + 1) b = bitAt ws i b := by
  unfold bitAt
  simp

theorem bitAt_nil (i : Nat) (b : BasisState) : bitAt [] i b = false := rfl

/-! ## Section 1: `notReg`, `copyReg`, `fanOut`, `xorWhenFalse` -/

theorem notReg_run (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    run (notReg r) m s = ⟨s.phase, fun w => if w ∈ r then !s.basis w else s.basis w⟩ := by
  induction r generalizing s with
  | nil => simp [notReg, run]
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hnd
    simp only [notReg, run]
    rw [ih hr]
    apply State.extensionality
    · rfl
    · funext w
      by_cases hw : w = a
      · subst hw; simp [writeBit_self, ha]
      · simp [writeBit_of_ne _ _ hw, hw]

theorem notReg_spec (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    let out := run (notReg r) m s
    out.phase = s.phase ∧
    regValue r out.basis = 2 ^ r.length - 1 - regValue r s.basis ∧
    ∀ q, q ∉ r → out.basis q = s.basis q := by
  dsimp only
  rw [notReg_run r hnd s m]
  refine ⟨rfl, ?_, fun q hq => by simp [hq]⟩
  rw [regValue_congr r _ (fun w => !s.basis w) (fun w hw => by simp [hw])]
  exact regValue_complement r s.basis

theorem copyReg_run_bits (src dst : List Wire) (hnd : (src ++ dst).Nodup)
    (hle : src.length ≤ dst.length) (s : State) (m : List Bool) :
    let out := run (copyReg src dst) m s
    out.phase = s.phase ∧
    (∀ i (hi : i < dst.length),
      out.basis dst[i] = (s.basis dst[i] ^^ bitAt src i s.basis)) ∧
    ∀ q, q ∉ dst.take src.length → out.basis q = s.basis q := by
  induction src generalizing dst s with
  | nil =>
    refine ⟨rfl, fun i hi => by simp [copyReg, run, bitAt], fun q _ => rfl⟩
  | cons a as ih =>
    cases dst with
    | nil => simp at hle
    | cons d ds =>
      have hne : d ≠ a := ne_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hd_as : d ∉ as := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hd_ds : d ∉ ds := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hnd' : (as ++ ds).Nodup := nodup_of_count_le hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      simp only [copyReg, run]
      let s1 : State := ⟨s.phase, writeBit s.basis d (s.basis d ^^ s.basis a)⟩
      have hrec := ih ds hnd' (by simp at hle; (clear * - hle; omega)) s1
      refine ⟨hrec.1, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, bitAt_zero_cons]
          have hd_not_take : d ∉ ds.take as.length := fun hm => hd_ds (List.mem_of_mem_take hm)
          rw [hrec.2.2 d hd_not_take]
          exact writeBit_self s.basis d _
        | succ i' =>
          have hi' : i' < ds.length := by simp at hi; (clear * - hi; omega)
          simp only [List.getElem_cons_succ, bitAt_succ_cons]
          have hdi' : ds[i'] ≠ d := fun heq => hd_ds (heq ▸ List.getElem_mem hi')
          rw [hrec.2.1 i' hi']
          dsimp only [s1]
          rw [writeBit_of_ne _ _ hdi']
          congr 1
          unfold bitAt
          split
          · rename_i hlt
            have ha' : as[i'] ≠ d := fun heq => hd_as (heq ▸ List.getElem_mem hlt)
            exact writeBit_of_ne _ _ ha'
          · rfl
      · intro q hq
        simp only [List.length_cons, List.take_succ_cons, List.mem_cons, not_or] at hq
        rw [hrec.2.2 q hq.2]
        exact writeBit_of_ne _ _ hq.1

theorem copyReg_run (src dst : List Wire) (hnd : (src ++ dst).Nodup)
    (hle : src.length ≤ dst.length) (s : State) (m : List Bool) :
    let out := run (copyReg src dst) m s
    out.phase = s.phase ∧
    (∀ i (hi : i < src.length),
      out.basis dst[i] = (s.basis dst[i] ^^ s.basis src[i])) ∧
    ∀ q, q ∉ dst.take src.length → out.basis q = s.basis q := by
  have h := copyReg_run_bits src dst hnd hle s m
  refine ⟨h.1, fun i hi => ?_, h.2.2⟩
  have h1 := h.2.1 i (Nat.lt_of_lt_of_le hi hle)
  simpa [bitAt, hi] using h1

theorem copyReg_zero_spec (src dst : List Wire) (hnd : (src ++ dst).Nodup)
    (hle : src.length ≤ dst.length) (s : State) (m : List Bool)
    (h0 : AllZero dst s.basis) :
    let out := run (copyReg src dst) m s
    out.phase = s.phase ∧
    regValue dst out.basis = regValue src s.basis ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  have h := copyReg_run_bits src dst hnd hle s m
  refine ⟨h.1, ?_, fun q hq => h.2.2 q (fun hm => hq (List.mem_of_mem_take hm))⟩
  have hv_lt : regValue src s.basis < 2 ^ dst.length :=
    Nat.lt_of_lt_of_le (regValue_lt src s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hle)
  apply regValue_eq_of_bits hv_lt
  intro i hi
  rw [h.2.1 i hi, h0 dst[i] (List.getElem_mem hi), Bool.false_xor, bitAt_eq_decide]
  have hmod : (regValue src s.basis / 2 ^ i) % 2 = 0 ∨ (regValue src s.basis / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  rcases hmod with hm | hm <;> simp [hm]

theorem copyReg_uncompute_spec (src dst : List Wire) (hnd : (src ++ dst).Nodup)
    (hle : src.length ≤ dst.length) (s : State) (m : List Bool)
    (heq : regValue dst s.basis = regValue src s.basis) :
    let out := run (copyReg src dst) m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  have h := copyReg_run_bits src dst hnd hle s m
  refine ⟨h.1, ?_, fun q hq => h.2.2 q (fun hm => hq (List.mem_of_mem_take hm))⟩
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  rw [h.2.1 i hi, regValue_getElem_eq dst i hi s.basis, bitAt_eq_decide, heq, Bool.xor_self]

theorem fanOut_run (c : Wire) (ys : List Wire) (hnd : (c :: ys).Nodup)
    (s : State) (m : List Bool) :
    run (fanOut c ys) m s =
      ⟨s.phase, fun w => if w ∈ ys then s.basis w ^^ s.basis c else s.basis w⟩ := by
  induction ys generalizing s with
  | nil => simp [fanOut, run]
  | cons y rest ih =>
    have hcy : c ≠ y := ne_of_nodup_count hnd (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hy_rest : y ∉ rest := not_mem_of_nodup_count hnd (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hnd' : (c :: rest).Nodup := nodup_of_count_le hnd (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    simp only [fanOut, run]
    rw [ih hnd']
    apply State.extensionality
    · rfl
    · funext w
      by_cases hw : w = y
      · subst hw; simp [writeBit_self, hy_rest]
      · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hcy, hw]

theorem fanOut_spec (c : Wire) (ys : List Wire) (hnd : (c :: ys).Nodup)
    (s : State) (m : List Bool) :
    let out := run (fanOut c ys) m s
    out.phase = s.phase ∧
    regValue ys out.basis =
      (if s.basis c then 2 ^ ys.length - 1 - regValue ys s.basis else regValue ys s.basis) ∧
    ∀ q, q ∉ ys → out.basis q = s.basis q := by
  dsimp only
  rw [fanOut_run c ys hnd s m]
  refine ⟨rfl, ?_, fun q hq => by simp [hq]⟩
  cases hc : s.basis c
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    exact regValue_congr ys _ s.basis (fun w hw => by simp [hw])
  · simp only [↓reduceIte, Bool.xor_true]
    rw [regValue_congr ys _ (fun w => !s.basis w) (fun w hw => by simp [hw])]
    exact regValue_complement ys s.basis

theorem xorWhenFalse_run (c : Wire) (ys : List Wire) (hnd : (c :: ys).Nodup)
    (s : State) (m : List Bool) :
    run (W4_Toom4_Square.xorWhenFalse c ys) m s =
      ⟨s.phase, fun w => if w ∈ ys then s.basis w ^^ !s.basis c else s.basis w⟩ := by
  induction ys generalizing s with
  | nil => simp [W4_Toom4_Square.xorWhenFalse, run]
  | cons y rest ih =>
    have hcy : c ≠ y := ne_of_nodup_count hnd (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hy_rest : y ∉ rest := not_mem_of_nodup_count hnd (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hnd' : (c :: rest).Nodup := nodup_of_count_le hnd (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    simp only [W4_Toom4_Square.xorWhenFalse, run]
    rw [ih hnd']
    apply State.extensionality
    · rfl
    · funext w
      by_cases hw : w = y
      · subst hw
        simp only [List.mem_cons, true_or, ↓reduceIte, hy_rest, writeBit_self,
          writeBit_of_ne _ _ hcy]
        cases s.basis w <;> cases s.basis c <;> rfl
      · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hcy, hw]

theorem xorWhenFalse_spec (c : Wire) (ys : List Wire) (hnd : (c :: ys).Nodup)
    (s : State) (m : List Bool) :
    let out := run (W4_Toom4_Square.xorWhenFalse c ys) m s
    out.phase = s.phase ∧
    regValue ys out.basis =
      (if s.basis c then regValue ys s.basis else 2 ^ ys.length - 1 - regValue ys s.basis) ∧
    ∀ q, q ∉ ys → out.basis q = s.basis q := by
  dsimp only
  rw [xorWhenFalse_run c ys hnd s m]
  refine ⟨rfl, ?_, fun q hq => by simp [hq]⟩
  cases hc : s.basis c
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.xor_true]
    rw [regValue_congr ys _ (fun w => !s.basis w) (fun w hw => by simp [hw])]
    exact regValue_complement ys s.basis
  · simp only [↓reduceIte, Bool.not_true, Bool.xor_false]
    exact regValue_congr ys _ s.basis (fun w hw => by simp [hw])

/-! ## Section 2A: Gidney In-Place Adder & Subtractor (`addGidney`, `subGidney`) -/

private theorem addGidney_last_all (a b ci co : Wire)
    (hab : a ≠ b) (hac : a ≠ co) (hbc : b ≠ co)
    (hca : ci ≠ a) (hcb : ci ≠ b) (hcc : ci ≠ co)
    (s : State) (m : List Bool) :
    let out := run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b] m s
    out.phase = s.phase ∧
    out.basis b = (s.basis a ^^ s.basis b ^^ s.basis ci) ∧
    out.basis co = (s.basis co ^^ maj3 (s.basis a) (s.basis b) (s.basis ci)) ∧
    ∀ q, q ≠ b → q ≠ co → out.basis q = s.basis q := by
  simp only [run, writeBit_self,
    writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm,
    writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
    writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
    writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
    writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
    writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hcc.symm, maj3]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> cases s.basis co <;> rfl
  · intro q hqb hqc
    by_cases hqa : q = a
    · subst hqa
      simp only [writeBit_self, writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hac]
      cases s.basis q <;> cases s.basis ci <;> rfl
    · simp [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hqa]

private theorem addGidney_fwd_all (a b ci co : Wire)
    (hab : a ≠ b) (hac : a ≠ co) (hbc : b ≠ co)
    (hca : ci ≠ a) (hcb : ci ≠ b) (hcc : ci ≠ co)
    (s : State) (m : List Bool) (hco0 : s.basis co = false) :
    let out := run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] m s
    out.phase = s.phase ∧
    out.basis b = (s.basis b ^^ s.basis ci) ∧
    out.basis co = maj3 (s.basis a) (s.basis b) (s.basis ci) ∧
    ∀ q, q ≠ b → q ≠ co → out.basis q = s.basis q := by
  simp only [run, writeBit_self,
    writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm,
    writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
    writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
    writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
    writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
    writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hcc.symm, maj3, hco0]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · intro q hqb hqc
    by_cases hqa : q = a
    · subst hqa
      simp only [writeBit_self, writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hac]
      cases s.basis q <;> cases s.basis ci <;> rfl
    · simp [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hqa]

private theorem addGidney_bwd_all (a b ci co : Wire)
    (hab : a ≠ b) (hac : a ≠ co) (hbc : b ≠ co)
    (hca : ci ≠ a) (hcb : ci ≠ b) (hcc : ci ≠ co)
    (a0 b0 c0 : Bool) (s : State) (m : List Bool)
    (ha : s.basis a = a0) (hb : s.basis b = (b0 ^^ c0))
    (hci : s.basis ci = c0) (hco : s.basis co = maj3 a0 b0 c0) :
    let out := run [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] m s
    out.phase = s.phase ∧
    out.basis b = (a0 ^^ b0 ^^ c0) ∧
    out.basis co = false ∧
    ∀ q, q ≠ b → q ≠ co → out.basis q = s.basis q := by
  have hsplit : ([.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] : Program) =
      [.CX ci co] ++ [.measureX co [] [.CZ a b, .CZ ci b]] ++ [.CX a b] := rfl
  dsimp only
  rw [hsplit]
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CX ci co] [.measureX co [] [.CZ a b, .CZ ci b]] [.CX a b] m s
  rw [hrun]
  set s1 := run [.CX ci co] m1 s
  have hs1 : s1 = ⟨s.phase, writeBit s.basis co (s.basis co ^^ s.basis ci)⟩ := rfl
  have hm_co : s1.basis co = ((s1.basis a ^^ s1.basis ci) && s1.basis b) := by
    rw [hs1]
    simp only [writeBit_self, writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hbc,
      writeBit_of_ne _ _ hcc, ha, hb, hci, hco, maj3]
    cases a0 <;> cases b0 <;> cases c0 <;> rfl
  have hpeel := measureX_xor_and_peel a b ci co hac hbc hcc s1 m2 hm_co
  rw [hpeel]
  simp only [run, hs1, writeBit_same, writeBit_self,
    writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm,
    writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
    writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm]
  refine ⟨trivial, ?_, trivial, ?_⟩
  · rw [ha, hb]; cases a0 <;> cases b0 <;> cases c0 <;> rfl
  · intro q hqb hqc
    simp [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]

private theorem add_step_mod_carry (a0 b0 c0 : Bool) (aHi bHi k : Nat) :
    let s0 := a0 ^^ b0 ^^ c0
    let c1 := maj3 a0 b0 c0
    s0.toNat + 2 * ((bHi + aHi + c1.toNat) % 2 ^ k) =
      ((b0.toNat + 2 * bHi) + (a0.toNat + 2 * aHi) + c0.toNat) % 2 ^ (k + 1) ∧
    decide (2 ^ k ≤ bHi + aHi + c1.toNat) =
      decide (2 ^ (k + 1) ≤ (b0.toNat + 2 * bHi) + (a0.toNat + 2 * aHi) + c0.toNat) := by
  have hfa := fullAdder_arith a0 b0 c0
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hs0 : (a0 ^^ b0 ^^ c0).toNat ≤ 1 := by cases a0 <;> cases b0 <;> cases c0 <;> decide
  have hsum : (b0.toNat + 2 * bHi) + (a0.toNat + 2 * aHi) + c0.toNat =
      (a0 ^^ b0 ^^ c0).toNat + 2 * (bHi + aHi + (maj3 a0 b0 c0).toNat) := by (clear * - hfa; omega)
  rw [hsum, hpow]
  have hq := Nat.div_add_mod (bHi + aHi + (maj3 a0 b0 c0).toNat) (2 ^ k)
  have hrm := Nat.mod_lt (bHi + aHi + (maj3 a0 b0 c0).toNat) (Nat.two_pow_pos k)
  refine ⟨?_, ?_⟩
  · have hmod_eq :
        ((a0 ^^ b0 ^^ c0).toNat + 2 * (bHi + aHi + (maj3 a0 b0 c0).toNat)) % (2 * 2 ^ k) =
        (a0 ^^ b0 ^^ c0).toNat + 2 * ((bHi + aHi + (maj3 a0 b0 c0).toNat) % 2 ^ k) := by
      have hdecomp : (a0 ^^ b0 ^^ c0).toNat + 2 * (bHi + aHi + (maj3 a0 b0 c0).toNat) =
          ((a0 ^^ b0 ^^ c0).toNat + 2 * ((bHi + aHi + (maj3 a0 b0 c0).toNat) % 2 ^ k)) +
          (2 * 2 ^ k) * ((bHi + aHi + (maj3 a0 b0 c0).toNat) / 2 ^ k) := by
        linarith
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by (clear * - hs0; omega))]
    exact hmod_eq.symm
  · by_cases hc : 2 ^ k ≤ bHi + aHi + (maj3 a0 b0 c0).toNat
    · rw [decide_eq_true hc, decide_eq_true (by (clear * - hc; omega))]
    · rw [decide_eq_false hc, decide_eq_false (by (clear * - hc hs0; omega))]

/-- **Exact `addGidney` Hoare / State-Run Spec** (all `Option Wire` `cin`/`cout` cases,
    any `A.length ≤ B.length`, `1 ≤ B.length`, phase-preserving for every tape `m`). -/
theorem addGidney_spec (A B carries : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis) :
    let out := run (addGidney A B carries cin cout) m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + a + c) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b + a + c))) ∧
    ∀ q, q ∉ B ++ optL cout → out.basis q = s.basis q := by
  induction B generalizing A carries cin s m with
  | nil => simp at hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      -- Base case: B = [b], A.length ≤ 1
      have hAlen : A.length ≤ 1 := by simpa using hAB
      cases A with
      | nil =>
        cases cout with
        | none =>
          cases cin with
          | none =>
            refine ⟨rfl, ?_, (fun _ h => by cases h), fun _ _ => rfl⟩
            simp only [addGidney, List.head?_nil, List.append_nil, run, regValue_nil_eq,
              regValue_singleton_eq, optVal_none, List.length_singleton, Nat.pow_one]
            cases s.basis b <;> rfl
          | some ci =>
            have hcb : ci ≠ b := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            refine ⟨rfl, ?_, (fun _ h => by cases h), fun q hq => ?_⟩
            · simp only [addGidney, List.head?_nil, List.nil_append, run, regValue_nil_eq,
                regValue_singleton_eq, optVal_some, List.length_singleton, Nat.pow_one,
                writeBit_self]
              cases s.basis b <;> cases s.basis ci <;> rfl
            · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
              simp only [addGidney, List.head?_nil, List.nil_append, run]
              exact writeBit_of_ne _ _ hq
        | some co =>
          have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
          cases cin with
          | none =>
            refine ⟨rfl, ?_, fun co' h => ?_, fun _ _ => rfl⟩
            · simp only [addGidney, List.head?_nil, run, regValue_nil_eq, regValue_singleton_eq,
                optVal_none, List.length_singleton, Nat.pow_one]
              cases s.basis b <;> rfl
            · cases h
              simp only [addGidney, List.head?_nil, run, regValue_nil_eq, regValue_singleton_eq,
                optVal_none, List.length_singleton, Nat.pow_one]
              cases s.basis b <;> cases s.basis co <;> rfl
          | some ci =>
            have hcb : ci ≠ b := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcc : ci ≠ co := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            refine ⟨rfl, ?_, fun co' h => ?_, fun q hq => ?_⟩
            · simp only [addGidney, List.head?_nil, run, regValue_nil_eq, regValue_singleton_eq,
                optVal_some, List.length_singleton, Nat.pow_one,
                writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcc]
              cases s.basis b <;> cases s.basis ci <;> rfl
            · cases h
              simp only [addGidney, List.head?_nil, run, regValue_nil_eq, regValue_singleton_eq,
                optVal_some, List.length_singleton, Nat.pow_one,
                writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
                writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcc]
              cases s.basis b <;> cases s.basis ci <;> cases s.basis co <;> rfl
            · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
              simp only [addGidney, List.head?_nil, run, writeBit_of_ne _ _ hq.1,
                writeBit_of_ne _ _ hq.2]
      | cons a as =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hAlen; (clear * - hAlen; omega))
        subst has
        have hab : a ≠ b := ne_of_nodup_count hnd (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        cases cout with
        | none =>
          cases cin with
          | none =>
            refine ⟨rfl, ?_, (fun _ h => by cases h), fun q hq => ?_⟩
            · simp only [addGidney, List.head?_cons, List.append_nil, run, regValue_singleton_eq,
                optVal_none, List.length_singleton, Nat.pow_one, writeBit_self]
              cases s.basis a <;> cases s.basis b <;> rfl
            · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
              simp only [addGidney, List.head?_cons, List.append_nil, run]
              exact writeBit_of_ne _ _ hq
          | some ci =>
            have hcb : ci ≠ b := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            refine ⟨rfl, ?_, (fun _ h => by cases h), fun q hq => ?_⟩
            · simp only [addGidney, List.head?_cons, List.cons_append, List.nil_append, run,
                regValue_singleton_eq, optVal_some, List.length_singleton, Nat.pow_one,
                writeBit_self, writeBit_of_ne _ _ hcb]
              cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
            · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
              simp only [addGidney, List.head?_cons, List.cons_append, List.nil_append, run,
                writeBit_of_ne _ _ hq]
        | some co =>
          have hac : a ≠ co := ne_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
          have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
          cases cin with
          | none =>
            refine ⟨rfl, ?_, fun co' h => ?_, fun q hq => ?_⟩
            · simp only [addGidney, List.head?_cons, run, regValue_singleton_eq, optVal_none,
                List.length_singleton, Nat.pow_one, writeBit_self,
                writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hbc]
              cases s.basis a <;> cases s.basis b <;> rfl
            · cases h
              simp only [addGidney, List.head?_cons, run, regValue_singleton_eq, optVal_none,
                List.length_singleton, Nat.pow_one, writeBit_self,
                writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hbc,
                writeBit_of_ne _ _ hbc.symm]
              cases s.basis a <;> cases s.basis b <;> cases s.basis co <;> rfl
            · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
              simp only [addGidney, List.head?_cons, run, writeBit_of_ne _ _ hq.1,
                writeBit_of_ne _ _ hq.2]
          | some ci =>
            have hca : ci ≠ a := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcb : ci ≠ b := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcc : ci ≠ co := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hstep := addGidney_last_all a b ci co hab hac hbc hca hcb hcc s m
            refine ⟨hstep.1, ?_, fun co' h => ?_, fun q hq => ?_⟩
            · simp only [addGidney, List.head?_cons, regValue_singleton_eq, optVal_some,
                List.length_singleton, Nat.pow_one]
              rw [hstep.2.1]; cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
            · cases h
              simp only [addGidney, List.head?_cons, regValue_singleton_eq, optVal_some,
                List.length_singleton, Nat.pow_one]
              rw [hstep.2.2.1]
              cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> cases s.basis co <;> rfl
            · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
              exact hstep.2.2.2 q hq.1 hq.2
    | cons b' bs' =>
      -- Recursive step: B = b :: b' :: bs', carries = co :: cs
      cases carries with
      | nil => simp at hc
      | cons co cs =>
        let Bhi := b' :: bs'
        have hco0 : s.basis co = false := hc0 co (by simp)
        have hcs0 : AllZero cs s.basis := fun w hw => hc0 w (List.mem_cons_of_mem _ hw)
        have hbco : b ≠ co := ne_of_nodup_count hnd (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hndNext : (A.tail ++ Bhi ++ cs ++ optL (some co) ++ optL cout).Nodup :=
          nodup_of_count_le hnd (fun w => by
            have ht := count_tail_le A w
            simp only [Bhi, List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - ht; omega))
        have hABNext : A.tail.length ≤ Bhi.length := by simp [Bhi] at hAB ⊢; (clear * - hAB; omega)
        have hcNext : Bhi.length - 1 ≤ cs.length := by simp [Bhi] at hc ⊢; (clear * - hc; omega)
        have hco_not_out : co ∉ Bhi ++ optL cout := not_mem_of_nodup_count hnd (fun w => by
          simp only [Bhi, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hb_not_out : b ∉ Bhi ++ optL cout := not_mem_of_nodup_count hnd (fun w => by
          simp only [Bhi, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec_frame : ∀ (s1 : State) (m2 : List Bool),
            (∀ q, q ≠ b → q ≠ co → s1.basis q = s.basis q) →
            let s2 := run (addGidney A.tail Bhi cs (some co) cout) m2 s1
            s2.phase = s1.phase ∧
            regValue Bhi s2.basis =
              (regValue Bhi s.basis + regValue A.tail s.basis + (s1.basis co).toNat) % 2 ^ Bhi.length ∧
            (∀ cOut, cout = some cOut →
              s2.basis cOut = (s.basis cOut ^^
                decide (2 ^ Bhi.length ≤ regValue Bhi s.basis + regValue A.tail s.basis + (s1.basis co).toNat))) ∧
            ∀ q, q ∉ Bhi ++ optL cout → s2.basis q = s1.basis q := by
          intro s1 m2 hs1_eq
          have hcs1 : AllZero cs s1.basis := hcs0.congr (fun w hw => hs1_eq w
            (fun hwb => by subst hwb; exact not_mem_of_nodup_count hnd (fun u => by
              simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)) hw)
            (fun hwc => by subst hwc; exact not_mem_of_nodup_count hnd (fun u => by
              simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)) hw))
          have hr := ih A.tail cs (some co) hndNext (by simp [Bhi]) hABNext hcNext s1 m2 hcs1
          have hBhi_eq : regValue Bhi s1.basis = regValue Bhi s.basis :=
            regValue_congr Bhi _ _ (fun q hq => hs1_eq q
              (fun h => hb_not_out (h ▸ List.mem_append_left _ hq))
              (fun h => hco_not_out (h ▸ List.mem_append_left _ hq)))
          have hAt_eq : regValue A.tail s1.basis = regValue A.tail s.basis :=
            regValue_congr A.tail _ _ (fun q hq => hs1_eq q
              (fun h => not_mem_of_nodup_count hnd (fun u => by
                have ht := count_tail_le A u
                simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - ht; omega)) (h ▸ hq))
              (fun h => not_mem_of_nodup_count hnd (fun u => by
                have ht := count_tail_le A u
                simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - ht; omega)) (h ▸ hq)))
          rw [hBhi_eq, hAt_eq, optVal_some] at hr
          refine ⟨hr.1, hr.2.1, fun cOut hcOut => ?_, hr.2.2.2⟩
          rw [hr.2.2.1 cOut hcOut, hs1_eq cOut
            (fun h => hb_not_out (by simp [hcOut, h]))
            (fun h => hco_not_out (by simp [hcOut, h]))]
        -- Case split on (A, cin)
        cases A with
        | nil =>
          cases cin with
          | none =>
            have hrec := hrec_frame s m (fun _ _ _ => rfl)
            simp only [addGidney, List.head?_nil, List.tail_nil, List.nil_append, List.append_nil,
              hco0, Bool.toNat_false, regValue_nil_eq, optVal_none, Nat.add_zero] at hrec ⊢
            have harith := add_step_mod_carry false (s.basis b) false 0 (regValue Bhi s.basis) Bhi.length
            simp only [Bool.false_xor, Bool.xor_false, maj3, Bool.false_and, Bool.and_false,
              Bool.toNat_false, Nat.add_zero, Nat.mul_zero] at harith
            refine ⟨hrec.1, ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
            · rw [regValue_cons_eq b Bhi, regValue_cons_eq b Bhi, hrec.2.2.2 b hb_not_out, hrec.2.1]
              simpa [List.length_cons, Bhi] using harith.1
            · rw [hrec.2.2.1 cOut hcOut, regValue_cons_eq b Bhi]
              simpa [List.length_cons, Bhi] using congrArg (s.basis cOut ^^ ·) harith.2
            · have hq' : q ≠ b ∧ q ∉ Bhi ++ optL cout := by simpa [Bhi] using hq
              exact hrec.2.2.2 q hq'.2
          | some ci =>
            have hcb : ci ≠ b := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcc : ci ≠ co := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hci_not_out : ci ∉ Bhi ++ optL cout := not_mem_of_nodup_count hnd (fun w => by
              simp only [Bhi, List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            dsimp only
            unfold addGidney
            simp only [List.head?_nil, List.tail_nil]
            obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX ci b co] (addGidney [] Bhi cs (some co) cout)
              [.measureX co [] [.CZ ci b], .CX ci b] m s
            rw [hrun]
            set s1 := run [.CCX ci b co] m1 s
            have hs1 : s1 = ⟨s.phase, writeBit s.basis co (s.basis ci && s.basis b)⟩ := by
              simp [s1, run, hco0]
            have hs1_eq : ∀ q, q ≠ b → q ≠ co → s1.basis q = s.basis q := fun q _ hqc => by
              rw [hs1]; exact writeBit_of_ne _ _ hqc
            set midP := addGidney [] Bhi cs (some co) cout
            set s2 := run midP m2 s1
            have hrec := hrec_frame s1 m2 hs1_eq
            simp only [List.tail_nil] at hrec
            have hs2_co : s2.basis co = (s2.basis ci && s2.basis b) := by
              rw [hrec.2.2.2 co hco_not_out, hrec.2.2.2 ci hci_not_out, hrec.2.2.2 b hb_not_out, hs1]
              simp [writeBit_self, writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hbco]
            have hbwd_split : ([.measureX co [] [.CZ ci b], .CX ci b] : Program) =
                [.measureX co [] [.CZ ci b]] ++ [.CX ci b] := rfl
            rw [hbwd_split]
            obtain ⟨m3a, m3b, hrun3⟩ := run_append2 [.measureX co [] [.CZ ci b]] [.CX ci b] m3 s2
            rw [hrun3]
            have hpeel := measureX_and_peel' ci b co hcc hbco s2 m3a hs2_co
            rw [hpeel]
            simp only [run, writeBit_self, writeBit_of_ne _ _ hcb,
              writeBit_of_ne _ _ hbco, writeBit_of_ne _ _ hcc]
            have hs2_b : s2.basis b = s.basis b := by
              rw [hrec.2.2.2 b hb_not_out, hs1]; exact writeBit_of_ne _ _ hbco
            have hs2_ci : s2.basis ci = s.basis ci := by
              rw [hrec.2.2.2 ci hci_not_out, hs1]; exact writeBit_of_ne _ _ hcc
            have hs1_co : s1.basis co = maj3 false (s.basis b) (s.basis ci) := by
              rw [hs1]; dsimp only; rw [writeBit_self]; cases s.basis b <;> cases s.basis ci <;> rfl
            have hBhi_s3 : regValue Bhi (writeBit (writeBit s2.basis co false) b (s2.basis b ^^ s2.basis ci)) =
                regValue Bhi s2.basis :=
              regValue_congr Bhi _ _ (fun q hq => by
                have hqb : q ≠ b := fun h => hb_not_out (h ▸ List.mem_append_left _ hq)
                have hqc : q ≠ co := fun h => hco_not_out (h ▸ List.mem_append_left _ hq)
                simp [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc])
            have harith := add_step_mod_carry false (s.basis b) (s.basis ci) 0 (regValue Bhi s.basis) Bhi.length
            simp only [Bool.false_xor, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at harith
            refine ⟨hrec.1.trans (by rw [hs1]), ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
            · rw [regValue_cons_eq b Bhi, regValue_cons_eq b Bhi, hBhi_s3, hrec.2.1, hs1_co,
                writeBit_self, hs2_b, hs2_ci]
              simp only [regValue_nil_eq, optVal_some, Nat.add_zero, List.length_cons, Bhi]
              simpa [Bool.xor_comm] using harith.1
            · have hq1 : cOut ≠ b := fun h => hb_not_out (by simp [hcOut, h])
              have hq2 : cOut ≠ co := fun h => hco_not_out (by simp [hcOut, h])
              rw [writeBit_of_ne _ _ hq1, writeBit_of_ne _ _ hq2, hrec.2.2.1 cOut hcOut, hs1_co]
              simp only [regValue_nil_eq, regValue_cons_eq, optVal_some, Nat.add_zero, List.length_cons, Bhi]
              simp only [Bhi, List.length_cons, regValue_cons_eq] at harith
              exact congrArg (s.basis cOut ^^ ·) harith.2
            · have hq' : q ≠ b ∧ q ∉ Bhi ++ optL cout := by simpa [Bhi] using hq
              rw [writeBit_of_ne _ _ hq'.1]
              by_cases hqc : q = co
              · subst hqc; simp [writeBit_self, hco0]
              · rw [writeBit_of_ne _ _ hqc, hrec.2.2.2 q hq'.2, hs1_eq q hq'.1 hqc]
        | cons a as =>
          have hab : a ≠ b := ne_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hac : a ≠ co := ne_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have ha_not_out : a ∉ Bhi ++ optL cout := not_mem_of_nodup_count hnd (fun w => by
            simp only [Bhi, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          cases cin with
          | none =>
            dsimp only
            unfold addGidney
            simp only [List.head?_cons, List.tail_cons]
            obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX a b co] (addGidney as Bhi cs (some co) cout)
              [.measureX co [] [.CZ a b], .CX a b] m s
            rw [hrun]
            set s1 := run [.CCX a b co] m1 s
            have hs1 : s1 = ⟨s.phase, writeBit s.basis co (s.basis a && s.basis b)⟩ := by
              simp [s1, run, hco0]
            have hs1_eq : ∀ q, q ≠ b → q ≠ co → s1.basis q = s.basis q := fun q _ hqc => by
              rw [hs1]; exact writeBit_of_ne _ _ hqc
            set midP := addGidney as Bhi cs (some co) cout
            set s2 := run midP m2 s1
            have hrec := hrec_frame s1 m2 hs1_eq
            simp only [List.tail_cons] at hrec
            have hs2_co : s2.basis co = (s2.basis a && s2.basis b) := by
              rw [hrec.2.2.2 co hco_not_out, hrec.2.2.2 a ha_not_out, hrec.2.2.2 b hb_not_out, hs1]
              simp [writeBit_self, writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hbco]
            have hbwd_split : ([.measureX co [] [.CZ a b], .CX a b] : Program) =
                [.measureX co [] [.CZ a b]] ++ [.CX a b] := rfl
            rw [hbwd_split]
            obtain ⟨m3a, m3b, hrun3⟩ := run_append2 [.measureX co [] [.CZ a b]] [.CX a b] m3 s2
            rw [hrun3]
            have hpeel := measureX_and_peel' a b co hac hbco s2 m3a hs2_co
            rw [hpeel]
            simp only [run, writeBit_self, writeBit_of_ne _ _ hab,
              writeBit_of_ne _ _ hbco, writeBit_of_ne _ _ hac]
            have hs2_b : s2.basis b = s.basis b := by
              rw [hrec.2.2.2 b hb_not_out, hs1]; exact writeBit_of_ne _ _ hbco
            have hs2_a : s2.basis a = s.basis a := by
              rw [hrec.2.2.2 a ha_not_out, hs1]; exact writeBit_of_ne _ _ hac
            have hs1_co : s1.basis co = maj3 (s.basis a) (s.basis b) false := by
              rw [hs1]; dsimp only; rw [writeBit_self]; cases s.basis a <;> cases s.basis b <;> rfl
            have hBhi_s3 : regValue Bhi (writeBit (writeBit s2.basis co false) b (s2.basis b ^^ s2.basis a)) =
                regValue Bhi s2.basis :=
              regValue_congr Bhi _ _ (fun q hq => by
                have hqb : q ≠ b := fun h => hb_not_out (h ▸ List.mem_append_left _ hq)
                have hqc : q ≠ co := fun h => hco_not_out (h ▸ List.mem_append_left _ hq)
                simp [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc])
            have harith := add_step_mod_carry (s.basis a) (s.basis b) false (regValue as s.basis) (regValue Bhi s.basis) Bhi.length
            simp only [Bool.xor_false, Bool.toNat_false, Nat.add_zero] at harith
            refine ⟨hrec.1.trans (by rw [hs1]), ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
            · rw [regValue_cons_eq b Bhi, regValue_cons_eq b Bhi, regValue_cons_eq a as,
                hBhi_s3, hrec.2.1, hs1_co, writeBit_self, hs2_b, hs2_a]
              simp only [optVal_none, Nat.add_zero, List.length_cons, Bhi]
              simpa [Bool.xor_comm] using harith.1
            · have hq1 : cOut ≠ b := fun h => hb_not_out (by simp [hcOut, h])
              have hq2 : cOut ≠ co := fun h => hco_not_out (by simp [hcOut, h])
              rw [writeBit_of_ne _ _ hq1, writeBit_of_ne _ _ hq2, hrec.2.2.1 cOut hcOut, hs1_co]
              simp only [regValue_cons_eq, optVal_none, Nat.add_zero, List.length_cons, Bhi]
              simp only [Bhi, List.length_cons, regValue_cons_eq] at harith
              exact congrArg (s.basis cOut ^^ ·) harith.2
            · have hq' : q ≠ b ∧ q ∉ Bhi ++ optL cout := by simpa [Bhi] using hq
              rw [writeBit_of_ne _ _ hq'.1]
              by_cases hqc : q = co
              · subst hqc; simp [writeBit_self, hco0]
              · rw [writeBit_of_ne _ _ hqc, hrec.2.2.2 q hq'.2, hs1_eq q hq'.1 hqc]
          | some ci =>
            have hca : ci ≠ a := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcb : ci ≠ b := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcc : ci ≠ co := ne_of_nodup_count hnd (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hci_not_out : ci ∉ Bhi ++ optL cout := not_mem_of_nodup_count hnd (fun w => by
              simp only [Bhi, List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            dsimp only
            unfold addGidney
            simp only [List.head?_cons, List.tail_cons]
            obtain ⟨m1, m2, m3, hrun⟩ := run_append3
              [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a]
              (addGidney as Bhi cs (some co) cout)
              [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] m s
            rw [hrun]
            set s1 := run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] m1 s
            have hf := addGidney_fwd_all a b ci co hab hac hbco hca hcb hcc s m1 hco0
            set midP := addGidney as Bhi cs (some co) cout
            set s2 := run midP m2 s1
            have hrec := hrec_frame s1 m2 hf.2.2.2
            simp only [List.tail_cons] at hrec
            have hs2_a : s2.basis a = s.basis a := by
              rw [hrec.2.2.2 a ha_not_out, hf.2.2.2 a hab hac]
            have hs2_b : s2.basis b = (s.basis b ^^ s.basis ci) := by
              rw [hrec.2.2.2 b hb_not_out, hf.2.1]
            have hs2_ci : s2.basis ci = s.basis ci := by
              rw [hrec.2.2.2 ci hci_not_out, hf.2.2.2 ci hcb hcc]
            have hs2_co : s2.basis co = maj3 (s.basis a) (s.basis b) (s.basis ci) := by
              rw [hrec.2.2.2 co hco_not_out, hf.2.2.1]
            have hbwd := addGidney_bwd_all a b ci co hab hac hbco hca hcb hcc
              (s.basis a) (s.basis b) (s.basis ci) s2 m3 hs2_a hs2_b hs2_ci hs2_co
            set s3 := run [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] m3 s2
            have hBhi_s3 : regValue Bhi s3.basis = regValue Bhi s2.basis :=
              regValue_congr Bhi _ _ (fun q hq => hbwd.2.2.2 q
                (fun h => hb_not_out (h ▸ List.mem_append_left _ hq))
                (fun h => hco_not_out (h ▸ List.mem_append_left _ hq)))
            have harith := add_step_mod_carry (s.basis a) (s.basis b) (s.basis ci)
              (regValue as s.basis) (regValue Bhi s.basis) Bhi.length
            dsimp only at harith
            refine ⟨hbwd.1.trans (hrec.1.trans hf.1), ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
            · rw [regValue_cons_eq b Bhi, regValue_cons_eq b Bhi, regValue_cons_eq a as,
                hBhi_s3, hrec.2.1, hf.2.2.1, hbwd.2.1]
              simp only [optVal_some, List.length_cons, Bhi]
              exact harith.1
            · have hq1 : cOut ≠ b := fun h => hb_not_out (by simp [hcOut, h])
              have hq2 : cOut ≠ co := fun h => hco_not_out (by simp [hcOut, h])
              rw [hbwd.2.2.2 cOut hq1 hq2, hrec.2.2.1 cOut hcOut, hf.2.2.1]
              rw [regValue_cons_eq b Bhi, regValue_cons_eq a as]
              simp only [optVal_some, List.length_cons, Bhi]
              exact congrArg (s.basis cOut ^^ ·) harith.2
            · have hq' : q ≠ b ∧ q ∉ Bhi ++ optL cout := by simpa [Bhi] using hq
              by_cases hqc : q = co
              · subst hqc; exact hbwd.2.2.1.trans hco0.symm
              · rw [hbwd.2.2.2 q hq'.1 hqc, hrec.2.2.2 q hq'.2, hf.2.2.2 q hq'.1 hqc]

/-- **Exact `subGidney` Hoare / State-Run Spec** (`B := (B + 2^n - (A + cin)) mod 2^n`,
    `cout ^= decide (B < A + cin)`). -/
theorem subGidney_spec (A B carries : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis) :
    let out := run (subGidney A B carries cin cout) m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + 2 ^ B.length - (a + c)) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (b < a + c))) ∧
    ∀ q, q ∉ B ++ optL cout → out.basis q = s.basis q := by
  have hBnd : B.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append]; (clear * -; omega))
  dsimp only
  unfold subGidney
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (notReg B) (addGidney A B carries cin cout) (notReg B) m s
  rw [hrun]
  set s1 := run (notReg B) m1 s
  have h1 := notReg_spec B hBnd s m1
  have hB_disj_A : ∀ w ∈ A, w ∉ B := fun w hw hb =>
    not_mem_of_nodup_append_left (nodup_of_count_le hnd (fun u => by simp only [List.count_append]; (clear * -; omega))) hw hb
  have hB_disj_c : ∀ w ∈ carries, w ∉ B := fun w hw hb =>
    not_mem_of_nodup_append_right (nodup_of_count_le hnd (fun u => by simp only [List.count_append]; (clear * -; omega))) hw hb
  have hB_disj_ci : ∀ w ∈ optL cin, w ∉ B := fun w hw hb =>
    not_mem_of_nodup_append_right (nodup_of_count_le hnd (fun u => by simp only [List.count_append]; (clear * -; omega))) hw hb
  have hB_disj_co : ∀ w ∈ optL cout, w ∉ B := fun w hw hb =>
    not_mem_of_nodup_append_right (nodup_of_count_le hnd (fun u => by simp only [List.count_append]; (clear * -; omega))) hw hb
  have hcs1 : AllZero carries s1.basis := hc0.congr (fun w hw => h1.2.2 w (hB_disj_c w hw))
  set s2 := run (addGidney A B carries cin cout) m2 s1
  have h2 := addGidney_spec A B carries cin cout hnd hB hAB hc s1 m2 hcs1
  have hA1 : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => h1.2.2 w (hB_disj_A w hw))
  have hci1 : optVal cin s1.basis = optVal cin s.basis :=
    optVal_congr cin _ _ (fun w hw => h1.2.2 w (hB_disj_ci w hw))
  have h3 := notReg_spec B hBnd s2 m3
  set s3 := run (notReg B) m3 s2
  have ha_lt : regValue A s.basis < 2 ^ B.length :=
    Nat.lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAB)
  have hb_lt : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hc_le : optVal cin s.basis ≤ 1 := optVal_le_one cin s.basis
  have hcc := complement_add_complement (regValue A s.basis) (regValue B s.basis) (optVal cin s.basis) (2 ^ B.length) ha_lt hb_lt hc_le
  refine ⟨h3.1.trans (h2.1.trans h1.1), ?_, fun co hco => ?_, fun q hq => ?_⟩
  · rw [h3.2.1, h2.2.1, h1.2.1, hA1, hci1]; exact hcc.1
  · have hco_notB : co ∉ B := hB_disj_co co (by simp [hco])
    rw [h3.2.2 co hco_notB, h2.2.2.1 co hco, h1.2.2 co hco_notB, h1.2.1, hA1, hci1]
    exact congrArg (s.basis co ^^ ·) hcc.2
  · simp only [List.mem_append, not_or] at hq
    rw [h3.2.2 q hq.1, h2.2.2.2 q (by simp [hq.1, hq.2]), h1.2.2 q hq.1]


section AddGidneyOptSec

def regValueOpt : List (Option Wire) → BasisState → Nat
  | [], _ => 0
  | none :: ws, b => 2 * regValueOpt ws b
  | some w :: ws, b => (b w).toNat + 2 * regValueOpt ws b

theorem regValueOpt_lt (A : List (Option Wire)) (b : BasisState) :
    regValueOpt A b < 2 ^ A.length := by
  induction A with
  | nil => simp [regValueOpt]
  | cons o os ih =>
    cases o with
    | none => simp only [regValueOpt, List.length_cons, Nat.pow_succ']; omega
    | some w =>
      have := Bool.toNat_le (b w)
      simp only [regValueOpt, List.length_cons, Nat.pow_succ']; omega

theorem regValueOpt_congr (A : List (Option Wire)) (b1 b2 : BasisState)
    (h : ∀ w ∈ optWires A, b1 w = b2 w) : regValueOpt A b1 = regValueOpt A b2 := by
  induction A with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | none => simp only [regValueOpt]; rw [ih h]
    | some w =>
      simp only [regValueOpt]
      rw [h w (by simp [optWires]), ih (fun x hx => h x (by simp [optWires, hx]))]

theorem v33OptWires_len (u2 u3 u4 u5 neg : Wire) :
    (v33OptWires u2 u3 u4 u5 neg).length = 33 := rfl

theorem v33OptWires_mem (u2 u3 u4 u5 neg w : Wire)
    (hw : w ∈ optWires (v33OptWires u2 u3 u4 u5 neg)) :
    w ∈ [u2, u3, u4, u5, neg] := by
  simp only [v33OptWires, List.replicate, List.cons_append, List.nil_append,
    optWires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem regValueOpt_v33 (u2 u3 u4 u5 neg : Wire) (b : BasisState) :
    regValueOpt (v33OptWires u2 u3 u4 u5 neg) b =
      (b u5).toNat + 2 ^ 4 * (b u4).toNat + (b u3).toNat * (2 ^ 10 - 2 ^ 6) +
      (b u2).toNat * 2 ^ 10 + (b neg).toNat * (2 ^ 33 - 2 ^ 11) := by
  simp only [v33OptWires, List.replicate, List.cons_append, List.nil_append, regValueOpt]
  ring

private def maj3_opt (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private theorem wb_self (b : BasisState) (q : Wire) (v : Bool) :
    ECDSAAdd.writeBit b q v q = v := by simp [ECDSAAdd.writeBit]

private theorem wb_ne (b : BasisState) (q : Wire) (v : Bool) {w : Wire} (h : w ≠ q) :
    ECDSAAdd.writeBit b q v w = b w := by simp [ECDSAAdd.writeBit, h]

private def corrEval_opt : List Correction → BasisState → Bool
  | [], _ => false
  | .Z w :: cs, b => b w ^^ corrEval_opt cs b
  | .CZ u v :: cs, b => (b u && b v) ^^ corrEval_opt cs b

private theorem correct_eq_corrEval_opt (cs : List Correction) (s : State) :
    (correct cs s).phase = (s.phase ^^ corrEval_opt cs s.basis) ∧
    (correct cs s).basis = s.basis := by
  induction cs generalizing s with
  | nil => simp [correct, corrEval_opt]
  | cons c cs ih =>
    cases c with
    | Z w =>
      have h := ih ⟨s.phase ^^ s.basis w, s.basis⟩
      exact ⟨by simp [correct, corrEval_opt, h.1, Bool.xor_assoc], by simp [correct, h.2]⟩
    | CZ u v =>
      have h := ih ⟨s.phase ^^ (s.basis u && s.basis v), s.basis⟩
      exact ⟨by simp [correct, corrEval_opt, h.1, Bool.xor_assoc], by simp [correct, h.2]⟩

private theorem state_eq {s1 s2 : State} (hp : s1.phase = s2.phase) (hb : ∀ w, s1.basis w = s2.basis w) :
    s1 = s2 := by cases s1; cases s2; congr 1; funext w; exact hb w

private theorem measureX_peel_opt (co : Wire) (cs : List Correction) (s : State) (m : List Bool)
    (hco : s.basis co = corrEval_opt cs (ECDSAAdd.writeBit s.basis co false)) :
    run [.measureX co [] cs] m s = ⟨s.phase, ECDSAAdd.writeBit s.basis co false⟩ := by
  simp only [run, measureAndCorrect]
  cases m.headD false
  · exact state_eq (by simp [correct]) (fun w => by simp [correct, ECDSAAdd.writeBit])
  · simp only [↓reduceIte, Bool.true_and]
    have hce := correct_eq_corrEval_opt cs ⟨s.phase ^^ s.basis co, ECDSAAdd.writeBit s.basis co false⟩
    exact state_eq (by rw [hce.1]; dsimp only; rw [← hco, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]) (fun _ => hce.2 ▸ rfl)

private theorem measureX_and_peel_opt (a b co : Wire) (ha : a ≠ co) (hb : b ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = (s.basis a && s.basis b)) :
    run [.measureX co [] [.CZ a b]] m s = ⟨s.phase, ECDSAAdd.writeBit s.basis co false⟩ :=
  measureX_peel_opt co [.CZ a b] s m (by simp [corrEval_opt, wb_ne _ _ _ ha, wb_ne _ _ _ hb, hco])

private theorem measureX_xor_and_peel_opt (a b ci co : Wire) (ha : a ≠ co) (hb : b ≠ co) (hc : ci ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = ((s.basis a ^^ s.basis ci) && s.basis b)) :
    run [.measureX co [] [.CZ a b, .CZ ci b]] m s = ⟨s.phase, ECDSAAdd.writeBit s.basis co false⟩ :=
  measureX_peel_opt co [.CZ a b, .CZ ci b] s m (by
    simp only [corrEval_opt, wb_ne _ _ _ ha, wb_ne _ _ _ hb, wb_ne _ _ _ hc, hco]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl)

private theorem add_bit_step_arith_opt (a0 b0 c0 : Bool) (Ahi Bhi M : Nat) (hM : 0 < M) :
    let s0 := (b0 ^^ (a0 ^^ c0)).toNat
    let c1 := (maj3_opt c0 b0 a0).toNat
    s0 + 2 * ((Bhi + Ahi + c1) % M) =
      (b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat) % (2 * M) ∧
    decide (M ≤ Bhi + Ahi + c1) =
      decide (2 * M ≤ b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat) := by
  dsimp only
  have h1 : (b0 ^^ (a0 ^^ c0)).toNat + 2 * (maj3_opt c0 b0 a0).toNat = b0.toNat + a0.toNat + c0.toNat := by
    cases a0 <;> cases b0 <;> cases c0 <;> rfl
  have hlt2 : (b0 ^^ (a0 ^^ c0)).toNat < 2 := by cases (b0 ^^ (a0 ^^ c0)) <;> decide
  set s0 := (b0 ^^ (a0 ^^ c0)).toNat
  set c1 := (maj3_opt c0 b0 a0).toNat
  have htot : b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat = s0 + 2 * (Bhi + Ahi + c1) := by omega
  rw [htot]
  have hdiv := Nat.mod_add_div (Bhi + Ahi + c1) M
  have hltM : (Bhi + Ahi + c1) % M < M := Nat.mod_lt _ hM
  have hmod : (s0 + 2 * (Bhi + Ahi + c1)) % (2 * M) = s0 + 2 * ((Bhi + Ahi + c1) % M) := by
    have hrew : s0 + 2 * (Bhi + Ahi + c1) =
        (s0 + 2 * ((Bhi + Ahi + c1) % M)) + (2 * M) * ((Bhi + Ahi + c1) / M) := by
      have : 2 * (Bhi + Ahi + c1) = 2 * ((Bhi + Ahi + c1) % M) + (2 * M) * ((Bhi + Ahi + c1) / M) := by
        calc 2 * (Bhi + Ahi + c1)
            = 2 * ((Bhi + Ahi + c1) % M + M * ((Bhi + Ahi + c1) / M)) := by rw [hdiv]
          _ = 2 * ((Bhi + Ahi + c1) % M) + (2 * M) * ((Bhi + Ahi + c1) / M) := by ring
      omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hmod.symm, ?_⟩
  by_cases hge : M ≤ Bhi + Ahi + c1
  · simp [hge, show 2 * M ≤ s0 + 2 * (Bhi + Ahi + c1) by omega]
  · simp [hge, show ¬ (2 * M ≤ s0 + 2 * (Bhi + Ahi + c1)) by omega]

private theorem regValueOpt_cons_head (A : List (Option Wire)) (b : BasisState) :
    regValueOpt A b = (match (A.head?).join with | some a => (b a).toNat | none => 0) + 2 * regValueOpt A.tail b := by
  cases A with
  | nil => rfl
  | cons o os => cases o <;> simp [regValueOpt]

private theorem optWires_tail_sub (A : List (Option Wire)) {w : Wire} (hw : w ∈ optWires A.tail) : w ∈ optWires A := by
  cases A with
  | nil => simp [optWires] at hw
  | cons o os =>
    cases o with
    | none => exact hw
    | some x => exact List.mem_cons_of_mem x hw

private theorem optWires_head_mem (A : List (Option Wire)) {a : Wire} (ha : (A.head?).join = some a) : a ∈ optWires A := by
  cases A with
  | nil => simp at ha
  | cons o os => cases o <;> simp [optWires] at ha ⊢; exact Or.inl ha.symm

private theorem nodup_ne {L : List Wire} {x y : Wire} (hnd : L.Nodup)
    (hle : ∀ w, ([x, y] : List Wire).count w ≤ L.count w) : x ≠ y := by
  intro heq; subst heq
  have h1 := List.nodup_iff_count_le_one.mp hnd x
  have h2 := hle x
  simp at h2; omega

private theorem nodup_sub {L1 L2 : List Wire} (hnd : L2.Nodup) (hle : ∀ w, L1.count w ≤ L2.count w) : L1.Nodup :=
  List.nodup_iff_count_le_one.mpr fun w => (hle w).trans (List.nodup_iff_count_le_one.mp hnd w)

private theorem nodup_not_mem {L A : List Wire} {x : Wire} (hnd : L.Nodup)
    (hle : ∀ w, [x].count w + A.count w ≤ L.count w) : x ∉ A := by
  intro hx
  have h1 := List.nodup_iff_count_le_one.mp hnd x
  have h2 := hle x
  have h3 : 1 ≤ A.count x := List.count_pos_iff.mpr hx
  simp at h2; omega

private theorem addGidneyOpt_spec_raw (A : List (Option Wire)) (B carries : List Wire) (cin cout : Option Wire)
    (hB : 1 ≤ B.length) (hA : A.length ≤ B.length) (hC : B.length - 1 ≤ carries.length)
    (hnd : (B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (s : State) (m : List Bool) (hz : AllZero carries s.basis) :
    let s' := run (addGidneyOpt A B carries cin cout) m s
    let vA := regValueOpt A s.basis
    let vB := regValue B s.basis
    let vCi := optVal cin s.basis
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
    regValue B s'.basis = (vB + vA + vCi) % 2 ^ B.length ∧
    (∀ co, cout = some co → s'.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ vB + vA + vCi))) := by
  induction B generalizing A carries cin s m with
  | nil => simp at hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hAtail : A.tail = [] := by
        cases A with
        | nil => rfl
        | cons _ t => simp at hA; exact hA
      have hvA : regValueOpt A s.basis = (match (A.head?).join with | some a => (s.basis a).toNat | none => 0) := by
        rw [regValueOpt_cons_head, hAtail]; simp [regValueOpt]
      dsimp only [addGidneyOpt]
      cases ha : (A.head?).join with
      | none =>
        rw [hvA, ha]
        cases cin with
        | none =>
          cases cout with
          | none =>
            refine ⟨rfl, fun _ _ => rfl, ?_, fun _ h => by cases h⟩
            simp [run, regValue_singleton_eq, optVal, List.length_singleton, Nat.pow_one]; cases s.basis b <;> rfl
          | some co =>
            refine ⟨rfl, fun _ _ => rfl, ?_, fun co' hco => by cases hco; simp [run, regValue_singleton_eq, optVal, List.length_singleton, Nat.pow_one]; cases s.basis b <;> cases s.basis co <;> rfl⟩
            simp [run, regValue_singleton_eq, optVal, List.length_singleton, Nat.pow_one]; cases s.basis b <;> rfl
        | some ci =>
          have hcb : ci ≠ b := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
          cases cout with
          | none =>
            refine ⟨rfl, ?_, ?_, fun _ h => by cases h⟩
            · intro w hw; have hwb : w ≠ b := fun h => hw (by simp [h])
              simp [run, wb_ne _ _ _ hwb]
            · simp [run, regValue_singleton_eq, optVal, wb_self]; cases s.basis b <;> cases s.basis ci <;> rfl
          | some co =>
            have hco : ci ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
            have hbo : b ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro w hw
              have hwb : w ≠ b := fun h => hw (by simp [h])
              have hwo : w ≠ co := fun h => hw (by simp [optL, h])
              simp [run, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo]
            · simp [run, regValue_singleton_eq, optVal, wb_self, wb_ne _ _ _ hbo, wb_ne _ _ _ hco]
              cases s.basis b <;> cases s.basis ci <;> rfl
            · intro co' hco'; cases hco'
              simp [run, regValue_singleton_eq, optVal, wb_ne _ _ _ hbo.symm, wb_self]
              cases s.basis b <;> cases s.basis ci <;> rfl
      | some a =>
        have haM : a ∈ optWires A := optWires_head_mem A ha
        have haN := hdisj a haM
        have hab : a ≠ b := fun h => haN (by simp [h])
        rw [hvA, ha]
        cases cin with
        | none =>
          cases cout with
          | none =>
            refine ⟨rfl, ?_, ?_, fun _ h => by cases h⟩
            · intro w hw; have hwb : w ≠ b := fun h => hw (by simp [h])
              simp [run, wb_ne _ _ _ hwb]
            · simp [run, regValue_singleton_eq, optVal, wb_self]; cases s.basis b <;> cases s.basis a <;> rfl
          | some co =>
            have hao : a ≠ co := fun h => haN (by simp [optL, h])
            have hbo : b ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append])
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro w hw
              have hwb : w ≠ b := fun h => hw (by simp [h])
              have hwo : w ≠ co := fun h => hw (by simp [optL, h])
              simp [run, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo]
            · simp [run, regValue_singleton_eq, optVal, wb_self, wb_ne _ _ _ hbo, wb_ne _ _ _ hao]
              cases s.basis b <;> cases s.basis a <;> rfl
            · intro co' hco'; cases hco'
              simp [run, regValue_singleton_eq, optVal, wb_ne _ _ _ hbo.symm, wb_self]
              cases s.basis b <;> cases s.basis a <;> rfl
        | some ci =>
          have hac : a ≠ ci := fun h => haN (by simp [optL, h])
          have hcb : ci ≠ b := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
          cases cout with
          | none =>
            refine ⟨rfl, ?_, ?_, fun _ h => by cases h⟩
            · intro w hw; have hwb : w ≠ b := fun h => hw (by simp [h])
              simp [run, wb_ne _ _ _ hwb]
            · simp [run, regValue_singleton_eq, optVal, wb_self, wb_ne _ _ _ hcb]
              cases s.basis b <;> cases s.basis a <;> cases s.basis ci <;> rfl
          | some co =>
            have hao : a ≠ co := fun h => haN (by simp [optL, h])
            have hco : ci ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
            have hbo : b ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
            refine ⟨rfl, ?_, ?_, ?_⟩
            · intro w hw
              have hwb : w ≠ b := fun h => hw (by simp [h])
              have hwo : w ≠ co := fun h => hw (by simp [optL, h])
              dsimp only [run]
              by_cases hwa : w = a
              · subst hwa
                simp only [wb_self, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo, wb_ne _ _ _ hac, wb_ne _ _ _ hac.symm,
                  wb_ne _ _ _ hcb, wb_ne _ _ _ hcb.symm, wb_ne _ _ _ hbo, wb_ne _ _ _ hbo.symm,
                  wb_ne _ _ _ hco, wb_ne _ _ _ hco.symm]
                cases s.basis ci <;> cases s.basis w <;> rfl
              · simp only [wb_ne _ _ _ hwb, wb_ne _ _ _ hwo, wb_ne _ _ _ hwa]
            · dsimp only [run]; simp only [regValue_singleton_eq, optVal_some]
              simp only [wb_self, wb_ne _ _ _ hab, wb_ne _ _ _ hac, wb_ne _ _ _ hao, wb_ne _ _ _ hcb, wb_ne _ _ _ hco, wb_ne _ _ _ hbo,
                wb_ne _ _ _ hab.symm, wb_ne _ _ _ hac.symm, wb_ne _ _ _ hao.symm, wb_ne _ _ _ hcb.symm, wb_ne _ _ _ hco.symm, wb_ne _ _ _ hbo.symm,
                List.length_singleton, Nat.pow_one]
              cases s.basis b <;> cases s.basis a <;> cases s.basis ci <;> rfl
            · intro co' hco'; cases hco'
              dsimp only [run]; simp only [regValue_singleton_eq, optVal_some]
              simp only [wb_self, wb_ne _ _ _ hab, wb_ne _ _ _ hac, wb_ne _ _ _ hao, wb_ne _ _ _ hcb, wb_ne _ _ _ hco, wb_ne _ _ _ hbo,
                wb_ne _ _ _ hab.symm, wb_ne _ _ _ hac.symm, wb_ne _ _ _ hao.symm, wb_ne _ _ _ hcb.symm, wb_ne _ _ _ hco.symm, wb_ne _ _ _ hbo.symm,
                List.length_singleton, Nat.pow_one]
              cases s.basis co <;> cases s.basis b <;> cases s.basis a <;> cases s.basis ci <;> rfl
    | cons b' bs' =>
      cases carries with
      | nil => simp at hC
      | cons co cs =>
        dsimp only [addGidneyOpt]
        have hbo : b ≠ co := nodup_ne hnd (fun w => by simp [List.count_cons, List.count_append]; omega)
        have hco0 : s.basis co = false := hz co (by simp)
        have hnd_rec : ((b' :: bs') ++ cs ++ optL (some co) ++ optL cout).Nodup :=
          nodup_sub hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
        have hdisj_rec : ∀ w ∈ optWires A.tail, w ∉ (b' :: bs') ++ cs ++ optL (some co) ++ optL cout := by
          intro w hw hmem
          have hwA : w ∈ optWires A := optWires_tail_sub A hw
          apply hdisj w hwA
          simp only [optL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
          rcases hmem with ((h1 | h2) | h3) | h4
          · left; left; left; right; exact h1
          · left; left; right; right; exact h2
          · left; left; right; left; exact h3
          · right; exact h4
        have hA' : A.tail.length ≤ (b' :: bs').length := by cases A with | nil => simp | cons _ _ => simp at hA ⊢; omega
        have hC' : (b' :: bs').length - 1 ≤ cs.length := by simp at hC ⊢; omega
        have hb_n : b ∉ (b' :: bs') ++ optL cout := nodup_not_mem hnd (fun w => by simp [List.count_cons, List.count_append]; omega)
        have ho_n : co ∉ (b' :: bs') ++ optL cout := nodup_not_mem hnd (fun w => by simp [List.count_cons, List.count_append]; omega)
        set aBit : Bool := match (A.head?).join with | some a => s.basis a | none => false
        set cBit : Bool := match cin with | some ci => s.basis ci | none => false
        set fwd := addGidneyOptFwd (A.head?).join cin b co
        set bwd := addGidneyOptBwd (A.head?).join cin b co
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 fwd (addGidneyOpt A.tail (b' :: bs') cs (some co) cout) bwd m s
        rw [hrun]
        have hfwd :
            (run fwd m1 s).phase = s.phase ∧
            (run fwd m1 s).basis co = maj3_opt cBit (s.basis b) aBit ∧
            (∀ w, w ≠ b → w ≠ co → (run fwd m1 s).basis w = s.basis w) ∧
            (run fwd m1 s).basis b = (match (A.head?).join, cin with
              | some _, some _ => s.basis b ^^ cBit
              | _, _ => s.basis b) := by
          dsimp only [fwd, addGidneyOptFwd, aBit, cBit]
          cases ha : (A.head?).join with
          | none =>
            cases cin with
            | none => refine ⟨rfl, by simp [run, hco0, maj3_opt], fun _ _ _ => rfl, rfl⟩
            | some ci =>
              have hco : ci ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              refine ⟨rfl, ?_, fun w _ hwo => by simp [run, wb_ne _ _ _ hwo], by simp [run, wb_ne _ _ _ hbo]⟩
              simp [run, wb_self, hco0, maj3_opt]
          | some a =>
            have haN := hdisj a (optWires_head_mem A ha)
            have hab : a ≠ b := fun h => haN (by simp [h])
            have hao : a ≠ co := fun h => haN (by simp [h])
            cases cin with
            | none =>
              refine ⟨rfl, ?_, fun w _ hwo => by simp [run, wb_ne _ _ _ hwo], by simp [run, wb_ne _ _ _ hbo]⟩
              simp [run, wb_self, hco0, maj3_opt]; cases s.basis a <;> cases s.basis b <;> rfl
            | some ci =>
              have hac : a ≠ ci := fun h => haN (by simp [optL, h])
              have hcb : ci ≠ b := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hco : ci ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              refine ⟨rfl, ?_, ?_, ?_⟩
              · dsimp only [run]
                simp only [wb_self, wb_ne _ _ _ hab, wb_ne _ _ _ hac, wb_ne _ _ _ hao, wb_ne _ _ _ hcb, wb_ne _ _ _ hco, wb_ne _ _ _ hbo,
                  wb_ne _ _ _ hab.symm, wb_ne _ _ _ hac.symm, wb_ne _ _ _ hao.symm, wb_ne _ _ _ hcb.symm, wb_ne _ _ _ hco.symm, wb_ne _ _ _ hbo.symm,
                  hco0, maj3_opt]
                cases s.basis ci <;> cases s.basis b <;> cases s.basis a <;> rfl
              · intro w hwb hwo; dsimp only [run]
                by_cases hwa : w = a
                · subst hwa
                  simp only [wb_self, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo, wb_ne _ _ _ hac, wb_ne _ _ _ hac.symm,
                    wb_ne _ _ _ hcb, wb_ne _ _ _ hcb.symm, wb_ne _ _ _ hco, wb_ne _ _ _ hco.symm,
                    wb_ne _ _ _ hbo, wb_ne _ _ _ hbo.symm]
                  cases s.basis ci <;> cases s.basis w <;> rfl
                · simp only [wb_ne _ _ _ hwb, wb_ne _ _ _ hwo, wb_ne _ _ _ hwa]
              · dsimp only [run]
                simp only [wb_self, wb_ne _ _ _ hab, wb_ne _ _ _ hac, wb_ne _ _ _ hao, wb_ne _ _ _ hcb, wb_ne _ _ _ hco, wb_ne _ _ _ hbo,
                  wb_ne _ _ _ hab.symm, wb_ne _ _ _ hac.symm, wb_ne _ _ _ hao.symm, wb_ne _ _ _ hcb.symm, wb_ne _ _ _ hco.symm, wb_ne _ _ _ hbo.symm]
        set s1 := run fwd m1 s
        have hz1 : AllZero cs s1.basis := by
          intro w hw
          have hwb : w ≠ b := fun h => (nodup_not_mem hnd (fun q => by simp [List.count_cons, List.count_append]; omega)) (h ▸ hw)
          have hwo : w ≠ co := fun h => (nodup_not_mem hnd (fun q => by simp [List.count_cons, List.count_append]; omega)) (h ▸ hw)
          rw [hfwd.2.2.1 w hwb hwo]; exact hz w (by simp [hw])
        have hrec := ih A.tail cs (some co) (by simp) hA' hC' hnd_rec hdisj_rec s1 m2 hz1
        set s2 := run (addGidneyOpt A.tail (b' :: bs') cs (some co) cout) m2 s1
        have hs1_B : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
          apply regValue_congr (b' :: bs'); intro w hw
          have hwb : w ≠ b := fun h => (nodup_not_mem hnd (fun q => by simp [List.count_cons, List.count_append]; omega)) (h ▸ hw)
          have hwo : w ≠ co := fun h => (nodup_not_mem hnd (fun q => by simp [List.count_cons, List.count_append]; omega)) (h ▸ hw)
          exact hfwd.2.2.1 w hwb hwo
        have hs1_A : regValueOpt A.tail s1.basis = regValueOpt A.tail s.basis := by
          apply regValueOpt_congr A.tail; intro w hw
          have hwA := hdisj w (optWires_tail_sub A hw)
          have hwb : w ≠ b := fun h => hwA (by simp [h])
          have hwo : w ≠ co := fun h => hwA (by simp [h])
          exact hfwd.2.2.1 w hwb hwo
        have hbwd :
            (run bwd m3 s2).phase = s2.phase ∧
            (run bwd m3 s2).basis co = false ∧
            (run bwd m3 s2).basis b = (s.basis b ^^ (aBit ^^ cBit)) ∧
            (∀ w, w ≠ b → w ≠ co → (run bwd m3 s2).basis w = s2.basis w) := by
          dsimp only [bwd, addGidneyOptBwd, aBit, cBit]
          have hs2_co : s2.basis co = maj3_opt cBit (s.basis b) aBit := by rw [hrec.2.1 co ho_n, hfwd.2.1]
          have hs2_b : s2.basis b = s1.basis b := hrec.2.1 b hb_n
          cases ha : (A.head?).join with
          | none =>
            cases cin with
            | none =>
              refine ⟨rfl, ?_, ?_, fun _ _ _ => rfl⟩
              · change s2.basis co = false; rw [hs2_co]; dsimp only [aBit, cBit]; simp [ha, maj3_opt]
              · change s2.basis b = (s.basis b ^^ (false ^^ false)); rw [hs2_b, hfwd.2.2.2]; simp [ha]
            | some ci =>
              have hcb : ci ≠ b := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hco : ci ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hci_n : ci ∉ (b' :: bs') ++ optL cout := nodup_not_mem hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hs2_ci : s2.basis ci = s.basis ci := by rw [hrec.2.1 ci hci_n, hfwd.2.2.1 ci hcb hco]
              have hstep := measureX_and_peel_opt ci b co hco hbo s2 (m3.take 1) (by
                rw [hs2_co, hs2_ci, hs2_b, hfwd.2.2.2]; simp [ha, aBit, cBit, maj3_opt])
              have hrun2 : run [.measureX co [] [.CZ ci b], .CX ci b] m3 s2 =
                  run [.CX ci b] (m3.drop 1) (run [.measureX co [] [.CZ ci b]] (m3.take 1) s2) := by
                change run ([.measureX co [] [.CZ ci b]] ++ [.CX ci b]) m3 s2 = _; rw [run_append]; rfl
              rw [hrun2, hstep]
              refine ⟨rfl, by simp [run, wb_ne _ _ _ hbo.symm, wb_self], ?_, ?_⟩
              · simp only [run, wb_self, wb_ne _ _ _ hbo, wb_ne _ _ _ hco, hs2_b, hfwd.2.2.2, hs2_ci, ha]
                cases s.basis b <;> cases s.basis ci <;> rfl
              · intro w hwb hwo; simp [run, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo]
          | some a =>
            have haN := hdisj a (optWires_head_mem A ha)
            have hab : a ≠ b := fun h => haN (by simp [h])
            have hao : a ≠ co := fun h => haN (by simp [h])
            have ha_n : a ∉ (b' :: bs') ++ optL cout := fun h => haN (by simp at h ⊢; tauto)
            have hs2_a : s2.basis a = s.basis a := by rw [hrec.2.1 a ha_n, hfwd.2.2.1 a hab hao]
            cases cin with
            | none =>
              have hstep := measureX_and_peel_opt a b co hao hbo s2 (m3.take 1) (by
                rw [hs2_co, hs2_a, hs2_b, hfwd.2.2.2]; simp [ha, aBit, cBit, maj3_opt]; cases s.basis a <;> cases s.basis b <;> rfl)
              have hrun2 : run [.measureX co [] [.CZ a b], .CX a b] m3 s2 =
                  run [.CX a b] (m3.drop 1) (run [.measureX co [] [.CZ a b]] (m3.take 1) s2) := by
                change run ([.measureX co [] [.CZ a b]] ++ [.CX a b]) m3 s2 = _; rw [run_append]; rfl
              rw [hrun2, hstep]
              refine ⟨rfl, by simp [run, wb_ne _ _ _ hbo.symm, wb_self], ?_, ?_⟩
              · simp only [run, wb_self, wb_ne _ _ _ hbo, wb_ne _ _ _ hao, hs2_b, hfwd.2.2.2, hs2_a, ha]
                cases s.basis b <;> cases s.basis a <;> rfl
              · intro w hwb hwo; simp [run, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo]
            | some ci =>
              have hac : a ≠ ci := fun h => haN (by simp [optL, h])
              have hcb : ci ≠ b := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hco : ci ≠ co := nodup_ne hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hci_n : ci ∉ (b' :: bs') ++ optL cout := nodup_not_mem hnd (fun w => by simp [optL, List.count_cons, List.count_append]; omega)
              have hs2_ci : s2.basis ci = s.basis ci := by rw [hrec.2.1 ci hci_n, hfwd.2.2.1 ci hcb hco]
              have hrun2 : run [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] m3 s2 =
                  run [.CX a b] (m3.drop 1) (run [.measureX co [] [.CZ a b, .CZ ci b]] (m3.take 1) (run [.CX ci co] [] s2)) := by
                change run ([.CX ci co] ++ [.measureX co [] [.CZ a b, .CZ ci b]] ++ [.CX a b]) m3 s2 = _
                rw [run_append, run_append]; rfl
              rw [hrun2]
              have hstep := measureX_xor_and_peel_opt a b ci co hao hbo hco (run [.CX ci co] [] s2) (m3.take 1) (by
                simp only [run, wb_self, wb_ne _ _ _ hao, wb_ne _ _ _ hbo, wb_ne _ _ _ hco,
                  hs2_co, hs2_ci, hs2_a, hs2_b, hfwd.2.2.2, ha, aBit, cBit, maj3_opt]
                cases s.basis ci <;> cases s.basis b <;> cases s.basis a <;> rfl)
              rw [hstep]
              refine ⟨rfl, by simp [run, wb_ne _ _ _ hbo.symm, wb_self], ?_, ?_⟩
              · simp only [run, wb_self, wb_ne _ _ _ hbo, wb_ne _ _ _ hao, hs2_b, hfwd.2.2.2, hs2_a, ha, cBit]
                cases s.basis b <;> cases s.basis a <;> cases s.basis ci <;> rfl
              · intro w hwb hwo; simp [run, wb_ne _ _ _ hwb, wb_ne _ _ _ hwo]
        have hs3_B' : regValue (b' :: bs') (run bwd m3 s2).basis = regValue (b' :: bs') s2.basis := by
          apply regValue_congr (b' :: bs'); intro w hw
          have hwb : w ≠ b := fun h => (nodup_not_mem hnd (fun q => by simp [List.count_cons, List.count_append]; omega)) (h ▸ hw)
          have hwo : w ≠ co := fun h => (nodup_not_mem hnd (fun q => by simp [List.count_cons, List.count_append]; omega)) (h ▸ hw)
          exact hbwd.2.2.2 w hwb hwo
        refine ⟨by rw [hbwd.1, hrec.1, hfwd.1], ?_, ?_, ?_⟩
        · intro w hw
          have hwb : w ≠ b := fun h => hw (by simp [h])
          have hwn : w ∉ (b' :: bs') ++ optL cout := fun h => hw (by simp at h ⊢; tauto)
          by_cases hwo : w = co
          · subst hwo; rw [hbwd.2.1, hco0]
          · rw [hbwd.2.2.2 w hwb hwo, hrec.2.1 w hwn, hfwd.2.2.1 w hwb hwo]
        · rw [regValue_cons_eq, hs3_B', hbwd.2.2.1, hrec.2.2.1]
          have hco_opt : optVal (some co) s1.basis = (s1.basis co).toNat := optVal_some co s1.basis
          rw [hco_opt, hfwd.2.1, hs1_B, hs1_A,
            show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ'],
            regValue_cons_eq b (b' :: bs'), regValueOpt_cons_head A s.basis]
          have ha_eq : (match (A.head?).join with | some a => (s.basis a).toNat | none => 0) = aBit.toNat := by
            dsimp only [aBit]; cases (A.head?).join <;> rfl
          have hc_eq : optVal cin s.basis = cBit.toNat := by
            dsimp only [cBit]; cases cin <;> simp [optVal]
          rw [ha_eq, hc_eq]
          exact (add_bit_step_arith_opt aBit (s.basis b) cBit (regValueOpt A.tail s.basis)
            (regValue (b' :: bs') s.basis) (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).1
        · intro co' hco'
          have hco'_b : co' ≠ b := fun h => hb_n (by simp [hco', optL, h])
          have hco'_o : co' ≠ co := fun h => ho_n (by simp [hco', optL, h])
          rw [hbwd.2.2.2 co' hco'_b hco'_o, hrec.2.2.2 co' hco', hfwd.2.2.1 co' hco'_b hco'_o]
          have hco_opt : optVal (some co) s1.basis = (s1.basis co).toNat := optVal_some co s1.basis
          rw [hco_opt, hfwd.2.1, hs1_B, hs1_A,
            (add_bit_step_arith_opt aBit (s.basis b) cBit (regValueOpt A.tail s.basis)
              (regValue (b' :: bs') s.basis) (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).2,
            show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ'],
            regValue_cons_eq b (b' :: bs'), regValueOpt_cons_head A s.basis]
          have ha_eq : (match (A.head?).join with | some a => (s.basis a).toNat | none => 0) = aBit.toNat := by
            dsimp only [aBit]; cases (A.head?).join <;> rfl
          have hc_eq : optVal cin s.basis = cBit.toNat := by
            dsimp only [cBit]; cases cin <;> simp [optVal]
          rw [ha_eq, hc_eq]

theorem addGidneyOpt_spec (A : List (Option Wire)) (B carries : List Wire) (cin cout : Option Wire)
    (hnd : (B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hdisj : ∀ a ∈ optWires A, a ∉ B ++ carries ++ optL cin ++ optL cout)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hC : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hz : AllZero carries s.basis) :
    let out := run (addGidneyOpt A B carries cin cout) m s
    let a := regValueOpt A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + a + c) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b + a + c))) ∧
    ∀ q, q ∉ B ++ optL cout → out.basis q = s.basis q := by
  have h := addGidneyOpt_spec_raw A B carries cin cout hB hAB hC hnd hdisj s m hz
  exact ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩

theorem subGidneyOpt_spec
    (A : List (Option Wire)) (B carries : List Wire) (cin cout : Option Wire)
    (hnd : (B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hdisj : ∀ a ∈ optWires A, a ∉ B ++ carries ++ optL cin ++ optL cout)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hC : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hz : AllZero carries s.basis) :
    let out := run (subGidneyOpt A B carries cin cout) m s
    let a := regValueOpt A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + 2 ^ B.length - (a + c)) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (b < a + c))) ∧
    ∀ q, q ∉ B ++ optL cout → out.basis q = s.basis q := by
  unfold subGidneyOpt
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (notReg B) (addGidneyOpt A B carries cin cout) (notReg B) m s
  rw [hrun]
  have hndB : B.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append])
  have h1 := notReg_spec B hndB s m1
  set s1 := run (notReg B) m1 s; clear_value s1
  have hz1 : AllZero carries s1.basis := fun w hw => by
    have hwB : w ∉ B := nodup_not_mem hnd (fun q => by
      have hc : [w].count q ≤ carries.count q := by
        by_cases hqw : q = w
        · subst hqw; have hpos := List.count_pos_iff.mpr hw; simp; omega
        · simp [hqw, Ne.symm hqw]
      simp only [List.count_append]; clear * - hc; omega)
    rw [h1.2.2 w hwB, hz w hw]
  have h2 := addGidneyOpt_spec A B carries cin cout hnd hdisj hB hAB hC s1 m2 hz1
  set s2 := run (addGidneyOpt A B carries cin cout) m2 s1; clear_value s2
  have h3 := notReg_spec B hndB s2 m3
  set s3 := run (notReg B) m3 s2; clear_value s3
  have hA1 : regValueOpt A s1.basis = regValueOpt A s.basis :=
    regValueOpt_congr A s1.basis s.basis (fun w hw =>
      h1.2.2 w (fun hm => hdisj w hw (by simp [hm])))
  have hB1 : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis := h1.2.1
  have hc1 : optVal cin s1.basis = optVal cin s.basis := by
    cases cin with
    | none => rfl
    | some ci =>
      simp only [optVal_some]
      rw [h1.2.2 ci (nodup_not_mem hnd (fun q => by simp only [optL_some, List.count_append]; clear * -; omega))]
  have hB3 : regValue B s3.basis = 2 ^ B.length - 1 - regValue B s2.basis := h3.2.1
  have hBlt : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hAlt : regValueOpt A s.basis < 2 ^ B.length :=
    Nat.lt_of_lt_of_le (regValueOpt_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
  have hclt : optVal cin s.basis ≤ 1 := by
    cases cin with | none => simp [optVal_none] | some ci => simp [optVal_some, Bool.toNat_le]
  have hB2 : regValue B s2.basis = (2 ^ B.length - 1 - regValue B s.basis + regValueOpt A s.basis + optVal cin s.basis) % 2 ^ B.length := by
    rw [h2.2.1, hB1, hA1, hc1]
  refine ⟨by rw [h3.1, h2.1, h1.1], ?_, ?_, ?_⟩
  · rw [hB3, hB2]
    by_cases hlt : regValue B s.basis < regValueOpt A s.basis + optVal cin s.basis
    · have hge : 2 ^ B.length ≤ 2 ^ B.length - 1 - regValue B s.basis + regValueOpt A s.basis + optVal cin s.basis := by omega
      have hsub1 : 2 ^ B.length - 1 - regValue B s.basis + regValueOpt A s.basis + optVal cin s.basis =
          (2 ^ B.length - 1 - regValue B s.basis + regValueOpt A s.basis + optVal cin s.basis - 2 ^ B.length) + 2 ^ B.length := by omega
      rw [hsub1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt2 : 2 ^ B.length - 1 - regValue B s.basis + regValueOpt A s.basis + optVal cin s.basis < 2 ^ B.length := by omega
      rw [Nat.mod_eq_of_lt hlt2]
      have hsub2 : regValue B s.basis + 2 ^ B.length - (regValueOpt A s.basis + optVal cin s.basis) =
          (regValue B s.basis - (regValueOpt A s.basis + optVal cin s.basis)) + 2 ^ B.length := by omega
      rw [hsub2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · intro co hco
    have hcoB : co ∉ B := nodup_not_mem hnd (fun q => by rw [hco]; simp only [optL_some, List.count_append]; clear * -; omega)
    rw [h3.2.2 co hcoB, h2.2.2.1 co hco, h1.2.2 co hcoB, hB1, hA1, hc1]
    congr 1; exact decide_eq_decide.mpr (by omega)
  · intro q hq
    have hqB : q ∉ B := fun hm => hq (List.mem_append_left _ hm)
    rw [h3.2.2 q hqB, h2.2.2.2 q hq, h1.2.2 q hqB]


end AddGidneyOptSec

/-! ## Section 2B: Variable-Bank KBC (`addKBC`/`Rev`, `subKBC`/`Rev`, `rsubKBC`/`Rev`) -/

def AddKbcKept (a0 b0 : Nat) (c0 : Bool) (kept : List BankEntry) (b : BasisState) : Prop :=
  ∀ e ∈ kept, b e.kc =
    decide (2 ^ (e.pos + e.bsz) ≤ a0 % 2 ^ (e.pos + e.bsz) + b0 % 2 ^ (e.pos + e.bsz) + c0.toNat)

def SubKbcKept (a0 b0 : Nat) (c0 : Bool) (kept : List BankEntry) (b : BasisState) : Prop :=
  ∀ e ∈ kept, b e.kc =
    decide (b0 % 2 ^ (e.pos + e.bsz) < a0 % 2 ^ (e.pos + e.bsz) + c0.toNat)

def RsubKbcKept (a0 b0 : Nat) (kept : List BankEntry) (b : BasisState) : Prop :=
  ∀ e ∈ kept, b e.kc =
    decide (b0 % 2 ^ (e.pos + e.bsz) ≤ a0 % 2 ^ (e.pos + e.bsz))

theorem AddKbcKept.congr {a0 b0 : Nat} {c0 : Bool} {kept : List BankEntry} {b1 b2 : BasisState}
    (h : ∀ w ∈ keptWires kept, b2 w = b1 w) (hk : AddKbcKept a0 b0 c0 kept b1) :
    AddKbcKept a0 b0 c0 kept b2 :=
  fun e he => (h e.kc (List.mem_map_of_mem he)).trans (hk e he)

theorem SubKbcKept.congr {a0 b0 : Nat} {c0 : Bool} {kept : List BankEntry} {b1 b2 : BasisState}
    (h : ∀ w ∈ keptWires kept, b2 w = b1 w) (hk : SubKbcKept a0 b0 c0 kept b1) :
    SubKbcKept a0 b0 c0 kept b2 :=
  fun e he => (h e.kc (List.mem_map_of_mem he)).trans (hk e he)

theorem RsubKbcKept.congr {a0 b0 : Nat} {kept : List BankEntry} {b1 b2 : BasisState}
    (h : ∀ w ∈ keptWires kept, b2 w = b1 w) (hk : RsubKbcKept a0 b0 kept b1) :
    RsubKbcKept a0 b0 kept b2 :=
  fun e he => (h e.kc (List.mem_map_of_mem he)).trans (hk e he)

private theorem carry_split_iff (a b c0 : Nat) (hc : c0 ≤ 1) (k1 k2 : Nat) :
    let loA := a % 2 ^ k1
    let loB := b % 2 ^ k1
    let cMid : Nat := (decide (2 ^ k1 ≤ loA + loB + c0)).toNat
    let hiA := (a / 2 ^ k1) % 2 ^ k2
    let hiB := (b / 2 ^ k1) % 2 ^ k2
    (loB + loA + c0) % 2 ^ k1 + 2 ^ k1 * ((hiB + hiA + cMid) % 2 ^ k2) =
      (b % 2 ^ (k1 + k2) + a % 2 ^ (k1 + k2) + c0) % 2 ^ (k1 + k2) ∧
    decide (2 ^ k2 ≤ hiB + hiA + cMid) =
      decide (2 ^ (k1 + k2) ≤ b % 2 ^ (k1 + k2) + a % 2 ^ (k1 + k2) + c0) := by
  have hp : 2 ^ (k1 + k2) = 2 ^ k1 * 2 ^ k2 := Nat.pow_add 2 k1 k2
  have ha_split : a % 2 ^ (k1 + k2) = a % 2 ^ k1 + 2 ^ k1 * ((a / 2 ^ k1) % 2 ^ k2) := by
    rw [hp, Nat.mod_mul]
  have hb_split : b % 2 ^ (k1 + k2) = b % 2 ^ k1 + 2 ^ k1 * ((b / 2 ^ k1) % 2 ^ k2) := by
    rw [hp, Nat.mod_mul]
  have hloA : a % 2 ^ k1 < 2 ^ k1 := Nat.mod_lt _ (Nat.two_pow_pos k1)
  have hloB : b % 2 ^ k1 < 2 ^ k1 := Nat.mod_lt _ (Nat.two_pow_pos k1)
  have hlo_eq : b % 2 ^ k1 + a % 2 ^ k1 + c0 =
      (b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 +
      2 ^ k1 * (decide (2 ^ k1 ≤ a % 2 ^ k1 + b % 2 ^ k1 + c0)).toNat := by
    by_cases hge : 2 ^ k1 ≤ a % 2 ^ k1 + b % 2 ^ k1 + c0
    · simp only [hge, decide_true, Bool.toNat_true, Nat.mul_one]
      have hge' : 2 ^ k1 ≤ b % 2 ^ k1 + a % 2 ^ k1 + c0 := by (clear * - hge; omega)
      have hlt' : b % 2 ^ k1 + a % 2 ^ k1 + c0 - 2 ^ k1 < 2 ^ k1 := by (clear * - hc; omega)
      rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hlt']; (clear * - hge; omega)
    · simp only [hge, decide_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      have hlt' : b % 2 ^ k1 + a % 2 ^ k1 + c0 < 2 ^ k1 := by (clear * - hge; omega)
      rw [Nat.mod_eq_of_lt hlt']
  have htotal : b % 2 ^ (k1 + k2) + a % 2 ^ (k1 + k2) + c0 =
      (b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 +
      2 ^ k1 * ((b / 2 ^ k1) % 2 ^ k2 + (a / 2 ^ k1) % 2 ^ k2 +
        (decide (2 ^ k1 ≤ a % 2 ^ k1 + b % 2 ^ k1 + c0)).toNat) := by
    rw [ha_split, hb_split]; linarith
  have hlo_mod : (b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 < 2 ^ k1 := Nat.mod_lt _ (Nat.two_pow_pos k1)
  set S := (b / 2 ^ k1) % 2 ^ k2 + (a / 2 ^ k1) % 2 ^ k2 +
    (decide (2 ^ k1 ≤ a % 2 ^ k1 + b % 2 ^ k1 + c0)).toNat
  have hS_div : S = S % 2 ^ k2 + 2 ^ k2 * (S / 2 ^ k2) := (Nat.mod_add_div S (2 ^ k2)).symm
  have hS_mod : S % 2 ^ k2 < 2 ^ k2 := Nat.mod_lt _ (Nat.two_pow_pos k2)
  refine ⟨?_, ?_⟩
  · rw [htotal, hp]
    have hdecomp : (b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 + 2 ^ k1 * S =
        ((b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 + 2 ^ k1 * (S % 2 ^ k2)) +
        (2 ^ k1 * 2 ^ k2) * (S / 2 ^ k2) := by
      have := congrArg (2 ^ k1 * ·) hS_div; linarith
    have hlt : (b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 + 2 ^ k1 * (S % 2 ^ k2) < 2 ^ k1 * 2 ^ k2 := by
      have : 2 ^ k1 * (S % 2 ^ k2 + 1) ≤ 2 ^ k1 * 2 ^ k2 := Nat.mul_le_mul_left _ (by (clear * -; omega))
      linarith
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [htotal, hp]
    by_cases hge : 2 ^ k2 ≤ S
    · have h1 : 2 ^ k1 * 2 ^ k2 ≤ 2 ^ k1 * S := Nat.mul_le_mul_left _ hge
      rw [decide_eq_true hge, decide_eq_true (by (clear * - h1; omega))]
    · have h1 : 2 ^ k1 * (S + 1) ≤ 2 ^ k1 * 2 ^ k2 := Nat.mul_le_mul_left _ (by (clear * - hge; omega))
      have h2 : (b % 2 ^ k1 + a % 2 ^ k1 + c0) % 2 ^ k1 + 2 ^ k1 * S < 2 ^ k1 * 2 ^ k2 := by linarith
      rw [decide_eq_false hge, decide_eq_false (Nat.not_le.mpr h2)]

private theorem addKBCAux_spec (fuel : Nat) (A B : List Wire) (pos : Nat)
    (curCin cout : Option Wire) (pool : Pool)
    (hnd : (A ++ B ++ optL curCin ++ optL cout ++ pool).Nodup)
    (hpos : pos < B.length) (hAB : A.length ≤ B.length)
    (hfuel : B.length - pos ≤ fuel) (hcap : B.length - pos ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := addKBCAux fuel A B pos curCin cout pool
    let out := run res.1 m s
    let aS := regValue (slice A pos B.length) s.basis
    let bS := regValue (slice B pos B.length) s.basis
    let c0 := optBit curCin s.basis
    let rem := B.length - pos
    out.phase = s.phase ∧
    regValue (slice B pos B.length) out.basis = (bS + aS + c0.toNat) % 2 ^ rem ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ rem ≤ bS + aS + c0.toNat))) ∧
    (∀ e ∈ res.2.1, out.basis e.kc =
      decide (2 ^ (e.pos + e.bsz - pos) ≤
        aS % 2 ^ (e.pos + e.bsz - pos) + bS % 2 ^ (e.pos + e.bsz - pos) + c0.toNat)) ∧
    KbcLayout pos B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ slice B pos B.length ++ optL cout ++ keptWires res.2.1 → out.basis q = s.basis q := by
  induction fuel generalizing pos curCin pool s m with
  | zero => (clear * - hfuel hpos; omega)
  | succ f ih =>
    have hnotge : ¬ (pos ≥ B.length) := by (clear * - hpos; omega)
    dsimp only
    unfold addKBCAux
    simp only [hnotge, ↓reduceIte]
    by_cases hrem : B.length - pos - 1 ≤ pool.length
    · simp only [hrem, ↓reduceIte]
      obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (B.length - pos - 1) pool hrem
      set cs := (alloc (B.length - pos - 1) pool).1
      set p1 := (alloc (B.length - pos - 1) pool).2
      have hrel := release_perm cs p1
      have hpermFin : List.Perm (release cs p1) pool := hrel.2.trans hperm1
      have hndG : (slice A pos B.length ++ slice B pos B.length ++ cs ++ optL curCin ++ optL cout).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_slice_le A pos B.length w
          have h2 := count_slice_le B pos B.length w
          have h3 := hperm1.count_eq w
          simp only [List.count_append] at h3 ⊢; (clear * - h1 h2 h3; omega))
      have hBlen : (slice B pos B.length).length = B.length - pos :=
        slice_length_of_le B pos B.length (le_refl _)
      have hAlen : (slice A pos B.length).length ≤ (slice B pos B.length).length := by
        rw [slice_length, hBlen]; (clear * -; omega)
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
      have hG := addGidney_spec (slice A pos B.length) (slice B pos B.length) cs curCin cout
        hndG (by (clear * - hBlen hpos; omega)) hAlen (by (clear * - hBlen hcsLen; omega)) s m hcs0
      rw [hBlen] at hG
      refine ⟨hG.1, hG.2.1, hG.2.2.1, fun _ hm => by simp at hm, ?_, ?_, ?_⟩
      · simp only [KbcLayout, hrel.1]; exact ⟨hpos, by (clear * - hcsLen; omega)⟩
      · simpa only [keptWires_nil, List.nil_append] using hpermFin
      · intro q hq
        simp only [keptWires_nil, List.append_nil] at hq
        exact hG.2.2.2 q hq
    · simp only [hrem, ↓reduceIte]
      have hav2 : 2 ≤ pool.length := by
        by_contra hlt
        have : pool.length = 0 ∨ pool.length = 1 := by (clear * - hlt; omega)
        rcases this with h0 | h1
        · rw [h0, kbcCap_zero] at hcap; (clear * - hcap hrem; omega)
        · rw [h1] at hcap; simp [kbcCap] at hcap; (clear * - h1 hcap hrem; omega)
      set bsz := pool.length
      obtain ⟨hp1Len, hperm1⟩ := alloc1_perm pool (by (clear * - hav2; omega))
      set kc := (alloc1 pool).1
      set p1 := (alloc1 pool).2
      obtain ⟨hcsLen, hp2Len, hperm2⟩ := alloc_perm (bsz - 1) p1 (by (clear * - hp1Len; omega))
      set cs := (alloc (bsz - 1) p1).1
      set p2 := (alloc (bsz - 1) p1).2
      have hrel := release_perm cs p2
      set p3 := release cs p2
      have hp3Len : p3.length = bsz - 1 := by (clear * - hcsLen hp1Len hp2Len hrel; omega)
      have hp3Perm : List.Perm (kc :: p3) pool :=
        ((hrel.2.trans hperm2).cons kc).trans hperm1
      have hkc0 : s.basis kc = false := hpool kc (hp3Perm.subset (by simp))
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => hperm1.subset (List.mem_cons_of_mem _ (hperm2.subset (List.mem_append_left _ hw)))) hpool
      have hndG : (slice A pos (pos + bsz) ++ slice B pos (pos + bsz) ++ cs ++ optL curCin ++ optL (some kc)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_slice_le A pos (pos + bsz) w
          have h2 := count_slice_le B pos (pos + bsz) w
          have h3 := hperm1.count_eq w
          have h4 := hperm2.count_eq w
          simp only [List.count_append, count_cons_eq, optL_some, List.count_nil] at h3 h4 ⊢
          (clear * - h1 h2 h3 h4; omega))
      have hB1len : (slice B pos (pos + bsz)).length = bsz := by
        rw [slice_length]; (clear * - hrem; omega)
      have hA1len : (slice A pos (pos + bsz)).length ≤ bsz := by
        rw [slice_length]; (clear * -; omega)
      rw [run_append]
      set prg1 := addGidney (slice A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
      set s1 := run prg1 (m.take (measurementCount prg1)) s
      have hG := addGidney_spec (slice A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
        hndG (by (clear * - hB1len hav2; omega)) (by (clear * - hA1len hB1len; omega)) (by (clear * - hB1len hcsLen; omega)) s (m.take (measurementCount prg1)) hcs0
      rw [hB1len] at hG
      have hndRec : (A ++ B ++ optL (some kc) ++ optL cout ++ p3).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have hp := hp3Perm.count_eq w
          simp only [List.count_append, count_cons_eq, optL_some, List.count_nil] at hp ⊢
          (clear * - hp; omega))
      have hp3_disj : ∀ w ∈ p3, w ∉ slice B pos (pos + bsz) ++ optL (some kc) := by
        intro w hw hm
        have hcnt := List.nodup_iff_count.mp hnd w
        have hp := hp3Perm.count_eq w
        have hsb := count_slice_le B pos (pos + bsz) w
        have hw1 : 0 < p3.count w := List.count_pos_iff.mpr hw
        simp only [List.mem_append, optL_some, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · have hw2 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hm
          simp only [List.count_append, count_cons_eq] at hcnt hp; (clear * - hcnt hp hsb hw1 hw2; omega)
        · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - hcnt hp hw1; omega)
      have hp3Zero : AllZero p3 s1.basis :=
        (AllZero.of_subset (fun w hw => hp3Perm.subset (List.mem_cons_of_mem _ hw)) hpool).congr
          (fun w hw => hG.2.2.2 w (hp3_disj w hw))
      have hcapNext : B.length - (pos + bsz) ≤ kbcCap p3.length := by
        rw [hp3Len]; have := kbcCap_step bsz (by (clear * - hav2; omega)); omega
      have hrec := ih (pos + bsz) (some kc) p3 hndRec (by (clear * - hrem; omega)) (by (clear * - hav2 hfuel; omega)) hcapNext
        s1 (m.drop (measurementCount prg1)) hp3Zero
      set res2 := addKBCAux f A B (pos + bsz) (some kc) cout p3
      set s2 := run res2.1 (m.drop (measurementCount prg1)) s1
      have hkc_val : s1.basis kc =
          decide (2 ^ bsz ≤ regValue (slice B pos (pos + bsz)) s.basis +
            regValue (slice A pos (pos + bsz)) s.basis + optVal curCin s.basis) := by
        rw [hG.2.2.1 kc rfl, hkc0, Bool.false_xor]
      -- Slices of A and B above `pos + bsz` were untouched by `prg1`
      have hAhi_eq : regValue (slice A (pos + bsz) B.length) s1.basis =
          regValue (slice A (pos + bsz) B.length) s.basis :=
        regValue_congr _ _ _ (fun w hw => hG.2.2.2 w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have hp := hp3Perm.count_eq w
          have h1 := count_slice_le A (pos + bsz) B.length w
          have h2 := count_slice_le B pos (pos + bsz) w
          have hw1 : 0 < (slice A (pos + bsz) B.length).count w := List.count_pos_iff.mpr hw
          simp only [List.mem_append, optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hw2 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt hw1 hw2; omega)
          · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - h1 hcnt hp hw1; omega)))
      have hBhi_eq : regValue (slice B (pos + bsz) B.length) s1.basis =
          regValue (slice B (pos + bsz) B.length) s.basis :=
        regValue_congr _ _ _ (fun w hw => hG.2.2.2 w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have hp := hp3Perm.count_eq w
          have hsp := count_slice_split B pos (pos + bsz) B.length (by (clear * -; omega)) (by (clear * - hrem; omega)) w
          have hsb := count_slice_le B pos B.length w
          have hw1 : 0 < (slice B (pos + bsz) B.length).count w := List.count_pos_iff.mpr hw
          simp only [List.mem_append, optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hw2 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - hcnt hsb hsp hw1 hw2; omega)
          · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - hcnt hp hsb hsp hw1; omega)))
      -- `s2` didn't touch `slice B pos (pos + bsz)` or `kc`
      have hBlo_s2 : regValue (slice B pos (pos + bsz)) s2.basis =
          regValue (slice B pos (pos + bsz)) s1.basis :=
        regValue_congr _ _ _ (fun w hw => hrec.2.2.2.2.2.2 w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hndRec w
          have hp2 := hrec.2.2.2.2.2.1.count_eq w
          have hsp := count_slice_split B pos (pos + bsz) B.length (by (clear * -; omega)) (by (clear * - hrem; omega)) w
          have hsb := count_slice_le B pos B.length w
          have hw1 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hw
          simp only [List.mem_append] at hm
          rcases hm with (hm | hm) | hm
          · have hw2 : 0 < (slice B (pos + bsz) B.length).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - hcnt hsb hsp hw1 hw2; omega)
          · have hw2 : 0 < (optL cout).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - hcnt hsb hsp hw1 hw2; omega)
          · have hw2 : 0 < (keptWires res2.2.1).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt hp2; (clear * - hcnt hp2 hsb hsp hw1 hw2; omega)))
      have hkc_not_rec : kc ∉ slice B (pos + bsz) B.length ++ optL cout ++ keptWires res2.2.1 := by
        intro hm
        have hcnt := List.nodup_iff_count.mp hndRec kc
        have hp2 := hrec.2.2.2.2.2.1.count_eq kc
        have hsb := count_slice_le B (pos + bsz) B.length kc
        simp only [List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · have hw2 : 0 < (slice B (pos + bsz) B.length).count kc := List.count_pos_iff.mpr hm
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - hcnt hsb hw2; omega)
        · have hw2 : 0 < (optL cout).count kc := List.count_pos_iff.mpr hm
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - hcnt hw2; omega)
        · have hw2 : 0 < (keptWires res2.2.1).count kc := List.count_pos_iff.mpr hm
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp2; (clear * - hcnt hp2 hw2; omega)
      -- Connect slices to `aS` and `bS` via `carry_split_iff`
      set aS := regValue (slice A pos B.length) s.basis
      set bS := regValue (slice B pos B.length) s.basis
      set c0 := optBit curCin s.basis
      have hAlo_val : regValue (slice A pos (pos + bsz)) s.basis = aS % 2 ^ bsz :=
        slice_lo_val A pos bsz B.length (by (clear * - hrem; omega)) s.basis
      have hAhi_val : regValue (slice A (pos + bsz) B.length) s.basis = (aS / 2 ^ bsz) % 2 ^ (B.length - (pos + bsz)) := by
        have hhi := slice_hi_val A pos bsz B.length (by (clear * - hrem; omega)) s.basis
        have hlen : (slice A (pos + bsz) B.length).length ≤ B.length - (pos + bsz) := by rw [slice_length]; (clear * -; omega)
        have hlt2 : regValue (slice A (pos + bsz) B.length) s.basis < 2 ^ (B.length - (pos + bsz)) :=
          Nat.lt_of_lt_of_le (regValue_lt _ _) (Nat.pow_le_pow_right (by (clear * -; omega)) hlen)
        rw [← hhi, Nat.mod_eq_of_lt hlt2]
      have hBlo_val : regValue (slice B pos (pos + bsz)) s.basis = bS % 2 ^ bsz :=
        slice_lo_val B pos bsz B.length (by (clear * - hrem; omega)) s.basis
      have hBhi_val : regValue (slice B (pos + bsz) B.length) s.basis = (bS / 2 ^ bsz) % 2 ^ (B.length - (pos + bsz)) := by
        have hhi := slice_hi_val B pos bsz B.length (by (clear * - hrem; omega)) s.basis
        have hlen : (slice B (pos + bsz) B.length).length ≤ B.length - (pos + bsz) := by rw [slice_length]; (clear * -; omega)
        have hlt2 : regValue (slice B (pos + bsz) B.length) s.basis < 2 ^ (B.length - (pos + bsz)) :=
          Nat.lt_of_lt_of_le (regValue_lt _ _) (Nat.pow_le_pow_right (by (clear * -; omega)) hlen)
        rw [← hhi, Nat.mod_eq_of_lt hlt2]
      have hsplit := carry_split_iff aS bS c0.toNat (by cases c0 <;> decide) bsz (B.length - (pos + bsz))
      have hsum_rem : bsz + (B.length - (pos + bsz)) = B.length - pos := by (clear * - hrem; omega)
      have haS_mod : aS % 2 ^ (B.length - pos) = aS := Nat.mod_eq_of_lt (by
        have := regValue_lt (slice A pos B.length) s.basis
        have hl : (slice A pos B.length).length ≤ B.length - pos := by rw [slice_length]; (clear * -; omega)
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by (clear * -; omega)) hl))
      have hbS_mod : bS % 2 ^ (B.length - pos) = bS := Nat.mod_eq_of_lt (by
        simpa [slice_length_of_le B pos B.length (le_refl _)] using regValue_lt (slice B pos B.length) s.basis)
      have hkc_val' : s1.basis kc = decide (2 ^ bsz ≤ aS % 2 ^ bsz + bS % 2 ^ bsz + c0.toNat) := by
        rw [hkc_val, hAlo_val, hBlo_val]
        simp only [optVal, c0]
        rw [Nat.add_comm (bS % 2 ^ bsz) (aS % 2 ^ bsz)]
      have hperm_final : List.Perm (kc :: keptWires res2.2.1 ++ res2.2.2) pool := by
        rw [List.cons_append]
        exact (hrec.2.2.2.2.2.1.cons kc).trans hp3Perm
      have hlen_final : res2.2.2.length + res2.2.1.length = bsz - 1 := by
        have := hrec.2.2.2.2.2.1.length_eq
        simp only [List.length_append, keptWires_length, hp3Len] at this; omega
      refine ⟨hrec.1.trans hG.1, ?_, fun co hco => ?_, fun e he => ?_, ?_, hperm_final, fun q hq => ?_⟩
      · rw [slice_split B pos (pos + bsz) B.length (by (clear * -; omega)) (by (clear * - hrem; omega)), regValue_append_eq,
          hB1len, hBlo_s2, hG.2.1, hrec.2.1, hAhi_eq, hBhi_eq, optBit_some, hkc_val',
          hAlo_val, hBlo_val, hAhi_val, hBhi_val]
        simp only [optVal, c0] at hsplit ⊢
        rw [hsum_rem, haS_mod, hbS_mod] at hsplit
        exact hsplit.1
      · have hco_not1 : co ∉ slice B pos (pos + bsz) ++ optL (some kc) := by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd co
          have hp := hp3Perm.count_eq co
          have hsb := count_slice_le B pos (pos + bsz) co
          simp only [List.mem_append, optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hw2 : 0 < (slice B pos (pos + bsz)).count co := List.count_pos_iff.mpr hm
            simp only [List.count_append, optL_some, hco, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - hcnt hsb hw2; omega)
          · simp only [List.count_append, optL_some, hco, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - hcnt hp; omega)
        rw [hrec.2.2.1 co hco, hG.2.2.2 co hco_not1, hAhi_eq, hBhi_eq, optBit_some, hkc_val',
          hAhi_val, hBhi_val]
        simp only [optVal, c0] at hsplit ⊢
        rw [hsum_rem, haS_mod, hbS_mod] at hsplit
        exact congrArg (s.basis co ^^ ·) hsplit.2
      · rcases List.mem_cons.mp he with rfl | he
        · rw [hrec.2.2.2.2.2.2 kc hkc_not_rec, hkc_val']
          simp only [Nat.add_sub_cancel_left]
        · have hbnd := (hrec.2.2.2.2.1.bounds.2 e he)
          have hre := hrec.2.2.2.1 e he
          rw [hAhi_eq, hBhi_eq, optBit_some, hkc_val', hAhi_val, hBhi_val] at hre
          rw [hre]
          set k2 := e.pos + e.bsz - (pos + bsz)
          have hk2_le : k2 ≤ B.length - (pos + bsz) := by (clear * - hbnd; omega)
          have hsp2 := carry_split_iff aS bS c0.toNat (by cases c0 <;> decide) bsz k2
          have hmodA : ((aS / 2 ^ bsz) % 2 ^ (B.length - (pos + bsz))) % 2 ^ k2 = (aS / 2 ^ bsz) % 2 ^ k2 :=
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk2_le)
          have hmodB : ((bS / 2 ^ bsz) % 2 ^ (B.length - (pos + bsz))) % 2 ^ k2 = (bS / 2 ^ bsz) % 2 ^ k2 :=
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk2_le)
          rw [hmodA, hmodB]
          rw [show bsz + k2 = e.pos + e.bsz - pos by (clear * - hbnd; omega)] at hsp2
          have hcomm : (aS / 2 ^ bsz) % 2 ^ k2 + (bS / 2 ^ bsz) % 2 ^ k2 +
              (decide (2 ^ bsz ≤ aS % 2 ^ bsz + bS % 2 ^ bsz + c0.toNat)).toNat =
              (bS / 2 ^ bsz) % 2 ^ k2 + (aS / 2 ^ bsz) % 2 ^ k2 +
              (decide (2 ^ bsz ≤ aS % 2 ^ bsz + bS % 2 ^ bsz + c0.toNat)).toNat := by (clear * -; omega)
          rw [hcomm, hsp2.2, Nat.add_comm (bS % _) (aS % _)]
      · dsimp only [KbcLayout]
        refine ⟨rfl, by (clear * - hav2; omega), by (clear * - hrem; omega), ?_, hrec.2.2.2.2.1⟩
        change bsz - 1 ≤ res2.2.2.length + res2.2.1.length
        (clear * - hlen_final; omega)
      · simp only [List.mem_append, keptWires_cons, List.mem_cons, not_or] at hq
        have hq_not_lo : q ∉ slice B pos (pos + bsz) := fun hm =>
          hq.1.1 (by rw [slice_split B pos (pos + bsz) B.length (by (clear * -; omega)) (by (clear * - hrem; omega))]; exact List.mem_append_left _ hm)
        have hq_not_hi : q ∉ slice B (pos + bsz) B.length := fun hm =>
          hq.1.1 (by rw [slice_split B pos (pos + bsz) B.length (by (clear * -; omega)) (by (clear * - hrem; omega))]; exact List.mem_append_right _ hm)
        rw [hrec.2.2.2.2.2.2 q (by simp [hq_not_hi, hq.1.2, hq.2.2]),
            hG.2.2.2 q (by simp [hq_not_lo, hq.2.1])]

/-- **Exact `addKBC` Hoare / State-Run Spec**. -/
theorem addKBC_spec (A B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hnd : (A ++ B ++ optL cin ++ optL cout ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hcap : B.length ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := addKBC A B cin cout pool
    let out := run res.1 m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    let c := optBit cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + a + c.toNat) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b + a + c.toNat))) ∧
    AddKbcKept a b c res.2.1 out.basis ∧
    KbcLayout 0 B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ B ++ optL cout ++ keptWires res.2.1 → out.basis q = s.basis q := by
  have h := addKBCAux_spec B.length A B 0 cin cout pool hnd (by (clear * - hB; omega)) hAB (by (clear * -; omega)) (by (clear * - hcap; omega)) s m hpool
  have hsliceA : slice A 0 B.length = A := by
    unfold slice; simp [List.take_of_length_le hAB]
  simpa only [addKBC, slice_zero_length, hsliceA, Nat.sub_zero, AddKbcKept] using h

private theorem addKBCRevLoop_append (A B : List Wire) (l1 l2 : List RevBank) (pool : Pool) :
    addKBCRevLoop A B (l1 ++ l2) pool =
      let r1 := addKBCRevLoop A B l1 pool
      let r2 := addKBCRevLoop A B l2 r1.2
      (r1.1 ++ r2.1, r2.2) := by
  induction l1 generalizing pool with
  | nil => simp [addKBCRevLoop]
  | cons bk bks ih =>
    simp only [List.cons_append, addKBCRevLoop, ih, List.append_assoc]

private theorem addKBCRev_aux (A B : List Wire) (pos : Nat) (kept : List BankEntry)
    (curCin cout : Option Wire) (pool : Pool)
    (hnd : (A ++ B ++ optL curCin ++ optL cout ++ keptWires kept ++ pool).Nodup)
    (hAB : A.length ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout pos B.length avMin kept) (hav : avMin ≤ pool.length)
    (a0 b0 : Nat) (c0 : Bool) (hb0 : b0 < 2 ^ (B.length - pos))
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValue (slice A pos B.length) s.basis = a0)
    (hBv : regValue (slice B pos B.length) s.basis = (b0 + a0 + c0.toNat) % 2 ^ (B.length - pos))
    (hCin : optBit curCin s.basis = c0)
    (hKept : ∀ e ∈ kept, s.basis e.kc =
      decide (2 ^ (e.pos + e.bsz - pos) ≤
        a0 % 2 ^ (e.pos + e.bsz - pos) + b0 % 2 ^ (e.pos + e.bsz - pos) + c0.toNat)) :
    let res := addKBCRevLoop A B (buildRevBanks B.length pos curCin cout kept).reverse pool
    let out := run res.1 m s
    let rem := B.length - pos
    out.phase = s.phase ∧
    regValue (slice B pos B.length) out.basis = b0 ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ rem ≤ b0 + a0 + c0.toNat))) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ slice B pos B.length ++ optL cout ++ keptWires kept → out.basis q = s.basis q := by
  induction kept generalizing pos curCin pool b0 a0 c0 s m with
  | nil =>
    obtain ⟨hpos, hrem⟩ := hlay
    dsimp only
    simp only [buildRevBanks, hpos, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
      addKBCRevLoop, List.append_nil, Bool.false_eq_true, show pos + (B.length - pos) = B.length by (clear * - hpos; omega)]
    obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (B.length - pos - 1) pool (by (clear * - hav hrem; omega))
    set cs := (alloc (B.length - pos - 1) pool).1
    set p1 := (alloc (B.length - pos - 1) pool).2
    have hrel := release_perm cs p1
    have hndG : (slice A pos B.length ++ slice B pos B.length ++ cs ++ optL curCin ++ optL cout).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have h1 := count_slice_le A pos B.length w
        have h2 := count_slice_le B pos B.length w
        have h3 := hperm1.count_eq w
        simp only [List.count_append] at h3 ⊢; (clear * - h1 h2 h3; omega))
    have hBlen : (slice B pos B.length).length = B.length - pos :=
      slice_length_of_le B pos B.length (le_refl _)
    have hAlen : (slice A pos B.length).length ≤ B.length - pos := by
      rw [slice_length]; (clear * -; omega)
    have hcs0 : AllZero cs s.basis :=
      AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
    have hG := subGidney_spec (slice A pos B.length) (slice B pos B.length) cs curCin cout
      hndG (by (clear * - hBlen hpos; omega)) (by (clear * - hAlen hBlen; omega)) (by (clear * - hBlen hcsLen; omega)) s m hcs0
    rw [hBlen, hA, hBv] at hG
    have ha0_lt : a0 < 2 ^ (B.length - pos) := by
      rw [← hA]; exact Nat.lt_of_lt_of_le (regValue_lt _ _) (Nat.pow_le_pow_right (by (clear * -; omega)) hAlen)
    have hc0_le : c0.toNat ≤ 1 := by cases c0 <;> decide
    have hopt_eq : optVal curCin s.basis = c0.toNat := by simp [optVal, hCin]
    rw [hopt_eq] at hG
    have hcancel := sub_add_mod_cancel a0 b0 c0.toNat (2 ^ (B.length - pos)) ha0_lt hb0 hc0_le
    refine ⟨hG.1, hG.2.1.trans hcancel.1, fun co hco => ?_, AllZero.nil _, hrel.2.trans hperm1, fun q hq => ?_⟩
    · rw [hG.2.2.1 co hco, hcancel.2]
    · simp only [keptWires_nil, List.append_nil] at hq
      exact hG.2.2.2 q hq
  | cons e es ih =>
    obtain ⟨hpos_e, hbsz, hlt_e, hcap_e, hlay_es⟩ := hlay
    subst hpos_e
    set pos1 := e.pos + e.bsz
    dsimp only
    simp only [buildRevBanks, List.reverse_cons]
    rw [addKBCRevLoop_append]
    set resHi := addKBCRevLoop A B (buildRevBanks B.length pos1 (some e.kc) cout es).reverse pool
    -- High-slice values and carry
    have hkc_val : s.basis e.kc =
        decide (2 ^ e.bsz ≤ a0 % 2 ^ e.bsz + b0 % 2 ^ e.bsz + c0.toNat) := by
      have h := hKept e (by simp)
      simpa [Nat.add_sub_cancel_left] using h
    set cMid := decide (2 ^ e.bsz ≤ a0 % 2 ^ e.bsz + b0 % 2 ^ e.bsz + c0.toNat)
    set aLo := a0 % 2 ^ e.bsz
    set bLo := b0 % 2 ^ e.bsz
    set aHi := a0 / 2 ^ e.bsz
    set bHi := b0 / 2 ^ e.bsz
    have hrem_split : e.bsz + (B.length - pos1) = B.length - e.pos := by (clear * - hlt_e; omega)
    have hAlen : (slice A e.pos B.length).length ≤ B.length - e.pos := by rw [slice_length]; (clear * -; omega)
    have ha0_lt : a0 < 2 ^ (B.length - e.pos) := by
      rw [← hA]; exact Nat.lt_of_lt_of_le (regValue_lt _ _) (Nat.pow_le_pow_right (by (clear * -; omega)) hAlen)
    have hAhi_lt : aHi < 2 ^ (B.length - pos1) := by
      have : a0 < 2 ^ e.bsz * 2 ^ (B.length - pos1) := by rw [← Nat.pow_add, hrem_split]; exact ha0_lt
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e.bsz)).mpr (by linarith)
    have hBhi_lt : bHi < 2 ^ (B.length - pos1) := by
      have : b0 < 2 ^ e.bsz * 2 ^ (B.length - pos1) := by rw [← Nat.pow_add, hrem_split]; exact hb0
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e.bsz)).mpr (by linarith)
    have hAhi_eq : regValue (slice A pos1 B.length) s.basis = aHi := by
      dsimp only [aHi, pos1]
      rw [← hA]
      exact slice_hi_val A e.pos e.bsz B.length (by (clear * - hlt_e; omega)) s.basis
    have hsp := carry_split_iff a0 b0 c0.toNat (by cases c0 <;> decide) e.bsz (B.length - pos1)
    rw [hrem_split, Nat.mod_eq_of_lt ha0_lt, Nat.mod_eq_of_lt hb0,
        Nat.mod_eq_of_lt hAhi_lt, Nat.mod_eq_of_lt hBhi_lt] at hsp
    have hBhi_s : regValue (slice B pos1 B.length) s.basis =
        (bHi + aHi + cMid.toNat) % 2 ^ (B.length - pos1) := by
      have hB1len : (slice B e.pos pos1).length = e.bsz := by rw [slice_length]; (clear * - hlt_e; omega)
      have hsplitB := congrArg (· / 2 ^ e.bsz) hBv
      dsimp only at hsplitB
      rw [slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega)), regValue_append_eq, hB1len,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos e.bsz),
          Nat.div_eq_of_lt (by simpa [hB1len] using regValue_lt (slice B e.pos pos1) s.basis),
          Nat.zero_add] at hsplitB
      rw [hsplitB, ← hsp.1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e.bsz),
          Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos e.bsz)), Nat.zero_add]
    have hBlo_s : regValue (slice B e.pos pos1) s.basis = (bLo + aLo + c0.toNat) % 2 ^ e.bsz := by
      have hB1len : (slice B e.pos pos1).length = e.bsz := by rw [slice_length]; (clear * - hlt_e; omega)
      have hsplitB := congrArg (· % 2 ^ e.bsz) hBv
      dsimp only at hsplitB
      rw [slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega)), regValue_append_eq, hB1len,
          Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by simpa [hB1len] using regValue_lt (slice B e.pos pos1) s.basis)] at hsplitB
      rw [hsplitB, ← hsp.1, Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hKept_es : ∀ e' ∈ es, s.basis e'.kc =
        decide (2 ^ (e'.pos + e'.bsz - pos1) ≤
          aHi % 2 ^ (e'.pos + e'.bsz - pos1) + bHi % 2 ^ (e'.pos + e'.bsz - pos1) + cMid.toNat) := by
      intro e' he'
      have hbnd' := hlay_es.bounds.2 e' he'
      have h1 := hKept e' (List.mem_cons_of_mem _ he')
      have hsp' := carry_split_iff a0 b0 c0.toNat (by cases c0 <;> decide) e.bsz (e'.pos + e'.bsz - pos1)
      rw [show e.bsz + (e'.pos + e'.bsz - pos1) = e'.pos + e'.bsz - e.pos by (clear * - hbnd'; omega)] at hsp'
      rw [h1, Nat.add_comm (a0 % _) (b0 % _), ← hsp'.2, Nat.add_comm (bHi % _) (aHi % _)]
    have hndHi : (A ++ B ++ optL (some e.kc) ++ optL cout ++ keptWires es ++ pool).Nodup :=
      nodup_of_count_le hnd (fun w => by
        simp only [List.count_append, optL_some, keptWires_cons, count_cons_eq, List.count_nil]; (clear * -; omega))
    rw [run_append]
    set s1 := run resHi.1 (m.take (measurementCount resHi.1)) s
    have hHi := ih pos1 (some e.kc) pool hndHi hlay_es hav aHi bHi cMid hBhi_lt
      s (m.take (measurementCount resHi.1)) hpool hAhi_eq hBhi_s (by simpa using hkc_val) hKept_es
    -- Now run the final single bank `⟨e.pos, e.bsz, curCin, some e.kc, true⟩` on `resHi.2`
    set p1Pool := resHi.2
    have hp1Len : p1Pool.length = es.length + pool.length := by
      have := hHi.2.2.2.2.1.length_eq
      simp only [List.length_append, keptWires_length] at this; exact this
    simp only [addKBCRevLoop, ↓reduceIte, List.append_nil]
    obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (e.bsz - 1) p1Pool (by (clear * - hav hcap_e hp1Len; omega))
    set cs := (alloc (e.bsz - 1) p1Pool).1
    set p2 := (alloc (e.bsz - 1) p1Pool).2
    have hrel := release_perm cs p2
    have hrel1 := release1_perm e.kc (release cs p2)
    have hpermFin : List.Perm (release1 e.kc (release cs p2)) (keptWires (e :: es) ++ pool) := by
      have h1 : List.Perm (release cs p2) (keptWires es ++ pool) := (hrel.2.trans hpermCs).trans hHi.2.2.2.2.1
      simpa only [keptWires_cons, List.cons_append] using hrel1.2.trans (h1.cons e.kc)
    have hndLo : (slice A e.pos pos1 ++ slice B e.pos pos1 ++ cs ++ optL curCin ++ optL (some e.kc)).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have h1 := count_slice_le A e.pos pos1 w
        have h2 := count_slice_le B e.pos pos1 w
        have h3 := (hpermCs.trans hHi.2.2.2.2.1).count_eq w
        simp only [List.count_append, keptWires_cons, optL_some, count_cons_eq, List.count_nil] at h3 ⊢
        (clear * - h1 h2 h3; omega))
    have hp1Zero : AllZero p1Pool s1.basis := by
      apply AllZero.of_perm hHi.2.2.2.2.1
      apply AllZero.append hHi.2.2.2.1
      exact hpool.congr (fun w hw => hHi.2.2.2.2.2 w (fun hm => by
        have hcnt := List.nodup_iff_count.mp hnd w
        have hsb := count_slice_le B pos1 B.length w
        have hw1 : 0 < pool.count w := List.count_pos_iff.mpr hw
        simp only [List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · have hw2 : 0 < (slice B pos1 B.length).count w := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - hcnt hsb hw1 hw2; omega)
        · have hw2 : 0 < (optL cout).count w := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - hcnt hw1 hw2; omega)
        · have hw2 : 0 < (keptWires es).count w := List.count_pos_iff.mpr hm
          simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - hcnt hw1 hw2; omega)))
    have hcs0 : AllZero cs s1.basis :=
      AllZero.of_subset (fun w hw => hpermCs.subset (List.mem_append_left _ hw)) hp1Zero
    have hB1len : (slice B e.pos pos1).length = e.bsz := by rw [slice_length]; (clear * - hlt_e; omega)
    have hA1len : (slice A e.pos pos1).length ≤ e.bsz := by rw [slice_length]; (clear * -; omega)
    have hLo := subGidney_spec (slice A e.pos pos1) (slice B e.pos pos1) cs curCin (some e.kc)
      hndLo (by (clear * - hB1len hbsz; omega)) (by (clear * - hA1len hB1len; omega)) (by (clear * - hB1len hcsLen; omega)) s1 (m.drop (measurementCount resHi.1)) hcs0
    rw [hB1len] at hLo
    set s2 := run (subGidney (slice A e.pos pos1) (slice B e.pos pos1) cs curCin (some e.kc))
      (m.drop (measurementCount resHi.1)) s1
    -- `s1` preserved `slice A e.pos pos1`, `slice B e.pos pos1`, `curCin`, `e.kc`
    have hnotHi : ∀ w, (w ∈ slice A e.pos pos1 ∨ w ∈ slice B e.pos pos1 ∨ w ∈ optL curCin ∨ w = e.kc) →
        w ∉ slice B pos1 B.length ++ optL cout ++ keptWires es := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsp := count_slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega)) w
      have hsb := count_slice_le B e.pos B.length w
      have hsa := count_slice_le A e.pos pos1 w
      have hsb2 := count_slice_le B pos1 B.length w
      simp only [List.mem_append] at hm
      have hw_hi : 0 < (slice B pos1 B.length).count w + (optL cout).count w + (keptWires es).count w := by
        rcases hm with (hm | hm) | hm
        · have hz1 := List.count_pos_iff.mpr hm; (clear * - hz1; omega)
        · have hz2 := List.count_pos_iff.mpr hm; (clear * - hz2; omega)
        · have hz3 := List.count_pos_iff.mpr hm; (clear * - hz3; omega)
      rcases hw with hw | hw | hw | rfl
      · have h1 := List.count_pos_iff.mpr hw
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 hcnt hsa hsb hsp hw_hi; omega)
      · have h1 := List.count_pos_iff.mpr hw
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 hcnt hsb hsp hw_hi; omega)
      · have h1 := List.count_pos_iff.mpr hw
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 hcnt hsb hsp hw_hi; omega)
      · simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - hcnt hsb hsp hw_hi; omega)
    have hAlo_s1 : regValue (slice A e.pos pos1) s1.basis = aLo := by
      rw [regValue_congr _ _ s.basis (fun w hw => hHi.2.2.2.2.2 w (hnotHi w (Or.inl hw)))]
      dsimp only [aLo, pos1]
      rw [← hA]
      exact slice_lo_val A e.pos e.bsz B.length (by (clear * - hlt_e; omega)) s.basis
    have hBlo_s1 : regValue (slice B e.pos pos1) s1.basis = (bLo + aLo + c0.toNat) % 2 ^ e.bsz := by
      rw [regValue_congr _ _ s.basis (fun w hw => hHi.2.2.2.2.2 w (hnotHi w (Or.inr (Or.inl hw))))]
      exact hBlo_s
    have hCin_s1 : optVal curCin s1.basis = c0.toNat := by
      rw [optVal_congr curCin _ s.basis (fun w hw => hHi.2.2.2.2.2 w (hnotHi w (Or.inr (Or.inr (Or.inl hw)))))]
      simp [optVal, hCin]
    have hkc_s1 : s1.basis e.kc = cMid :=
      (hHi.2.2.2.2.2 e.kc (hnotHi e.kc (Or.inr (Or.inr (Or.inr rfl))))).trans hkc_val
    rw [hAlo_s1, hBlo_s1, hCin_s1] at hLo
    have haLo_lt : aLo < 2 ^ e.bsz := Nat.mod_lt _ (Nat.two_pow_pos e.bsz)
    have hbLo_lt : bLo < 2 ^ e.bsz := Nat.mod_lt _ (Nat.two_pow_pos e.bsz)
    have hc0_le : c0.toNat ≤ 1 := by cases c0 <;> decide
    have hcancelLo := sub_add_mod_cancel aLo bLo c0.toNat (2 ^ e.bsz) haLo_lt hbLo_lt hc0_le
    have hBlo_s2 : regValue (slice B e.pos pos1) s2.basis = bLo := hLo.2.1.trans hcancelLo.1
    have hkc_s2 : s2.basis e.kc = false := by
      rw [hLo.2.2.1 e.kc rfl, hkc_s1, hcancelLo.2]
      have hcomm : decide (2 ^ e.bsz ≤ bLo + aLo + c0.toNat) = cMid := by
        dsimp only [cMid, aLo, bLo]; rw [Nat.add_comm bLo aLo]
      rw [hcomm, Bool.xor_self]
    have hnotLo : ∀ w, (w ∈ slice B pos1 B.length ∨ w ∈ optL cout ∨ w ∈ keptWires es) →
        w ∉ slice B e.pos pos1 ++ optL (some e.kc) := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsp := count_slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega)) w
      have hsb := count_slice_le B e.pos B.length w
      simp only [List.mem_append, optL_some, List.mem_singleton] at hm
      have hw_lo : 0 < (slice B e.pos pos1).count w + (if e.kc == w then 1 else 0) := by
        rcases hm with hm | rfl
        · have hz4 := List.count_pos_iff.mpr hm; (clear * - hz4; omega)
        · simp
      rcases hw with hw | hw | hw
      · have hz5 := List.count_pos_iff.mpr hw
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - hcnt hsb hsp hw_lo hz5; omega)
      · have hz6 := List.count_pos_iff.mpr hw
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - hcnt hsb hsp hw_lo hz6; omega)
      · have hz7 := List.count_pos_iff.mpr hw
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - hcnt hsb hsp hw_lo hz7; omega)
    have hBhi_s2 : regValue (slice B pos1 B.length) s2.basis = bHi :=
      (regValue_congr _ _ s1.basis (fun w hw => hLo.2.2.2 w (hnotLo w (Or.inl hw)))).trans hHi.2.1
    refine ⟨hLo.1.trans hHi.1, ?_, fun co hco => ?_, ?_, hpermFin, fun q hq => ?_⟩
    · rw [slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega)), regValue_append_eq,
        hB1len, hBlo_s2, hBhi_s2]
      exact Nat.mod_add_div b0 (2 ^ e.bsz)
    · rw [hLo.2.2.2 co (hnotLo co (Or.inr (Or.inl (by simp [hco])))), hHi.2.2.1 co hco]
      exact congrArg (s.basis co ^^ ·) hsp.2
    · rw [keptWires_cons]
      exact AllZero.cons hkc_s2 (hHi.2.2.2.1.congr (fun w hw => hLo.2.2.2 w (hnotLo w (Or.inr (Or.inr hw)))))
    · simp only [List.mem_append, keptWires_cons, List.mem_cons, not_or] at hq
      have hq_not_lo : q ∉ slice B e.pos pos1 := fun hm =>
        hq.1.1 (by rw [slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega))]; exact List.mem_append_left _ hm)
      have hq_not_hi : q ∉ slice B pos1 B.length := fun hm =>
        hq.1.1 (by rw [slice_split B e.pos pos1 B.length (by (clear * -; omega)) (by (clear * - hlt_e; omega))]; exact List.mem_append_right _ hm)
      rw [hLo.2.2.2 q (by simp [hq_not_lo, hq.2.1]),
          hHi.2.2.2.2.2 q (by simp [hq_not_hi, hq.1.2, hq.2.2])]

/-- **Exact `addKBCRev` Hoare / State-Run Spec**. -/
theorem addKBCRev_spec (A B : List Wire) (kept : List BankEntry) (cin cout : Option Wire) (pool : Pool)
    (hnd : (A ++ B ++ optL cin ++ optL cout ++ keptWires kept ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout 0 B.length avMin kept) (hav : avMin ≤ pool.length)
    (a0 b0 : Nat) (c0 : Bool) (hb0 : b0 < 2 ^ B.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValue A s.basis = a0)
    (hBv : regValue B s.basis = (b0 + a0 + c0.toNat) % 2 ^ B.length)
    (hCin : optBit cin s.basis = c0)
    (hKept : AddKbcKept a0 b0 c0 kept s.basis) :
    let res := addKBCRev A B kept cin cout pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue B out.basis = b0 ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b0 + a0 + c0.toNat))) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ B ++ optL cout ++ keptWires kept → out.basis q = s.basis q := by
  have hsliceA : slice A 0 B.length = A := by unfold slice; simp [List.take_of_length_le hAB]
  have h := addKBCRev_aux A B 0 kept cin cout pool hnd hAB avMin hlay hav a0 b0 c0 (by simpa using hb0)
    s m hpool (by simpa [hsliceA] using hA) (by simpa [slice_zero_length] using hBv) hCin
    (by simpa [AddKbcKept] using hKept)
  simpa only [addKBCRev, slice_zero_length, Nat.sub_zero] using h

private theorem complement_mod_eq (b0 n k : Nat) (hb0 : b0 < 2 ^ n) (hk : k ≤ n) :
    (2 ^ n - 1 - b0) % 2 ^ k = 2 ^ k - 1 - b0 % 2 ^ k := by
  have hdvd : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 hk
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by (clear * - h0; omega)
    subst this; simp at hq
  have hbm : b0 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hdiv : b0 = b0 % 2 ^ k + 2 ^ k * (b0 / 2 ^ k) := (Nat.mod_add_div b0 (2 ^ k)).symm
  have hq_ge : b0 / 2 ^ k + 1 ≤ q := by
    have : 2 ^ k * (b0 / 2 ^ k) ≤ b0 := by (clear * - hdiv; omega)
    have hlt : 2 ^ k * (b0 / 2 ^ k) < 2 ^ k * q := by linarith
    have hz8 : b0 / 2 ^ k < q := Nat.lt_of_mul_lt_mul_left hlt
    (clear * - hz8; omega)
  have heq : 2 ^ n - 1 - b0 = (2 ^ k - 1 - b0 % 2 ^ k) + 2 ^ k * (q - 1 - b0 / 2 ^ k) := by
    have h1 : 2 ^ k * (q - 1 - b0 / 2 ^ k) + 2 ^ k * (b0 / 2 ^ k) + 2 ^ k = 2 ^ k * q := by
      have : (q - 1 - b0 / 2 ^ k) + (b0 / 2 ^ k) + 1 = q := by (clear * - hq_ge; omega)
      calc 2 ^ k * (q - 1 - b0 / 2 ^ k) + 2 ^ k * (b0 / 2 ^ k) + 2 ^ k
          = 2 ^ k * ((q - 1 - b0 / 2 ^ k) + (b0 / 2 ^ k) + 1) := by ring
        _ = 2 ^ k * q := by rw [this]
    (clear * - h1 hdiv hq; omega)
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by (clear * -; omega))]

/-- **Exact `subKBC` Hoare / State-Run Spec**. -/
theorem subKBC_spec (A B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hnd : (A ++ B ++ optL cin ++ optL cout ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hcap : B.length ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := subKBC A B cin cout pool
    let out := run res.1 m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    let c := optBit cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + 2 ^ B.length - (a + c.toNat)) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (b < a + c.toNat))) ∧
    SubKbcKept a b c res.2.1 out.basis ∧
    KbcLayout 0 B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ B ++ optL cout ++ keptWires res.2.1 → out.basis q = s.basis q := by
  have hBnd : B.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append]; (clear * -; omega))
  dsimp only
  unfold subKBC
  set addRes := addKBC A B cin cout pool
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (notReg B) addRes.1 (notReg B) m s
  rw [hrun]
  set s1 := run (notReg B) m1 s
  have h1 := notReg_spec B hBnd s m1
  have hdisj : ∀ w, (w ∈ A ∨ w ∈ optL cin ∨ w ∈ optL cout ∨ w ∈ pool) → w ∉ B := by
    intro w hw hb
    have hcnt := List.nodup_iff_count.mp hnd w
    have hwb := List.count_pos_iff.mpr hb
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw | hw | hw <;>
      · have hz9 := List.count_pos_iff.mpr hw; (clear * - hcnt hwb hz9; omega)
  have hp1 : AllZero pool s1.basis := hpool.congr (fun w hw => h1.2.2 w (hdisj w (Or.inr (Or.inr (Or.inr hw)))))
  set s2 := run addRes.1 m2 s1
  have h2 := addKBC_spec A B cin cout pool hnd hB hAB hcap s1 m2 hp1
  have hA1 : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => h1.2.2 w (hdisj w (Or.inl hw)))
  have hci1 : optBit cin s1.basis = optBit cin s.basis :=
    optBit_congr cin _ _ (fun w hw => h1.2.2 w (hdisj w (Or.inr (Or.inl hw))))
  set s3 := run (notReg B) m3 s2
  have h3 := notReg_spec B hBnd s2 m3
  have ha_lt : regValue A s.basis < 2 ^ B.length :=
    Nat.lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAB)
  have hb_lt : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hc_le : (optBit cin s.basis).toNat ≤ 1 := by cases optBit cin s.basis <;> decide
  have hcc := complement_add_complement (regValue A s.basis) (regValue B s.basis)
    (optBit cin s.basis).toNat (2 ^ B.length) ha_lt hb_lt hc_le
  refine ⟨h3.1.trans (h2.1.trans h1.1), ?_, fun co hco => ?_, ?_, h2.2.2.2.2.1, h2.2.2.2.2.2.1, fun q hq => ?_⟩
  · rw [h3.2.1, h2.2.1, h1.2.1, hA1, hci1]; exact hcc.1
  · have hco_notB : co ∉ B := hdisj co (Or.inr (Or.inr (Or.inl (by simp [hco]))))
    rw [h3.2.2 co hco_notB, h2.2.2.1 co hco, h1.2.2 co hco_notB, h1.2.1, hA1, hci1]
    exact congrArg (s.basis co ^^ ·) hcc.2
  · intro e he
    have he_notB : e.kc ∉ B := hdisj e.kc (Or.inr (Or.inr (Or.inr (h2.2.2.2.2.2.1.subset (List.mem_append_left _ (List.mem_map_of_mem he))))))
    rw [h3.2.2 e.kc he_notB, h2.2.2.2.1 e he, h1.2.1, hA1, hci1]
    have hbnd := h2.2.2.2.2.1.bounds.2 e he
    rw [complement_mod_eq (regValue B s.basis) B.length (e.pos + e.bsz) hb_lt (by (clear * - hbnd; omega))]
    have hbm : regValue B s.basis % 2 ^ (e.pos + e.bsz) < 2 ^ (e.pos + e.bsz) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    by_cases hlt : regValue B s.basis % 2 ^ (e.pos + e.bsz) <
        regValue A s.basis % 2 ^ (e.pos + e.bsz) + (optBit cin s.basis).toNat
    · rw [decide_eq_true (by (clear * - hlt; omega)), decide_eq_true hlt]
    · rw [decide_eq_false (by (clear * - hlt; omega)), decide_eq_false hlt]
  · simp only [List.mem_append, not_or] at hq
    rw [h3.2.2 q hq.1.1, h2.2.2.2.2.2.2 q (by simp only [List.mem_append, not_or]; exact ⟨⟨hq.1.1, hq.1.2⟩, hq.2⟩), h1.2.2 q hq.1.1]

/-- **Exact `subKBCRev` Hoare / State-Run Spec**. -/
theorem subKBCRev_spec (A B : List Wire) (kept : List BankEntry) (cin cout : Option Wire) (pool : Pool)
    (hnd : (A ++ B ++ optL cin ++ optL cout ++ keptWires kept ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout 0 B.length avMin kept) (hav : avMin ≤ pool.length)
    (a0 b0 : Nat) (c0 : Bool) (hb0 : b0 < 2 ^ B.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValue A s.basis = a0)
    (hBv : regValue B s.basis = (b0 + 2 ^ B.length - (a0 + c0.toNat)) % 2 ^ B.length)
    (hCin : optBit cin s.basis = c0)
    (hKept : SubKbcKept a0 b0 c0 kept s.basis) :
    let res := subKBCRev A B kept cin cout pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue B out.basis = b0 ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (b0 < a0 + c0.toNat))) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ B ++ optL cout ++ keptWires kept → out.basis q = s.basis q := by
  have hBnd : B.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append]; (clear * -; omega))
  dsimp only
  unfold subKBCRev
  set revRes := addKBCRev A B kept cin cout pool
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (notReg B) revRes.1 (notReg B) m s
  rw [hrun]
  set s1 := run (notReg B) m1 s
  have h1 := notReg_spec B hBnd s m1
  have hdisj : ∀ w, (w ∈ A ∨ w ∈ optL cin ∨ w ∈ optL cout ∨ w ∈ keptWires kept ∨ w ∈ pool) → w ∉ B := by
    intro w hw hb
    have hcnt := List.nodup_iff_count.mp hnd w
    have hwb := List.count_pos_iff.mpr hb
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw | hw | hw | hw <;>
      · have hz10 := List.count_pos_iff.mpr hw; (clear * - hcnt hwb hz10; omega)
  have ha0_lt : a0 < 2 ^ B.length := by
    rw [← hA]; exact Nat.lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAB)
  have hc0_le : c0.toNat ≤ 1 := by cases c0 <;> decide
  set b0' := 2 ^ B.length - 1 - b0
  have hb0'_lt : b0' < 2 ^ B.length := by (clear * - hb0; omega)
  have hB1 : regValue B s1.basis = (b0' + a0 + c0.toNat) % 2 ^ B.length := by
    rw [h1.2.1, hBv]
    exact complement_sub_eq_add a0 b0 c0.toNat (2 ^ B.length) ha0_lt hb0 hc0_le
  have hKept1 : AddKbcKept a0 b0' c0 kept s1.basis := by
    intro e he
    have he_notB : e.kc ∉ B := hdisj e.kc (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem he)))))
    rw [h1.2.2 e.kc he_notB, hKept e he]
    have hbnd := hlay.bounds.2 e he
    rw [complement_mod_eq b0 B.length (e.pos + e.bsz) hb0 (by (clear * - hbnd; omega))]
    have hbm : b0 % 2 ^ (e.pos + e.bsz) < 2 ^ (e.pos + e.bsz) := Nat.mod_lt _ (Nat.two_pow_pos _)
    by_cases hlt : b0 % 2 ^ (e.pos + e.bsz) < a0 % 2 ^ (e.pos + e.bsz) + c0.toNat
    · rw [decide_eq_true hlt, decide_eq_true (by (clear * - hlt; omega))]
    · rw [decide_eq_false hlt, decide_eq_false (by (clear * - hlt; omega))]
  have hp1 : AllZero pool s1.basis := hpool.congr (fun w hw => h1.2.2 w (hdisj w (Or.inr (Or.inr (Or.inr (Or.inr hw))))))
  have hA1 : regValue A s1.basis = a0 := (regValue_congr A _ _ (fun w hw => h1.2.2 w (hdisj w (Or.inl hw)))).trans hA
  have hCin1 : optBit cin s1.basis = c0 := (optBit_congr cin _ _ (fun w hw => h1.2.2 w (hdisj w (Or.inr (Or.inl hw))))).trans hCin
  set s2 := run revRes.1 m2 s1
  have h2 := addKBCRev_spec A B kept cin cout pool hnd hB hAB avMin hlay hav a0 b0' c0 hb0'_lt
    s1 m2 hp1 hA1 hB1 hCin1 hKept1
  set s3 := run (notReg B) m3 s2
  have h3 := notReg_spec B hBnd s2 m3
  refine ⟨h3.1.trans (h2.1.trans h1.1), ?_, fun co hco => ?_, ?_, h2.2.2.2.2.1, fun q hq => ?_⟩
  · rw [h3.2.1, h2.2.1]; (clear * - hb0; omega)
  · have hco_notB : co ∉ B := hdisj co (Or.inr (Or.inr (Or.inl (by simp [hco]))))
    rw [h3.2.2 co hco_notB, h2.2.2.1 co hco, h1.2.2 co hco_notB]
    exact congrArg (s.basis co ^^ ·) (complement_add_complement a0 b0 c0.toNat (2 ^ B.length) ha0_lt hb0 hc0_le).2
  · exact h2.2.2.2.1.congr (fun w hw => h3.2.2 w (hdisj w (Or.inr (Or.inr (Or.inr (Or.inl hw))))))
  · simp only [List.mem_append, not_or] at hq
    rw [h3.2.2 q hq.1.1, h2.2.2.2.2.2 q (by simp [hq.1.1, hq.1.2, hq.2]), h1.2.2 q hq.1.1]

/-- **Exact `rsubKBC` Hoare / State-Run Spec** (`dst := (src + 2^n - dst) mod 2^n`). -/
theorem rsubKBC_spec (src dst : List Wire) (pool : Pool)
    (hnd : (src ++ dst ++ pool).Nodup)
    (hD : 1 ≤ dst.length) (hSD : src.length ≤ dst.length)
    (hp1 : 1 ≤ pool.length) (hcap : dst.length ≤ kbcCap (pool.length - 1))
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := rsubKBC src dst pool
    let out := run res.1 m s
    let a := regValue src s.basis
    let b := regValue dst s.basis
    out.phase = s.phase ∧
    regValue dst out.basis = (a + 2 ^ dst.length - b) % 2 ^ dst.length ∧
    RsubKbcKept a b res.2.1 out.basis ∧
    1 ≤ res.2.2.length ∧
    KbcLayout 0 dst.length (res.2.2.length - 1) res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ dst ++ keptWires res.2.1 → out.basis q = s.basis q := by
  have hDnd : dst.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append]; (clear * -; omega))
  dsimp only
  unfold rsubKBC
  obtain ⟨hp1Len, hperm1⟩ := alloc1_perm pool hp1
  set w1 := (alloc1 pool).1
  set p1 := (alloc1 pool).2
  set addRes := addKBC src dst (some w1) none p1
  have hrel1 := release1_perm w1 addRes.2.2
  obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4 (notReg dst) [.X w1] addRes.1 [.X w1] m s
  rw [hrun]
  set s1 := run (notReg dst) m1 s
  have h1 := notReg_spec dst hDnd s m1
  have hdisj : ∀ w, (w ∈ src ∨ w ∈ pool) → w ∉ dst := by
    intro w hw hd
    have hcnt := List.nodup_iff_count.mp hnd w
    have hwd := List.count_pos_iff.mpr hd
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw <;> (have hz11 := List.count_pos_iff.mpr hw; (clear * - hcnt hwd hz11; omega))
  have hw1_in : w1 ∈ pool := hperm1.subset (by simp)
  have hw1_0 : s.basis w1 = false := hpool w1 hw1_in
  have hw1_notD : w1 ∉ dst := hdisj w1 (Or.inr hw1_in)
  set s2 := run [.X w1] m2 s1
  have hs2 : s2 = ⟨s1.phase, writeBit s1.basis w1 (!s1.basis w1)⟩ := rfl
  have hs2_w1 : s2.basis w1 = true := by rw [hs2]; dsimp only; rw [writeBit_self, h1.2.2 w1 hw1_notD, hw1_0]; rfl
  have hndAdd : (src ++ dst ++ optL (some w1) ++ optL none ++ p1).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hp := hperm1.count_eq w
      simp only [List.count_append, optL_some, optL_none, count_cons_eq, List.count_nil] at hp ⊢; (clear * - hp; omega))
  have hp1_not_w1 : ∀ w ∈ p1, w ≠ w1 := fun w hw heq => by
    subst heq
    have hcnt := List.nodup_iff_count.mp hnd w1
    have hp := hperm1.count_eq w1
    have h1 := List.count_pos_iff.mpr hw
    simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - h1 hcnt hp; omega)
  have hp1Zero : AllZero p1 s2.basis := fun w hw => by
    rw [hs2]; dsimp only
    rw [writeBit_of_ne _ _ (hp1_not_w1 w hw),
      h1.2.2 w (hdisj w (Or.inr (hperm1.subset (List.mem_cons_of_mem _ hw))))]
    exact hpool w (hperm1.subset (List.mem_cons_of_mem _ hw))
  set s3 := run addRes.1 m3 s2
  have h3 := addKBC_spec src dst (some w1) none p1 hndAdd hD hSD (by rw [hp1Len]; exact hcap) s2 m3 hp1Zero
  have hA2 : regValue src s2.basis = regValue src s.basis :=
    regValue_congr src _ _ (fun w hw => by
      have hne : w ≠ w1 := fun heq => by
        subst heq; have hcnt := List.nodup_iff_count.mp hnd w1
        have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hw1_in
        simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
      rw [hs2]; dsimp only; rw [writeBit_of_ne _ _ hne, h1.2.2 w (hdisj w (Or.inl hw))])
  have hD2 : regValue dst s2.basis = 2 ^ dst.length - 1 - regValue dst s.basis :=
    (regValue_congr dst _ s1.basis (fun w hw => by
      rw [hs2]; dsimp only; exact writeBit_of_ne _ _ (fun heq => hw1_notD (heq.symm ▸ hw)))).trans h1.2.1
  set s4 := run [.X w1] m4 s3
  have hs4 : s4 = ⟨s3.phase, writeBit s3.basis w1 (!s3.basis w1)⟩ := rfl
  have hw1_not3 : w1 ∉ dst ++ optL none ++ keptWires addRes.2.1 := by
    intro hm
    simp only [List.mem_append, optL_none, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · exact hw1_notD hm
    · exact hp1_not_w1 w1 (h3.2.2.2.2.2.1.subset (List.mem_append_left _ hm)) rfl
  have hs4_w1 : s4.basis w1 = false := by
    rw [hs4]; dsimp only; rw [writeBit_self, h3.2.2.2.2.2.2 w1 hw1_not3, hs2_w1]; rfl
  have hpermFin : List.Perm (keptWires addRes.2.1 ++ release1 w1 addRes.2.2) pool := by
    have hmid : List.Perm (keptWires addRes.2.1 ++ (w1 :: addRes.2.2)) (w1 :: (keptWires addRes.2.1 ++ addRes.2.2)) :=
      List.perm_middle
    exact ((hrel1.2.append_left _).trans hmid).trans ((h3.2.2.2.2.2.1.cons w1).trans hperm1)
  have hb_lt : regValue dst s.basis < 2 ^ dst.length := regValue_lt dst s.basis
  refine ⟨h3.1.trans h1.1, ?_, ?_, by rw [hrel1.1]; (clear * -; omega), ?_, hpermFin, fun q hq => ?_⟩
  · have hD4 : regValue dst s4.basis = regValue dst s3.basis :=
      regValue_congr dst _ _ (fun w hw => by rw [hs4]; dsimp only; exact writeBit_of_ne _ _ (fun heq => hw1_notD (heq.symm ▸ hw)))
    rw [hD4, h3.2.1, hD2, hA2, optBit_some, hs2_w1, Bool.toNat_true]
    congr 1; (clear * - hb_lt; omega)
  · intro e he
    have he_ne : e.kc ≠ w1 := hp1_not_w1 e.kc (h3.2.2.2.2.2.1.subset (List.mem_append_left _ (List.mem_map_of_mem he)))
    rw [hs4]; dsimp only
    rw [writeBit_of_ne _ _ he_ne, h3.2.2.2.1 e he, hA2, hD2, optBit_some, hs2_w1, Bool.toNat_true]
    have hbnd := h3.2.2.2.2.1.bounds.2 e he
    rw [complement_mod_eq (regValue dst s.basis) dst.length (e.pos + e.bsz) hb_lt (by (clear * - hbnd; omega))]
    have hbm : regValue dst s.basis % 2 ^ (e.pos + e.bsz) < 2 ^ (e.pos + e.bsz) := Nat.mod_lt _ (Nat.two_pow_pos _)
    by_cases hle : regValue dst s.basis % 2 ^ (e.pos + e.bsz) ≤ regValue src s.basis % 2 ^ (e.pos + e.bsz)
    · rw [decide_eq_true (by (clear * - hle; omega)), decide_eq_true hle]
    · rw [decide_eq_false (by (clear * - hle; omega)), decide_eq_false hle]
  · simpa only [hrel1.1, Nat.add_sub_cancel] using h3.2.2.2.2.1
  · by_cases hqw : q = w1
    · subst hqw; exact hs4_w1.trans hw1_0.symm
    · simp only [List.mem_append, not_or] at hq
      rw [hs4]; dsimp only
      rw [writeBit_of_ne _ _ hqw, h3.2.2.2.2.2.2 q (by simp only [List.mem_append, optL_none, List.not_mem_nil, not_or]; exact ⟨⟨hq.1, not_false⟩, hq.2⟩),
        hs2]; dsimp only; rw [writeBit_of_ne _ _ hqw, h1.2.2 q hq.1]

/-- **Exact `rsubKBCRev` Hoare / State-Run Spec**. -/
theorem rsubKBCRev_spec (src dst : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (src ++ dst ++ keptWires kept ++ pool).Nodup)
    (hD : 1 ≤ dst.length) (hSD : src.length ≤ dst.length)
    (avMin : Nat) (hlay : KbcLayout 0 dst.length avMin kept) (hav : avMin + 1 ≤ pool.length)
    (a0 b0 : Nat) (hb0 : b0 < 2 ^ dst.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValue src s.basis = a0)
    (hBv : regValue dst s.basis = (a0 + 2 ^ dst.length - b0) % 2 ^ dst.length)
    (hKept : RsubKbcKept a0 b0 kept s.basis) :
    let res := rsubKBCRev src dst kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dst out.basis = b0 ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ dst ++ keptWires kept → out.basis q = s.basis q := by
  have hDnd : dst.Nodup := nodup_of_count_le hnd (fun w => by simp [List.count_append]; (clear * -; omega))
  dsimp only
  unfold rsubKBCRev
  obtain ⟨hp1Len, hperm1⟩ := alloc1_perm pool (by (clear * - hav; omega))
  set w1 := (alloc1 pool).1
  set p1 := (alloc1 pool).2
  set revRes := addKBCRev src dst kept (some w1) none p1
  have hrel1 := release1_perm w1 revRes.2
  obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4 [.X w1] revRes.1 [.X w1] (notReg dst) m s
  rw [hrun]
  have hw1_in : w1 ∈ pool := hperm1.subset (by simp)
  have hw1_0 : s.basis w1 = false := hpool w1 hw1_in
  have hdisj_pool : ∀ w ∈ pool, w ∉ src ∧ w ∉ dst ∧ w ∉ keptWires kept := by
    intro w hw
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hw
    simp only [List.count_append] at hcnt
    exact ⟨fun h => by have hz12 := List.count_pos_iff.mpr h; (clear * - h1 hcnt hz12; omega),
           fun h => by have hz13 := List.count_pos_iff.mpr h; (clear * - h1 hcnt hz13; omega),
           fun h => by have hz14 := List.count_pos_iff.mpr h; (clear * - h1 hcnt hz14; omega)⟩
  have hp1_not_w1 : ∀ w ∈ p1, w ≠ w1 := fun w hw heq => by
    subst heq; have hcnt := List.nodup_iff_count.mp hnd w1
    have hp := hperm1.count_eq w1; have h1 := List.count_pos_iff.mpr hw
    simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - h1 hcnt hp; omega)
  set s1 := run [.X w1] m1 s
  have hs1 : s1 = ⟨s.phase, writeBit s.basis w1 true⟩ := by simp [s1, run, hw1_0]
  have hndRev : (src ++ dst ++ optL (some w1) ++ optL none ++ keptWires kept ++ p1).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hp := hperm1.count_eq w
      simp only [List.count_append, optL_some, optL_none, count_cons_eq, List.count_nil] at hp ⊢; (clear * - hp; omega))
  have hp1Zero : AllZero p1 s1.basis := fun w hw => by
    rw [hs1]; dsimp only
    rw [writeBit_of_ne _ _ (hp1_not_w1 w hw)]
    exact hpool w (hperm1.subset (List.mem_cons_of_mem _ hw))
  set b0' := 2 ^ dst.length - 1 - b0
  have hb0'_lt : b0' < 2 ^ dst.length := by (clear * - hb0; omega)
  have hA1 : regValue src s1.basis = a0 :=
    (regValue_congr src _ s.basis (fun w hw => by
      rw [hs1]; dsimp only; exact writeBit_of_ne _ _ (fun heq => (hdisj_pool w1 hw1_in).1 (heq.symm ▸ hw)))).trans hA
  have hB1 : regValue dst s1.basis = (b0' + a0 + (true : Bool).toNat) % 2 ^ dst.length := by
    rw [regValue_congr dst _ s.basis (fun w hw => by
      rw [hs1]; dsimp only; exact writeBit_of_ne _ _ (fun heq => (hdisj_pool w1 hw1_in).2.1 (heq.symm ▸ hw))), hBv]
    congr 1; simp [b0']; (clear * - hb0; omega)
  have hKept1 : AddKbcKept a0 b0' true kept s1.basis := by
    intro e he
    have he_ne : e.kc ≠ w1 := fun heq => (hdisj_pool w1 hw1_in).2.2 (heq.symm ▸ List.mem_map_of_mem he)
    rw [hs1]; dsimp only
    rw [writeBit_of_ne _ _ he_ne, hKept e he]
    have hbnd := hlay.bounds.2 e he
    rw [complement_mod_eq b0 dst.length (e.pos + e.bsz) hb0 (by (clear * - hbnd; omega))]
    have hbm : b0 % 2 ^ (e.pos + e.bsz) < 2 ^ (e.pos + e.bsz) := Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [Bool.toNat_true]
    by_cases hle : b0 % 2 ^ (e.pos + e.bsz) ≤ a0 % 2 ^ (e.pos + e.bsz)
    · rw [decide_eq_true hle, decide_eq_true (by (clear * - hle; omega))]
    · rw [decide_eq_false hle, decide_eq_false (by (clear * - hle; omega))]
  set s2 := run revRes.1 m2 s1
  have h2 := addKBCRev_spec src dst kept (some w1) none p1 hndRev hD hSD avMin hlay (by (clear * - hav hp1Len; omega))
    a0 b0' true hb0'_lt s1 m2 hp1Zero hA1 hB1 (by rw [optBit_some, hs1]; exact writeBit_self _ _ _) hKept1
  set s3 := run [.X w1] m3 s2
  have hs3 : s3 = ⟨s2.phase, writeBit s2.basis w1 (!s2.basis w1)⟩ := rfl
  have hw1_not2 : w1 ∉ dst ++ optL none ++ keptWires kept := by
    simp [(hdisj_pool w1 hw1_in).2.1, (hdisj_pool w1 hw1_in).2.2]
  have hs3_w1 : s3.basis w1 = false := by
    rw [hs3]; dsimp only; rw [writeBit_self, h2.2.2.2.2.2 w1 hw1_not2, hs1]; dsimp only; rw [writeBit_self]; rfl
  set s4 := run (notReg dst) m4 s3
  have h4 := notReg_spec dst hDnd s3 m4
  have hpermFin : List.Perm (release1 w1 revRes.2) (keptWires kept ++ pool) := by
    have hmid : List.Perm (w1 :: (keptWires kept ++ p1)) (keptWires kept ++ (w1 :: p1)) :=
      List.perm_middle.symm
    exact ((hrel1.2.trans (h2.2.2.2.2.1.cons w1)).trans hmid).trans (hperm1.append_left _)
  refine ⟨h4.1.trans h2.1, ?_, ?_, hpermFin, fun q hq => ?_⟩
  · have hD3 : regValue dst s3.basis = b0' :=
      (regValue_congr dst _ s2.basis (fun w hw => by
        rw [hs3]; dsimp only; exact writeBit_of_ne _ _ (fun heq => (hdisj_pool w1 hw1_in).2.1 (heq.symm ▸ hw)))).trans h2.2.1
    rw [h4.2.1, hD3]; (clear * - hb0; omega)
  · refine h2.2.2.2.1.congr (fun w hw => ?_)
    have hwnD : w ∉ dst := fun hd => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hd
      simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
    have hne : w ≠ w1 := fun heq => (hdisj_pool w1 hw1_in).2.2 (heq.symm ▸ hw)
    rw [h4.2.2 w hwnD, hs3]; dsimp only; exact writeBit_of_ne _ _ hne
  · simp only [List.mem_append, not_or] at hq
    rw [h4.2.2 q hq.1]
    by_cases hqw : q = w1
    · subst hqw; exact hs3_w1.trans hw1_0.symm
    · rw [hs3]; dsimp only
      rw [writeBit_of_ne _ _ hqw, h2.2.2.2.2.2 q (by simp only [List.mem_append, optL_none, List.not_mem_nil, not_or]; exact ⟨⟨hq.1, not_false⟩, hq.2⟩), hs1]
      dsimp only; exact writeBit_of_ne _ _ hqw

/-! ## Section 2C: Out-of-Place Add & Shifted Add (`addOutOfPlace`, `uncomputeAddOop0T`, `addShiftedOop`) -/

def addCarryAt (a b : Nat) (c0 : Bool) (i : Nat) : Bool :=
  decide (2 ^ i ≤ a % 2 ^ i + b % 2 ^ i + c0.toNat)

theorem addCarryAt_zero (a b : Nat) (c0 : Bool) : addCarryAt a b c0 0 = c0 := by
  unfold addCarryAt; cases c0 <;> simp [Nat.mod_one]

theorem addCarryAt_succ (a b : Nat) (c0 : Bool) (i : Nat) :
    addCarryAt a b c0 (i + 1) =
      maj3 (decide ((a / 2 ^ i) % 2 = 1)) (decide ((b / 2 ^ i) % 2 = 1)) (addCarryAt a b c0 i) := by
  have hsp := carry_split_iff a b c0.toNat (by cases c0 <;> decide) i 1
  unfold addCarryAt at hsp ⊢
  rw [Nat.add_comm (a % _) (b % _), ← hsp.2]
  have ha : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  have hb : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    cases hc : decide (2 ^ i ≤ a % 2 ^ i + b % 2 ^ i + c0.toNat) <;>
    simp [ha, hb, hc, maj3]

theorem addCarryAt_div2 (a b : Nat) (c0 : Bool) (i : Nat) :
    addCarryAt (a / 2) (b / 2) (addCarryAt a b c0 1) i = addCarryAt a b c0 (i + 1) := by
  induction i with
  | zero => rw [addCarryAt_zero]
  | succ k ih =>
    rw [addCarryAt_succ _ _ _ k, addCarryAt_succ _ _ _ (k + 1), ih]
    simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.pow_succ]

theorem bit_add_eq_xor_carry (a b : Nat) (c0 : Bool) (i : Nat) :
    decide (((a + b + c0.toNat) / 2 ^ i) % 2 = 1) =
      (decide ((a / 2 ^ i) % 2 = 1) ^^ decide ((b / 2 ^ i) % 2 = 1) ^^ addCarryAt a b c0 i) := by
  have ha := Nat.mod_add_div a (2 ^ i)
  have hb := Nat.mod_add_div b (2 ^ i)
  have hloA : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hloB : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hc_le : c0.toNat ≤ 1 := by cases c0 <;> decide
  have hdiv : (a + b + c0.toNat) / 2 ^ i = a / 2 ^ i + b / 2 ^ i + (addCarryAt a b c0 i).toNat := by
    have hsum : a + b + c0.toNat = (a % 2 ^ i + b % 2 ^ i + c0.toNat) + 2 ^ i * (a / 2 ^ i + b / 2 ^ i) := by
      linarith
    rw [hsum, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    unfold addCarryAt
    by_cases hge : 2 ^ i ≤ a % 2 ^ i + b % 2 ^ i + c0.toNat
    · have h1 : (a % 2 ^ i + b % 2 ^ i + c0.toNat) / 2 ^ i = 1 := by
        rw [Nat.div_eq_sub_div (Nat.two_pow_pos i) hge, Nat.div_eq_of_lt (by (clear * - hc_le; omega))]
      simp [hge, h1]; (clear * -; omega)
    · have h0 : (a % 2 ^ i + b % 2 ^ i + c0.toNat) / 2 ^ i = 0 := Nat.div_eq_of_lt (by (clear * - hge; omega))
      simp [hge, h0]
  rw [hdiv]
  have h1 : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  have h2 : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    cases hc : addCarryAt a b c0 i <;> simp [h1, h2, hc] <;> (clear * - h1 h2; omega)

private def addOopStep (aOpt bOpt cin : Option Wire) (z' : Wire) : Program :=
  match aOpt, bOpt, cin with
  | some a, some b, none    => [.CCX a b z']
  | some a, some b, some ci => [.CX ci a, .CX ci b, .CCX a b z', .CX ci z', .CX ci a, .CX ci b]
  | some a, none,   some ci => [.CCX a ci z']
  | none,   some b, some ci => [.CCX b ci z']
  | _,      _,      _       => []

private theorem addOopStep_run (aOpt bOpt cin : Option Wire) (z' : Wire)
    (ha : ∀ a, aOpt = some a → a ≠ z') (hb : ∀ b, bOpt = some b → b ≠ z')
    (hci : ∀ c, cin = some c → c ≠ z')
    (hab : ∀ a b, aOpt = some a → bOpt = some b → a ≠ b)
    (hac : ∀ a c, aOpt = some a → cin = some c → a ≠ c)
    (hbc : ∀ b c, bOpt = some b → cin = some c → b ≠ c)
    (s : State) (m : List Bool) (hz0 : s.basis z' = false) :
    run (addOopStep aOpt bOpt cin z') m s =
      ⟨s.phase, writeBit s.basis z' (maj3 (optBit aOpt s.basis) (optBit bOpt s.basis) (optBit cin s.basis))⟩ := by
  cases aOpt with
  | none =>
    cases bOpt with
    | none =>
      cases cin with
      | none => cases s; simp only [addOopStep, run, optBit, maj3, Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false]; rw [← hz0, writeBit_id]
      | some ci => cases s; simp only [addOopStep, run, optBit, maj3, Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false]; rw [← hz0, writeBit_id]
    | some b =>
      cases cin with
      | none => cases s; simp only [addOopStep, run, optBit, maj3, Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false]; rw [← hz0, writeBit_id]
      | some ci =>
        simp only [addOopStep, run, optBit_none, optBit_some, hz0, Bool.false_xor, maj3]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = z'
          · subst hw; simp only [writeBit_self]; cases s.basis b <;> cases s.basis ci <;> rfl
          · simp [writeBit_of_ne _ _ hw]
  | some a =>
    cases bOpt with
    | none =>
      cases cin with
      | none => cases s; simp only [addOopStep, run, optBit, maj3, Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false]; rw [← hz0, writeBit_id]
      | some ci =>
        simp only [addOopStep, run, optBit_none, optBit_some, hz0, Bool.false_xor, maj3]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = z'
          · subst hw; simp only [writeBit_self]; cases s.basis a <;> cases s.basis ci <;> rfl
          · simp [writeBit_of_ne _ _ hw]
    | some b =>
      cases cin with
      | none =>
        simp only [addOopStep, run, optBit_none, optBit_some, hz0, Bool.false_xor, maj3]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = z'
          · subst hw; simp only [writeBit_self]; cases s.basis a <;> cases s.basis b <;> rfl
          · simp [writeBit_of_ne _ _ hw]
      | some ci =>
        have h1 := ha a rfl; have h2 := hb b rfl; have h3 := hci ci rfl
        have h4 := hab a b rfl rfl; have h5 := hac a ci rfl rfl; have h6 := hbc b ci rfl rfl
        simp only [addOopStep, run, optBit_some, hz0, maj3, writeBit_self,
          writeBit_of_ne _ _ h1, writeBit_of_ne _ _ h1.symm,
          writeBit_of_ne _ _ h2, writeBit_of_ne _ _ h2.symm,
          writeBit_of_ne _ _ h3, writeBit_of_ne _ _ h3.symm,
          writeBit_of_ne _ _ h4, writeBit_of_ne _ _ h4.symm,
          writeBit_of_ne _ _ h5, writeBit_of_ne _ _ h5.symm,
          writeBit_of_ne _ _ h6, writeBit_of_ne _ _ h6.symm]
        apply State.extensionality; · rfl
        · funext w
          by_cases hw : w = z'
          · subst hw
            simp only [writeBit_self, writeBit_of_ne _ _ h1.symm, writeBit_of_ne _ _ h2.symm,
              writeBit_of_ne _ _ h3.symm]
            cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
          · by_cases hwa : w = a
            · subst hwa
              simp only [writeBit_self, writeBit_of_ne _ _ hw, writeBit_of_ne _ _ h4]
              cases s.basis w <;> cases s.basis ci <;> rfl
            · by_cases hwb : w = b
              · subst hwb
                simp only [writeBit_self, writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa]
                cases s.basis w <;> cases s.basis ci <;> rfl
              · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwb]

private theorem addOopCarries_spec (A B Z : List Wire) (cin : Option Wire)
    (hnd : (A ++ B ++ Z.tail ++ optL cin).Nodup)
    (s : State) (m : List Bool) (hZ0 : AllZero Z.tail s.basis) :
    let out := run (addOopCarries A B Z cin) m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    let c0 := optBit cin s.basis
    out.phase = s.phase ∧
    (∀ i (hi : 1 ≤ i) (hlt : i < Z.length), out.basis Z[i] = addCarryAt a b c0 i) ∧
    ∀ q, q ∉ Z.tail → out.basis q = s.basis q := by
  induction Z generalizing A B cin s m with
  | nil => exact ⟨rfl, fun _ _ hlt => by simp at hlt, fun _ _ => rfl⟩
  | cons z zs ih =>
    cases zs with
    | nil => exact ⟨rfl, fun i hi hlt => by simp at hlt; (clear * - hi hlt; omega), fun _ _ => rfl⟩
    | cons z' zs' =>
      dsimp only
      have hunf : addOopCarries A B (z :: z' :: zs') cin =
          addOopStep A.head? B.head? cin z' ++ addOopCarries A.tail B.tail (z' :: zs') (some z') := rfl
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 (addOopStep A.head? B.head? cin z')
        (addOopCarries A.tail B.tail (z' :: zs') (some z')) m s
      rw [hrun]
      have hz'0 : s.basis z' = false := hZ0 z' (by simp)
      have hStep := addOopStep_run A.head? B.head? cin z'
        (fun a ha => ne_of_nodup_count hnd (fun w => by
          have hm : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun b hb => ne_of_nodup_count hnd (fun w => by
          have hm : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun c hc => ne_of_nodup_count hnd (fun w => by
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
        (fun a b ha hb => ne_of_nodup_count hnd (fun w => by
          have h1 : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          have h2 : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega)))
        (fun a c ha hc => ne_of_nodup_count hnd (fun w => by
          have h1 : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega)))
        (fun b c hb hc => ne_of_nodup_count hnd (fun w => by
          have h2 : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h2; omega)))
        s m1 hz'0
      set s1 := run (addOopStep A.head? B.head? cin z') m1 s
      have hs1_c1 : s1.basis z' = addCarryAt (regValue A s.basis) (regValue B s.basis) (optBit cin s.basis) 1 := by
        rw [hStep]; dsimp only; rw [writeBit_self, addCarryAt_succ, addCarryAt_zero]
        have hA0 : optBit A.head? s.basis = decide ((regValue A s.basis / 2 ^ 0) % 2 = 1) := by
          cases A with
          | nil => simp [regValue_nil_eq]
          | cons a as =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            cases s.basis a <;> simp
        have hB0 : optBit B.head? s.basis = decide ((regValue B s.basis / 2 ^ 0) % 2 = 1) := by
          cases B with
          | nil => simp [regValue_nil_eq]
          | cons b bs =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            cases s.basis b <;> simp
        rw [hA0, hB0]
      have hndNext : (A.tail ++ B.tail ++ (z' :: zs').tail ++ optL (some z')).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_tail_le A w
          have h2 := count_tail_le B w
          simp only [List.tail_cons, List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hzs'_not_z' : z' ∉ zs' := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hzs'0 : AllZero zs' s1.basis := fun w hw => by
        have hne : w ≠ z' := fun h => hzs'_not_z' (h ▸ hw)
        rw [hStep]; dsimp only; rw [writeBit_of_ne _ _ hne]
        exact hZ0 w (List.mem_cons_of_mem _ hw)
      have hrec := ih A.tail B.tail (some z') hndNext s1 m2 hzs'0
      have hAt_eq : regValue A.tail s1.basis = regValue A s.basis / 2 := by
        rw [← regValue_tail_eq]
        exact regValue_congr A.tail _ s.basis (fun w hw => by
          have hne : w ≠ z' := fun h => by
            subst h
            have hcnt := List.nodup_iff_count.mp hnd w
            have h1 : 0 < A.count w := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hw) (count_tail_le A w)
            simp only [List.tail_cons, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          rw [hStep]; exact writeBit_of_ne _ _ hne)
      have hBt_eq : regValue B.tail s1.basis = regValue B s.basis / 2 := by
        rw [← regValue_tail_eq]
        exact regValue_congr B.tail _ s.basis (fun w hw => by
          have hne : w ≠ z' := fun h => by
            subst h
            have hcnt := List.nodup_iff_count.mp hnd w
            have h1 : 0 < B.count w := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hw) (count_tail_le B w)
            simp only [List.tail_cons, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          rw [hStep]; exact writeBit_of_ne _ _ hne)
      refine ⟨hrec.1.trans (by rw [hStep]), ?_, fun q hq => ?_⟩
      · intro i hi hlt
        cases i with
        | zero => (clear * - hi; omega)
        | succ i' =>
          cases i' with
          | zero =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hrec.2.2 z' hzs'_not_z', hs1_c1]
          | succ k =>
            simp only [List.getElem_cons_succ]
            have h1 := hrec.2.1 (k + 1) (by (clear * -; omega)) (by simp only [List.length_cons] at hlt ⊢; (clear * - hlt; omega))
            simp only [List.getElem_cons_succ, optBit_some, hAt_eq, hBt_eq, hs1_c1] at h1
            rw [h1, addCarryAt_div2]
      · simp only [List.tail_cons, List.mem_cons, not_or] at hq
        rw [hrec.2.2 q hq.2, hStep]; exact writeBit_of_ne _ _ hq.1

private def uncompOopStep (aOpt bOpt cin : Option Wire) (z' : Wire) : Program :=
  match aOpt, bOpt, cin with
  | some a, some b, none    => [.measureX z' [] [.CZ a b]]
  | some a, some b, some ci => [.measureX z' [] [.CZ a b, .CZ a ci, .CZ b ci]]
  | some a, none,   some ci => [.measureX z' [] [.CZ a ci]]
  | none,   some b, some ci => [.measureX z' [] [.CZ b ci]]
  | _,      _,      _       => []

private theorem uncompOopStep_run (aOpt bOpt cin : Option Wire) (z' : Wire)
    (ha : ∀ a, aOpt = some a → a ≠ z') (hb : ∀ b, bOpt = some b → b ≠ z')
    (hci : ∀ c, cin = some c → c ≠ z')
    (s : State) (m : List Bool)
    (hz' : s.basis z' = maj3 (optBit aOpt s.basis) (optBit bOpt s.basis) (optBit cin s.basis)) :
    run (uncompOopStep aOpt bOpt cin z') m s = ⟨s.phase, writeBit s.basis z' false⟩ := by
  cases aOpt with
  | none =>
    cases bOpt with
    | none =>
      cases cin with
      | none => simp [uncompOopStep, run, optBit, maj3] at hz' ⊢; rw [← hz', writeBit_id]
      | some ci => simp [uncompOopStep, run, optBit, maj3] at hz' ⊢; rw [← hz', writeBit_id]
    | some b =>
      cases cin with
      | none => simp [uncompOopStep, run, optBit, maj3] at hz' ⊢; rw [← hz', writeBit_id]
      | some ci =>
        have h1 : s.basis z' = (s.basis b && s.basis ci) := by
          rw [hz']; simp only [optBit_none, optBit_some, maj3]
          cases s.basis b <;> cases s.basis ci <;> rfl
        exact measureX_and_peel' b ci z' (hb b rfl) (hci ci rfl) s m h1
  | some a =>
    cases bOpt with
    | none =>
      cases cin with
      | none => simp [uncompOopStep, run, optBit, maj3] at hz' ⊢; rw [← hz', writeBit_id]
      | some ci =>
        have h1 : s.basis z' = (s.basis a && s.basis ci) := by
          rw [hz']; simp only [optBit_none, optBit_some, maj3]
          cases s.basis a <;> cases s.basis ci <;> rfl
        exact measureX_and_peel' a ci z' (ha a rfl) (hci ci rfl) s m h1
    | some b =>
      cases cin with
      | none =>
        have h1 : s.basis z' = (s.basis a && s.basis b) := by
          rw [hz']; simp only [optBit_none, optBit_some, maj3]
          cases s.basis a <;> cases s.basis b <;> rfl
        exact measureX_and_peel' a b z' (ha a rfl) (hb b rfl) s m h1
      | some ci =>
        exact measureX_maj_peel' a b ci z' (ha a rfl) (hb b rfl) (hci ci rfl) s m hz'

private theorem uncompOopCarries_spec (A B Z : List Wire) (cin : Option Wire)
    (hnd : (A ++ B ++ Z.tail ++ optL cin).Nodup)
    (s : State) (m : List Bool)
    (hZ : ∀ i (hi : 1 ≤ i) (hlt : i < Z.length),
      s.basis Z[i] = addCarryAt (regValue A s.basis) (regValue B s.basis) (optBit cin s.basis) i) :
    let out := run (uncompOopCarries A B Z cin) m s
    out.phase = s.phase ∧
    AllZero Z.tail out.basis ∧
    ∀ q, q ∉ Z.tail → out.basis q = s.basis q := by
  induction Z generalizing A B cin s m with
  | nil => exact ⟨rfl, AllZero.nil _, fun _ _ => rfl⟩
  | cons z zs ih =>
    cases zs with
    | nil => exact ⟨rfl, AllZero.nil _, fun _ _ => rfl⟩
    | cons z' zs' =>
      dsimp only
      have hunf : uncompOopCarries A B (z :: z' :: zs') cin =
          uncompOopCarries A.tail B.tail (z' :: zs') (some z') ++ uncompOopStep A.head? B.head? cin z' := rfl
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 (uncompOopCarries A.tail B.tail (z' :: zs') (some z'))
        (uncompOopStep A.head? B.head? cin z') m s
      rw [hrun]
      have hndNext : (A.tail ++ B.tail ++ (z' :: zs').tail ++ optL (some z')).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_tail_le A w; have h2 := count_tail_le B w
          simp only [List.tail_cons, List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hz'_eq : s.basis z' = addCarryAt (regValue A s.basis) (regValue B s.basis) (optBit cin s.basis) 1 := by
        simpa using hZ 1 (le_refl 1) (by simp)
      have hZNext : ∀ i (hi : 1 ≤ i) (hlt : i < (z' :: zs').length),
          s.basis (z' :: zs')[i] =
            addCarryAt (regValue A.tail s.basis) (regValue B.tail s.basis) (optBit (some z') s.basis) i := by
        intro i hi hlt
        have h1 := hZ (i + 1) (by (clear * -; omega)) (by simp only [List.length_cons] at hlt ⊢; (clear * - hlt; omega))
        simp only [List.getElem_cons_succ] at h1
        rw [h1, regValue_tail_eq, regValue_tail_eq, optBit_some, hz'_eq, addCarryAt_div2]
      set s1 := run (uncompOopCarries A.tail B.tail (z' :: zs') (some z')) m1 s
      have hrec := ih A.tail B.tail (some z') hndNext s m1 hZNext
      have hnotZs' : ∀ w, (w ∈ A ∨ w ∈ B ∨ w ∈ optL cin ∨ w = z') → w ∉ zs' := by
        intro w hw hm
        have hcnt := List.nodup_iff_count.mp hnd w
        have h2 := List.count_pos_iff.mpr hm
        simp only [List.tail_cons, List.count_append, count_cons_eq] at hcnt
        rcases hw with hw | hw | hw | rfl
        · have hz15 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz15; omega)
        · have hz16 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz16; omega)
        · have hz17 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz17; omega)
        · simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega)
      have hs1_z' : s1.basis z' = maj3 (optBit A.head? s1.basis) (optBit B.head? s1.basis) (optBit cin s1.basis) := by
        rw [hrec.2.2 z' (hnotZs' z' (Or.inr (Or.inr (Or.inr rfl)))), hz'_eq, addCarryAt_succ, addCarryAt_zero]
        have hA0 : optBit A.head? s1.basis = decide ((regValue A s.basis / 2 ^ 0) % 2 = 1) := by
          cases A with
          | nil => simp [regValue_nil_eq]
          | cons a as =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            rw [hrec.2.2 a (hnotZs' a (Or.inl (by simp)))]
            cases s.basis a <;> simp
        have hB0 : optBit B.head? s1.basis = decide ((regValue B s.basis / 2 ^ 0) % 2 = 1) := by
          cases B with
          | nil => simp [regValue_nil_eq]
          | cons b bs =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            rw [hrec.2.2 b (hnotZs' b (Or.inr (Or.inl (by simp))))]
            cases s.basis b <;> simp
        have hCi : optBit cin s1.basis = optBit cin s.basis :=
          optBit_congr cin _ _ (fun w hw => hrec.2.2 w (hnotZs' w (Or.inr (Or.inr (Or.inl hw)))))
        rw [hA0, hB0, hCi]
      have hStep := uncompOopStep_run A.head? B.head? cin z'
        (fun a ha => ne_of_nodup_count hnd (fun w => by
          have hm : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun b hb => ne_of_nodup_count hnd (fun w => by
          have hm : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun c hc => ne_of_nodup_count hnd (fun w => by
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
        s1 m2 hs1_z'
      rw [hStep]
      refine ⟨hrec.1, ?_, fun q hq => ?_⟩
      · simp only [List.tail_cons]
        apply AllZero.cons (writeBit_self _ _ _)
        intro w hw
        have hne : w ≠ z' := fun h => hnotZs' z' (Or.inr (Or.inr (Or.inr rfl))) (h ▸ hw)
        rw [writeBit_of_ne _ _ hne]
        exact hrec.2.1 w hw
      · simp only [List.tail_cons, List.mem_cons, not_or] at hq
        dsimp only; rw [writeBit_of_ne _ _ hq.1, hrec.2.2 q hq.2]

/-- **Exact `addOutOfPlace` Hoare / State-Run Spec**. -/
theorem addOutOfPlace_spec (A B Z : List Wire)
    (hnd : (A ++ B ++ Z).Nodup) (hAZ : A.length ≤ Z.length) (hBZ : B.length ≤ Z.length)
    (s : State) (m : List Bool) (hZ0 : AllZero Z s.basis) :
    let out := run (addOutOfPlace A B Z) m s
    out.phase = s.phase ∧
    regValue Z out.basis = (regValue A s.basis + regValue B s.basis) % 2 ^ Z.length ∧
    ∀ q, q ∉ Z → out.basis q = s.basis q := by
  dsimp only
  unfold addOutOfPlace
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (addOopCarries A B Z none) (copyReg A Z) (copyReg B Z) m s
  rw [hrun]
  have hndC : (A ++ B ++ Z.tail ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have ht := count_tail_le Z w
      simp only [optL_none, List.count_append, List.count_nil]; (clear * - ht; omega))
  have hZtail0 : AllZero Z.tail s.basis :=
    AllZero.of_count_le (count_tail_le Z) hZ0
  set s1 := run (addOopCarries A B Z none) m1 s
  have h1 := addOopCarries_spec A B Z none hndC s m1 hZtail0
  have hndAZ : (A ++ Z).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBZ : (B ++ Z).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  set s2 := run (copyReg A Z) m2 s1
  have h2 := copyReg_run_bits A Z hndAZ hAZ s1 m2
  set s3 := run (copyReg B Z) m3 s2
  have h3 := copyReg_run_bits B Z hndBZ hBZ s2 m3
  have hA_notZ : ∀ w ∈ A, w ∉ Z := fun w hw => not_mem_of_nodup_append_left hndAZ hw
  have hB_notZ : ∀ w ∈ B, w ∉ Z := fun w hw => not_mem_of_nodup_append_left hndBZ hw
  have hA1 : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => h1.2.2 w (fun hm => hA_notZ w hw (List.mem_of_mem_tail hm)))
  have hB2 : regValue B s2.basis = regValue B s.basis :=
    regValue_congr B _ _ (fun w hw =>
      (h2.2.2 w (fun hm => hB_notZ w hw (List.mem_of_mem_take hm))).trans
        (h1.2.2 w (fun hm => hB_notZ w hw (List.mem_of_mem_tail hm))))
  refine ⟨h3.1.trans (h2.1.trans h1.1), ?_, fun q hq => ?_⟩
  · apply regValue_eq_of_bits (Nat.mod_lt _ (Nat.two_pow_pos Z.length))
    intro i hi
    rw [h3.2.1 i hi, h2.2.1 i hi, bitAt_eq_decide, bitAt_eq_decide, hA1, hB2]
    have hZ1i : s1.basis Z[i] = addCarryAt (regValue A s.basis) (regValue B s.basis) false i := by
      cases i with
      | zero =>
        cases Z with
        | nil => simp at hi
        | cons z zs =>
          have hz_not_zs : z ∉ zs := not_mem_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          simp only [List.getElem_cons_zero, addCarryAt_zero]
          rw [h1.2.2 z hz_not_zs, hZ0 z (by simp)]
      | succ k => exact h1.2.1 (k + 1) (by (clear * -; omega)) hi
    rw [hZ1i]
    have hbit := bit_add_eq_xor_carry (regValue A s.basis) (regValue B s.basis) false i
    have hmod_bit : (((regValue A s.basis + regValue B s.basis) % 2 ^ Z.length) / 2 ^ i) % 2 =
        ((regValue A s.basis + regValue B s.basis) / 2 ^ i) % 2 := by
      have hsp : Z.length = i + (Z.length - i) := by (clear * - hi; omega)
      rw [hsp, Nat.pow_add, mod_mul_div_eq _ _ _ (Nat.two_pow_pos i)]
      have hge : 1 ≤ Z.length - i := by (clear * - hi; omega)
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hge)
    rw [hmod_bit]
    simp only [Bool.toNat_false, Nat.add_zero] at hbit
    have hcomm : (addCarryAt (regValue A s.basis) (regValue B s.basis) false i ^^
        decide ((regValue A s.basis / 2 ^ i) % 2 = 1) ^^
        decide ((regValue B s.basis / 2 ^ i) % 2 = 1)) =
        decide (((regValue A s.basis + regValue B s.basis) / 2 ^ i) % 2 = 1) := by
      rw [hbit]; cases addCarryAt (regValue A s.basis) (regValue B s.basis) false i <;>
        cases decide ((regValue A s.basis / 2 ^ i) % 2 = 1) <;>
        cases decide ((regValue B s.basis / 2 ^ i) % 2 = 1) <;> rfl
    rw [hcomm]
    have h2m : ((regValue A s.basis + regValue B s.basis) / 2 ^ i) % 2 = 0 ∨
        ((regValue A s.basis + regValue B s.basis) / 2 ^ i) % 2 = 1 := by (clear * -; omega)
    rcases h2m with hm | hm <;> simp [hm]
  · rw [h3.2.2 q (fun hm => hq (List.mem_of_mem_take hm)),
        h2.2.2 q (fun hm => hq (List.mem_of_mem_take hm)),
        h1.2.2 q (fun hm => hq (List.mem_of_mem_tail hm))]

/-- **Exact `uncomputeAddOop0T` Hoare / State-Run Spec** (`0-T` measurement uncomputation). -/
theorem uncomputeAddOop0T_spec (A B Z : List Wire)
    (hnd : (A ++ B ++ Z).Nodup) (hAZ : A.length ≤ Z.length) (hBZ : B.length ≤ Z.length)
    (s : State) (m : List Bool)
    (hZ : regValue Z s.basis = (regValue A s.basis + regValue B s.basis) % 2 ^ Z.length) :
    let out := run (uncomputeAddOop0T A B Z) m s
    out.phase = s.phase ∧
    AllZero Z out.basis ∧
    ∀ q, q ∉ Z → out.basis q = s.basis q := by
  dsimp only
  unfold uncomputeAddOop0T
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (copyReg A Z) (copyReg B Z) (uncompOopCarries A B Z none) m s
  rw [hrun]
  have hndAZ : (A ++ Z).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBZ : (B ++ Z).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndC : (A ++ B ++ Z.tail ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have ht := count_tail_le Z w
      simp only [optL_none, List.count_append, List.count_nil]; (clear * - ht; omega))
  set s1 := run (copyReg A Z) m1 s
  have h1 := copyReg_run_bits A Z hndAZ hAZ s m1
  set s2 := run (copyReg B Z) m2 s1
  have h2 := copyReg_run_bits B Z hndBZ hBZ s1 m2
  have hA_notZ : ∀ w ∈ A, w ∉ Z := fun w hw => not_mem_of_nodup_append_left hndAZ hw
  have hB_notZ : ∀ w ∈ B, w ∉ Z := fun w hw => not_mem_of_nodup_append_left hndBZ hw
  have hA2 : regValue A s2.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw =>
      (h2.2.2 w (fun hm => hA_notZ w hw (List.mem_of_mem_take hm))).trans
        (h1.2.2 w (fun hm => hA_notZ w hw (List.mem_of_mem_take hm))))
  have hB1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ (fun w hw => h1.2.2 w (fun hm => hB_notZ w hw (List.mem_of_mem_take hm)))
  have hB2 : regValue B s2.basis = regValue B s.basis :=
    (regValue_congr B _ s1.basis (fun w hw => h2.2.2 w (fun hm => hB_notZ w hw (List.mem_of_mem_take hm)))).trans hB1
  have hs2_bits : ∀ i (hi : i < Z.length),
      s2.basis Z[i] = addCarryAt (regValue A s.basis) (regValue B s.basis) false i := by
    intro i hi
    rw [h2.2.1 i hi, h1.2.1 i hi, regValue_getElem_eq Z i hi s.basis, hZ,
      bitAt_eq_decide, bitAt_eq_decide, hB1]
    have hmod_bit : (((regValue A s.basis + regValue B s.basis) % 2 ^ Z.length) / 2 ^ i) % 2 =
        ((regValue A s.basis + regValue B s.basis) / 2 ^ i) % 2 := by
      have hsp : Z.length = i + (Z.length - i) := by (clear * - hi; omega)
      rw [hsp, Nat.pow_add, mod_mul_div_eq _ _ _ (Nat.two_pow_pos i)]
      have hge : 1 ≤ Z.length - i := by (clear * - hi; omega)
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hge)
    rw [hmod_bit]
    have hbit := bit_add_eq_xor_carry (regValue A s.basis) (regValue B s.basis) false i
    simp only [Bool.toNat_false, Nat.add_zero] at hbit
    rw [hbit]
    cases decide ((regValue A s.basis / 2 ^ i) % 2 = 1) <;>
      cases decide ((regValue B s.basis / 2 ^ i) % 2 = 1) <;>
      cases addCarryAt (regValue A s.basis) (regValue B s.basis) false i <;> rfl
  set s3 := run (uncompOopCarries A B Z none) m3 s2
  have h3 := uncompOopCarries_spec A B Z none hndC s2 m3 (fun i _ hlt => by
    rw [hA2, hB2, optBit_none]; exact hs2_bits i hlt)
  refine ⟨h3.1.trans (h2.1.trans h1.1), ?_, fun q hq => ?_⟩
  · cases Z with
    | nil => exact AllZero.nil _
    | cons z zs =>
      apply AllZero.cons _ h3.2.1
      have hz_not_zs : z ∉ zs := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      rw [h3.2.2 z hz_not_zs]
      simpa [addCarryAt_zero] using hs2_bits 0 (by simp)
  · rw [h3.2.2 q (fun hm => hq (List.mem_of_mem_tail hm)),
        h2.2.2 q (fun hm => hq (List.mem_of_mem_take hm)),
        h1.2.2 q (fun hm => hq (List.mem_of_mem_take hm))]

/-- **Exact `addShiftedOop` Hoare / State-Run Spec**. -/
theorem addShiftedOop_spec (A B : List Wire) (shiftB : Nat) (Z : List Wire)
    (hnd : (A ++ B ++ Z).Nodup)
    (hsA : shiftB ≤ A.length) (hAZ : A.length ≤ Z.length) (hBZ : shiftB + B.length ≤ Z.length)
    (s : State) (m : List Bool) (hZ0 : AllZero Z s.basis) :
    let out := run (addShiftedOop A B shiftB Z) m s
    out.phase = s.phase ∧
    regValue Z out.basis = (regValue A s.basis + 2 ^ shiftB * regValue B s.basis) % 2 ^ Z.length ∧
    ∀ q, q ∉ Z → out.basis q = s.basis q := by
  dsimp only
  unfold addShiftedOop
  obtain ⟨m1, m2, hrun⟩ := run_append2 (copyReg (A.take shiftB) (Z.take shiftB))
    (addOutOfPlace (A.drop shiftB) B (Z.drop shiftB)) m s
  rw [hrun]
  have hnd1 : (A.take shiftB ++ Z.take shiftB).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := count_take_le A shiftB w; have h2 := count_take_le Z shiftB w
      simp only [List.count_append]; (clear * - h1 h2; omega))
  have hnd2 : (A.drop shiftB ++ B ++ Z.drop shiftB).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := count_drop_le A shiftB w; have h2 := count_drop_le Z shiftB w
      simp only [List.count_append]; (clear * - h1 h2; omega))
  set s1 := run (copyReg (A.take shiftB) (Z.take shiftB)) m1 s
  have h1 := copyReg_zero_spec (A.take shiftB) (Z.take shiftB) hnd1 (by simp [hsA]; (clear * - hAZ hsA; omega)) s m1
    (AllZero.of_subset (fun w hw => List.mem_of_mem_take hw) hZ0)
  have hdisj_tk : ∀ w, (w ∈ A.drop shiftB ∨ w ∈ B ∨ w ∈ Z.drop shiftB) → w ∉ Z.take shiftB := by
    intro w hw hm
    have hcnt := List.nodup_iff_count.mp hnd w
    have ht := count_take_add_drop Z shiftB w
    have ha := count_drop_le A shiftB w
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw | hw <;> (have := List.count_pos_iff.mpr hw; omega)
  have hZdrop0 : AllZero (Z.drop shiftB) s1.basis :=
    (AllZero.of_subset (fun w hw => List.mem_of_mem_drop hw) hZ0).congr
      (fun w hw => h1.2.2 w (hdisj_tk w (Or.inr (Or.inr hw))))
  set s2 := run (addOutOfPlace (A.drop shiftB) B (Z.drop shiftB)) m2 s1
  have h2 := addOutOfPlace_spec (A.drop shiftB) B (Z.drop shiftB) hnd2 (by simp; (clear * - hAZ; omega)) (by simp; (clear * - hBZ; omega)) s1 m2 hZdrop0
  have hAdrop1 : regValue (A.drop shiftB) s1.basis = regValue (A.drop shiftB) s.basis :=
    regValue_congr _ _ _ (fun w hw => h1.2.2 w (hdisj_tk w (Or.inl hw)))
  have hB1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr _ _ _ (fun w hw => h1.2.2 w (hdisj_tk w (Or.inr (Or.inl hw))))
  have hZtake2 : regValue (Z.take shiftB) s2.basis = regValue (A.take shiftB) s.basis :=
    (regValue_congr _ _ s1.basis (fun w hw => h2.2.2 w (fun hm => hdisj_tk w (Or.inr (Or.inr hm)) hw))).trans h1.2.1
  refine ⟨h2.1.trans h1.1, ?_, fun q hq => ?_⟩
  · have hZsplit : Z = Z.take shiftB ++ Z.drop shiftB := (List.take_append_drop shiftB Z).symm
    conv_lhs => rw [hZsplit, regValue_append_eq]
    rw [hZtake2, h2.2.1, hAdrop1, hB1, regValue_take_eq, regValue_drop_eq]
    have hlenT : (Z.take shiftB).length = shiftB := by simp; (clear * - hAZ hsA; omega)
    have hlenD : (Z.drop shiftB).length = Z.length - shiftB := by simp
    rw [hlenT, hlenD]
    have hsp : Z.length = shiftB + (Z.length - shiftB) := by (clear * - hAZ hsA; omega)
    set k := Z.length - shiftB
    have hA_mod : regValue A s.basis % 2 ^ shiftB < 2 ^ shiftB := Nat.mod_lt _ (Nat.two_pow_pos shiftB)
    have hsum : regValue A s.basis + 2 ^ shiftB * regValue B s.basis =
        regValue A s.basis % 2 ^ shiftB + 2 ^ shiftB * (regValue A s.basis / 2 ^ shiftB + regValue B s.basis) := by
      have := Nat.mod_add_div (regValue A s.basis) (2 ^ shiftB); linarith
    set Q := regValue A s.basis / 2 ^ shiftB + regValue B s.basis
    have hQ : Q = Q % 2 ^ k + 2 ^ k * (Q / 2 ^ k) := (Nat.mod_add_div Q (2 ^ k)).symm
    have hQmod : Q % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [hsum, hsp, Nat.pow_add]
    have hdecomp : regValue A s.basis % 2 ^ shiftB + 2 ^ shiftB * Q =
        (regValue A s.basis % 2 ^ shiftB + 2 ^ shiftB * (Q % 2 ^ k)) +
        (2 ^ shiftB * 2 ^ k) * (Q / 2 ^ k) := by
      have := congrArg (2 ^ shiftB * ·) hQ; linarith
    have hlt : regValue A s.basis % 2 ^ shiftB + 2 ^ shiftB * (Q % 2 ^ k) < 2 ^ shiftB * 2 ^ k := by
      have : 2 ^ shiftB * (Q % 2 ^ k + 1) ≤ 2 ^ shiftB * 2 ^ k := Nat.mul_le_mul_left _ (by (clear * -; omega))
      linarith
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [h2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm)),
        h1.2.2 q (fun hm => hq (List.mem_of_mem_take hm))]

/-- **Exact `uncomputeAddShiftedOop0T` Hoare / State-Run Spec**. -/
theorem uncomputeAddShiftedOop0T_spec (A B : List Wire) (shiftB : Nat) (Z : List Wire)
    (hnd : (A ++ B ++ Z).Nodup)
    (hsA : shiftB ≤ A.length) (hAZ : A.length ≤ Z.length) (hBZ : shiftB + B.length ≤ Z.length)
    (s : State) (m : List Bool)
    (hZ : regValue Z s.basis = (regValue A s.basis + 2 ^ shiftB * regValue B s.basis) % 2 ^ Z.length) :
    let out := run (uncomputeAddShiftedOop0T A B shiftB Z) m s
    out.phase = s.phase ∧
    AllZero Z out.basis ∧
    ∀ q, q ∉ Z → out.basis q = s.basis q := by
  dsimp only
  unfold uncomputeAddShiftedOop0T
  obtain ⟨m1, m2, hrun⟩ := run_append2 (uncomputeAddOop0T (A.drop shiftB) B (Z.drop shiftB))
    (copyReg (A.take shiftB) (Z.take shiftB)) m s
  rw [hrun]
  have hnd1 : (A.take shiftB ++ Z.take shiftB).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := count_take_le A shiftB w; have h2 := count_take_le Z shiftB w
      simp only [List.count_append]; (clear * - h1 h2; omega))
  have hnd2 : (A.drop shiftB ++ B ++ Z.drop shiftB).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := count_drop_le A shiftB w; have h2 := count_drop_le Z shiftB w
      simp only [List.count_append]; (clear * - h1 h2; omega))
  have hZdrop_eq : regValue (Z.drop shiftB) s.basis =
      (regValue (A.drop shiftB) s.basis + regValue B s.basis) % 2 ^ (Z.drop shiftB).length := by
    rw [regValue_drop_eq, regValue_drop_eq, hZ, List.length_drop]
    have hsp : 2 ^ Z.length = 2 ^ shiftB * 2 ^ (Z.length - shiftB) := by
      rw [← Nat.pow_add, show shiftB + (Z.length - shiftB) = Z.length by (clear * - hAZ hsA; omega)]
    rw [hsp, mod_mul_div_eq _ _ _ (Nat.two_pow_pos shiftB)]
    have hsum : (regValue A s.basis + 2 ^ shiftB * regValue B s.basis) / 2 ^ shiftB =
        regValue A s.basis / 2 ^ shiftB + regValue B s.basis :=
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos shiftB)
    rw [hsum]
  set s1 := run (uncomputeAddOop0T (A.drop shiftB) B (Z.drop shiftB)) m1 s
  have h1 := uncomputeAddOop0T_spec (A.drop shiftB) B (Z.drop shiftB) hnd2 (by simp; (clear * - hAZ; omega)) (by simp; (clear * - hBZ; omega)) s m1 hZdrop_eq
  have hdisj_dr : ∀ w, (w ∈ A.take shiftB ∨ w ∈ Z.take shiftB) → w ∉ Z.drop shiftB := by
    intro w hw hm
    have hcnt := List.nodup_iff_count.mp hnd w
    have ht := count_take_add_drop Z shiftB w
    have ha := count_take_le A shiftB w
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw <;> (have := List.count_pos_iff.mpr hw; omega)
  have hZtake_eq : regValue (Z.take shiftB) s1.basis = regValue (A.take shiftB) s1.basis := by
    rw [regValue_congr _ _ s.basis (fun w hw => h1.2.2 w (hdisj_dr w (Or.inr hw))),
        regValue_congr (A.take shiftB) _ s.basis (fun w hw => h1.2.2 w (hdisj_dr w (Or.inl hw))),
        regValue_take_eq, regValue_take_eq, hZ]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by (clear * - hAZ hsA; omega))), Nat.add_mul_mod_self_left]
  set s2 := run (copyReg (A.take shiftB) (Z.take shiftB)) m2 s1
  have h2 := copyReg_uncompute_spec (A.take shiftB) (Z.take shiftB) hnd1 (by simp [hsA]; (clear * - hAZ hsA; omega)) s1 m2 hZtake_eq
  refine ⟨h2.1.trans h1.1, ?_, fun q hq => ?_⟩
  · have hZsplit : Z = Z.take shiftB ++ Z.drop shiftB := (List.take_append_drop shiftB Z).symm
    rw [hZsplit]
    exact AllZero.append h2.2.1 (h1.2.1.congr (fun w hw => h2.2.2 w (fun hm => hdisj_dr w (Or.inr hm) hw)))
  · rw [h2.2.2 q (fun hm => hq (List.mem_of_mem_take hm)),
        h1.2.2 q (fun hm => hq (List.mem_of_mem_drop hm))]

/-! ## Section 2D: Borrow Chain, `absDiffOop`, and `oddAbsDiffHalf` -/

def subBorrowAt (a b : Nat) (b0 : Bool) (i : Nat) : Bool :=
  decide (a % 2 ^ i < b % 2 ^ i + b0.toNat)

theorem subBorrowAt_zero (a b : Nat) (b0 : Bool) : subBorrowAt a b b0 0 = b0 := by
  unfold subBorrowAt; cases b0 <;> simp [Nat.mod_one]

theorem subBorrowAt_succ (a b : Nat) (b0 : Bool) (i : Nat) :
    subBorrowAt a b b0 (i + 1) =
      maj3 (!decide ((a / 2 ^ i) % 2 = 1)) (decide ((b / 2 ^ i) % 2 = 1)) (subBorrowAt a b b0 i) := by
  unfold subBorrowAt
  have hp : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have ha_sp : a % 2 ^ (i + 1) = a % 2 ^ i + 2 ^ i * ((a / 2 ^ i) % 2) := by rw [hp, Nat.mod_mul]
  have hb_sp : b % 2 ^ (i + 1) = b % 2 ^ i + 2 ^ i * ((b / 2 ^ i) % 2) := by rw [hp, Nat.mod_mul]
  have ha_lt : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hb_lt : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have h1 : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  have h2 : (b / 2 ^ i) % 2 = 0 ∨ (b / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  have hc : b0.toNat ≤ 1 := by cases b0 <;> decide
  rw [ha_sp, hb_sp]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    by_cases hlt : a % 2 ^ i < b % 2 ^ i + b0.toNat <;>
    simp [h1, h2, hlt, maj3] <;> omega

theorem subBorrowAt_div2 (a b : Nat) (b0 : Bool) (i : Nat) :
    subBorrowAt (a / 2) (b / 2) (subBorrowAt a b b0 1) i = subBorrowAt a b b0 (i + 1) := by
  induction i with
  | zero => rw [subBorrowAt_zero]
  | succ k ih =>
    rw [subBorrowAt_succ _ _ _ k, subBorrowAt_succ _ _ _ (k + 1), ih]
    simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.pow_succ]

theorem bit_sub_eq_xor_borrow (a b m i : Nat) (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hi : i < m) :
    decide ((((a + 2 ^ m - b) % 2 ^ m) / 2 ^ i) % 2 = 1) =
      (decide ((a / 2 ^ i) % 2 = 1) ^^ decide ((b / 2 ^ i) % 2 = 1) ^^ subBorrowAt a b false i) := by
  have hsp : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
    rw [← Nat.pow_add, show i + (m - i) = m by (clear * - hi; omega)]
  have hmod : (((a + 2 ^ m - b) % 2 ^ m) / 2 ^ i) % 2 = ((a + 2 ^ m - b) / 2 ^ i) % 2 := by
    rw [hsp, mod_mul_div_eq _ _ _ (Nat.two_pow_pos i)]
    have hge : 1 ≤ m - i := by (clear * - hi; omega)
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hge)
  rw [hmod]
  set qa := a / 2 ^ i
  set qb := b / 2 ^ i
  set Q := 2 ^ (m - i)
  have ha_sp : a % 2 ^ i + 2 ^ i * qa = a := Nat.mod_add_div a (2 ^ i)
  have hb_sp : b % 2 ^ i + 2 ^ i * qb = b := Nat.mod_add_div b (2 ^ i)
  have ha_lt : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hb_lt : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have h2m : 2 ^ m = 2 ^ i * Q := hsp
  have hb_div_le : qb < Q := by
    rw [h2m] at hb; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by linarith)
  have hdiv : (a + 2 ^ m - b) / 2 ^ i = qa + Q - qb - (subBorrowAt a b false i).toNat := by
    have hq_le : qb + 1 ≤ qa + Q := Nat.le_trans (Nat.succ_le_of_lt hb_div_le) (Nat.le_add_left Q qa)
    unfold subBorrowAt
    simp only [Bool.toNat_false, Nat.add_zero]
    by_cases hlt : a % 2 ^ i < b % 2 ^ i
    · simp only [hlt, decide_true, Bool.toNat_true]
      have heq : a + 2 ^ m - b = (a % 2 ^ i + 2 ^ i - b % 2 ^ i) + 2 ^ i * (qa + Q - qb - 1) := by
        have hmul : 2 ^ i * (qa + Q - qb - 1) + 2 ^ i * qb + 2 ^ i = 2 ^ i * qa + 2 ^ i * Q := by
          have hsub : (qa + Q - qb - 1) + qb + 1 = qa + Q := by
            have h1 : (qa + Q - qb - 1) + 1 = qa + Q - qb := Nat.sub_add_cancel (Nat.le_sub_of_add_le (by (clear * - hq_le; omega)))
            have h2 : (qa + Q - qb) + qb = qa + Q := Nat.sub_add_cancel (Nat.le_of_succ_le hq_le)
            (clear * - hq_le; omega)
          calc 2 ^ i * (qa + Q - qb - 1) + 2 ^ i * qb + 2 ^ i
              = 2 ^ i * ((qa + Q - qb - 1) + qb + 1) := by ring
            _ = 2 ^ i * (qa + Q) := by rw [hsub]
            _ = 2 ^ i * qa + 2 ^ i * Q := by ring
        (clear * - ha_sp hb_sp hmul hsp; omega)
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (by (clear * - hlt; omega)), Nat.zero_add]
    · simp only [hlt, decide_false, Bool.toNat_false, Nat.sub_zero]
      have heq : a + 2 ^ m - b = (a % 2 ^ i - b % 2 ^ i) + 2 ^ i * (qa + Q - qb) := by
        have hmul : 2 ^ i * (qa + Q - qb) + 2 ^ i * qb = 2 ^ i * qa + 2 ^ i * Q := by
          have hsub : (qa + Q - qb) + qb = qa + Q := Nat.sub_add_cancel (Nat.le_of_succ_le hq_le)
          calc 2 ^ i * (qa + Q - qb) + 2 ^ i * qb
              = 2 ^ i * ((qa + Q - qb) + qb) := by ring
            _ = 2 ^ i * (qa + Q) := by rw [hsub]
            _ = 2 ^ i * qa + 2 ^ i * Q := by ring
        (clear * - ha_sp hb_sp hlt hmul hsp; omega)
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (by (clear * -; omega)), Nat.zero_add]
  rw [hdiv]
  have heven : Q % 2 = 0 := by
    dsimp only [Q]
    rw [show m - i = (m - i - 1) + 1 by (clear * - hi; omega), Nat.pow_succ]; (clear * -; omega)
  have h1 : qa % 2 = 0 ∨ qa % 2 = 1 := by (clear * -; omega)
  have h2 : qb % 2 = 0 ∨ qb % 2 = 1 := by (clear * -; omega)
  have hpar : ∀ x y z : Nat, y < z → z % 2 = 0 → ∀ c : Bool,
      decide (((x + z - y - c.toNat) % 2) = 1) = (decide (x % 2 = 1) ^^ decide (y % 2 = 1) ^^ c) := by
    intro x y z hyz hz c
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by (clear * -; omega)
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by (clear * -; omega)
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> cases c <;> simp [hx, hy] <;> omega
  exact hpar qa qb Q hb_div_le heven (subBorrowAt a b false i)

private def borrowStepFwd (aOpt bOpt bin : Option Wire) (bOut : Wire) : Program :=
  match aOpt, bOpt, bin with
  | some a, some b, none    => [.X a, .CCX a b bOut, .X a]
  | some a, some b, some bi => [.X a, .CX bi a, .CX bi b, .CCX a b bOut, .CX bi bOut, .CX bi a, .CX bi b, .X a]
  | some a, none,   some bi => [.X a, .CCX a bi bOut, .X a]
  | some a, none,   none    => [.X a, .X a]
  | none,   some b, none    => [.CX b bOut]
  | none,   some b, some bi => [.CX b bOut, .CX bi bOut, .CCX b bi bOut]
  | none,   none,   _       => []

private theorem borrowStepFwd_eq_parts (aOpt bOpt bin : Option Wire) (bOut : Wire) :
    (match aOpt with | some a => [.X a] | none => []) ++
    (match aOpt, bOpt, bin with
     | some a, some b, none    => [.CCX a b bOut]
     | some a, some b, some bi => [.CX bi a, .CX bi b, .CCX a b bOut, .CX bi bOut, .CX bi a, .CX bi b]
     | some a, none,   some bi => [.CCX a bi bOut]
     | none,   some b, none    => [.CX b bOut]
     | none,   some b, some bi => [.CX b bOut, .CX bi bOut, .CCX b bi bOut]
     | _,      _,      _       => []) ++
    (match aOpt with | some a => [.X a] | none => []) = borrowStepFwd aOpt bOpt bin bOut := by
  cases aOpt <;> cases bOpt <;> cases bin <;> rfl

private theorem borrowStepFwd_run (aOpt bOpt bin : Option Wire) (bOut : Wire)
    (hnotboth : aOpt.isSome ∨ bOpt.isSome)
    (ha : ∀ a, aOpt = some a → a ≠ bOut) (hb : ∀ b, bOpt = some b → b ≠ bOut)
    (hbi : ∀ c, bin = some c → c ≠ bOut)
    (hab : ∀ a b, aOpt = some a → bOpt = some b → a ≠ b)
    (hac : ∀ a c, aOpt = some a → bin = some c → a ≠ c)
    (hbc : ∀ b c, bOpt = some b → bin = some c → b ≠ c)
    (s : State) (m : List Bool) (ho0 : s.basis bOut = false) :
    run (borrowStepFwd aOpt bOpt bin bOut) m s =
      ⟨s.phase, writeBit s.basis bOut (maj3 (!optBit aOpt s.basis) (optBit bOpt s.basis) (optBit bin s.basis))⟩ := by
  cases aOpt with
  | none =>
    cases bOpt with
    | none => simp at hnotboth
    | some b =>
      have h2 := hb b rfl
      cases bin with
      | none =>
        simp only [borrowStepFwd, List.nil_append, List.append_nil, run, optBit_none, optBit_some, ho0, maj3,
          Bool.not_false, Bool.false_xor]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = bOut
          · subst hw; simp only [writeBit_self]; cases s.basis b <;> rfl
          · simp [writeBit_of_ne _ _ hw]
      | some bi =>
        have h3 := hbi bi rfl; have h6 := hbc b bi rfl rfl
        simp only [borrowStepFwd, List.nil_append, List.append_nil, run, optBit_none, optBit_some, ho0, maj3,
          Bool.not_false, writeBit_self, writeBit_of_ne _ _ h2, writeBit_of_ne _ _ h3]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = bOut
          · subst hw; simp only [writeBit_self]; cases s.basis b <;> cases s.basis bi <;> rfl
          · simp [writeBit_of_ne _ _ hw]
  | some a =>
    have h1 := ha a rfl
    cases bOpt with
    | none =>
      cases bin with
      | none =>
        simp only [borrowStepFwd, List.append_nil, List.cons_append, List.nil_append, run, optBit_none, optBit_some,
          ho0, maj3, writeBit_self]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = bOut
          · subst hw; simp [writeBit_self, writeBit_of_ne _ _ h1.symm, ho0]
          · by_cases hwa : w = a
            · subst hwa; simp [writeBit_self, writeBit_of_ne _ _ hw]
            · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa]
      | some bi =>
        have h3 := hbi bi rfl; have h5 := hac a bi rfl rfl
        simp only [borrowStepFwd, List.cons_append, List.nil_append, run, optBit_none, optBit_some, ho0, maj3,
          writeBit_self, writeBit_of_ne _ _ h1, writeBit_of_ne _ _ h1.symm,
          writeBit_of_ne _ _ h3, writeBit_of_ne _ _ h5.symm]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = bOut
          · subst hw; simp only [writeBit_self, writeBit_of_ne _ _ h1.symm]
            cases s.basis a <;> cases s.basis bi <;> rfl
          · by_cases hwa : w = a
            · subst hwa; simp [writeBit_self, writeBit_of_ne _ _ hw]
            · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa]
    | some b =>
      have h2 := hb b rfl; have h4 := hab a b rfl rfl
      cases bin with
      | none =>
        simp only [borrowStepFwd, List.cons_append, List.nil_append, run, optBit_none, optBit_some, ho0, maj3,
          writeBit_self, writeBit_of_ne _ _ h1, writeBit_of_ne _ _ h1.symm,
          writeBit_of_ne _ _ h2, writeBit_of_ne _ _ h4.symm]
        apply State.extensionality; · rfl
        · funext w; by_cases hw : w = bOut
          · subst hw; simp only [writeBit_self, writeBit_of_ne _ _ h1.symm]
            cases s.basis a <;> cases s.basis b <;> rfl
          · by_cases hwa : w = a
            · subst hwa; simp [writeBit_self, writeBit_of_ne _ _ hw]
            · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa]
      | some bi =>
        have h3 := hbi bi rfl; have h5 := hac a bi rfl rfl; have h6 := hbc b bi rfl rfl
        simp only [borrowStepFwd, List.cons_append, List.nil_append, run, optBit_some, ho0, maj3,
          writeBit_self,
          writeBit_of_ne _ _ h1, writeBit_of_ne _ _ h1.symm,
          writeBit_of_ne _ _ h2, writeBit_of_ne _ _ h2.symm,
          writeBit_of_ne _ _ h3, writeBit_of_ne _ _ h3.symm,
          writeBit_of_ne _ _ h4, writeBit_of_ne _ _ h4.symm,
          writeBit_of_ne _ _ h5, writeBit_of_ne _ _ h5.symm,
          writeBit_of_ne _ _ h6, writeBit_of_ne _ _ h6.symm]
        apply State.extensionality; · rfl
        · funext w
          by_cases hw : w = bOut
          · subst hw
            simp only [writeBit_self, writeBit_of_ne _ _ h1.symm, writeBit_of_ne _ _ h2.symm,
              writeBit_of_ne _ _ h3.symm]
            cases s.basis a <;> cases s.basis b <;> cases s.basis bi <;> rfl
          · by_cases hwa : w = a
            · subst hwa
              simp only [writeBit_self, writeBit_of_ne _ _ hw, writeBit_of_ne _ _ h4]
              cases s.basis w <;> cases s.basis bi <;> rfl
            · by_cases hwb : w = b
              · subst hwb
                simp only [writeBit_self, writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa]
                cases s.basis w <;> cases s.basis bi <;> rfl
              · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwb]

private def borrowStepRev (aOpt bOpt bin : Option Wire) (bOut : Wire) : Program :=
  [.measureX bOut []
    (match aOpt, bOpt, bin with
     | some a, some b, none    => [.Z b, .CZ a b]
     | some a, some b, some bi => [.Z b, .CZ a b, .Z bi, .CZ a bi, .CZ b bi]
     | some a, none,   some bi => [.Z bi, .CZ a bi]
     | none,   some b, none    => [.Z b]
     | none,   some b, some bi => [.Z b, .Z bi, .CZ b bi]
     | _,      _,      _       => [])]

private theorem borrowStepRev_run (aOpt bOpt bin : Option Wire) (bOut : Wire)
    (hnotboth : aOpt.isSome ∨ bOpt.isSome)
    (ha : ∀ a, aOpt = some a → a ≠ bOut) (hb : ∀ b, bOpt = some b → b ≠ bOut)
    (hbi : ∀ c, bin = some c → c ≠ bOut)
    (s : State) (m : List Bool)
    (ho : s.basis bOut = maj3 (!optBit aOpt s.basis) (optBit bOpt s.basis) (optBit bin s.basis)) :
    run (borrowStepRev aOpt bOpt bin bOut) m s = ⟨s.phase, writeBit s.basis bOut false⟩ := by
  cases aOpt with
  | none =>
    cases bOpt with
    | none => simp at hnotboth
    | some b =>
      cases bin with
      | none =>
        have h1 : s.basis bOut = s.basis b := by
          rw [ho]; simp only [optBit_none, optBit_some, maj3, Bool.not_false]
          cases s.basis b <;> rfl
        exact measureX_Z_peel b bOut (hb b rfl) s m h1
      | some bi =>
        have h1 : s.basis bOut = (s.basis b || s.basis bi) := by
          rw [ho]; simp only [optBit_none, optBit_some, maj3, Bool.not_false]
          cases s.basis b <;> cases s.basis bi <;> rfl
        exact measureX_or_peel b bi bOut (hb b rfl) (hbi bi rfl) s m h1
  | some a =>
    cases bOpt with
    | none =>
      cases bin with
      | none =>
        have h1 : s.basis bOut = false := by
          rw [ho]; simp [optBit_none, optBit_some, maj3]
        exact measureX_zero_peel bOut s m h1
      | some bi =>
        have h1 : s.basis bOut = (!s.basis a && s.basis bi) := by
          rw [ho]; simp only [optBit_none, optBit_some, maj3]
          cases s.basis a <;> cases s.basis bi <;> rfl
        exact measureX_notAnd_peel a bi bOut (ha a rfl) (hbi bi rfl) s m h1
    | some b =>
      cases bin with
      | none =>
        have h1 : s.basis bOut = (!s.basis a && s.basis b) := by
          rw [ho]; simp only [optBit_none, optBit_some, maj3]
          cases s.basis a <;> cases s.basis b <;> rfl
        exact measureX_notAnd_peel a b bOut (ha a rfl) (hb b rfl) s m h1
      | some bi =>
        exact measureX_borrow_peel a b bi bOut (ha a rfl) (hb b rfl) (hbi bi rfl) s m ho

private theorem borrowChainFwd_spec (A B D : List Wire) (sgn : Wire) (bin : Option Wire)
    (hnd : (A ++ B ++ D.tail ++ [sgn] ++ optL bin).Nodup)
    (hD : 1 ≤ D.length) (hDle : D.length ≤ max A.length B.length)
    (s : State) (m : List Bool) (hD0 : AllZero D.tail s.basis) (hsgn0 : s.basis sgn = false) :
    let out := run (borrowChainFwd A B D sgn bin) m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    let b0 := optBit bin s.basis
    out.phase = s.phase ∧
    (∀ i (hi : 1 ≤ i) (hlt : i < D.length), out.basis D[i] = subBorrowAt a b b0 i) ∧
    out.basis sgn = subBorrowAt a b b0 D.length ∧
    ∀ q, q ∉ D.tail ++ [sgn] → out.basis q = s.basis q := by
  induction D generalizing A B bin s m with
  | nil => simp at hD
  | cons d ds ih =>
    have hnotboth : A.head?.isSome ∨ B.head?.isSome := by
      cases A with
      | nil =>
        cases B with
        | nil => simp at hDle
        | cons _ _ => exact Or.inr rfl
      | cons _ _ => exact Or.inl rfl
    have hA0 : optBit A.head? s.basis = decide ((regValue A s.basis / 2 ^ 0) % 2 = 1) := by
      cases A with
      | nil => simp [regValue_nil_eq]
      | cons a as =>
        simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
        cases s.basis a <;> simp
    have hB0 : optBit B.head? s.basis = decide ((regValue B s.basis / 2 ^ 0) % 2 = 1) := by
      cases B with
      | nil => simp [regValue_nil_eq]
      | cons b bs =>
        simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
        cases s.basis b <;> simp
    cases ds with
    | nil =>
      dsimp only
      have hunf : borrowChainFwd A B [d] sgn bin = borrowStepFwd A.head? B.head? bin sgn := by
        unfold borrowChainFwd
        simp only [borrowChainFwd, List.append_nil, ← List.append_assoc]
        exact borrowStepFwd_eq_parts A.head? B.head? bin sgn
      rw [hunf]
      have hStep := borrowStepFwd_run A.head? B.head? bin sgn hnotboth
        (fun a ha => ne_of_nodup_count hnd (fun w => by
          have hm : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun b hb => ne_of_nodup_count hnd (fun w => by
          have hm : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun c hc => ne_of_nodup_count hnd (fun w => by
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
        (fun a b ha hb => ne_of_nodup_count hnd (fun w => by
          have h1 : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          have h2 : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega)))
        (fun a c ha hc => ne_of_nodup_count hnd (fun w => by
          have h1 : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega)))
        (fun b c hb hc => ne_of_nodup_count hnd (fun w => by
          have h2 : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h2; omega)))
        s m hsgn0
      rw [hStep]
      refine ⟨rfl, fun i hi hlt => by simp at hlt; (clear * - hi hlt; omega), ?_, fun q hq => ?_⟩
      · simp only [writeBit_self, List.length_singleton, subBorrowAt_succ, subBorrowAt_zero, hA0, hB0]
      · simp only [List.tail_cons, List.nil_append, List.mem_singleton] at hq
        exact writeBit_of_ne _ _ hq
    | cons d' ds' =>
      dsimp only
      have hunf : borrowChainFwd A B (d :: d' :: ds') sgn bin =
          borrowStepFwd A.head? B.head? bin d' ++ borrowChainFwd A.tail B.tail (d' :: ds') sgn (some d') := by
        conv_lhs => unfold borrowChainFwd
        rw [← borrowStepFwd_eq_parts A.head? B.head? bin d']
        all_goals rfl  -- no-op in single-module build; closes cross-module matcher copies
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 (borrowStepFwd A.head? B.head? bin d')
        (borrowChainFwd A.tail B.tail (d' :: ds') sgn (some d')) m s
      rw [hrun]
      have hd'0 : s.basis d' = false := hD0 d' (by simp)
      have hStep := borrowStepFwd_run A.head? B.head? bin d' hnotboth
        (fun a ha => ne_of_nodup_count hnd (fun w => by
          have hm : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun b hb => ne_of_nodup_count hnd (fun w => by
          have hm : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun c hc => ne_of_nodup_count hnd (fun w => by
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
        (fun a b ha hb => ne_of_nodup_count hnd (fun w => by
          have h1 : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          have h2 : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega)))
        (fun a c ha hc => ne_of_nodup_count hnd (fun w => by
          have h1 : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega)))
        (fun b c hb hc => ne_of_nodup_count hnd (fun w => by
          have h2 : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h2; omega)))
        s m1 hd'0
      set s1 := run (borrowStepFwd A.head? B.head? bin d') m1 s
      have hs1_b1 : s1.basis d' = subBorrowAt (regValue A s.basis) (regValue B s.basis) (optBit bin s.basis) 1 := by
        rw [hStep]; dsimp only; rw [writeBit_self, subBorrowAt_succ, subBorrowAt_zero, hA0, hB0]
      have hndNext : (A.tail ++ B.tail ++ (d' :: ds').tail ++ [sgn] ++ optL (some d')).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_tail_le A w; have h2 := count_tail_le B w
          simp only [List.tail_cons, List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hd'_not_rest : d' ∉ ds' ++ [sgn] := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hds'0 : AllZero ds' s1.basis := fun w hw => by
        have hne : w ≠ d' := fun h => hd'_not_rest (h ▸ List.mem_append_left _ hw)
        rw [hStep]; dsimp only; rw [writeBit_of_ne _ _ hne]; exact hD0 w (List.mem_cons_of_mem _ hw)
      have hsgn1 : s1.basis sgn = false := by
        have hne : sgn ≠ d' := fun h => hd'_not_rest (h ▸ by simp)
        rw [hStep]; dsimp only; rw [writeBit_of_ne _ _ hne, hsgn0]
      have hDleNext : (d' :: ds').length ≤ max A.tail.length B.tail.length := by
        simp only [List.length_cons, List.length_tail] at hDle ⊢; (clear * - hDle; omega)
      have hrec := ih A.tail B.tail (some d') hndNext (by simp) hDleNext s1 m2 hds'0 hsgn1
      have hAt_eq : regValue A.tail s1.basis = regValue A s.basis / 2 := by
        rw [← regValue_tail_eq]
        exact regValue_congr A.tail _ s.basis (fun w hw => by
          have hne : w ≠ d' := fun h => by
            subst h; have hcnt := List.nodup_iff_count.mp hnd w
            have h1 := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hw) (count_tail_le A w)
            simp only [List.tail_cons, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          rw [hStep]; exact writeBit_of_ne _ _ hne)
      have hBt_eq : regValue B.tail s1.basis = regValue B s.basis / 2 := by
        rw [← regValue_tail_eq]
        exact regValue_congr B.tail _ s.basis (fun w hw => by
          have hne : w ≠ d' := fun h => by
            subst h; have hcnt := List.nodup_iff_count.mp hnd w
            have h1 := Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hw) (count_tail_le B w)
            simp only [List.tail_cons, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          rw [hStep]; exact writeBit_of_ne _ _ hne)
      refine ⟨hrec.1.trans (by rw [hStep]), ?_, ?_, fun q hq => ?_⟩
      · intro i hi hlt
        cases i with
        | zero => (clear * - hi; omega)
        | succ i' =>
          cases i' with
          | zero =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hrec.2.2.2 d' hd'_not_rest, hs1_b1]
          | succ k =>
            simp only [List.getElem_cons_succ]
            have h1 := hrec.2.1 (k + 1) (by (clear * -; omega)) (by simp only [List.length_cons] at hlt ⊢; (clear * - hlt; omega))
            simp only [List.getElem_cons_succ, optBit_some, hAt_eq, hBt_eq, hs1_b1] at h1
            rw [h1, subBorrowAt_div2]
      · rw [hrec.2.2.1, hAt_eq, hBt_eq, optBit_some, hs1_b1, subBorrowAt_div2]
        simp
      · simp only [List.tail_cons, List.cons_append, List.mem_cons, not_or] at hq
        rw [hrec.2.2.2 q hq.2, hStep]; exact writeBit_of_ne _ _ hq.1

private theorem borrowChainRev0T_spec (A B D : List Wire) (sgn : Wire) (bin : Option Wire)
    (hnd : (A ++ B ++ D.tail ++ [sgn] ++ optL bin).Nodup)
    (hD : 1 ≤ D.length) (hDle : D.length ≤ max A.length B.length)
    (s : State) (m : List Bool)
    (hDb : ∀ i (hi : 1 ≤ i) (hlt : i < D.length),
      s.basis D[i] = subBorrowAt (regValue A s.basis) (regValue B s.basis) (optBit bin s.basis) i)
    (hsgn : s.basis sgn = subBorrowAt (regValue A s.basis) (regValue B s.basis) (optBit bin s.basis) D.length) :
    let out := run (borrowChainRev0T A B D sgn bin) m s
    out.phase = s.phase ∧
    AllZero D.tail out.basis ∧
    out.basis sgn = false ∧
    ∀ q, q ∉ D.tail ++ [sgn] → out.basis q = s.basis q := by
  induction D generalizing A B bin s m with
  | nil => simp at hD
  | cons d ds ih =>
    have hnotboth : A.head?.isSome ∨ B.head?.isSome := by
      cases A with
      | nil =>
        cases B with
        | nil => simp at hDle
        | cons _ _ => exact Or.inr rfl
      | cons _ _ => exact Or.inl rfl
    cases ds with
    | nil =>
      dsimp only
      have hunf : borrowChainRev0T A B [d] sgn bin = borrowStepRev A.head? B.head? bin sgn := by
        unfold borrowChainRev0T borrowStepRev
        simp only [borrowChainRev0T, List.nil_append]
        all_goals rfl  -- no-op in single-module build; closes cross-module matcher copies
      rw [hunf]
      have ho : s.basis sgn = maj3 (!optBit A.head? s.basis) (optBit B.head? s.basis) (optBit bin s.basis) := by
        rw [hsgn]; simp only [List.length_singleton, subBorrowAt_succ, subBorrowAt_zero]
        have hA0 : optBit A.head? s.basis = decide ((regValue A s.basis / 2 ^ 0) % 2 = 1) := by
          cases A with
          | nil => simp [regValue_nil_eq]
          | cons a as =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            cases s.basis a <;> simp
        have hB0 : optBit B.head? s.basis = decide ((regValue B s.basis / 2 ^ 0) % 2 = 1) := by
          cases B with
          | nil => simp [regValue_nil_eq]
          | cons b bs =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            cases s.basis b <;> simp
        rw [hA0, hB0]
      have hStep := borrowStepRev_run A.head? B.head? bin sgn hnotboth
        (fun a ha => ne_of_nodup_count hnd (fun w => by
          have hm : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun b hb => ne_of_nodup_count hnd (fun w => by
          have hm : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun c hc => ne_of_nodup_count hnd (fun w => by
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
        s m ho
      rw [hStep]
      exact ⟨rfl, AllZero.nil _, writeBit_self _ _ _, fun q hq => by
        simp only [List.tail_cons, List.nil_append, List.mem_singleton] at hq
        exact writeBit_of_ne _ _ hq⟩
    | cons d' ds' =>
      dsimp only
      have hunf : borrowChainRev0T A B (d :: d' :: ds') sgn bin =
          borrowChainRev0T A.tail B.tail (d' :: ds') sgn (some d') ++ borrowStepRev A.head? B.head? bin d' := rfl
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 (borrowChainRev0T A.tail B.tail (d' :: ds') sgn (some d'))
        (borrowStepRev A.head? B.head? bin d') m s
      rw [hrun]
      have hndNext : (A.tail ++ B.tail ++ (d' :: ds').tail ++ [sgn] ++ optL (some d')).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_tail_le A w; have h2 := count_tail_le B w
          simp only [List.tail_cons, List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hd'_eq : s.basis d' = subBorrowAt (regValue A s.basis) (regValue B s.basis) (optBit bin s.basis) 1 := by
        simpa using hDb 1 (le_refl 1) (by simp)
      have hDleNext : (d' :: ds').length ≤ max A.tail.length B.tail.length := by
        simp only [List.length_cons, List.length_tail] at hDle ⊢; (clear * - hDle; omega)
      have hDbNext : ∀ i (hi : 1 ≤ i) (hlt : i < (d' :: ds').length),
          s.basis (d' :: ds')[i] =
            subBorrowAt (regValue A.tail s.basis) (regValue B.tail s.basis) (optBit (some d') s.basis) i := by
        intro i hi hlt
        have h1 := hDb (i + 1) (by (clear * -; omega)) (by simp only [List.length_cons] at hlt ⊢; (clear * - hlt; omega))
        simp only [List.getElem_cons_succ] at h1
        rw [h1, regValue_tail_eq, regValue_tail_eq, optBit_some, hd'_eq, subBorrowAt_div2]
      have hsgnNext : s.basis sgn =
          subBorrowAt (regValue A.tail s.basis) (regValue B.tail s.basis) (optBit (some d') s.basis) (d' :: ds').length := by
        rw [hsgn, regValue_tail_eq, regValue_tail_eq, optBit_some, hd'_eq, subBorrowAt_div2]; simp
      set s1 := run (borrowChainRev0T A.tail B.tail (d' :: ds') sgn (some d')) m1 s
      have hrec := ih A.tail B.tail (some d') hndNext (by simp) hDleNext s m1 hDbNext hsgnNext
      have hnotRest : ∀ w, (w ∈ A ∨ w ∈ B ∨ w ∈ optL bin ∨ w = d') → w ∉ ds' ++ [sgn] := by
        intro w hw hm
        have hcnt := List.nodup_iff_count.mp hnd w
        have h2 := List.count_pos_iff.mpr hm
        simp only [List.tail_cons, List.count_append, count_cons_eq] at hcnt h2
        rcases hw with hw | hw | hw | rfl
        · have hz18 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz18; omega)
        · have hz19 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz19; omega)
        · have hz20 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz20; omega)
        · simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega)
      have hs1_d' : s1.basis d' = maj3 (!optBit A.head? s1.basis) (optBit B.head? s1.basis) (optBit bin s1.basis) := by
        rw [hrec.2.2.2 d' (hnotRest d' (Or.inr (Or.inr (Or.inr rfl)))), hd'_eq, subBorrowAt_succ, subBorrowAt_zero]
        have hA0 : optBit A.head? s1.basis = decide ((regValue A s.basis / 2 ^ 0) % 2 = 1) := by
          cases A with
          | nil => simp [regValue_nil_eq]
          | cons a as =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            rw [hrec.2.2.2 a (hnotRest a (Or.inl (by simp)))]
            cases s.basis a <;> simp
        have hB0 : optBit B.head? s1.basis = decide ((regValue B s.basis / 2 ^ 0) % 2 = 1) := by
          cases B with
          | nil => simp [regValue_nil_eq]
          | cons b bs =>
            simp only [List.head?_cons, optBit_some, Nat.pow_zero, Nat.div_one, regValue_cons_eq]
            rw [hrec.2.2.2 b (hnotRest b (Or.inr (Or.inl (by simp))))]
            cases s.basis b <;> simp
        have hBi : optBit bin s1.basis = optBit bin s.basis :=
          optBit_congr bin _ _ (fun w hw => hrec.2.2.2 w (hnotRest w (Or.inr (Or.inr (Or.inl hw)))))
        rw [hA0, hB0, hBi]
      have hStep := borrowStepRev_run A.head? B.head? bin d' hnotboth
        (fun a ha => ne_of_nodup_count hnd (fun w => by
          have hm : [a].count w ≤ A.count w := by
            cases A with | nil => simp at ha | cons x xs => simp at ha; subst ha; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun b hb => ne_of_nodup_count hnd (fun w => by
          have hm : [b].count w ≤ B.count w := by
            cases B with | nil => simp at hb | cons x xs => simp at hb; subst hb; simp [count_cons_eq]
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil] at hm ⊢; (clear * - hm; omega)))
        (fun c hc => ne_of_nodup_count hnd (fun w => by
          simp only [hc, optL_some, List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
        s1 m2 hs1_d'
      rw [hStep]
      have hsgn_ne : sgn ≠ d' := fun h => hnotRest d' (Or.inr (Or.inr (Or.inr rfl))) (h ▸ by simp)
      refine ⟨hrec.1, ?_, by dsimp only; rw [writeBit_of_ne _ _ hsgn_ne, hrec.2.2.1], fun q hq => ?_⟩
      · simp only [List.tail_cons]
        apply AllZero.cons (writeBit_self _ _ _)
        intro w hw
        have hne : w ≠ d' := fun h => hnotRest d' (Or.inr (Or.inr (Or.inr rfl))) (h ▸ List.mem_append_left _ hw)
        rw [writeBit_of_ne _ _ hne]; exact hrec.2.1 w hw
      · simp only [List.tail_cons, List.cons_append, List.mem_cons, not_or] at hq
        dsimp only; rw [writeBit_of_ne _ _ hq.1, hrec.2.2.2 q hq.2]

def negCarryAt (d : Nat) (k0 : Bool) (i : Nat) : Bool :=
  k0 && decide (d % 2 ^ i = 0)

theorem negCarryAt_zero (d : Nat) (k0 : Bool) : negCarryAt d k0 0 = k0 := by
  simp [negCarryAt, Nat.mod_one]

theorem negCarryAt_succ (d : Nat) (k0 : Bool) (i : Nat) :
    negCarryAt d k0 (i + 1) = (negCarryAt d k0 i && !decide ((d / 2 ^ i) % 2 = 1)) := by
  unfold negCarryAt
  have hp : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  have hsp : d % 2 ^ (i + 1) = d % 2 ^ i + 2 ^ i * ((d / 2 ^ i) % 2) := by rw [hp, Nat.mod_mul]
  have h2 : (d / 2 ^ i) % 2 = 0 ∨ (d / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [hsp]
  cases k0 <;> rcases h2 with h2 | h2 <;> by_cases hz : d % 2 ^ i = 0 <;>
    simp [h2, hz, Nat.ne_of_gt hpos]

theorem negCarryAt_div2 (d : Nat) (k0 : Bool) (i : Nat) :
    negCarryAt (d / 2) (negCarryAt d k0 1) i = negCarryAt d k0 (i + 1) := by
  induction i with
  | zero => rw [negCarryAt_zero]
  | succ k ih =>
    rw [negCarryAt_succ _ _ k, negCarryAt_succ _ _ (k + 1), ih]
    simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.pow_succ]

theorem bit_neg_eq (d m i : Nat) (hd0 : 0 < d) (hdm : d < 2 ^ m) (hi : i < m) :
    decide (((2 ^ m - d) / 2 ^ i) % 2 = 1) =
      (if i = 0 then decide ((d / 2 ^ 0) % 2 = 1)
       else decide ((d / 2 ^ i) % 2 = 1) ^^ true ^^ negCarryAt d true i) := by
  have hd_sp := Nat.mod_add_div d (2 ^ i)
  have hd_lt : d % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hsp : m = i + (m - i) := by (clear * - hi; omega)
  have h2m : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add, ← hsp]
  have hd_div_lt : d / 2 ^ i < 2 ^ (m - i) := by
    rw [h2m] at hdm; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by linarith)
  have heven : 2 ^ (m - i) % 2 = 0 := by
    rw [show m - i = (m - i - 1) + 1 by (clear * - hi; omega), Nat.pow_succ]; (clear * -; omega)
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte, Nat.pow_zero, Nat.div_one, Nat.sub_zero] at heven ⊢
    have h1 : d % 2 = 0 ∨ d % 2 = 1 := by (clear * -; omega)
    rcases h1 with h1 | h1 <;> simp [h1] <;> omega
  · simp only [hi0, ↓reduceIte, negCarryAt, Bool.true_and]
    by_cases hz : d % 2 ^ i = 0
    · simp only [hz, decide_true] at hd_sp ⊢
      have heq : 2 ^ m - d = 2 ^ i * (2 ^ (m - i) - d / 2 ^ i) := by
        rw [Nat.mul_sub_left_distrib, ← h2m]; (clear * - hd_sp; omega)
      rw [heq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      have h1 : (d / 2 ^ i) % 2 = 0 ∨ (d / 2 ^ i) % 2 = 1 := by (clear * -; omega)
      rcases h1 with h1 | h1 <;> simp [h1] <;> omega
    · simp only [hz, decide_false]
      have heq : 2 ^ m - d = (2 ^ i - d % 2 ^ i) + 2 ^ i * (2 ^ (m - i) - d / 2 ^ i - 1) := by
        have hmul : 2 ^ i * (2 ^ (m - i) - d / 2 ^ i - 1) + 2 ^ i * (d / 2 ^ i) + 2 ^ i = 2 ^ i * 2 ^ (m - i) := by
          have : (2 ^ (m - i) - d / 2 ^ i - 1) + d / 2 ^ i + 1 = 2 ^ (m - i) := by (clear * - hd_div_lt; omega)
          calc 2 ^ i * (2 ^ (m - i) - d / 2 ^ i - 1) + 2 ^ i * (d / 2 ^ i) + 2 ^ i
              = 2 ^ i * ((2 ^ (m - i) - d / 2 ^ i - 1) + d / 2 ^ i + 1) := by ring
            _ = 2 ^ i * 2 ^ (m - i) := by rw [this]
        (clear * - h2m hd_sp hmul; omega)
      rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (by (clear * - hz; omega)), Nat.zero_add]
      have h1 : (d / 2 ^ i) % 2 = 0 ∨ (d / 2 ^ i) % 2 = 1 := by (clear * -; omega)
      rcases h1 with h1 | h1 <;> simp [h1] <;> omega

private theorem absDiffNegCarryFwd_spec (D Z : List Wire) (kin : Wire)
    (hnd : (D ++ Z.tail ++ [kin]).Nodup) (hlen : Z.length ≤ D.length)
    (s : State) (m : List Bool) (hZ0 : AllZero Z.tail s.basis) :
    let out := run (absDiffNegCarryFwd D Z kin) m s
    out.phase = s.phase ∧
    (∀ i (hi : 1 ≤ i) (hlt : i < Z.length), out.basis Z[i] = negCarryAt (regValue D s.basis) (s.basis kin) i) ∧
    ∀ q, q ∉ Z.tail → out.basis q = s.basis q := by
  induction Z generalizing D kin s m with
  | nil => cases D <;> exact ⟨rfl, fun _ _ hlt => by simp at hlt, fun _ _ => rfl⟩
  | cons z zs ih =>
    cases D with
    | nil => simp at hlen
    | cons d ds =>
      cases zs with
      | nil => exact ⟨rfl, fun i hi hlt => by simp at hlt; (clear * - hi hlt; omega), fun _ _ => rfl⟩
      | cons z' zs' =>
        dsimp only
        unfold absDiffNegCarryFwd
        obtain ⟨m1, m2, hrun⟩ := run_append2 [.X d, .CCX kin d z', .X d] (absDiffNegCarryFwd ds (z' :: zs') z') m s
        rw [hrun]
        have hdk : d ≠ kin := ne_of_nodup_count hnd (fun w => by
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hdz' : d ≠ z' := ne_of_nodup_count hnd (fun w => by
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hkz' : kin ≠ z' := ne_of_nodup_count hnd (fun w => by
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hz'0 : s.basis z' = false := hZ0 z' (by simp)
        set s1 := run [.X d, .CCX kin d z', .X d] m1 s
        have hs1 : s1 = ⟨s.phase, writeBit s.basis z' (s.basis kin && !s.basis d)⟩ := by
          simp only [s1, run, writeBit_self, writeBit_of_ne _ _ hdk.symm, writeBit_of_ne _ _ hdz',
            writeBit_of_ne _ _ hdz'.symm, hz'0, Bool.false_xor]
          apply State.extensionality; · rfl
          · funext w; by_cases hw : w = z'
            · subst hw; simp [writeBit_self, writeBit_of_ne _ _ hdz'.symm]
            · by_cases hwd : w = d
              · subst hwd; simp [writeBit_self, writeBit_of_ne _ _ hw]
              · simp [writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hwd]
        have hs1_z' : s1.basis z' = negCarryAt (regValue (d :: ds) s.basis) (s.basis kin) 1 := by
          rw [hs1]; dsimp only; rw [writeBit_self, negCarryAt_succ, negCarryAt_zero]
          simp only [Nat.pow_zero, Nat.div_one, regValue_cons_eq]
          cases s.basis kin <;> cases s.basis d <;> simp
        have hndNext : (ds ++ (z' :: zs').tail ++ [z']).Nodup :=
          nodup_of_count_le hnd (fun w => by
            simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hz'_not_zs' : z' ∉ zs' := not_mem_of_nodup_count hnd (fun w => by
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hzs'0 : AllZero zs' s1.basis := fun w hw => by
          have hne : w ≠ z' := fun h => hz'_not_zs' (h ▸ hw)
          rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hne]; exact hZ0 w (List.mem_cons_of_mem _ hw)
        have hrec := ih ds z' hndNext (by simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)) s1 m2 hzs'0
        have hds_eq : regValue ds s1.basis = regValue (d :: ds) s.basis / 2 := by
          rw [← regValue_tail_eq (d :: ds) s.basis, List.tail_cons]
          exact regValue_congr ds _ s.basis (fun w hw => by
            have hne : w ≠ z' := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hnd w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.tail_cons, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            rw [hs1]; exact writeBit_of_ne _ _ hne)
        refine ⟨hrec.1.trans (by rw [hs1]), ?_, fun q hq => ?_⟩
        · intro i hi hlt
          cases i with
          | zero => (clear * - hi; omega)
          | succ i' =>
            cases i' with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hrec.2.2 z' hz'_not_zs', hs1_z']
            | succ k =>
              simp only [List.getElem_cons_succ]
              have h1 := hrec.2.1 (k + 1) (by (clear * -; omega)) (by simp only [List.length_cons] at hlt ⊢; (clear * - hlt; omega))
              simp only [List.getElem_cons_succ, hds_eq, hs1_z'] at h1
              rw [h1, negCarryAt_div2]
        · simp only [List.tail_cons, List.mem_cons, not_or] at hq
          rw [hrec.2.2 q hq.2, hs1]; exact writeBit_of_ne _ _ hq.1

private theorem absDiffNegCarryRev0T_spec (D Z : List Wire) (kin : Wire)
    (hnd : (D ++ Z.tail ++ [kin]).Nodup) (hlen : Z.length ≤ D.length)
    (s : State) (m : List Bool)
    (hZ : ∀ i (hi : 1 ≤ i) (hlt : i < Z.length), s.basis Z[i] = negCarryAt (regValue D s.basis) (s.basis kin) i) :
    let out := run (absDiffNegCarryRev0T D Z kin) m s
    out.phase = s.phase ∧
    AllZero Z.tail out.basis ∧
    ∀ q, q ∉ Z.tail → out.basis q = s.basis q := by
  induction Z generalizing D kin s m with
  | nil => cases D <;> exact ⟨rfl, AllZero.nil _, fun _ _ => rfl⟩
  | cons z zs ih =>
    cases D with
    | nil => simp at hlen
    | cons d ds =>
      cases zs with
      | nil => exact ⟨rfl, AllZero.nil _, fun _ _ => rfl⟩
      | cons z' zs' =>
        dsimp only
        unfold absDiffNegCarryRev0T
        obtain ⟨m1, m2, hrun⟩ := run_append2 (absDiffNegCarryRev0T ds (z' :: zs') z')
          [.measureX z' [] [.Z kin, .CZ kin d]] m s
        rw [hrun]
        have hndNext : (ds ++ (z' :: zs').tail ++ [z']).Nodup :=
          nodup_of_count_le hnd (fun w => by
            simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hz'_eq : s.basis z' = negCarryAt (regValue (d :: ds) s.basis) (s.basis kin) 1 := by
          simpa using hZ 1 (le_refl 1) (by simp)
        have hZNext : ∀ i (hi : 1 ≤ i) (hlt : i < (z' :: zs').length),
            s.basis (z' :: zs')[i] = negCarryAt (regValue ds s.basis) (s.basis z') i := by
          intro i hi hlt
          have h1 := hZ (i + 1) (by (clear * -; omega)) (by simp only [List.length_cons] at hlt ⊢; (clear * - hlt; omega))
          simp only [List.getElem_cons_succ] at h1
          have hds_div : regValue ds s.basis = regValue (d :: ds) s.basis / 2 := by
            rw [← regValue_tail_eq (d :: ds) s.basis, List.tail_cons]
          rw [h1, hds_div, hz'_eq, negCarryAt_div2]
        set s1 := run (absDiffNegCarryRev0T ds (z' :: zs') z') m1 s
        have hrec := ih ds z' hndNext (by simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)) s m1 hZNext
        have hnotZs' : ∀ w, (w = d ∨ w = kin ∨ w = z') → w ∉ zs' := by
          intro w hw hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have h2 := List.count_pos_iff.mpr hm
          simp only [List.tail_cons, List.count_append, count_cons_eq] at hcnt
          rcases hw with rfl | rfl | rfl <;> (simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega))
        have hkz' : kin ≠ z' := ne_of_nodup_count hnd (fun w => by
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hdz' : d ≠ z' := ne_of_nodup_count hnd (fun w => by
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hs1_z' : s1.basis z' = (s1.basis kin && !s1.basis d) := by
          rw [hrec.2.2 z' (hnotZs' z' (Or.inr (Or.inr rfl))),
              hrec.2.2 kin (hnotZs' kin (Or.inr (Or.inl rfl))),
              hrec.2.2 d (hnotZs' d (Or.inl rfl)), hz'_eq, negCarryAt_succ, negCarryAt_zero]
          simp only [Nat.pow_zero, Nat.div_one, regValue_cons_eq]
          cases s.basis kin <;> cases s.basis d <;> simp
        have hpeel := measureX_andNot_peel kin d z' hkz' hdz' s1 m2 hs1_z'
        rw [hpeel]
        refine ⟨hrec.1, ?_, fun q hq => ?_⟩
        · simp only [List.tail_cons]
          apply AllZero.cons (writeBit_self _ _ _)
          intro w hw
          have hne : w ≠ z' := fun h => hnotZs' z' (Or.inr (Or.inr rfl)) (h ▸ hw)
          rw [writeBit_of_ne _ _ hne]; exact hrec.2.1 w hw
        · simp only [List.tail_cons, List.mem_cons, not_or] at hq
          dsimp only; rw [writeBit_of_ne _ _ hq.1, hrec.2.2 q hq.2]

private theorem absDiffXorFinal_run (D Z : List Wire) (sgn : Wire) (isFirst : Bool)
    (hnd : (D ++ Z ++ [sgn]).Nodup) (hlen : Z.length = D.length)
    (s : State) (m : List Bool) :
    let out := run (absDiffXorFinal D Z sgn isFirst) m s
    out.phase = s.phase ∧
    (∀ i (hi : i < Z.length),
      out.basis Z[i] =
        (if isFirst ∧ i = 0 then s.basis Z[i] ^^ s.basis D[i]
         else s.basis Z[i] ^^ s.basis D[i] ^^ s.basis sgn)) ∧
    ∀ q, q ∉ Z → out.basis q = s.basis q := by
  induction Z generalizing D isFirst s m with
  | nil =>
    cases D with
    | nil => exact ⟨rfl, fun _ hi => by simp at hi, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons z zs ih =>
    cases D with
    | nil => simp at hlen
    | cons d ds =>
      have hdz : d ≠ z := ne_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hsz : sgn ≠ z := ne_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hz_zs : z ∉ zs := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hndNext : (ds ++ zs ++ [sgn]).Nodup := nodup_of_count_le hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      dsimp only
      unfold absDiffXorFinal
      obtain ⟨m1, m2, hrun⟩ := run_append2 (if isFirst then [.CX d z] else [.CX d z, .CX sgn z])
        (absDiffXorFinal ds zs sgn false) m s
      rw [hrun]
      set s1 := run (if isFirst then [.CX d z] else [.CX d z, .CX sgn z]) m1 s
      have hs1 : s1 = ⟨s.phase, writeBit s.basis z
          (if isFirst then s.basis z ^^ s.basis d else s.basis z ^^ s.basis d ^^ s.basis sgn)⟩ := by
        cases isFirst
        · simp [s1, run, writeBit_self, writeBit_of_ne _ _ hsz, writeBit_same]
        · simp [s1, run]
      have hrec := ih ds false hndNext (by simp only [List.length_cons] at hlen; (clear * - hlen; omega)) s1 m2
      refine ⟨hrec.1.trans (by rw [hs1]), ?_, fun q hq => ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [hrec.2.2 z hz_zs, hs1]; dsimp only; rw [writeBit_self]
          cases isFirst <;> simp
        | succ k =>
          have hk : k < zs.length := by simp only [List.length_cons] at hi; (clear * - hi; omega)
          have hkD : k < ds.length := by simp only [List.length_cons] at hlen; (clear * - hk hlen; omega)
          simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have h1 := hrec.2.1 k hk
          simp only [Bool.false_eq_true, false_and, ↓reduceIte] at h1
          have hzk : zs[k] ≠ z := fun h => hz_zs (h ▸ List.getElem_mem hk)
          have hdk : ds[k] ≠ z := fun h => by
            have hcnt := List.nodup_iff_count.mp hnd z
            have h2 := List.count_pos_iff.mpr (h ▸ List.getElem_mem hkD)
            simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega)
          rw [h1, hs1]; dsimp only
          rw [writeBit_of_ne _ _ hzk, writeBit_of_ne _ _ hdk, writeBit_of_ne _ _ hsz]
      · simp only [List.mem_cons, not_or] at hq
        rw [hrec.2.2 q hq.2, hs1]; exact writeBit_of_ne _ _ hq.1

/-- **Exact `absDiffOop` Hoare / State-Run Spec**. -/
theorem absDiffOop_spec (A B Z : List Wire) (sgn : Wire) (pool : Pool)
    (hnd : (A ++ B ++ Z ++ [sgn] ++ pool).Nodup)
    (hZlen : Z.length = max A.length B.length) (hZpos : 1 ≤ Z.length)
    (hp : Z.length ≤ pool.length)
    (s : State) (m : List Bool)
    (hZ0 : AllZero Z s.basis) (hsgn0 : s.basis sgn = false) (hpool : AllZero pool s.basis) :
    let res := absDiffOop A B Z sgn pool
    let out := run res.1 m s
    let a := regValue A s.basis
    let b := regValue B s.basis
    out.phase = s.phase ∧
    regValue Z out.basis = (if a < b then b - a else a - b) ∧
    out.basis sgn = decide (a < b) ∧
    regValue res.2.1 out.basis = (a + 2 ^ Z.length - b) % 2 ^ Z.length ∧
    res.2.1.length = Z.length ∧
    List.Perm (res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ Z ++ [sgn] ++ res.2.1 → out.basis q = s.basis q := by
  dsimp only
  unfold absDiffOop
  obtain ⟨hDlen, hp1Len, hperm1⟩ := alloc_perm (max A.length B.length) pool (by (clear * - hZlen hp; omega))
  set D := (alloc (max A.length B.length) pool).1
  set p1 := (alloc (max A.length B.length) pool).2
  have hZD : Z.length = D.length := by (clear * - hDlen hZlen; omega)
  have hAD : A.length ≤ D.length := by (clear * - hDlen; omega)
  have hBD : B.length ≤ D.length := by (clear * - hDlen; omega)
  have hD0 : AllZero D s.basis := AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
  have hndAll : (A ++ B ++ Z ++ [sgn] ++ D).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have hp := hperm1.count_eq w
      simp only [List.count_append] at hp ⊢; (clear * - hp; omega))
  obtain ⟨m1, m2, m3, m4, m5, hrun⟩ := run_append5
    (borrowChainFwd A B D sgn none) (copyReg A D) (copyReg B D) (absDiffNegCarryFwd D Z sgn)
    (absDiffXorFinal D Z sgn true) m s
  rw [hrun]
  have hndBor : (A ++ B ++ D.tail ++ [sgn] ++ optL none).Nodup :=
    nodup_of_count_le hndAll (fun w => by
      have ht := count_tail_le D w
      simp only [optL_none, List.count_append, List.count_nil]; (clear * - ht; omega))
  set s1 := run (borrowChainFwd A B D sgn none) m1 s
  have h1 := borrowChainFwd_spec A B D sgn none hndBor (by (clear * - hDlen hZlen hZpos; omega)) (by (clear * - hDlen; omega)) s m1
    (AllZero.of_count_le (count_tail_le D) hD0) hsgn0
  have hndAD : (A ++ D).Nodup := nodup_of_count_le hndAll (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBD : (B ++ D).Nodup := nodup_of_count_le hndAll (fun w => by simp only [List.count_append]; (clear * -; omega))
  set s2 := run (copyReg A D) m2 s1
  have h2 := copyReg_run_bits A D hndAD hAD s1 m2
  set s3 := run (copyReg B D) m3 s2
  have h3 := copyReg_run_bits B D hndBD hBD s2 m3
  have hdisj : ∀ w, (w ∈ A ∨ w ∈ B ∨ w ∈ Z) → w ∉ D ++ [sgn] := by
    intro w hw hm
    have hcnt := List.nodup_iff_count.mp hndAll w
    have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2
    rcases hw with hw | hw | hw <;> (have hz21 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz21; omega))
  have hA1 : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => h1.2.2.2 w (fun hm => hdisj w (Or.inl hw) (by
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (List.mem_of_mem_tail hm)
      · exact List.mem_append_right _ hm)))
  have hB2 : regValue B s2.basis = regValue B s.basis :=
    regValue_congr B _ _ (fun w hw =>
      (h2.2.2 w (fun hm => hdisj w (Or.inr (Or.inl hw)) (List.mem_append_left _ (List.mem_of_mem_take hm)))).trans
        (h1.2.2.2 w (fun hm => hdisj w (Or.inr (Or.inl hw)) (by
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_of_mem_tail hm)
          · exact List.mem_append_right _ hm))))
  have ha_lt : regValue A s.basis < 2 ^ D.length :=
    Nat.lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAD)
  have hb_lt : regValue B s.basis < 2 ^ D.length :=
    Nat.lt_of_lt_of_le (regValue_lt B s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hBD)
  have hD3_val : regValue D s3.basis = (regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length := by
    apply regValue_eq_of_bits (Nat.mod_lt _ (Nat.two_pow_pos D.length))
    intro i hi
    rw [h3.2.1 i hi, h2.2.1 i hi, bitAt_eq_decide, bitAt_eq_decide, hA1, hB2]
    have hD1i : s1.basis D[i] = subBorrowAt (regValue A s.basis) (regValue B s.basis) false i := by
      cases i with
      | zero =>
        obtain ⟨d, ds, hDeq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hi)
        have hd_not : d ∉ ds ++ [sgn] := by
          have hndAll' : (A ++ B ++ Z ++ [sgn] ++ (d :: ds)).Nodup := hDeq ▸ hndAll
          exact not_mem_of_nodup_count hndAll' (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have h1' := h1.2.2.2 d (by rw [hDeq]; exact hd_not)
        have h0' := hD0 d (by rw [hDeq]; simp)
        have hget : D[0] = d := by simp [hDeq]
        rw [hget, h1', h0', subBorrowAt_zero]
      | succ k => exact h1.2.1 (k + 1) (by (clear * -; omega)) hi
    rw [hD1i]
    have hbit := bit_sub_eq_xor_borrow (regValue A s.basis) (regValue B s.basis) D.length i ha_lt hb_lt hi
    have hcomm : (subBorrowAt (regValue A s.basis) (regValue B s.basis) false i ^^
        decide ((regValue A s.basis / 2 ^ i) % 2 = 1) ^^
        decide ((regValue B s.basis / 2 ^ i) % 2 = 1)) =
        decide ((((regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length) / 2 ^ i) % 2 = 1) := by
      rw [hbit]
      cases subBorrowAt (regValue A s.basis) (regValue B s.basis) false i <;>
        cases decide ((regValue A s.basis / 2 ^ i) % 2 = 1) <;>
        cases decide ((regValue B s.basis / 2 ^ i) % 2 = 1) <;> rfl
    rw [hcomm]
    have h2m : (((regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length) / 2 ^ i) % 2 = 0 ∨
        (((regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length) / 2 ^ i) % 2 = 1 := by (clear * -; omega)
    rcases h2m with hm | hm <;> simp [hm]
  have hsgn_notD : sgn ∉ D := not_mem_of_nodup_count hndAll (fun w => by
    simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hsgn3 : s3.basis sgn = decide (regValue A s.basis < regValue B s.basis) := by
    rw [h3.2.2 sgn (fun hm => hsgn_notD (List.mem_of_mem_take hm)),
        h2.2.2 sgn (fun hm => hsgn_notD (List.mem_of_mem_take hm)), h1.2.2.1]
    simp only [subBorrowAt, optBit_none, Bool.toNat_false, Nat.add_zero,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  have hZ3_0 : AllZero Z s3.basis := hZ0.congr (fun w hw =>
    (h3.2.2 w (fun hm => hdisj w (Or.inr (Or.inr hw)) (List.mem_append_left _ (List.mem_of_mem_take hm)))).trans
      ((h2.2.2 w (fun hm => hdisj w (Or.inr (Or.inr hw)) (List.mem_append_left _ (List.mem_of_mem_take hm)))).trans
        (h1.2.2.2 w (fun hm => hdisj w (Or.inr (Or.inr hw)) (by
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_of_mem_tail hm)
          · exact List.mem_append_right _ hm)))))
  have hndNeg : (D ++ Z.tail ++ [sgn]).Nodup := nodup_of_count_le hndAll (fun w => by
    have ht := count_tail_le Z w; simp only [List.count_append]; (clear * - ht; omega))
  set s4 := run (absDiffNegCarryFwd D Z sgn) m4 s3
  have h4 := absDiffNegCarryFwd_spec D Z sgn hndNeg (by (clear * - hDlen hZlen; omega)) s3 m4 (AllZero.of_count_le (count_tail_le Z) hZ3_0)
  have hndXor : (D ++ Z ++ [sgn]).Nodup := nodup_of_count_le hndAll (fun w => by simp only [List.count_append]; (clear * -; omega))
  set s5 := run (absDiffXorFinal D Z sgn true) m5 s4
  have h5 := absDiffXorFinal_run D Z sgn true hndXor hZD s4 m5
  have hDsgn_notZ : ∀ w, (w ∈ D ∨ w = sgn) → w ∉ Z := fun w hw hz =>
    hdisj w (Or.inr (Or.inr hz)) (by rcases hw with hw | rfl; exact List.mem_append_left _ hw; simp)
  have hD5 : regValue D s5.basis = (regValue A s.basis + 2 ^ Z.length - regValue B s.basis) % 2 ^ Z.length := by
    rw [hZD]
    exact (regValue_congr D _ s3.basis (fun w hw =>
      (h5.2.2 w (hDsgn_notZ w (Or.inl hw))).trans
        (h4.2.2 w (fun hm => hDsgn_notZ w (Or.inl hw) (List.mem_of_mem_tail hm))))).trans hD3_val
  have hsgn5 : s5.basis sgn = decide (regValue A s.basis < regValue B s.basis) := by
    rw [h5.2.2 sgn (hDsgn_notZ sgn (Or.inr rfl)),
        h4.2.2 sgn (fun hm => hDsgn_notZ sgn (Or.inr rfl) (List.mem_of_mem_tail hm)), hsgn3]
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), ?_, hsgn5, hD5, hZD.symm, hperm1, fun q hq => ?_⟩
  · have htarget_lt : (if regValue A s.basis < regValue B s.basis
        then regValue B s.basis - regValue A s.basis
        else regValue A s.basis - regValue B s.basis) < 2 ^ Z.length := by
      rw [hZD]; split <;> omega
    apply regValue_eq_of_bits htarget_lt
    intro i hi
    have hiD : i < D.length := by (clear * - hDlen hZlen hi; omega)
    rw [h5.2.1 i hi]
    have hD4i : s4.basis D[i] = s3.basis D[i] :=
      h4.2.2 D[i] (fun hm => hDsgn_notZ D[i] (Or.inl (List.getElem_mem hiD)) (List.mem_of_mem_tail hm))
    have hsgn4 : s4.basis sgn = decide (regValue A s.basis < regValue B s.basis) :=
      (h4.2.2 sgn (fun hm => hDsgn_notZ sgn (Or.inr rfl) (List.mem_of_mem_tail hm))).trans hsgn3
    have hZ4i : s4.basis Z[i] =
        (if i = 0 then false else negCarryAt (regValue D s3.basis) (decide (regValue A s.basis < regValue B s.basis)) i) := by
      cases i with
      | zero =>
        cases Z with
        | nil => simp at hi
        | cons z zs =>
          have hz_zs : z ∉ zs := not_mem_of_nodup_count hndAll (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          simp only [List.getElem_cons_zero, ↓reduceIte]
          rw [h4.2.2 z hz_zs, hZ3_0 z (by simp)]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [h4.2.1 (k + 1) (by (clear * -; omega)) hi, hsgn3]
    rw [hD4i, hsgn4, hZ4i, regValue_getElem_eq D i hiD s3.basis, hD3_val]
    by_cases hlt : regValue A s.basis < regValue B s.basis
    · simp only [hlt, decide_true, ↓reduceIte]
      have hD_eq : (regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length =
          2 ^ D.length - (regValue B s.basis - regValue A s.basis) := by
        rw [Nat.mod_eq_of_lt (by (clear * - ha_lt hlt; omega))]; (clear * - hlt; omega)
      rw [hD_eq]
      have hsub_eq : regValue B s.basis - regValue A s.basis =
          2 ^ D.length - (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) := by (clear * - hb_lt; omega)
      have hbit := bit_neg_eq (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) D.length i
        (by (clear * - hb_lt; omega)) (by (clear * - ha_lt hlt; omega)) hiD
      rw [← hsub_eq] at hbit
      cases i with
      | zero =>
        simp only [eq_self_iff_true, and_self, ↓reduceIte, Bool.false_xor] at hbit ⊢
        rw [← hbit]
        have h2m : (regValue B s.basis - regValue A s.basis) % 2 = 0 ∨
            (regValue B s.basis - regValue A s.basis) % 2 = 1 := by (clear * -; omega)
        rcases h2m with hm | hm <;> simp [hm]
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hbit ⊢
        have hcomm : (negCarryAt (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) true (k + 1) ^^
            decide (((2 ^ D.length - (regValue B s.basis - regValue A s.basis)) / 2 ^ (k + 1)) % 2 = 1) ^^ true) =
            decide (((regValue B s.basis - regValue A s.basis) / 2 ^ (k + 1)) % 2 = 1) := by
          rw [hbit]
          cases negCarryAt (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) true (k + 1) <;>
            cases decide (((2 ^ D.length - (regValue B s.basis - regValue A s.basis)) / 2 ^ (k + 1)) % 2 = 1) <;> rfl
        rw [hcomm]
        have h2m : ((regValue B s.basis - regValue A s.basis) / 2 ^ (k + 1)) % 2 = 0 ∨
            ((regValue B s.basis - regValue A s.basis) / 2 ^ (k + 1)) % 2 = 1 := by (clear * -; omega)
        rcases h2m with hm | hm <;> simp [hm]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, negCarryAt, Bool.false_and]
      have hD_eq : (regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length =
          regValue A s.basis - regValue B s.basis := by
        rw [Nat.mod_eq_sub_mod (by (clear * - hlt; omega)), Nat.mod_eq_of_lt (by (clear * - ha_lt; omega))]; (clear * -; omega)
      rw [hD_eq]
      cases i with
      | zero =>
        have h2m : (regValue A s.basis - regValue B s.basis) % 2 = 0 ∨
            (regValue A s.basis - regValue B s.basis) % 2 = 1 := by (clear * -; omega)
        rcases h2m with hm | hm <;> simp [hm]
      | succ k =>
        have h2m : ((regValue A s.basis - regValue B s.basis) / 2 ^ (k + 1)) % 2 = 0 ∨
            ((regValue A s.basis - regValue B s.basis) / 2 ^ (k + 1)) % 2 = 1 := by (clear * -; omega)
        rcases h2m with hm | hm <;> simp [hm]
  · simp only [List.mem_append, List.mem_singleton, not_or] at hq
    rw [h5.2.2 q hq.1.1,
        h4.2.2 q (fun hm => hq.1.1 (List.mem_of_mem_tail hm)),
        h3.2.2 q (fun hm => hq.2 (List.mem_of_mem_take hm)),
        h2.2.2 q (fun hm => hq.2 (List.mem_of_mem_take hm)),
        h1.2.2.2 q (fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hq.2 (List.mem_of_mem_tail hm)
          · simp at hm; exact hq.1.2 hm)]

/-- **Exact `uncomputeAbsDiffOop0T` Hoare / State-Run Spec**. -/
theorem uncomputeAbsDiffOop0T_spec (A B Z : List Wire) (sgn : Wire) (D : List Wire) (pool : Pool)
    (hnd : (A ++ B ++ Z ++ [sgn] ++ D ++ pool).Nodup)
    (hDlen : D.length = max A.length B.length) (hZlen : Z.length = D.length) (hDpos : 1 ≤ D.length)
    (s : State) (m : List Bool)
    (hZ : regValue Z s.basis = (if regValue A s.basis < regValue B s.basis
            then regValue B s.basis - regValue A s.basis else regValue A s.basis - regValue B s.basis))
    (hsgn : s.basis sgn = decide (regValue A s.basis < regValue B s.basis))
    (hD : regValue D s.basis = (regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length) :
    let res := uncomputeAbsDiffOop0T A B Z sgn D pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    AllZero Z out.basis ∧
    out.basis sgn = false ∧
    AllZero D out.basis ∧
    List.Perm res.2 (D ++ pool) ∧
    ∀ q, q ∉ Z ++ [sgn] ++ D → out.basis q = s.basis q := by
  dsimp only
  unfold uncomputeAbsDiffOop0T
  obtain ⟨m1, m2, m3, m4, m5, hrun⟩ := run_append5
    (absDiffXorFinal D Z sgn true) (absDiffNegCarryRev0T D Z sgn) (copyReg A D) (copyReg B D)
    (borrowChainRev0T A B D sgn none) m s
  rw [hrun]
  have hAD : A.length ≤ D.length := by (clear * - hDlen; omega)
  have hBD : B.length ≤ D.length := by (clear * - hDlen; omega)
  have ha_lt : regValue A s.basis < 2 ^ D.length :=
    Nat.lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAD)
  have hb_lt : regValue B s.basis < 2 ^ D.length :=
    Nat.lt_of_lt_of_le (regValue_lt B s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hBD)
  have hndXor : (D ++ Z ++ [sgn]).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndNeg : (D ++ Z.tail ++ [sgn]).Nodup := nodup_of_count_le hnd (fun w => by
    have ht := count_tail_le Z w; simp only [List.count_append]; (clear * - ht; omega))
  have hndAD : (A ++ D).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBD : (B ++ D).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBor : (A ++ B ++ D.tail ++ [sgn] ++ optL none).Nodup := nodup_of_count_le hnd (fun w => by
    have ht := count_tail_le D w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - ht; omega))
  have hnotZ : ∀ w, (w ∈ A ∨ w ∈ B ∨ w = sgn ∨ w ∈ D) → w ∉ Z := by
    intro w hw hz
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hz
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw | rfl | hw
    · have hz22 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz22; omega)
    · have hz23 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz23; omega)
    · simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
    · have hz24 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz24; omega)
  have hnotD : ∀ w, (w ∈ A ∨ w ∈ B ∨ w ∈ Z ∨ w = sgn) → w ∉ D := by
    intro w hw hd
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hd
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw | hw | rfl
    · have hz25 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz25; omega)
    · have hz26 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz26; omega)
    · have hz27 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz27; omega)
    · simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
  set s1 := run (absDiffXorFinal D Z sgn true) m1 s
  have h1 := absDiffXorFinal_run D Z sgn true hndXor hZlen s m1
  have hD1 : regValue D s1.basis = regValue D s.basis :=
    regValue_congr D _ _ (fun w hw => h1.2.2 w (hnotZ w (Or.inr (Or.inr (Or.inr hw)))))
  have hsgn1 : s1.basis sgn = s.basis sgn := h1.2.2 sgn (hnotZ sgn (Or.inr (Or.inr (Or.inl rfl))))
  have hs1_Z : ∀ i (hi : i < Z.length),
      s1.basis Z[i] = (if i = 0 then false else negCarryAt (regValue D s1.basis) (s1.basis sgn) i) := by
    intro i hi
    have hiD : i < D.length := by (clear * - hZlen hi; omega)
    rw [h1.2.1 i hi, regValue_getElem_eq Z i hi s.basis, regValue_getElem_eq D i hiD s.basis,
      hD1, hsgn1, hZ, hsgn, hD]
    by_cases hlt : regValue A s.basis < regValue B s.basis
    · simp only [hlt, decide_true, ↓reduceIte]
      have hD_eq : (regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length =
          2 ^ D.length - (regValue B s.basis - regValue A s.basis) := by
        rw [Nat.mod_eq_of_lt (by (clear * - hD hlt; omega))]; (clear * - hlt; omega)
      rw [hD_eq]
      have hsub_eq : regValue B s.basis - regValue A s.basis =
          2 ^ D.length - (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) := by (clear * - hb_lt; omega)
      have hbit := bit_neg_eq (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) D.length i
        (by (clear * - hb_lt; omega)) (by (clear * - hD hlt; omega)) hiD
      rw [← hsub_eq] at hbit
      cases i with
      | zero => simp only [eq_self_iff_true, and_self, ↓reduceIte] at hbit ⊢; rw [hbit]; simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hbit ⊢
        rw [hbit]
        cases decide (((2 ^ D.length - (regValue B s.basis - regValue A s.basis)) / 2 ^ (k + 1)) % 2 = 1) <;>
          cases negCarryAt (2 ^ D.length - (regValue B s.basis - regValue A s.basis)) true (k + 1) <;> rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, negCarryAt, Bool.false_and]
      have hD_eq : (regValue A s.basis + 2 ^ D.length - regValue B s.basis) % 2 ^ D.length =
          regValue A s.basis - regValue B s.basis := by
        rw [Nat.mod_eq_sub_mod (by (clear * - hlt; omega)), Nat.mod_eq_of_lt (by (clear * - ha_lt; omega))]; (clear * -; omega)
      rw [hD_eq]
      cases i <;> simp
  set s2 := run (absDiffNegCarryRev0T D Z sgn) m2 s1
  have h2 := absDiffNegCarryRev0T_spec D Z sgn hndNeg (by (clear * - hZlen; omega)) s1 m2 (fun i hi hlt => by
    have := hs1_Z i hlt; simp [show i ≠ 0 by (clear * - hi; omega)] at this; exact this)
  have hZ2_0 : AllZero Z s2.basis := by
    cases Z with
    | nil => exact AllZero.nil _
    | cons z zs =>
      apply AllZero.cons _ h2.2.1
      have hz_zs : z ∉ zs := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      rw [h2.2.2 z hz_zs]
      simpa using hs1_Z 0 (by simp)
  set s3 := run (copyReg A D) m3 s2
  have h3 := copyReg_run_bits A D hndAD hAD s2 m3
  set s4 := run (copyReg B D) m4 s3
  have h4 := copyReg_run_bits B D hndBD hBD s3 m4
  have hkeep2 : ∀ w, w ∉ Z → s2.basis w = s.basis w := fun w hw =>
    (h2.2.2 w (fun hm => hw (List.mem_of_mem_tail hm))).trans (h1.2.2 w hw)
  have hA2 : regValue A s2.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hkeep2 w (hnotZ w (Or.inl hw)))
  have hB3 : regValue B s3.basis = regValue B s.basis :=
    regValue_congr B _ _ (fun w hw =>
      (h3.2.2 w (fun hm => hnotD w (Or.inr (Or.inl hw)) (List.mem_of_mem_take hm))).trans
        (hkeep2 w (hnotZ w (Or.inr (Or.inl hw)))))
  have hA4 : regValue A s4.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw =>
      (h4.2.2 w (fun hm => hnotD w (Or.inl hw) (List.mem_of_mem_take hm))).trans
        ((h3.2.2 w (fun hm => hnotD w (Or.inl hw) (List.mem_of_mem_take hm))).trans
          (hkeep2 w (hnotZ w (Or.inl hw)))))
  have hB4 : regValue B s4.basis = regValue B s.basis :=
    (regValue_congr B _ s3.basis (fun w hw =>
      h4.2.2 w (fun hm => hnotD w (Or.inr (Or.inl hw)) (List.mem_of_mem_take hm)))).trans hB3
  have hs4_D : ∀ i (hi : i < D.length),
      s4.basis D[i] = subBorrowAt (regValue A s.basis) (regValue B s.basis) false i := by
    intro i hi
    rw [h4.2.1 i hi, h3.2.1 i hi, hkeep2 D[i] (hnotZ D[i] (Or.inr (Or.inr (Or.inr (List.getElem_mem hi))))),
      regValue_getElem_eq D i hi s.basis, hD, bitAt_eq_decide, bitAt_eq_decide, hA2, hB3]
    rw [bit_sub_eq_xor_borrow (regValue A s.basis) (regValue B s.basis) D.length i ha_lt hb_lt hi]
    cases decide ((regValue A s.basis / 2 ^ i) % 2 = 1) <;>
      cases decide ((regValue B s.basis / 2 ^ i) % 2 = 1) <;>
      cases subBorrowAt (regValue A s.basis) (regValue B s.basis) false i <;> rfl
  have hsgn4 : s4.basis sgn = subBorrowAt (regValue A s4.basis) (regValue B s4.basis) false D.length := by
    rw [h4.2.2 sgn (fun hm => hnotD sgn (Or.inr (Or.inr (Or.inr rfl))) (List.mem_of_mem_take hm)),
        h3.2.2 sgn (fun hm => hnotD sgn (Or.inr (Or.inr (Or.inr rfl))) (List.mem_of_mem_take hm)),
        hkeep2 sgn (hnotZ sgn (Or.inr (Or.inr (Or.inl rfl)))), hsgn, hA4, hB4]
    simp only [subBorrowAt, Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  set s5 := run (borrowChainRev0T A B D sgn none) m5 s4
  have h5 := borrowChainRev0T_spec A B D sgn none hndBor hDpos (by (clear * - hDlen; omega)) s4 m5
    (fun i _ hi => by rw [hA4, hB4, optBit_none]; exact hs4_D i hi) hsgn4
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), ?_, h5.2.2.1, ?_, (release_perm D pool).2, fun q hq => ?_⟩
  · refine hZ2_0.congr (fun w hw => ?_)
    have hw_notBor : w ∉ D.tail ++ [sgn] := fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hnotD w (Or.inr (Or.inr (Or.inl hw))) (List.mem_of_mem_tail hm)
      · simp at hm; exact hnotZ w (Or.inr (Or.inr (Or.inl hm))) hw
    rw [h5.2.2.2 w hw_notBor,
        h4.2.2 w (fun hm => hnotD w (Or.inr (Or.inr (Or.inl hw))) (List.mem_of_mem_take hm)),
        h3.2.2 w (fun hm => hnotD w (Or.inr (Or.inr (Or.inl hw))) (List.mem_of_mem_take hm))]
  · cases D with
    | nil => simp at hDpos
    | cons d ds =>
      apply AllZero.cons _ h5.2.1
      have hd_not : d ∉ ds ++ [sgn] := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      rw [h5.2.2.2 d hd_not]
      simpa [subBorrowAt_zero] using hs4_D 0 (by simp)
  · simp only [List.mem_append, List.mem_singleton, not_or] at hq
    rw [h5.2.2.2 q (fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hq.2 (List.mem_of_mem_tail hm)
          · simp at hm; exact hq.1.2 hm),
        h4.2.2 q (fun hm => hq.2 (List.mem_of_mem_take hm)),
        h3.2.2 q (fun hm => hq.2 (List.mem_of_mem_take hm)),
        hkeep2 q hq.1.1]

/-- **Exact `oddAbsDiffHalfMake` Hoare / State-Run Spec**. -/
theorem oddAbsDiffHalfMake_spec (u0Hi u1 dst : List Wire) (sgn : Wire)
    (hnd : (u0Hi ++ u1 ++ dst ++ [sgn]).Nodup)
    (hdst : dst.length = max u0Hi.length u1.length) (hpos : 1 ≤ dst.length)
    (s : State) (m : List Bool) (h0 : AllZero dst s.basis) (hsgn0 : s.basis sgn = false) :
    let out := run (oddAbsDiffHalfMake u0Hi u1 dst sgn) m s
    let a := regValue u0Hi s.basis
    let b := regValue u1 s.basis
    out.phase = s.phase ∧
    out.basis sgn = decide (a < b) ∧
    regValue dst out.basis = (if a < b then b - a - 1 else a - b) ∧
    ∀ q, q ∉ dst ++ [sgn] → out.basis q = s.basis q := by
  dsimp only
  unfold oddAbsDiffHalfMake
  obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4
    (borrowChainFwd u0Hi u1 dst sgn none) (copyReg u0Hi dst) (copyReg u1 dst) (fanOut sgn dst) m s
  rw [hrun]
  have hAD : u0Hi.length ≤ dst.length := by (clear * - hdst; omega)
  have hBD : u1.length ≤ dst.length := by (clear * - hdst; omega)
  have ha_lt : regValue u0Hi s.basis < 2 ^ dst.length :=
    Nat.lt_of_lt_of_le (regValue_lt u0Hi s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAD)
  have hb_lt : regValue u1 s.basis < 2 ^ dst.length :=
    Nat.lt_of_lt_of_le (regValue_lt u1 s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hBD)
  have hndBor : (u0Hi ++ u1 ++ dst.tail ++ [sgn] ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have ht := count_tail_le dst w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - ht; omega))
  have hndAD : (u0Hi ++ dst).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBD : (u1 ++ dst).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndFan : (sgn :: dst).Nodup := nodup_of_count_le hnd (fun w => by
    simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  set s1 := run (borrowChainFwd u0Hi u1 dst sgn none) m1 s
  have h1 := borrowChainFwd_spec u0Hi u1 dst sgn none hndBor hpos (by (clear * - hdst; omega)) s m1
    (AllZero.of_count_le (count_tail_le dst) h0) hsgn0
  set s2 := run (copyReg u0Hi dst) m2 s1
  have h2 := copyReg_run_bits u0Hi dst hndAD hAD s1 m2
  set s3 := run (copyReg u1 dst) m3 s2
  have h3 := copyReg_run_bits u1 dst hndBD hBD s2 m3
  set s4 := run (fanOut sgn dst) m4 s3
  have h4 := fanOut_spec sgn dst hndFan s3 m4
  have hdisj : ∀ w, (w ∈ u0Hi ∨ w ∈ u1) → w ∉ dst ++ [sgn] := by
    intro w hw hm
    have hcnt := List.nodup_iff_count.mp hnd w
    have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2
    rcases hw with hw | hw <;> (have hz28 := List.count_pos_iff.mpr hw; (clear * - h2 hcnt hz28; omega))
  have hA1 : regValue u0Hi s1.basis = regValue u0Hi s.basis :=
    regValue_congr u0Hi _ _ (fun w hw => h1.2.2.2 w (fun hm => hdisj w (Or.inl hw) (by
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (List.mem_of_mem_tail hm)
      · exact List.mem_append_right _ hm)))
  have hB2 : regValue u1 s2.basis = regValue u1 s.basis :=
    regValue_congr u1 _ _ (fun w hw =>
      (h2.2.2 w (fun hm => hdisj w (Or.inr hw) (List.mem_append_left _ (List.mem_of_mem_take hm)))).trans
        (h1.2.2.2 w (fun hm => hdisj w (Or.inr hw) (by
          rcases List.mem_append.mp hm with hm | hm
          · exact List.mem_append_left _ (List.mem_of_mem_tail hm)
          · exact List.mem_append_right _ hm))))
  have hD3 : regValue dst s3.basis = (regValue u0Hi s.basis + 2 ^ dst.length - regValue u1 s.basis) % 2 ^ dst.length := by
    apply regValue_eq_of_bits (Nat.mod_lt _ (Nat.two_pow_pos dst.length))
    intro i hi
    rw [h3.2.1 i hi, h2.2.1 i hi, bitAt_eq_decide, bitAt_eq_decide, hA1, hB2]
    have hD1i : s1.basis dst[i] = subBorrowAt (regValue u0Hi s.basis) (regValue u1 s.basis) false i := by
      cases i with
      | zero =>
        cases dst with
        | nil => simp at hi
        | cons d ds =>
          have hd_not : d ∉ ds ++ [sgn] := not_mem_of_nodup_count hnd (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          simp only [List.getElem_cons_zero, subBorrowAt_zero]
          rw [h1.2.2.2 d hd_not, h0 d (by simp)]
      | succ k => exact h1.2.1 (k + 1) (by (clear * -; omega)) hi
    rw [hD1i]
    have hbit := bit_sub_eq_xor_borrow (regValue u0Hi s.basis) (regValue u1 s.basis) dst.length i ha_lt hb_lt hi
    have hcomm : (subBorrowAt (regValue u0Hi s.basis) (regValue u1 s.basis) false i ^^
        decide ((regValue u0Hi s.basis / 2 ^ i) % 2 = 1) ^^
        decide ((regValue u1 s.basis / 2 ^ i) % 2 = 1)) =
        decide ((((regValue u0Hi s.basis + 2 ^ dst.length - regValue u1 s.basis) % 2 ^ dst.length) / 2 ^ i) % 2 = 1) := by
      rw [hbit]
      cases subBorrowAt (regValue u0Hi s.basis) (regValue u1 s.basis) false i <;>
        cases decide ((regValue u0Hi s.basis / 2 ^ i) % 2 = 1) <;>
        cases decide ((regValue u1 s.basis / 2 ^ i) % 2 = 1) <;> rfl
    rw [hcomm]
    have h2m : (((regValue u0Hi s.basis + 2 ^ dst.length - regValue u1 s.basis) % 2 ^ dst.length) / 2 ^ i) % 2 = 0 ∨
        (((regValue u0Hi s.basis + 2 ^ dst.length - regValue u1 s.basis) % 2 ^ dst.length) / 2 ^ i) % 2 = 1 := by (clear * -; omega)
    rcases h2m with hm | hm <;> simp [hm]
  have hsgn_notD : sgn ∉ dst := (List.nodup_cons.mp hndFan).1
  have hsgn3 : s3.basis sgn = decide (regValue u0Hi s.basis < regValue u1 s.basis) := by
    rw [h3.2.2 sgn (fun hm => hsgn_notD (List.mem_of_mem_take hm)),
        h2.2.2 sgn (fun hm => hsgn_notD (List.mem_of_mem_take hm)), h1.2.2.1]
    simp only [subBorrowAt, optBit_none, Bool.toNat_false, Nat.add_zero,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  refine ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)), (h4.2.2 sgn hsgn_notD).trans hsgn3, ?_, fun q hq => ?_⟩
  · rw [h4.2.1, hsgn3, hD3]
    by_cases hlt : regValue u0Hi s.basis < regValue u1 s.basis
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by (clear * - ha_lt hlt; omega))]; (clear * - hb_lt; omega)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by (clear * - hlt; omega)), Nat.mod_eq_of_lt (by (clear * - ha_lt; omega))]; (clear * -; omega)
  · simp only [List.mem_append, List.mem_singleton, not_or] at hq
    rw [h4.2.2 q hq.1,
        h3.2.2 q (fun hm => hq.1 (List.mem_of_mem_take hm)),
        h2.2.2 q (fun hm => hq.1 (List.mem_of_mem_take hm)),
        h1.2.2.2 q (fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hq.1 (List.mem_of_mem_tail hm)
          · simp at hm; exact hq.2 hm)]

/-- **Exact `oddAbsDiffHalfClear` Hoare / State-Run Spec**. -/
theorem oddAbsDiffHalfClear_spec (u0Hi u1 dst : List Wire) (sgn : Wire)
    (hnd : (u0Hi ++ u1 ++ dst ++ [sgn]).Nodup)
    (hdst : dst.length = max u0Hi.length u1.length) (hpos : 1 ≤ dst.length)
    (s : State) (m : List Bool)
    (hsgn : s.basis sgn = decide (regValue u0Hi s.basis < regValue u1 s.basis))
    (hval : regValue dst s.basis =
      (if regValue u0Hi s.basis < regValue u1 s.basis
        then regValue u1 s.basis - regValue u0Hi s.basis - 1
        else regValue u0Hi s.basis - regValue u1 s.basis)) :
    let out := run (oddAbsDiffHalfClear u0Hi u1 dst sgn) m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    out.basis sgn = false ∧
    ∀ q, q ∉ dst ++ [sgn] → out.basis q = s.basis q := by
  dsimp only
  unfold oddAbsDiffHalfClear
  obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4
    (fanOut sgn dst) (copyReg u0Hi dst) (copyReg u1 dst) (borrowChainRev0T u0Hi u1 dst sgn none) m s
  rw [hrun]
  have hAD : u0Hi.length ≤ dst.length := by (clear * - hdst; omega)
  have hBD : u1.length ≤ dst.length := by (clear * - hdst; omega)
  have ha_lt : regValue u0Hi s.basis < 2 ^ dst.length :=
    Nat.lt_of_lt_of_le (regValue_lt u0Hi s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hAD)
  have hb_lt : regValue u1 s.basis < 2 ^ dst.length :=
    Nat.lt_of_lt_of_le (regValue_lt u1 s.basis) (Nat.pow_le_pow_right (by (clear * -; omega)) hBD)
  have hndFan : (sgn :: dst).Nodup := nodup_of_count_le hnd (fun w => by
    simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hndAD : (u0Hi ++ dst).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBD : (u1 ++ dst).Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndBor : (u0Hi ++ u1 ++ dst.tail ++ [sgn] ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have ht := count_tail_le dst w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - ht; omega))
  set s1 := run (fanOut sgn dst) m1 s
  have h1 := fanOut_spec sgn dst hndFan s m1
  set s2 := run (copyReg u0Hi dst) m2 s1
  have h2 := copyReg_run_bits u0Hi dst hndAD hAD s1 m2
  set s3 := run (copyReg u1 dst) m3 s2
  have h3 := copyReg_run_bits u1 dst hndBD hBD s2 m3
  have hdisj : ∀ w, (w ∈ u0Hi ∨ w ∈ u1 ∨ w = sgn) → w ∉ dst := by
    intro w hw hd
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hd
    simp only [List.count_append] at hcnt
    rcases hw with hw | hw | rfl
    · have hz29 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz29; omega)
    · have hz30 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz30; omega)
    · simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  have hD1 : regValue dst s1.basis =
      (regValue u0Hi s.basis + 2 ^ dst.length - regValue u1 s.basis) % 2 ^ dst.length := by
    rw [h1.2.1, hsgn, hval]
    by_cases hlt : regValue u0Hi s.basis < regValue u1 s.basis
    · simp only [hlt, decide_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by (clear * - ha_lt hlt; omega))]; (clear * - hlt; omega)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by (clear * - hlt; omega)), Nat.mod_eq_of_lt (by (clear * - ha_lt; omega))]; (clear * -; omega)
  have hA1 : regValue u0Hi s1.basis = regValue u0Hi s.basis :=
    regValue_congr u0Hi _ _ (fun w hw => h1.2.2 w (hdisj w (Or.inl hw)))
  have hB2 : regValue u1 s2.basis = regValue u1 s.basis :=
    regValue_congr u1 _ _ (fun w hw =>
      (h2.2.2 w (fun hm => hdisj w (Or.inr (Or.inl hw)) (List.mem_of_mem_take hm))).trans
        (h1.2.2 w (hdisj w (Or.inr (Or.inl hw)))))
  have hA3 : regValue u0Hi s3.basis = regValue u0Hi s.basis :=
    (regValue_congr u0Hi _ s1.basis (fun w hw =>
      (h3.2.2 w (fun hm => hdisj w (Or.inl hw) (List.mem_of_mem_take hm))).trans
        (h2.2.2 w (fun hm => hdisj w (Or.inl hw) (List.mem_of_mem_take hm))))).trans hA1
  have hB3 : regValue u1 s3.basis = regValue u1 s.basis :=
    (regValue_congr u1 _ s2.basis (fun w hw =>
      h3.2.2 w (fun hm => hdisj w (Or.inr (Or.inl hw)) (List.mem_of_mem_take hm)))).trans hB2
  have hs3_D : ∀ i (hi : i < dst.length),
      s3.basis dst[i] = subBorrowAt (regValue u0Hi s.basis) (regValue u1 s.basis) false i := by
    intro i hi
    rw [h3.2.1 i hi, h2.2.1 i hi, regValue_getElem_eq dst i hi s1.basis, hD1,
      bitAt_eq_decide, bitAt_eq_decide, hA1, hB2]
    rw [bit_sub_eq_xor_borrow (regValue u0Hi s.basis) (regValue u1 s.basis) dst.length i ha_lt hb_lt hi]
    cases decide ((regValue u0Hi s.basis / 2 ^ i) % 2 = 1) <;>
      cases decide ((regValue u1 s.basis / 2 ^ i) % 2 = 1) <;>
      cases subBorrowAt (regValue u0Hi s.basis) (regValue u1 s.basis) false i <;> rfl
  have hsgn3 : s3.basis sgn = subBorrowAt (regValue u0Hi s3.basis) (regValue u1 s3.basis) false dst.length := by
    rw [h3.2.2 sgn (fun hm => hdisj sgn (Or.inr (Or.inr rfl)) (List.mem_of_mem_take hm)),
        h2.2.2 sgn (fun hm => hdisj sgn (Or.inr (Or.inr rfl)) (List.mem_of_mem_take hm)),
        h1.2.2 sgn (hdisj sgn (Or.inr (Or.inr rfl))), hsgn, hA3, hB3]
    simp only [subBorrowAt, Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  set s4 := run (borrowChainRev0T u0Hi u1 dst sgn none) m4 s3
  have h4 := borrowChainRev0T_spec u0Hi u1 dst sgn none hndBor hpos (by (clear * - hdst; omega)) s3 m4
    (fun i _ hi => by rw [hA3, hB3, optBit_none]; exact hs3_D i hi) hsgn3
  refine ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)), ?_, h4.2.2.1, fun q hq => ?_⟩
  · cases dst with
    | nil => simp at hpos
    | cons d ds =>
      apply AllZero.cons _ h4.2.1
      have hd_not : d ∉ ds ++ [sgn] := not_mem_of_nodup_count hnd (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      rw [h4.2.2.2 d hd_not]
      simpa [subBorrowAt_zero] using hs3_D 0 (by simp)
  · simp only [List.mem_append, List.mem_singleton, not_or] at hq
    rw [h4.2.2.2 q (fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hq.1 (List.mem_of_mem_tail hm)
          · simp at hm; exact hq.2 hm),
        h3.2.2 q (fun hm => hq.1 (List.mem_of_mem_take hm)),
        h2.2.2 q (fun hm => hq.1 (List.mem_of_mem_take hm)),
        h1.2.2 q hq.1]

end ECDSAAdd.Entrant.W4_Toom4_Sem
end

section
-- Section: W4_Toom4_Sem34

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Sem34`: Exact Hoare / State-Run Specs for Sections 3 & 4 of `W4_Toom4_Square.lean`

Covers:
- Fold-stage compatibility vocabulary aliases (`PoolClean`, `optList`, `BasisEqOff`, `*KeptValid`, `directSqTarget`)
- Section 3A: Exact in-place `div3` / `div9` (`exactDiv2kp1Bank`/`KBC`, `exactMul2kp1Bank`/`KBC`)
- Section 3B: Exact signed `div15` (`exactDiv2km1Bank`/`KBC`, `exactMul2km1Bank`/`KBC`)
- Section 4: Direct `0-liveT` signed triangular leaf squarers (`rawMakeSquare`, `rawClearSquare`,
  `signedDiagSub`, `signedDiagAdd`, `directSquareMake`, `directSquareClear`: even, odd-full, odd-stripped)

Zero `sorry`, zero `decide +kernel`, zero `native_decide`, strict `-DwarningAsError=true -s 6144` clean.
Explicit collision-free namespace `ECDSAAdd.Entrant.W4_Toom4_Sem`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic W4_Toom4_Square

/-! ## Section 0: Fold-Stage Compatibility Vocabulary & Pure Bit Helpers -/

/-- Alias of `AllZero` for fold-stage interface compatibility. -/
abbrev PoolClean := AllZero

/-- Alias of `optL` for fold-stage interface compatibility. -/
abbrev optList := optL

/-- Basis states agree outside a set of modified wires `W`. -/
def BasisEqOff (W : List Wire) (b1 b2 : BasisState) : Prop :=
  ∀ q, q ∉ W → b1 q = b2 q

/-- Bundled KBC kept-carry invariant for `addKBC` / `addKBCRev`. -/
def AddKeptValid (n vA vB : Nat) (vCin : Bool) (kept : List BankEntry) (minPool : Nat)
    (b : BasisState) : Prop :=
  KbcLayout 0 n minPool kept ∧ AddKbcKept vA vB vCin kept b

theorem AddKeptValid_congr {n vA vB : Nat} {vCin : Bool} {kept : List BankEntry} {minPool : Nat}
    {b1 b2 : BasisState} (h : ∀ w ∈ keptWires kept, b2 w = b1 w)
    (hv : AddKeptValid n vA vB vCin kept minPool b1) :
    AddKeptValid n vA vB vCin kept minPool b2 :=
  ⟨hv.1, hv.2.congr h⟩

private theorem mem_of_mem_slice {xs : List Wire} {lo hi : Nat} {x : Wire}
    (h : x ∈ slice xs lo hi) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem headD_eq_getElem_zero {l : List Wire} (h : 0 < l.length) :
    l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

private theorem add_step_mod_carry_Sem34 (a b c : Bool) (A B : Nat) (k : Nat) :
    ((a.toNat + 2 * A) + (b.toNat + 2 * B) + c.toNat) % 2 ^ (k + 1) =
      (a ^^ b ^^ c).toNat + 2 * ((A + B + (maj3 a b c).toNat) % 2 ^ k) ∧
    decide (2 ^ (k + 1) ≤ (a.toNat + 2 * A) + (b.toNat + 2 * B) + c.toNat) =
      decide (2 ^ k ≤ A + B + (maj3 a b c).toNat) := by
  have hfa := fullAdder_arith a b c
  have hsum : (a.toNat + 2 * A) + (b.toNat + 2 * B) + c.toNat =
      (a ^^ b ^^ c).toNat + 2 * (A + B + (maj3 a b c).toNat) := by linarith
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  have hbit : (a ^^ b ^^ c).toNat < 2 := by cases (a ^^ b ^^ c) <;> decide
  rw [hsum, hpow]
  constructor
  · have hsp := Nat.mod_add_div (A + B + (maj3 a b c).toNat) (2 ^ k)
    have hlt : (A + B + (maj3 a b c).toNat) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h1 : (a ^^ b ^^ c).toNat + 2 * (A + B + (maj3 a b c).toNat) =
        ((a ^^ b ^^ c).toNat + 2 * ((A + B + (maj3 a b c).toNat) % 2 ^ k)) +
        (2 * 2 ^ k) * ((A + B + (maj3 a b c).toNat) / 2 ^ k) := by linarith
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by (clear * - hbit; omega))]
  · by_cases hge : 2 ^ k ≤ A + B + (maj3 a b c).toNat
    · rw [decide_eq_true (by (clear * - hge; omega)), decide_eq_true hge]
    · rw [decide_eq_false (by (clear * - hbit hge; omega)), decide_eq_false hge]

/-- Bit `i` of natural number `n`. -/
def natBit (n i : Nat) : Bool :=
  decide ((n / 2 ^ i) % 2 = 1)

theorem natBit_eq_bitAt (A : List Wire) (i : Nat) (hi : i < A.length) (b : BasisState) :
    b A[i] = natBit (regValue A b) i :=
  regValue_getElem_eq A i hi b

theorem mod_pow_succ_eq (n i : Nat) :
    n % 2 ^ (i + 1) = n % 2 ^ i + (natBit n i).toNat * 2 ^ i := by
  have h1 : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  rw [h1, Nat.mod_mul]
  unfold natBit
  have h2 : (n / 2 ^ i) % 2 = 0 ∨ (n / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  rcases h2 with h2 | h2 <;> simp [h2, Nat.mul_comm]

theorem mod_pow_eq_bit_mod (n i W : Nat) (hi : i < W) :
    natBit (n % 2 ^ W) i = natBit n i := by
  unfold natBit
  have hsp : 2 ^ W = 2 ^ i * 2 ^ (W - i) := by
    rw [← Nat.pow_add, show i + (W - i) = W by (clear * - hi; omega)]
  have hdiv : (n % (2 ^ i * 2 ^ (W - i))) / 2 ^ i = (n / 2 ^ i) % 2 ^ (W - i) := by
    have h1 := Nat.mod_add_div n (2 ^ i * 2 ^ (W - i))
    have h2 : n % (2 ^ i * 2 ^ (W - i)) < 2 ^ i * 2 ^ (W - i) :=
      Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos i) (Nat.two_pow_pos (W - i)))
    have hq : (n % (2 ^ i * 2 ^ (W - i))) / 2 ^ i < 2 ^ (W - i) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by linarith)
    have h3 : n / 2 ^ i = (n % (2 ^ i * 2 ^ (W - i))) / 2 ^ i + 2 ^ (W - i) * (n / (2 ^ i * 2 ^ (W - i))) := by
      have h4 : n = n % (2 ^ i * 2 ^ (W - i)) + 2 ^ i * (2 ^ (W - i) * (n / (2 ^ i * 2 ^ (W - i)))) := by
        linarith
      conv_lhs => rw [h4]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  rw [hsp, hdiv]
  have hge : 1 ≤ W - i := by (clear * - hi; omega)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hge)]

/-- For any odd multiplier `d` and any `a0 < 2^W`, there exists `q0 < 2^W` with `(d * q0) % 2^W = a0`. -/
private theorem exists_odd_mul_mod_pow (d : Nat) (hd : d % 2 = 1) :
    ∀ W a0, a0 < 2 ^ W → ∃ q0, q0 < 2 ^ W ∧ (d * q0) % 2 ^ W = a0 := by
  intro W
  induction W with
  | zero =>
    intro a0 ha0
    exact ⟨0, by simp, by (clear * - ha0; omega)⟩
  | succ m ih =>
    intro a0 ha0
    have hpm : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    obtain ⟨q, hq_lt, hq_mod⟩ := ih (a0 % 2 ^ m) (Nat.mod_lt _ (Nat.two_pow_pos m))
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have ha_sp : a0 = a0 % 2 ^ m + 2 ^ m * (a0 / 2 ^ m) := (Nat.mod_add_div a0 (2 ^ m)).symm
    have ha_div_lt : a0 / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm, ← hpm]; exact ha0)
    have hdq_sp : d * q = (d * q) % 2 ^ m + 2 ^ m * ((d * q) / 2 ^ m) :=
      (Nat.mod_add_div (d * q) (2 ^ m)).symm
    by_cases hpar : ((d * q) / 2 ^ m) % 2 = a0 / 2 ^ m
    · refine ⟨q, by (clear * - hq_lt; omega), ?_⟩
      have h1 : (d * q) % (2 ^ m * 2) = (d * q) % 2 ^ m + 2 ^ m * (((d * q) / 2 ^ m) % 2) :=
        Nat.mod_mul
      rw [hpm, h1, hq_mod, hpar, ← ha_sp]
    · refine ⟨q + 2 ^ m, by (clear * - hq_lt; omega), ?_⟩
      have hmul : d * (q + 2 ^ m) = d * q + 2 ^ m * d := by ring
      have h1 : (d * (q + 2 ^ m)) % (2 ^ m * 2) =
          (d * (q + 2 ^ m)) % 2 ^ m + 2 ^ m * (((d * (q + 2 ^ m)) / 2 ^ m) % 2) := Nat.mod_mul
      rw [hpm, h1, hmul, Nat.add_mul_mod_self_left, hq_mod, Nat.add_mul_div_left _ _ hpos]
      have hflip : ((d * q) / 2 ^ m + d) % 2 = a0 / 2 ^ m := by
        rw [Nat.add_mod, hd]
        have h2 : ((d * q) / 2 ^ m) % 2 = 0 ∨ ((d * q) / 2 ^ m) % 2 = 1 := by (clear * -; omega)
        match h3 : a0 / 2 ^ m with
        | 0 =>
          rcases h2 with h2 | h2
          · exfalso; exact hpar (h2.trans h3.symm)
          · rw [h2]
        | 1 =>
          rcases h2 with h2 | h2
          · rw [h2]
          · exfalso; exact hpar (h2.trans h3.symm)
        | k + 2 =>
          exfalso; rw [h3] at ha_div_lt; (clear * - ha_div_lt; omega)
      rw [hflip, ← ha_sp]

/-- Look up target bit of wire `w` in a `Nodup` register `A` encoding `q0`. -/
private def wireTarget (A : List Wire) (q0 : Nat) (w : Wire) : Bool :=
  natBit q0 (A.idxOf w)

private theorem wireTarget_getElem {A : List Wire} (hnd : A.Nodup) (q0 : Nat)
    (i : Nat) (hi : i < A.length) :
    wireTarget A q0 A[i] = natBit q0 i := by
  unfold wireTarget
  rw [List.Nodup.idxOf_getElem hnd i hi]

/-! ## Section 3A: Exact In-Place Division / Multiplication by `2^k + 1` (`div3` at `k=1`, `div9` at `k=3`) -/

/-- Exact carry entering bit `pos` in `(2^k + 1) * q0 = a0` (`k ≤ pos`). -/
def div2kp1Carry (k q0 pos : Nat) : Bool :=
  decide (2 ^ pos ≤ q0 % 2 ^ pos + 2 ^ k * (q0 % 2 ^ (pos - k)))

/-- Kept-carry invariant for `exactDiv2kp1KBC` / `exactMul2kp1KBC`. -/
def Div2kp1Kept (k q0 : Nat) (kept : List BankEntry) (b : BasisState) : Prop :=
  ∀ e ∈ kept, b e.kc = div2kp1Carry k q0 (e.pos + e.bsz)

theorem Div2kp1Kept.congr {k q0 : Nat} {kept : List BankEntry} {b1 b2 : BasisState}
    (h : ∀ w ∈ keptWires kept, b1 w = b2 w) (hk : Div2kp1Kept k q0 kept b1) :
    Div2kp1Kept k q0 kept b2 := fun e he =>
  (h e.kc (List.mem_map_of_mem he)).symm.trans (hk e he)

/-- Bundled KBC kept-carry invariant for `exactDiv2kp1KBC` / `exactMul2kp1KBC` (L8 alias). -/
def Div2kp1KeptValid (k W vQ : Nat) (kept : List BankEntry) (minPool : Nat)
    (b : BasisState) : Prop :=
  KbcLayout k W minPool kept ∧ Div2kp1Kept k vQ kept b

theorem Div2kp1KeptValid_congr {k W vQ : Nat} {kept : List BankEntry} {minPool : Nat}
    {b1 b2 : BasisState} (h : ∀ w ∈ keptWires kept, b2 w = b1 w)
    (hv : Div2kp1KeptValid k W vQ kept minPool b1) :
    Div2kp1KeptValid k W vQ kept minPool b2 :=
  ⟨hv.1, hv.2.congr (fun w hw => (h w hw).symm)⟩

/-- Exact quotient lemma for `div_{2^k + 1}` when `(2^k + 1) ∣ a0`. -/
theorem exactDiv2kp1_quot_eq (k W a0 q0 : Nat) (hk : 1 ≤ k)
    (hdiv : (2 ^ k + 1) ∣ a0) (ha0 : a0 < 2 ^ W) (hq0 : q0 < 2 ^ W)
    (hmod : ((2 ^ k + 1) * q0) % 2 ^ W = a0) :
    q0 = a0 / (2 ^ k + 1) := by
  have heq : (2 ^ k + 1) * q0 = a0 + ((2 ^ k + 1) * q0 / 2 ^ W) * 2 ^ W := by
    have h := Nat.mod_add_div ((2 ^ k + 1) * q0) (2 ^ W)
    rw [hmod] at h
    linarith
  exact exactDiv2kp1_mod_eq k W a0 q0 hk hq0 _ heq hdiv ha0

private theorem div2kp1Carry_base (k q0 : Nat) : div2kp1Carry k q0 k = false := by
  unfold div2kp1Carry
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
  exact decide_eq_false (Nat.not_le_of_gt (Nat.mod_lt q0 (Nat.two_pow_pos k)))

private theorem div2kp1_low_bit (k q0 i : Nat) (hik : i < k) :
    natBit ((2 ^ k + 1) * q0) i = natBit q0 i := by
  have hsp : (2 ^ k + 1) * q0 = q0 + 2 ^ k * q0 := by ring
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by (clear * - hik; omega))
  have hmod : ((2 ^ k + 1) * q0) % 2 ^ (i + 1) = q0 % 2 ^ (i + 1) := by
    rw [hsp]
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [← mod_pow_eq_bit_mod ((2 ^ k + 1) * q0) i (i + 1) (by (clear * -; omega)), hmod,
      mod_pow_eq_bit_mod q0 i (i + 1) (by (clear * -; omega))]

private theorem div2kp1_step_bits (k q0 n : Nat) (hkn : k ≤ n) :
    natBit ((2 ^ k + 1) * q0) n = (natBit q0 n ^^ natBit q0 (n - k) ^^ div2kp1Carry k q0 n) ∧
    div2kp1Carry k q0 (n + 1) = maj3 (natBit q0 n) (natBit q0 (n - k)) (div2kp1Carry k q0 n) := by
  set S := q0 % 2 ^ n + 2 ^ k * (q0 % 2 ^ (n - k))
  have hS_lt : S < 2 * 2 ^ n := by
    have h1 : q0 % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have h2 : q0 % 2 ^ (n - k) < 2 ^ (n - k) := Nat.mod_lt _ (Nat.two_pow_pos (n - k))
    have h3 : 2 ^ k * (q0 % 2 ^ (n - k)) < 2 ^ n := by
      have hp : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← Nat.pow_add, show k + (n - k) = n by (clear * - hkn; omega)]
      rw [← hp]; exact Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos k)
    (clear * - h3; omega)
  have hS_decomp : S = S % 2 ^ n + (div2kp1Carry k q0 n).toNat * 2 ^ n := by
    change S = S % 2 ^ n + (decide (2 ^ n ≤ S)).toNat * 2 ^ n
    by_cases hge : 2 ^ n ≤ S
    · simp only [hge, decide_true, Bool.toNat_true, Nat.one_mul]
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by (clear * - hS_lt; omega))]; (clear * - hge; omega)
    · simp only [hge, decide_false, Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by (clear * - hge; omega))]
  have hsub : n + 1 - k = (n - k) + 1 := by (clear * - hkn; omega)
  have hpk : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← Nat.pow_add, show k + (n - k) = n by (clear * - hkn; omega)]
  set S1 := q0 % 2 ^ (n + 1) + 2 ^ k * (q0 % 2 ^ (n + 1 - k))
  have hS1_eq : S1 = S % 2 ^ n +
      ((natBit q0 n).toNat + (natBit q0 (n - k)).toNat + (div2kp1Carry k q0 n).toNat) * 2 ^ n := by
    have hmul : 2 ^ k * (q0 % 2 ^ (n - k) + (natBit q0 (n - k)).toNat * 2 ^ (n - k)) =
        2 ^ k * (q0 % 2 ^ (n - k)) + (natBit q0 (n - k)).toNat * 2 ^ n := by
      calc 2 ^ k * (q0 % 2 ^ (n - k) + (natBit q0 (n - k)).toNat * 2 ^ (n - k))
          = 2 ^ k * (q0 % 2 ^ (n - k)) + (natBit q0 (n - k)).toNat * (2 ^ k * 2 ^ (n - k)) := by ring
        _ = 2 ^ k * (q0 % 2 ^ (n - k)) + (natBit q0 (n - k)).toNat * 2 ^ n := by rw [hpk]
    have hS1_raw : S1 = S + ((natBit q0 n).toNat + (natBit q0 (n - k)).toNat) * 2 ^ n := by
      calc S1 = q0 % 2 ^ (n + 1) + 2 ^ k * (q0 % 2 ^ (n + 1 - k)) := rfl
        _ = (q0 % 2 ^ n + (natBit q0 n).toNat * 2 ^ n) +
            2 ^ k * (q0 % 2 ^ (n - k) + (natBit q0 (n - k)).toNat * 2 ^ (n - k)) := by
              rw [mod_pow_succ_eq q0 n, hsub, mod_pow_succ_eq q0 (n - k)]
        _ = (q0 % 2 ^ n + (natBit q0 n).toNat * 2 ^ n) +
            (2 ^ k * (q0 % 2 ^ (n - k)) + (natBit q0 (n - k)).toNat * 2 ^ n) := by rw [hmul]
        _ = (q0 % 2 ^ n + 2 ^ k * (q0 % 2 ^ (n - k))) +
            ((natBit q0 n).toNat + (natBit q0 (n - k)).toNat) * 2 ^ n := by ring
        _ = S + ((natBit q0 n).toNat + (natBit q0 (n - k)).toNat) * 2 ^ n := rfl
    rw [hS1_raw, hS_decomp, Nat.add_assoc, ← Nat.add_mul]
    congr 2; (clear * -; omega)
  have hfa := fullAdder_arith (natBit q0 n) (natBit q0 (n - k)) (div2kp1Carry k q0 n)
  rw [hfa] at hS1_eq
  have hS_mod_lt : S % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
  have hmod_prod : ((2 ^ k + 1) * q0) % 2 ^ (n + 1) = S1 % 2 ^ (n + 1) := by
    have hsp : (2 ^ k + 1) * q0 = q0 + 2 ^ k * q0 := by ring
    have hq1 := Nat.mod_add_div q0 (2 ^ (n + 1))
    have hq2 := Nat.mod_add_div q0 (2 ^ (n + 1 - k))
    have hpk1 : 2 ^ k * 2 ^ (n + 1 - k) = 2 ^ (n + 1) := by
      rw [← Nat.pow_add, show k + (n + 1 - k) = n + 1 by (clear * - hkn; omega)]
    have hdecomp : q0 + 2 ^ k * q0 =
        S1 + 2 ^ (n + 1) * (q0 / 2 ^ (n + 1) + q0 / 2 ^ (n + 1 - k)) := by
      dsimp only [S1]
      have h2 : 2 ^ k * q0 = 2 ^ k * (q0 % 2 ^ (n + 1 - k)) + 2 ^ (n + 1) * (q0 / 2 ^ (n + 1 - k)) := by
        calc 2 ^ k * q0 = 2 ^ k * (q0 % 2 ^ (n + 1 - k) + 2 ^ (n + 1 - k) * (q0 / 2 ^ (n + 1 - k))) := by
              rw [hq2]
          _ = 2 ^ k * (q0 % 2 ^ (n + 1 - k)) + (2 ^ k * 2 ^ (n + 1 - k)) * (q0 / 2 ^ (n + 1 - k)) := by ring
          _ = 2 ^ k * (q0 % 2 ^ (n + 1 - k)) + 2 ^ (n + 1) * (q0 / 2 ^ (n + 1 - k)) := by rw [hpk1]
      linarith
    rw [hsp, hdecomp, Nat.add_mul_mod_self_left]
  constructor
  · rw [← mod_pow_eq_bit_mod ((2 ^ k + 1) * q0) n (n + 1) (by (clear * -; omega)), hmod_prod,
        mod_pow_eq_bit_mod S1 n (n + 1) (by (clear * -; omega))]
    change decide (S1 / 2 ^ n % 2 = 1) = (natBit q0 n ^^ natBit q0 (n - k) ^^ div2kp1Carry k q0 n)
    rw [hS1_eq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hS_mod_lt, Nat.zero_add]
    cases (natBit q0 n ^^ natBit q0 (n - k) ^^ div2kp1Carry k q0 n) <;>
      cases maj3 (natBit q0 n) (natBit q0 (n - k)) (div2kp1Carry k q0 n) <;> simp
  · change decide (2 ^ (n + 1) ≤ S1) = maj3 (natBit q0 n) (natBit q0 (n - k)) (div2kp1Carry k q0 n)
    rw [hS1_eq, hpow1]
    cases (natBit q0 n ^^ natBit q0 (n - k) ^^ div2kp1Carry k q0 n) <;>
      cases maj3 (natBit q0 n) (natBit q0 (n - k)) (div2kp1Carry k q0 n)
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
      exact decide_eq_false (by (clear * -; omega))
    · simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.mul_one]
      exact decide_eq_true (by (clear * -; omega))
    · simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.one_mul]
      exact decide_eq_false (by (clear * -; omega))
    · simp only [Bool.toNat_true, Nat.mul_one]
      exact decide_eq_true (by (clear * -; omega))

/-- Pure carry recurrence along `(Qprev, Aseg)` for `2^k + 1` banks. -/
private def carry2kp1Chain (qVal : Wire → Bool) : List Wire → List Wire → Bool → Bool
  | qp :: qps, a :: as, c0 => carry2kp1Chain qVal qps as (maj3 (qVal a) (qVal qp) c0)
  | _, _, c0 => c0

private def div2kp1StepProg (a qp : Wire) (cin : Option Wire) (coOpt : Option Wire) : Program :=
  match cin, coOpt with
  | none,    none    => [.CX qp a]
  | some ci, none    => [.CX qp a, .CX ci a]
  | none,    some co => [.CX qp a, .CCX a qp co]
  | some ci, some co => [.CX qp a, .CX ci a, .CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]

private theorem div2kp1StepProg_none_run (a qp : Wire) (cin : Option Wire)
    (haq : a ≠ qp) (hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp)
    (s : State) (m : List Bool) :
    run (div2kp1StepProg a qp cin none) m s =
      ⟨s.phase, writeBit s.basis a (s.basis a ^^ s.basis qp ^^ optBit cin s.basis)⟩ := by
  cases cin with
  | none =>
    simp [div2kp1StepProg, run, optBit]
  | some ci =>
    obtain ⟨hca, _⟩ := hci ci rfl
    simp only [div2kp1StepProg, run, optBit_some, writeBit_self, writeBit_of_ne _ _ hca]
    apply State.extensionality; · rfl
    · funext w; by_cases hw : w = a
      · subst hw; simp [writeBit_self]
      · simp [writeBit_of_ne _ _ hw]

private theorem div2kp1StepProg_some_run (a qp co : Wire) (cin : Option Wire)
    (haq : a ≠ qp) (hac : a ≠ co) (hqc : qp ≠ co)
    (hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ c ≠ co)
    (s : State) (m : List Bool) :
    let cinVal := optBit cin s.basis
    let aNew := s.basis a ^^ s.basis qp ^^ cinVal
    run (div2kp1StepProg a qp cin (some co)) m s =
      ⟨s.phase, writeBit (writeBit s.basis a aNew) co (s.basis co ^^ maj3 aNew (s.basis qp) cinVal)⟩ := by
  cases cin with
  | none =>
    simpa [div2kp1StepProg, optBit] using div2kp1_step_run a qp co none haq hac hqc hci s m
  | some ci =>
    simpa [div2kp1StepProg, optBit] using div2kp1_step_run a qp co (some ci) haq hac hqc hci s m

private theorem exactDiv2kp1BankAux_spec (qVal : Wire → Bool)
    (Qprev Aseg carries : List Wire) (cin cout : Option Wire)
    (hndA : (Aseg ++ carries ++ optL cin ++ optL cout).Nodup)
    (hAne : 1 ≤ Aseg.length)
    (hlen : Aseg.length ≤ Qprev.length)
    (hprior : ∀ j (hj : j < Aseg.length), Qprev[j] ∉ Aseg.drop j)
    (hqDisj : ∀ j (hj : j < Aseg.length), Qprev[j] ∉ carries ++ optL cin ++ optL cout)
    (hcsLen : Aseg.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hQinit : ∀ j (hj : j < Aseg.length), Qprev[j] ∉ Aseg → s.basis Qprev[j] = qVal Qprev[j])
    (hAinit : ∀ j (hj : j < Aseg.length),
      s.basis Aseg[j] =
        (qVal Aseg[j] ^^ qVal Qprev[j] ^^
          carry2kp1Chain qVal (Qprev.take j) (Aseg.take j) (optBit cin s.basis))) :
    let out := run (exactDiv2kp1BankAux Qprev Aseg carries cin cout) m s
    out.phase = s.phase ∧
    (∀ w ∈ Aseg, out.basis w = qVal w) ∧
    (∀ co, cout = some co →
      out.basis co = (s.basis co ^^ carry2kp1Chain qVal Qprev Aseg (optBit cin s.basis))) ∧
    ∀ q, q ∉ Aseg ++ optL cout → out.basis q = s.basis q := by
  induction Aseg generalizing Qprev carries cin s m with
  | nil => simp at hAne
  | cons a rest ih =>
    cases Qprev with
    | nil => simp at hlen
    | cons qp qps =>
      have hqp_not_A : qp ∉ a :: rest := by simpa using hprior 0 (by simp)
      have haq : a ≠ qp := fun h => hqp_not_A (by simp [h])
      have hqp_val : s.basis qp = qVal qp := hQinit 0 (by simp) hqp_not_A
      have ha_val : s.basis a = (qVal a ^^ qVal qp ^^ optBit cin s.basis) := by
        simpa [carry2kp1Chain] using hAinit 0 (by simp)
      have hqp_disj0 : qp ∉ carries ++ optL cin ++ optL cout := by simpa using hqDisj 0 (by simp)
      cases rest with
      | nil =>
        have hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ (∀ co, cout = some co → c ≠ co) := by
          intro c hc
          have h1 : c ≠ a := ne_of_nodup_count hndA (fun w => by
            simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have h2 : c ≠ qp := fun h => hqp_disj0 (by simp [hc, h])
          refine ⟨h1, h2, fun co hco => ne_of_nodup_count hndA (fun w => by
            simp only [hc, hco, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))⟩
        cases cout with
        | none =>
          have hunf : exactDiv2kp1BankAux (qp :: qps) [a] carries cin none =
              div2kp1StepProg a qp cin none := by cases cin <;> rfl
          rw [hunf, div2kp1StepProg_none_run a qp cin haq (fun c hc => ⟨(hci c hc).1, (hci c hc).2.1⟩) s m]
          refine ⟨rfl, fun w hw => ?_, (fun _ h => by cases h), fun q hq => ?_⟩
          · simp only [List.mem_singleton] at hw; subst hw
            dsimp only; rw [writeBit_self, ha_val, hqp_val]
            cases qVal w <;> cases qVal qp <;> cases optBit cin s.basis <;> rfl
          · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
            exact writeBit_of_ne _ _ hq
        | some co =>
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqc : qp ≠ co := fun h => hqp_disj0 (by simp [h])
          have hunf : exactDiv2kp1BankAux (qp :: qps) [a] carries cin (some co) =
              div2kp1StepProg a qp cin (some co) := by
            cases cin <;> rfl
          rw [hunf, div2kp1StepProg_some_run a qp co cin haq hac hqc
            (fun c hc => ⟨(hci c hc).1, (hci c hc).2.1, (hci c hc).2.2 co rfl⟩) s m]
          have haNew : (s.basis a ^^ s.basis qp ^^ optBit cin s.basis) = qVal a := by
            rw [ha_val, hqp_val]
            cases qVal a <;> cases qVal qp <;> cases optBit cin s.basis <;> rfl
          refine ⟨rfl, fun w hw => ?_, fun co' hco' => ?_, fun q hq => ?_⟩
          · simp only [List.mem_singleton] at hw; subst hw
            dsimp only; rw [writeBit_of_ne _ _ hac, writeBit_self, haNew]
          · cases hco'
            dsimp only; rw [writeBit_self, haNew, hqp_val]
            cases qps <;> simp [carry2kp1Chain]
          · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
            dsimp only; rw [writeBit_of_ne _ _ hq.2, writeBit_of_ne _ _ hq.1]
      | cons a' as =>
        cases carries with
        | nil => simp at hcsLen
        | cons co cs =>
          have hlen' : (a' :: as).length ≤ qps.length := by
            simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)
          have hco0 : s.basis co = false := hc0 co (by simp)
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqc : qp ≠ co := fun h => hqp_disj0 (by simp [h])
          have hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ c ≠ co := fun c hc =>
            ⟨ne_of_nodup_count hndA (fun w => by
              simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)),
             fun h => hqp_disj0 (by simp [hc, h]),
             ne_of_nodup_count hndA (fun w => by
              simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))⟩
          set bwd : Program :=
            match cin with
            | none => [.measureX co [] [.CZ a qp]]
            | some ci => [.measureX co [] [.CZ a qp, .CZ a ci, .CZ qp ci]]
          have hunf : exactDiv2kp1BankAux (qp :: qps) (a :: a' :: as) (co :: cs) cin cout =
              div2kp1StepProg a qp cin (some co) ++
              exactDiv2kp1BankAux qps (a' :: as) cs (some co) cout ++ bwd := by
            cases cin <;> (dsimp only [exactDiv2kp1BankAux, div2kp1StepProg, bwd]; simp only [List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (div2kp1StepProg a qp cin (some co))
            (exactDiv2kp1BankAux qps (a' :: as) cs (some co) cout) bwd m s
          rw [hrun]
          set s1 := run (div2kp1StepProg a qp cin (some co)) m1 s
          have haNew : (s.basis a ^^ s.basis qp ^^ optBit cin s.basis) = qVal a := by
            rw [ha_val, hqp_val]
            cases qVal a <;> cases qVal qp <;> cases optBit cin s.basis <;> rfl
          have hs1 : s1 = ⟨s.phase, writeBit (writeBit s.basis a (qVal a)) co
              (maj3 (qVal a) (qVal qp) (optBit cin s.basis))⟩ := by
            dsimp only [s1]
            rw [div2kp1StepProg_some_run a qp co cin haq hac hqc hci s m1, haNew, hqp_val, hco0, Bool.false_xor]
          have hndNext : ((a' :: as) ++ cs ++ optL (some co) ++ optL cout).Nodup :=
            nodup_of_count_le hndA (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hpriorNext : ∀ j (hj : j < (a' :: as).length), qps[j] ∉ (a' :: as).drop j := by
            intro j hj
            have hp := hprior (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
            simpa using hp
          have hqDisjNext : ∀ j (hj : j < (a' :: as).length), qps[j] ∉ cs ++ optL (some co) ++ optL cout := by
            intro j hj hm
            have hd := hqDisj (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
            simp only [List.getElem_cons_succ, List.mem_append, optL_some, List.mem_singleton] at hd hm
            rcases hm with (hm | heq) | hm
            · exact hd (Or.inl (Or.inl (List.mem_cons_of_mem _ hm)))
            · exact hd (Or.inl (Or.inl (heq ▸ List.mem_cons_self)))
            · exact hd (Or.inr hm)
          have hcs1 : AllZero cs s1.basis := fun w hw => by
            have hwa : w ≠ a := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            have hwc : w ≠ co := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa]
            exact hc0 w (List.mem_cons_of_mem _ hw)
          have hQinitNext : ∀ j (hj : j < (a' :: as).length),
              qps[j] ∉ a' :: as → s1.basis qps[j] = qVal qps[j] := by
            intro j hj hnot
            have hqne_co : qps[j] ≠ co := fun h => hqDisjNext j hj (by simp [h])
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hqne_co]
            by_cases hqa : qps[j] = a
            · rw [hqa, writeBit_self]
            · rw [writeBit_of_ne _ _ hqa]
              have hq_not_all : qps[j] ∉ a :: a' :: as := by simp [hqa, hnot]
              simpa using hQinit (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) hq_not_all
          have hAinitNext : ∀ j (hj : j < (a' :: as).length),
              s1.basis (a' :: as)[j] =
                (qVal (a' :: as)[j] ^^ qVal qps[j] ^^
                  carry2kp1Chain qVal (qps.take j) ((a' :: as).take j) (optBit (some co) s1.basis)) := by
            intro j hj
            have hwa : (a' :: as)[j] ≠ a := by
              intro h
              have hcnt := List.nodup_iff_count.mp hndA a
              have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem hj)
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt h1; (clear * - h1 hcnt; omega)
            have hwc : (a' :: as)[j] ≠ co := by
              intro h
              have hcnt := List.nodup_iff_count.mp hndA co
              have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem hj)
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt h1; (clear * - h1 hcnt; omega)
            rw [hs1]; dsimp only
            rw [writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa, optBit_some, writeBit_self]
            have h0 := hAinit (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
            simpa [carry2kp1Chain] using h0
          set s2 := run (exactDiv2kp1BankAux qps (a' :: as) cs (some co) cout) m2 s1
          have hrec := ih qps cs (some co) hndNext (by simp) hlen'
            hpriorNext hqDisjNext (by simp only [List.length_cons] at hcsLen ⊢; (clear * - hcsLen; omega))
            s1 m2 hcs1 hQinitNext hAinitNext
          have ha_not_rec : a ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hco_not_rec : co ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqp_not_rec : qp ∉ (a' :: as) ++ optL cout := fun hm => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hqp_not_A (List.mem_cons_of_mem _ hm)
            · exact hqp_disj0 (by simp [hm])
          have hs2_a : s2.basis a = qVal a := by
            rw [hrec.2.2.2 a ha_not_rec, hs1]; dsimp only; rw [writeBit_of_ne _ _ hac, writeBit_self]
          have hs2_qp : s2.basis qp = qVal qp := by
            rw [hrec.2.2.2 qp hqp_not_rec, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ haq.symm, hqp_val]
          have hs2_co : s2.basis co = maj3 (qVal a) (qVal qp) (optBit cin s.basis) := by
            rw [hrec.2.2.2 co hco_not_rec, hs1]; dsimp only; rw [writeBit_self]
          have hbwd_run : run bwd m3 s2 = ⟨s2.phase, writeBit s2.basis co false⟩ := by
            cases cin with
            | none =>
              have hco_and : s2.basis co = (s2.basis a && s2.basis qp) := by
                rw [hs2_co, hs2_a, hs2_qp, optBit_none, maj3]
                cases qVal a <;> cases qVal qp <;> rfl
              exact measureX_and_peel' a qp co hac hqc s2 m3 hco_and
            | some ci =>
              have hci_not_rec : ci ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
                simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
              have hs2_ci : s2.basis ci = s.basis ci := by
                rw [hrec.2.2.2 ci hci_not_rec, hs1]; dsimp only
                rw [writeBit_of_ne _ _ (hci ci rfl).2.2, writeBit_of_ne _ _ (hci ci rfl).1]
              have hco_maj : s2.basis co = maj3 (s2.basis a) (s2.basis qp) (s2.basis ci) := by
                rw [hs2_co, hs2_a, hs2_qp, hs2_ci, optBit_some]
              exact measureX_maj_peel' a qp ci co hac hqc (hci ci rfl).2.2 s2 m3 hco_maj
          rw [hbwd_run]
          refine ⟨hrec.1.trans (by rw [hs1]), fun w hw => ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw
            · dsimp only; rw [writeBit_of_ne _ _ hac, hs2_a]
            · have hwc : w ≠ co := fun h => hco_not_rec (h ▸ List.mem_append_left _ hw)
              dsimp only; rw [writeBit_of_ne _ _ hwc]; exact hrec.2.1 w hw
          · have hne : cOut ≠ co := fun h => hco_not_rec (by simp [hcOut, h])
            have hneA : cOut ≠ a := fun h => ha_not_rec (by simp [hcOut, h])
            dsimp only; rw [writeBit_of_ne _ _ hne, hrec.2.2.1 cOut hcOut, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hne, writeBit_of_ne _ _ hneA, optBit_some, writeBit_self]
            rfl
          · simp only [List.cons_append, List.mem_cons, not_or] at hq
            have hq_not_rec : q ∉ (a' :: as) ++ optL cout := by
              simp only [List.cons_append, List.mem_cons, not_or]
              exact hq.2
            by_cases hqc' : q = co
            · subst hqc'; dsimp only; rw [writeBit_self, hco0]
            · dsimp only
              rw [writeBit_of_ne _ _ hqc', hrec.2.2.2 q hq_not_rec, hs1]; dsimp only
              rw [writeBit_of_ne _ _ hqc', writeBit_of_ne _ _ hq.1]

/-- Helper for the carry-compute-only step in `exactMul2kp1BankAux`. -/
private def mul2kp1CarryProg (a qp co : Wire) (cin : Option Wire) : Program :=
  match cin with
  | none    => [.CCX a qp co]
  | some ci => [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]

private theorem mul2kp1CarryProg_run (a qp co : Wire) (cin : Option Wire)
    (haq : a ≠ qp) (hac : a ≠ co) (hqc : qp ≠ co)
    (hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ c ≠ co)
    (s : State) (m : List Bool) :
    run (mul2kp1CarryProg a qp co cin) m s =
      ⟨s.phase, writeBit s.basis co (s.basis co ^^ maj3 (s.basis a) (s.basis qp) (optBit cin s.basis))⟩ := by
  cases cin with
  | none =>
    simp only [mul2kp1CarryProg, run, optBit_none, maj3]
    apply State.extensionality; · rfl
    · funext w; by_cases hw : w = co
      · subst hw; simp only [writeBit_self]
        cases s.basis w <;> cases s.basis a <;> cases s.basis qp <;> rfl
      · simp [writeBit_of_ne _ _ hw]
  | some ci =>
    obtain ⟨hca, hcq, hcc⟩ := hci ci rfl
    simp only [mul2kp1CarryProg, run, optBit_some, maj3, writeBit_self,
      writeBit_of_ne _ _ haq, writeBit_of_ne _ _ haq.symm,
      writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hac.symm,
      writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hqc.symm,
      writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
      writeBit_of_ne _ _ hcq, writeBit_of_ne _ _ hcq.symm,
      writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hcc.symm]
    apply State.extensionality; · rfl
    · funext w
      by_cases hw1 : w = co
      · subst hw1
        simp only [writeBit_self, writeBit_of_ne _ _ hac.symm,
          writeBit_of_ne _ _ hqc.symm, writeBit_of_ne _ _ hcc.symm]
        cases s.basis a <;> cases s.basis qp <;> cases s.basis ci <;> cases s.basis w <;> rfl
      · by_cases hw2 : w = a
        · subst hw2
          simp only [writeBit_self, writeBit_of_ne _ _ hw1, writeBit_of_ne _ _ haq]
          cases s.basis w <;> cases s.basis ci <;> rfl
        · by_cases hw3 : w = qp
          · subst hw3
            simp only [writeBit_self, writeBit_of_ne _ _ hw1, writeBit_of_ne _ _ hw2]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp [writeBit_of_ne _ _ hw1, writeBit_of_ne _ _ hw2, writeBit_of_ne _ _ hw3]

private theorem exactMul2kp1BankAux_spec (qVal : Wire → Bool)
    (Qprev Aseg carries : List Wire) (cin cout : Option Wire)
    (hndA : (Aseg ++ carries ++ optL cin ++ optL cout).Nodup)
    (hAne : 1 ≤ Aseg.length)
    (hlen : Aseg.length ≤ Qprev.length)
    (hprior : ∀ j (hj : j < Aseg.length), Qprev[j] ∉ Aseg.drop j)
    (hqDisj : ∀ j (hj : j < Aseg.length), Qprev[j] ∉ carries ++ optL cin ++ optL cout)
    (hcsLen : Aseg.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hQinit : ∀ j (hj : j < Aseg.length), s.basis Qprev[j] = qVal Qprev[j])
    (hAinit : ∀ w ∈ Aseg, s.basis w = qVal w) :
    let out := run (exactMul2kp1BankAux Qprev Aseg carries cin cout) m s
    out.phase = s.phase ∧
    (∀ j (hj : j < Aseg.length),
      out.basis Aseg[j] =
        (qVal Aseg[j] ^^ qVal Qprev[j] ^^
          carry2kp1Chain qVal (Qprev.take j) (Aseg.take j) (optBit cin s.basis))) ∧
    (∀ co, cout = some co →
      out.basis co = (s.basis co ^^ carry2kp1Chain qVal Qprev Aseg (optBit cin s.basis))) ∧
    ∀ q, q ∉ Aseg ++ optL cout → out.basis q = s.basis q := by
  induction Aseg generalizing Qprev carries cin s m with
  | nil => simp at hAne
  | cons a rest ih =>
    cases Qprev with
    | nil => simp at hlen
    | cons qp qps =>
      have hqp_not_A : qp ∉ a :: rest := by simpa using hprior 0 (by simp)
      have haq : a ≠ qp := fun h => hqp_not_A (by simp [h])
      have hqp_val : s.basis qp = qVal qp := by simpa using hQinit 0 (by simp)
      have ha_val : s.basis a = qVal a := hAinit a (by simp)
      have hqp_disj0 : qp ∉ carries ++ optL cin ++ optL cout := by simpa using hqDisj 0 (by simp)
      cases rest with
      | nil =>
        have hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ (∀ co, cout = some co → c ≠ co) := by
          intro c hc
          refine ⟨ne_of_nodup_count hndA (fun w => by
              simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)),
            fun h => hqp_disj0 (by simp [hc, h]),
            fun co hco => ne_of_nodup_count hndA (fun w => by
              simp only [hc, hco, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))⟩
        set bwd : Program := [.CX qp a] ++ (match cin with | some ci => [.CX ci a] | none => [])
        cases cout with
        | none =>
          have hunf : exactMul2kp1BankAux (qp :: qps) [a] carries cin none =
              div2kp1StepProg a qp cin none := by
            cases cin <;> simp [exactMul2kp1BankAux, div2kp1StepProg]
          rw [hunf, div2kp1StepProg_none_run a qp cin haq (fun c hc => ⟨(hci c hc).1, (hci c hc).2.1⟩) s m]
          refine ⟨rfl, fun j hj => ?_, (fun _ h => by cases h), fun q hq => ?_⟩
          · have hj0 : j = 0 := by simp at hj; (clear * - hj; omega)
            subst hj0; simp only [List.getElem_cons_zero]
            rw [writeBit_self, ha_val, hqp_val]; simp [carry2kp1Chain]
          · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
            exact writeBit_of_ne _ _ hq
        | some co =>
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqc : qp ≠ co := fun h => hqp_disj0 (by simp [h])
          have hunf : exactMul2kp1BankAux (qp :: qps) [a] carries cin (some co) =
              mul2kp1CarryProg a qp co cin ++ div2kp1StepProg a qp cin none := by
            cases cin <;> simp [exactMul2kp1BankAux, mul2kp1CarryProg, div2kp1StepProg]
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, hrun⟩ := run_append2 (mul2kp1CarryProg a qp co cin)
            (div2kp1StepProg a qp cin none) m s
          rw [hrun]
          set s1 := run (mul2kp1CarryProg a qp co cin) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis co
              (s.basis co ^^ maj3 (qVal a) (qVal qp) (optBit cin s.basis))⟩ := by
            dsimp only [s1]
            rw [mul2kp1CarryProg_run a qp co cin haq hac hqc
              (fun c hc => ⟨(hci c hc).1, (hci c hc).2.1, (hci c hc).2.2 co rfl⟩) s m1,
              ha_val, hqp_val]
          have hs2 := div2kp1StepProg_none_run a qp cin haq
            (fun c hc => ⟨(hci c hc).1, (hci c hc).2.1⟩) s1 m2
          rw [hs2]
          have hci1 : optBit cin s1.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci => rw [optBit_some, optBit_some, hs1]; exact writeBit_of_ne _ _ ((hci ci rfl).2.2 co rfl)
          refine ⟨by rw [hs1], fun j hj => ?_, fun co' hco' => ?_, fun q hq => ?_⟩
          · have hj0 : j = 0 := by simp at hj; (clear * - hj; omega)
            subst hj0; simp only [List.getElem_cons_zero]
            rw [writeBit_self, hci1, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hqc, ha_val, hqp_val]
            simp [carry2kp1Chain]
          · cases hco'; dsimp only; rw [writeBit_of_ne _ _ hac.symm, hs1]; dsimp only
            rw [writeBit_self]
            cases qps <;> simp [carry2kp1Chain]
          · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
            dsimp only; rw [writeBit_of_ne _ _ hq.1, hs1]; exact writeBit_of_ne _ _ hq.2
      | cons a' as =>
        cases carries with
        | nil => simp at hcsLen
        | cons co cs =>
          have hlen' : (a' :: as).length ≤ qps.length := by
            simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)
          have hco0 : s.basis co = false := hc0 co (by simp)
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqc : qp ≠ co := fun h => hqp_disj0 (by simp [h])
          have hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ c ≠ co := fun c hc =>
            ⟨ne_of_nodup_count hndA (fun w => by
              simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)),
             fun h => hqp_disj0 (by simp [hc, h]),
             ne_of_nodup_count hndA (fun w => by
              simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))⟩
          set measP : Program :=
            match cin with
            | none => [.measureX co [] [.CZ a qp]]
            | some ci => [.measureX co [] [.CZ a qp, .CZ a ci, .CZ qp ci]]
          have hunf : exactMul2kp1BankAux (qp :: qps) (a :: a' :: as) (co :: cs) cin cout =
              mul2kp1CarryProg a qp co cin ++
              exactMul2kp1BankAux qps (a' :: as) cs (some co) cout ++
              measP ++ div2kp1StepProg a qp cin none := by
            cases cin <;> (dsimp only [exactMul2kp1BankAux, mul2kp1CarryProg, div2kp1StepProg, measP]; simp only [List.append_assoc, List.nil_append, List.append_nil, List.cons_append])
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4 (mul2kp1CarryProg a qp co cin)
            (exactMul2kp1BankAux qps (a' :: as) cs (some co) cout) measP
            (div2kp1StepProg a qp cin none) m s
          rw [hrun]
          set s1 := run (mul2kp1CarryProg a qp co cin) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis co (maj3 (qVal a) (qVal qp) (optBit cin s.basis))⟩ := by
            dsimp only [s1]
            rw [mul2kp1CarryProg_run a qp co cin haq hac hqc hci s m1, ha_val, hqp_val, hco0, Bool.false_xor]
          have hndNext : ((a' :: as) ++ cs ++ optL (some co) ++ optL cout).Nodup :=
            nodup_of_count_le hndA (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hpriorNext : ∀ j (hj : j < (a' :: as).length), qps[j] ∉ (a' :: as).drop j := fun j hj => by
            simpa using hprior (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
          have hqDisjNext : ∀ j (hj : j < (a' :: as).length), qps[j] ∉ cs ++ optL (some co) ++ optL cout := by
            intro j hj hm
            have hd := hqDisj (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
            simp only [List.getElem_cons_succ, List.mem_append, optL_some, List.mem_singleton] at hd hm
            rcases hm with (hm | heq) | hm
            · exact hd (Or.inl (Or.inl (List.mem_cons_of_mem _ hm)))
            · exact hd (Or.inl (Or.inl (heq ▸ List.mem_cons_self)))
            · exact hd (Or.inr hm)
          have hcs1 : AllZero cs s1.basis := fun w hw => by
            have hwc : w ≠ co := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]
            exact hc0 w (List.mem_cons_of_mem _ hw)
          have hQinitNext : ∀ j (hj : j < (a' :: as).length), s1.basis qps[j] = qVal qps[j] := fun j hj => by
            have hwc : qps[j] ≠ co := fun h => hqDisjNext j hj (by simp [h])
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]
            simpa using hQinit (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
          have hAinitNext : ∀ w ∈ a' :: as, s1.basis w = qVal w := fun w hw => by
            have hwc : w ≠ co := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt h1; (clear * - h1 hcnt; omega)
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]
            exact hAinit w (List.mem_cons_of_mem _ hw)
          set s2 := run (exactMul2kp1BankAux qps (a' :: as) cs (some co) cout) m2 s1
          have hrec := ih qps cs (some co) hndNext (by simp) hlen'
            hpriorNext hqDisjNext (by simp only [List.length_cons] at hcsLen ⊢; (clear * - hcsLen; omega))
            s1 m2 hcs1 hQinitNext hAinitNext
          have ha_not_rec : a ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hco_not_rec : co ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqp_not_rec : qp ∉ (a' :: as) ++ optL cout := fun hm => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hqp_not_A (List.mem_cons_of_mem _ hm)
            · exact hqp_disj0 (by simp [hm])
          have hs2_a : s2.basis a = qVal a := by
            rw [hrec.2.2.2 a ha_not_rec, hs1]; dsimp only; rw [writeBit_of_ne _ _ hac, ha_val]
          have hs2_qp : s2.basis qp = qVal qp := by
            rw [hrec.2.2.2 qp hqp_not_rec, hs1]; dsimp only; rw [writeBit_of_ne _ _ hqc, hqp_val]
          have hs2_co : s2.basis co = maj3 (qVal a) (qVal qp) (optBit cin s.basis) := by
            rw [hrec.2.2.2 co hco_not_rec, hs1]; dsimp only; rw [writeBit_self]
          set s3 := run measP m3 s2
          have hs3 : s3 = ⟨s2.phase, writeBit s2.basis co false⟩ := by
            dsimp only [s3, measP]
            cases cin with
            | none =>
              have hco_and : s2.basis co = (s2.basis a && s2.basis qp) := by
                rw [hs2_co, hs2_a, hs2_qp, optBit_none, maj3]
                cases qVal a <;> cases qVal qp <;> rfl
              exact measureX_and_peel' a qp co hac hqc s2 m3 hco_and
            | some ci =>
              have hci_not_rec : ci ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
                simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
              have hs2_ci : s2.basis ci = s.basis ci := by
                rw [hrec.2.2.2 ci hci_not_rec, hs1]; exact writeBit_of_ne _ _ (hci ci rfl).2.2
              have hco_maj : s2.basis co = maj3 (s2.basis a) (s2.basis qp) (s2.basis ci) := by
                rw [hs2_co, hs2_a, hs2_qp, hs2_ci, optBit_some]
              exact measureX_maj_peel' a qp ci co hac hqc (hci ci rfl).2.2 s2 m3 hco_maj
          have hci3 : optBit cin s3.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci =>
              have hci_not_rec : ci ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
                simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
              rw [optBit_some, optBit_some, hs3]; dsimp only
              rw [writeBit_of_ne _ _ (hci ci rfl).2.2, hrec.2.2.2 ci hci_not_rec, hs1]
              exact writeBit_of_ne _ _ (hci ci rfl).2.2
          rw [div2kp1StepProg_none_run a qp cin haq (fun c hc => ⟨(hci c hc).1, (hci c hc).2.1⟩) s3 m4]
          refine ⟨by rw [hs3, hrec.1, hs1], fun j hj => ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
          · cases j with
            | zero =>
              simp only [List.getElem_cons_zero]
              rw [writeBit_self, hci3, hs3]; dsimp only
              rw [writeBit_of_ne _ _ hac, writeBit_of_ne _ _ hqc, hs2_a, hs2_qp]
              simp [carry2kp1Chain]
            | succ k =>
              have hk : k < (a' :: as).length := by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)
              have hwa : (a' :: as)[k] ≠ a := fun h => ha_not_rec (h ▸ List.mem_append_left _ (List.getElem_mem hk))
              have hwc : (a' :: as)[k] ≠ co := fun h => hco_not_rec (h ▸ List.mem_append_left _ (List.getElem_mem hk))
              simp only [List.getElem_cons_succ]
              rw [writeBit_of_ne _ _ hwa, hs3]; dsimp only
              rw [writeBit_of_ne _ _ hwc, hrec.2.1 k hk, hs1]; dsimp only
              rw [optBit_some, writeBit_self]
              rfl
          · have hneA : cOut ≠ a := fun h => ha_not_rec (by simp [hcOut, h])
            have hneC : cOut ≠ co := fun h => hco_not_rec (by simp [hcOut, h])
            dsimp only; rw [writeBit_of_ne _ _ hneA, hs3]; dsimp only
            rw [writeBit_of_ne _ _ hneC, hrec.2.2.1 cOut hcOut, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hneC, optBit_some, writeBit_self]
            rfl
          · simp only [List.cons_append, List.mem_cons, not_or] at hq
            have hq_not_rec : q ∉ (a' :: as) ++ optL cout := by
              simp only [List.cons_append, List.mem_cons, not_or]; exact hq.2
            dsimp only; rw [writeBit_of_ne _ _ hq.1, hs3]; dsimp only
            by_cases hqc' : q = co
            · subst hqc'; rw [writeBit_self, hco0]
            · rw [writeBit_of_ne _ _ hqc', hrec.2.2.2 q hq_not_rec, hs1]; exact writeBit_of_ne _ _ hqc'

private theorem carry2kp1Chain_eq_carry {A : List Wire} (hnd : A.Nodup) (k q0 lo : Nat)
    (hk : 1 ≤ k) (hkl : k ≤ lo) :
    ∀ len, lo + len ≤ A.length →
      carry2kp1Chain (wireTarget A q0) ((A.drop (lo - k)).take len) (slice A lo (lo + len))
        (div2kp1Carry k q0 lo) = div2kp1Carry k q0 (lo + len) := by
  intro len
  induction len generalizing lo with
  | zero =>
    intro _
    simp [slice, carry2kp1Chain]
  | succ m ih =>
    intro hle
    have h1 : lo < A.length := by (clear * - hle; omega)
    have h2 : lo - k < A.length := by (clear * - hle; omega)
    have hdrop : (A.drop (lo - k)).take (m + 1) = A[lo - k] :: (A.drop (lo + 1 - k)).take m := by
      have hd : A.drop (lo - k) = A[lo - k] :: A.drop (lo - k + 1) := List.drop_eq_getElem_cons h2
      rw [hd, List.take_succ_cons, show lo - k + 1 = lo + 1 - k by (clear * - hkl; omega)]
    have hslice : slice A lo (lo + (m + 1)) = A[lo] :: slice A (lo + 1) (lo + 1 + m) := by
      unfold slice
      rw [show lo + (m + 1) - lo = m + 1 by (clear * -; omega), show lo + 1 + m - (lo + 1) = m by (clear * -; omega),
          List.drop_eq_getElem_cons h1, List.take_succ_cons]
    rw [hdrop, hslice]
    simp only [carry2kp1Chain, wireTarget_getElem hnd q0 lo h1, wireTarget_getElem hnd q0 (lo - k) h2]
    rw [← (div2kp1_step_bits k q0 lo hkl).2]
    have hrec := ih (lo + 1) (by (clear * - hkl; omega)) (by (clear * - hle; omega))
    simpa only [show lo + 1 + m = lo + (m + 1) by (clear * -; omega)] using hrec

private theorem carry2kp1Chain_drop_eq {A : List Wire} (hnd : A.Nodup) (k q0 lo hi : Nat)
    (hk : 1 ≤ k) (hkl : k ≤ lo) (hlo : lo ≤ hi) (hhi : hi ≤ A.length) :
    carry2kp1Chain (wireTarget A q0) (A.drop (lo - k)) (slice A lo hi) (div2kp1Carry k q0 lo) =
      div2kp1Carry k q0 hi := by
  have htake : ∀ (Q B : List Wire) (c0 : Bool), B.length ≤ Q.length →
      carry2kp1Chain (wireTarget A q0) Q B c0 =
      carry2kp1Chain (wireTarget A q0) (Q.take B.length) B c0 := by
    intro Q B
    induction B generalizing Q with
    | nil => intro c0 _; cases Q <;> simp [carry2kp1Chain]
    | cons b bs ih =>
      intro c0 hle
      cases Q with
      | nil => simp at hle
      | cons q qs =>
        simp only [List.length_cons, List.take_succ_cons, carry2kp1Chain]
        exact ih qs _ (by simp only [List.length_cons] at hle; (clear * - hle; omega))
  have hlenB : (slice A lo hi).length = hi - lo := slice_length_of_le A lo hi hhi
  rw [htake _ _ _ (by simp only [List.length_drop, hlenB]; (clear * - hhi; omega)), hlenB]
  have heq : lo + (hi - lo) = hi := by (clear * - hlo; omega)
  have h := carry2kp1Chain_eq_carry hnd k q0 lo hk hkl (hi - lo) (by (clear * - hhi hlo; omega))
  simpa only [heq] using h

private theorem exactDiv2kp1Bank_spec (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire)
    (hnd : (A ++ carries ++ optL cin ++ optL cout).Nodup)
    (hk : 1 ≤ k) (hkl : k ≤ lo) (hlo : lo < hi) (hhi : hi ≤ A.length)
    (hcsLen : hi - lo - 1 ≤ carries.length)
    (q0 : Nat) (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hCin : optBit cin s.basis = div2kp1Carry k q0 lo)
    (hLow : ∀ i (hi' : i < lo), s.basis A[i] = natBit q0 i)
    (hSeg : ∀ i (h1 : lo ≤ i) (h2 : i < hi), s.basis A[i] = natBit ((2 ^ k + 1) * q0) i) :
    let out := run (exactDiv2kp1Bank A k lo hi carries cin cout) m s
    out.phase = s.phase ∧
    (∀ i (h1 : lo ≤ i) (h2 : i < hi), out.basis A[i] = natBit q0 i) ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ div2kp1Carry k q0 hi)) ∧
    ∀ q, q ∉ slice A lo hi ++ optL cout → out.basis q = s.basis q := by
  have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hSlen : (slice A lo hi).length = hi - lo := slice_length_of_le A lo hi hhi
  have hndA : (slice A lo hi ++ carries ++ optL cin ++ optL cout).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := count_slice_le A lo hi w
      simp only [List.count_append]; (clear * - h1; omega))
  have hQlen : (slice A lo hi).length ≤ (A.drop (lo - k)).length := by
    simp only [hSlen, List.length_drop]; (clear * - hhi; omega)
  have hSget : ∀ j (hj : j < (slice A lo hi).length), (slice A lo hi)[j] = A[lo + j] := fun j hj => by
    unfold slice; simp
  have hQget : ∀ j (hj : j < (A.drop (lo - k)).length),
      (A.drop (lo - k))[j] = A[lo - k + j]'(by simp only [List.length_drop] at hj; (clear * - hj; omega)) := fun j hj => by
    simp
  have hprior : ∀ j (hj : j < (slice A lo hi).length), (A.drop (lo - k))[j] ∉ (slice A lo hi).drop j := by
    intro j hj hm
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hm
    have hjQ : j < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    have hidx1 : lo - k + j < A.length := by (clear * - hSlen hhi hj; omega)
    have hidx2 : lo + (j + t) < A.length := by simp only [List.length_drop, hSlen] at ht; (clear * - hhi ht; omega)
    have hget1 : (A.drop (lo - k))[j] = A[lo - k + j] := by simp
    have hget2 : ((slice A lo hi).drop j)[t] = A[lo + (j + t)] := by
      simp [slice, Nat.add_assoc]
    rw [hget1, hget2] at hteq
    have heq := (List.Nodup.getElem_inj_iff hAnd).mp hteq
    (clear * - heq hk hkl; omega)
  have hqDisj : ∀ j (hj : j < (slice A lo hi).length),
      (A.drop (lo - k))[j] ∉ carries ++ optL cin ++ optL cout := by
    intro j hj hm
    have hjQ : j < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    have hmemA : (A.drop (lo - k))[j] ∈ A := List.mem_of_mem_drop (List.getElem_mem hjQ)
    have hcnt := List.nodup_iff_count.mp hnd (A.drop (lo - k))[j]
    have h1 := List.count_pos_iff.mpr hmemA
    have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2; (clear * - h1 h2 hcnt; omega)
  have hQinit : ∀ j (hj : j < (slice A lo hi).length),
      (A.drop (lo - k))[j] ∉ slice A lo hi →
      s.basis (A.drop (lo - k))[j] = wireTarget A q0 (A.drop (lo - k))[j] := by
    intro j hj hnot
    have hjQ : j < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    have hidx : lo - k + j < A.length := by (clear * - hSlen hhi hj; omega)
    have hlt_lo : lo - k + j < lo := by
      by_contra hge
      have ht : lo - k + j - lo < (slice A lo hi).length := by (clear * - hj; omega)
      apply hnot
      have hmem : (slice A lo hi)[lo - k + j - lo] ∈ slice A lo hi := List.getElem_mem ht
      have heq : (slice A lo hi)[lo - k + j - lo] = (A.drop (lo - k))[j] := by
        rw [hSget, hQget]; congr 1; (clear * - hge; omega)
      exact heq ▸ hmem
    rw [hQget j hjQ, hLow (lo - k + j) hlt_lo, wireTarget_getElem hAnd q0 (lo - k + j) hidx]
  have hAinit : ∀ j (hj : j < (slice A lo hi).length),
      s.basis (slice A lo hi)[j] =
        (wireTarget A q0 (slice A lo hi)[j] ^^ wireTarget A q0 (A.drop (lo - k))[j] ^^
          carry2kp1Chain (wireTarget A q0) ((A.drop (lo - k)).take j) ((slice A lo hi).take j)
            (optBit cin s.basis)) := by
    intro j hj
    have hjQ : j < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    have hidx1 : lo + j < A.length := by (clear * - hSlen hhi hj; omega)
    have hidx2 : lo - k + j < A.length := by (clear * - hSlen hhi hj; omega)
    rw [hSget j hj, hQget j hjQ, wireTarget_getElem hAnd q0 (lo + j) hidx1,
        wireTarget_getElem hAnd q0 (lo - k + j) hidx2, hCin]
    have htk : (slice A lo hi).take j = slice A lo (lo + j) := by
      unfold slice; rw [List.take_take, Nat.min_eq_left (by (clear * - hSlen hj; omega)), show lo + j - lo = j by (clear * -; omega)]
    rw [htk, carry2kp1Chain_eq_carry hAnd k q0 lo hk hkl j (by (clear * - hSlen hhi hj; omega)),
        hSeg (lo + j) (by (clear * -; omega)) (by (clear * - hSlen hj; omega))]
    have hst := (div2kp1_step_bits k q0 (lo + j) (by (clear * - hkl; omega))).1
    rw [show lo + j - k = lo - k + j by (clear * - hkl; omega)] at hst
    exact hst
  have haux := exactDiv2kp1BankAux_spec (wireTarget A q0) (A.drop (lo - k)) (slice A lo hi)
    carries cin cout hndA (by (clear * - hSlen hlo; omega)) hQlen hprior hqDisj (by (clear * - hSlen hcsLen; omega)) s m hc0 hQinit hAinit
  dsimp only [exactDiv2kp1Bank]
  refine ⟨haux.1, fun i h1 h2 => ?_, fun co hco => ?_, haux.2.2.2⟩
  · have hmem : A[i] ∈ slice A lo hi := by
      have hj : i - lo < (slice A lo hi).length := by (clear * - h2 hSlen hlo; omega)
      have heq : (slice A lo hi)[i - lo] = A[i] := by rw [hSget]; congr 1; (clear * - h1; omega)
      exact heq ▸ List.getElem_mem hj
    rw [haux.2.1 A[i] hmem, wireTarget_getElem hAnd q0 i (by (clear * - h2 hhi; omega))]
  · rw [haux.2.2.1 co hco, hCin, carry2kp1Chain_drop_eq hAnd k q0 lo hi hk hkl (by (clear * - hlo; omega)) hhi]

private theorem exactMul2kp1Bank_spec (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire)
    (hnd : (A ++ carries ++ optL cin ++ optL cout).Nodup)
    (hk : 1 ≤ k) (hkl : k ≤ lo) (hlo : lo < hi) (hhi : hi ≤ A.length)
    (hcsLen : hi - lo - 1 ≤ carries.length)
    (q0 : Nat) (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hCin : optBit cin s.basis = div2kp1Carry k q0 lo)
    (hInit : ∀ i (hi' : i < hi), s.basis A[i] = natBit q0 i) :
    let out := run (exactMul2kp1Bank A k lo hi carries cin cout) m s
    out.phase = s.phase ∧
    (∀ i (h1 : lo ≤ i) (h2 : i < hi), out.basis A[i] = natBit ((2 ^ k + 1) * q0) i) ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ div2kp1Carry k q0 hi)) ∧
    ∀ q, q ∉ slice A lo hi ++ optL cout → out.basis q = s.basis q := by
  have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hSlen : (slice A lo hi).length = hi - lo := slice_length_of_le A lo hi hhi
  have hndA : (slice A lo hi ++ carries ++ optL cin ++ optL cout).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 := count_slice_le A lo hi w
      simp only [List.count_append]; (clear * - h1; omega))
  have hQlen : (slice A lo hi).length ≤ (A.drop (lo - k)).length := by
    simp only [hSlen, List.length_drop]; (clear * - hhi; omega)
  have hSget : ∀ j (hj : j < (slice A lo hi).length), (slice A lo hi)[j] = A[lo + j] := fun j hj => by
    unfold slice; simp
  have hQget : ∀ j (hj : j < (A.drop (lo - k)).length),
      (A.drop (lo - k))[j] = A[lo - k + j]'(by simp only [List.length_drop] at hj; (clear * - hj; omega)) := fun j hj => by
    simp
  have hprior : ∀ j (hj : j < (slice A lo hi).length), (A.drop (lo - k))[j] ∉ (slice A lo hi).drop j := by
    intro j hj hm
    obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hm
    have hidx1 : lo - k + j < A.length := by (clear * - hSlen hhi hj; omega)
    have hidx2 : lo + (j + t) < A.length := by simp only [List.length_drop, hSlen] at ht; (clear * - hhi ht; omega)
    have hget1 : (A.drop (lo - k))[j] = A[lo - k + j] := by simp
    have hget2 : ((slice A lo hi).drop j)[t] = A[lo + (j + t)] := by simp [slice, Nat.add_assoc]
    rw [hget1, hget2] at hteq
    have heq := (List.Nodup.getElem_inj_iff hAnd).mp hteq; (clear * - heq hk hkl; omega)
  have hqDisj : ∀ j (hj : j < (slice A lo hi).length),
      (A.drop (lo - k))[j] ∉ carries ++ optL cin ++ optL cout := by
    intro j hj hm
    have hjQ : j < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    have hmemA : (A.drop (lo - k))[j] ∈ A := List.mem_of_mem_drop (List.getElem_mem hjQ)
    have hcnt := List.nodup_iff_count.mp hnd (A.drop (lo - k))[j]
    have h1 := List.count_pos_iff.mpr hmemA
    have h2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt h2; (clear * - h1 h2 hcnt; omega)
  have hQinit : ∀ j (hj : j < (slice A lo hi).length),
      s.basis (A.drop (lo - k))[j] = wireTarget A q0 (A.drop (lo - k))[j] := fun j hj => by
    have hjQ : j < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    rw [hQget j hjQ, hInit (lo - k + j) (by (clear * - hSlen hj; omega)), wireTarget_getElem hAnd q0 (lo - k + j) (by (clear * - hSlen hhi hj; omega))]
  have hAinit : ∀ w ∈ slice A lo hi, s.basis w = wireTarget A q0 w := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    rw [hSget j hj, hInit (lo + j) (by (clear * - hSlen hj; omega)), wireTarget_getElem hAnd q0 (lo + j) (by (clear * - hSlen hhi hj; omega))]
  have haux := exactMul2kp1BankAux_spec (wireTarget A q0) (A.drop (lo - k)) (slice A lo hi)
    carries cin cout hndA (by (clear * - hSlen hlo; omega)) hQlen hprior hqDisj (by (clear * - hSlen hcsLen; omega)) s m hc0 hQinit hAinit
  dsimp only [exactMul2kp1Bank]
  refine ⟨haux.1, fun i h1 h2 => ?_, fun co hco => ?_, haux.2.2.2⟩
  · have hj : i - lo < (slice A lo hi).length := by (clear * - h2 hSlen hlo; omega)
    have hjQ : i - lo < (A.drop (lo - k)).length := Nat.lt_of_lt_of_le hj hQlen
    have hbit := haux.2.1 (i - lo) hj
    have hidxA : A[lo + (i - lo)]'(by (clear * - h2 hhi hlo; omega)) = A[i] := by congr 1; (clear * - h1; omega)
    have hidxQ : A[lo - k + (i - lo)]'(by (clear * - h2 hhi hlo; omega)) = A[i - k]'(by (clear * - h2 hhi; omega)) := by congr 1; (clear * - h1 hkl; omega)
    rw [hSget (i - lo) hj, hQget (i - lo) hjQ, hidxA, hidxQ] at hbit
    rw [hbit, wireTarget_getElem hAnd q0 i (by (clear * - h2 hhi; omega)),
        wireTarget_getElem hAnd q0 (i - k) (by (clear * - h2 hhi; omega)), hCin]
    have htk : (slice A lo hi).take (i - lo) = slice A lo (lo + (i - lo)) := by
      unfold slice; rw [List.take_take, Nat.min_eq_left (by (clear * - h2; omega)), show lo + (i - lo) - lo = i - lo by (clear * -; omega)]
    rw [htk, carry2kp1Chain_eq_carry hAnd k q0 lo hk hkl (i - lo) (by (clear * - h2 hhi hlo; omega)),
        show lo + (i - lo) = i by (clear * - h1; omega)]
    exact (div2kp1_step_bits k q0 i (by (clear * - h1 hkl; omega))).1.symm
  · rw [haux.2.2.1 co hco, hCin, carry2kp1Chain_drop_eq hAnd k q0 lo hi hk hkl (by (clear * - hlo; omega)) hhi]

private theorem exactDiv2kp1KBCAux_spec (fuel : Nat) (A : List Wire) (k pos : Nat)
    (curCin : Option Wire) (pool : Pool)
    (hnd : (A ++ optL curCin ++ pool).Nodup)
    (hk : 1 ≤ k) (hkl : k ≤ pos) (hpos : pos < A.length)
    (hfuel : A.length - pos ≤ fuel) (hcap : A.length - pos ≤ kbcCap pool.length)
    (q0 : Nat) (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hCin : optBit curCin s.basis = div2kp1Carry k q0 pos)
    (hLow : ∀ i (hi : i < pos), s.basis A[i] = natBit q0 i)
    (hHi : ∀ i (h1 : pos ≤ i) (h2 : i < A.length), s.basis A[i] = natBit ((2 ^ k + 1) * q0) i) :
    let res := exactDiv2kp1KBCAux fuel A k pos curCin pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (∀ i (hi : i < A.length), out.basis A[i] = natBit q0 i) ∧
    Div2kp1Kept k q0 res.2.1 out.basis ∧
    KbcLayout pos A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ slice A pos A.length ++ keptWires res.2.1 → out.basis q = s.basis q := by
  induction fuel generalizing pos curCin pool s m with
  | zero => (clear * - hfuel hpos; omega)
  | succ f ih =>
    have hnotge : ¬(pos ≥ A.length) := by (clear * - hpos; omega)
    dsimp only
    unfold exactDiv2kp1KBCAux
    simp only [hnotge, ↓reduceIte]
    by_cases hrem : A.length - pos - 1 ≤ pool.length
    · simp only [hrem, ↓reduceIte]
      obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (A.length - pos - 1) pool hrem
      set cs := (alloc (A.length - pos - 1) pool).1
      set p1 := (alloc (A.length - pos - 1) pool).2
      have hrel := release_perm cs p1
      have hpermFin : List.Perm (release cs p1) pool := hrel.2.trans hperm1
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
      have hndB : (A ++ cs ++ optL curCin ++ optL none).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have hp := hperm1.count_eq w
          simp only [List.count_append, optL_none, List.count_nil] at hp ⊢; (clear * - hp; omega))
      have hB := exactDiv2kp1Bank_spec A k pos A.length cs curCin none hndB hk hkl hpos (le_refl _)
        (by (clear * - hcsLen; omega)) q0 s m hcs0 hCin hLow hHi
      refine ⟨hB.1, fun i hi => ?_, fun _ hm => by simp at hm, ?_, ?_, fun q hq => ?_⟩
      · by_cases hlt : i < pos
        · have hnot : A[i] ∉ slice A pos A.length ++ optL none := by
            intro hm
            simp only [optL_none, List.append_nil] at hm
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
            have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
            have hSlen : (slice A pos A.length).length = A.length - pos := slice_length_of_le A pos A.length (le_refl _)
            have hget : (slice A pos A.length)[j] = A[pos + j] := by unfold slice; simp
            rw [hget] at hjeq
            have hz1 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hlt hz1; omega)
          rw [hB.2.2.2 A[i] hnot, hLow i hlt]
        · exact hB.2.1 i (by (clear * - hlt; omega)) hi
      · simp only [KbcLayout, hrel.1]; exact ⟨hpos, by (clear * - hcsLen; omega)⟩
      · simpa only [keptWires_nil, List.nil_append] using hpermFin
      · simp only [keptWires_nil, List.append_nil] at hq
        exact hB.2.2.2 q (by simpa using hq)
    · simp only [hrem, ↓reduceIte]
      have hav2 : 2 ≤ pool.length := by
        by_contra hlt
        have : pool.length = 0 ∨ pool.length = 1 := by (clear * - hlt; omega)
        rcases this with h0 | h1
        · rw [h0, kbcCap_zero] at hcap; (clear * - hcap hrem; omega)
        · rw [h1] at hcap; simp [kbcCap] at hcap; (clear * - h1 hcap hrem; omega)
      set bsz := pool.length
      obtain ⟨hp1Len, hperm1⟩ := alloc1_perm pool (by (clear * - hav2; omega))
      set kc := (alloc1 pool).1
      set p1 := (alloc1 pool).2
      obtain ⟨hcsLen, hp2Len, hperm2⟩ := alloc_perm (bsz - 1) p1 (by (clear * - hp1Len; omega))
      set cs := (alloc (bsz - 1) p1).1
      set p2 := (alloc (bsz - 1) p1).2
      have hrel := release_perm cs p2
      set p3 := release cs p2
      have hp3Len : p3.length = bsz - 1 := by (clear * - hcsLen hp1Len hp2Len hrel; omega)
      have hp3Perm : List.Perm (kc :: p3) pool := ((hrel.2.trans hperm2).cons kc).trans hperm1
      have hkc0 : s.basis kc = false := hpool kc (hp3Perm.subset (by simp))
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => hperm1.subset (List.mem_cons_of_mem _ (hperm2.subset (List.mem_append_left _ hw)))) hpool
      have hndB : (A ++ cs ++ optL curCin ++ optL (some kc)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := hperm1.count_eq w; have h2 := hperm2.count_eq w
          simp only [List.count_append, count_cons_eq, optL_some, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega))
      let prg1 := exactDiv2kp1Bank A k pos (pos + bsz) cs curCin (some kc)
      let res2 := exactDiv2kp1KBCAux f A k (pos + bsz) (some kc) p3
      obtain ⟨m1, m2, hrun⟩ := run_append2 prg1 res2.1 m s
      rw [hrun]
      set s1 := run prg1 m1 s
      have hB := exactDiv2kp1Bank_spec A k pos (pos + bsz) cs curCin (some kc) hndB hk hkl
        (by (clear * - hav2; omega)) (by (clear * - hrem; omega)) (by (clear * - hcsLen; omega)) q0 s m1 hcs0 hCin hLow (fun i h1 h2 => hHi i h1 (by (clear * - h2 hrem; omega)))
      have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
      have hA_not_seg : ∀ i (hi : i < A.length), (i < pos ∨ pos + bsz ≤ i) →
          A[i] ∉ slice A pos (pos + bsz) ++ optL (some kc) := by
        intro i hi hor hm
        simp only [List.mem_append, optL_some, List.mem_singleton] at hm
        rcases hm with hm | heq
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have hSlen : (slice A pos (pos + bsz)).length = bsz := by rw [slice_length]; (clear * - hrem; omega)
          have hget : (slice A pos (pos + bsz))[j] = A[pos + j] := by unfold slice; simp
          rw [hget] at hjeq
          have hz2 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hSlen hj hor hz2; omega)
        · have hcnt := List.nodup_iff_count.mp hnd kc
          have h1 := List.count_pos_iff.mpr (heq ▸ List.getElem_mem hi)
          have h2 := List.count_pos_iff.mpr (hp3Perm.subset (by simp) : kc ∈ pool)
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
      have hndRec : (A ++ optL (some kc) ++ p3).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have hp := hp3Perm.count_eq w
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at hp ⊢; (clear * - hp; omega))
      have hp3Zero : AllZero p3 s1.basis := fun w hw => by
        have hnot : w ∉ slice A pos (pos + bsz) ++ optL (some kc) := by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have hp := hp3Perm.count_eq w
          have h1 := List.count_pos_iff.mpr hw
          have hsa := count_slice_le A pos (pos + bsz) w
          simp only [List.mem_append, optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append, count_cons_eq] at hcnt hp; (clear * - h1 h2 hcnt hp hsa; omega)
          · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - h1 hcnt hp; omega)
        rw [hB.2.2.2 w hnot]
        exact hpool w (hp3Perm.subset (List.mem_cons_of_mem _ hw))
      have hkc1 : optBit (some kc) s1.basis = div2kp1Carry k q0 (pos + bsz) := by
        rw [optBit_some, hB.2.2.1 kc rfl, hkc0, Bool.false_xor]
      have hLow1 : ∀ i (hi : i < pos + bsz), s1.basis A[i] = natBit q0 i := fun i hi => by
        by_cases hlt : i < pos
        · rw [hB.2.2.2 A[i] (hA_not_seg i (by (clear * - hi hrem; omega)) (Or.inl hlt)), hLow i hlt]
        · exact hB.2.1 i (by (clear * - hlt; omega)) hi
      have hHi1 : ∀ i (h1 : pos + bsz ≤ i) (h2 : i < A.length),
          s1.basis A[i] = natBit ((2 ^ k + 1) * q0) i := fun i h1 h2 => by
        rw [hB.2.2.2 A[i] (hA_not_seg i h2 (Or.inr h1)), hHi i (by (clear * - h1; omega)) h2]
      have hcapNext : A.length - (pos + bsz) ≤ kbcCap p3.length := by
        rw [hp3Len]; have := kbcCap_step bsz (by (clear * - hav2; omega)); omega
      have hrec := ih (pos + bsz) (some kc) p3 hndRec (by (clear * - hkl; omega)) (by (clear * - hrem; omega)) (by (clear * - hav2 hfuel; omega)) hcapNext
        s1 m2 hp3Zero hkc1 hLow1 hHi1
      have hpermFin : List.Perm (kc :: keptWires res2.2.1 ++ res2.2.2) pool := by
        rw [List.cons_append]; exact (hrec.2.2.2.2.1.cons kc).trans hp3Perm
      have hlenFin : res2.2.2.length + res2.2.1.length = bsz - 1 := by
        have := hrec.2.2.2.2.1.length_eq
        dsimp only [res2] at this ⊢
        simp only [List.length_append, keptWires_length, hp3Len] at this; omega
      have hkc_not_rec : kc ∉ slice A (pos + bsz) A.length ++ keptWires res2.2.1 := by
        intro hm
        have hcnt := List.nodup_iff_count.mp hndRec kc
        have hp2 := hrec.2.2.2.2.1.count_eq kc
        have hsa := count_slice_le A (pos + bsz) A.length kc
        simp only [List.mem_append] at hm
        rcases hm with hm | hm
        · have h2 := List.count_pos_iff.mpr hm
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt hsa; omega)
        · have h2 := List.count_pos_iff.mpr hm
          dsimp only [res2] at h2 hp2
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp2; (clear * - h2 hcnt hp2; omega)
      refine ⟨hrec.1.trans hB.1, hrec.2.1, fun e he => ?_, ?_, hpermFin, fun q hq => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · rw [hrec.2.2.2.2.2 kc hkc_not_rec]; simpa using hkc1
        · exact hrec.2.2.1 e he
      · dsimp only [KbcLayout]
        refine ⟨rfl, by (clear * - hav2; omega), by (clear * - hrem; omega), ?_, hrec.2.2.2.1⟩
        change bsz - 1 ≤ res2.2.2.length + res2.2.1.length; (clear * - hlenFin; omega)
      · simp only [List.mem_append, keptWires_cons, List.mem_cons, not_or] at hq
        have hq_not_lo : q ∉ slice A pos (pos + bsz) := fun hm =>
          hq.1 (by rw [slice_split A pos (pos + bsz) A.length (by (clear * -; omega)) (by (clear * - hrem; omega))]; exact List.mem_append_left _ hm)
        have hq_not_hi : q ∉ slice A (pos + bsz) A.length := fun hm =>
          hq.1 (by rw [slice_split A pos (pos + bsz) A.length (by (clear * -; omega)) (by (clear * - hrem; omega))]; exact List.mem_append_right _ hm)
        have hrec_fr := hrec.2.2.2.2.2 q (by simp [hq_not_hi, hq.2.2])
        rw [hrec_fr, hB.2.2.2 q (by simp [hq_not_lo, hq.2.1])]

/-- **Exact `exactDiv2kp1KBC` Hoare / State-Run Spec** (`div3` at `k=1`, `div9` at `k=3`). -/
theorem exactDiv2kp1KBC_spec (A : List Wire) (k : Nat) (pool : Pool)
    (hnd : (A ++ pool).Nodup) (hk : 1 ≤ k) (hkA : k < A.length)
    (hcap : A.length - k ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := exactDiv2kp1KBC A k pool
    let out := run res.1 m s
    let a0 := regValue A s.basis
    let q0 := regValue A out.basis
    out.phase = s.phase ∧
    ((2 ^ k + 1) * q0) % 2 ^ A.length = a0 ∧
    Div2kp1Kept k q0 res.2.1 out.basis ∧
    KbcLayout k A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ A ++ keptWires res.2.1 → out.basis q = s.basis q := by
  have hodd : (2 ^ k + 1) % 2 = 1 := by
    cases k with
    | zero => (clear * - hk; omega)
    | succ k' => rw [Nat.pow_succ]; (clear * -; omega)
  obtain ⟨q0, hq0_lt, hq0_mod⟩ := exists_odd_mul_mod_pow (2 ^ k + 1) hodd A.length (regValue A s.basis) (regValue_lt A s.basis)
  have hndAux : (A ++ optL none ++ pool).Nodup := by simpa using hnd
  have hLow : ∀ i (hi : i < k), s.basis A[i] = natBit q0 i := fun i hi => by
    rw [natBit_eq_bitAt A i (by (clear * - hi hkA; omega)) s.basis, ← hq0_mod,
        mod_pow_eq_bit_mod _ i A.length (by (clear * - hi hkA; omega)), div2kp1_low_bit k q0 i hi]
  have hHi : ∀ i (h1 : k ≤ i) (h2 : i < A.length), s.basis A[i] = natBit ((2 ^ k + 1) * q0) i := fun i _ h2 => by
    rw [natBit_eq_bitAt A i h2 s.basis, ← hq0_mod, mod_pow_eq_bit_mod _ i A.length h2]
  have h := exactDiv2kp1KBCAux_spec A.length A k k none pool hndAux hk (le_refl k) hkA (by (clear * -; omega)) hcap
    q0 s m hpool (by rw [optBit_none, div2kp1Carry_base]) hLow hHi
  dsimp only [exactDiv2kp1KBC] at h ⊢
  have hregQ : regValue A (run (exactDiv2kp1KBCAux A.length A k k none pool).1 m s).basis = q0 := by
    apply regValue_eq_of_bits hq0_lt
    intro i hi
    rw [h.2.1 i hi]
    unfold natBit
    have h2 : (q0 / 2 ^ i) % 2 = 0 ∨ (q0 / 2 ^ i) % 2 = 1 := by (clear * -; omega)
    rcases h2 with h2 | h2 <;> simp [h2]
  rw [hregQ]
  refine ⟨h.1, hq0_mod, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun q hq => h.2.2.2.2.2 q (fun hm => by
    simp only [List.mem_append, not_or] at hq
    rcases List.mem_append.mp hm with hm | hm
    · exact hq.1 (mem_of_mem_slice hm)
    · exact hq.2 hm)⟩

private theorem exactMul2kp1KBCLoop_append (A : List Wire) (k : Nat) (l1 l2 : List RevBank) (pool : Pool) :
    exactMul2kp1KBCLoop A k (l1 ++ l2) pool =
      let r1 := exactMul2kp1KBCLoop A k l1 pool
      let r2 := exactMul2kp1KBCLoop A k l2 r1.2
      (r1.1 ++ r2.1, r2.2) := by
  induction l1 generalizing pool with
  | nil => simp [exactMul2kp1KBCLoop]
  | cons bk bks ih =>
    simp only [List.cons_append, exactMul2kp1KBCLoop, ih, List.append_assoc]

private theorem exactMul2kp1KBC_aux (A : List Wire) (k pos : Nat) (kept : List BankEntry)
    (curCin : Option Wire) (pool : Pool)
    (hnd : (A ++ optL curCin ++ keptWires kept ++ pool).Nodup)
    (hk : 1 ≤ k) (hkl : k ≤ pos)
    (avMin : Nat) (hlay : KbcLayout pos A.length avMin kept) (hav : avMin ≤ pool.length)
    (q0 : Nat) (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hCin : optBit curCin s.basis = div2kp1Carry k q0 pos)
    (hInit : ∀ i (hi : i < A.length), s.basis A[i] = natBit q0 i)
    (hKept : Div2kp1Kept k q0 kept s.basis) :
    let res := exactMul2kp1KBCLoop A k (buildRevBanks A.length pos curCin none kept).reverse pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (∀ i (h1 : pos ≤ i) (h2 : i < A.length), out.basis A[i] = natBit ((2 ^ k + 1) * q0) i) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ slice A pos A.length ++ keptWires kept → out.basis q = s.basis q := by
  induction kept generalizing pos curCin pool s m with
  | nil =>
    obtain ⟨hpos, hrem⟩ := hlay
    dsimp only
    simp only [buildRevBanks, hpos, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
      exactMul2kp1KBCLoop, List.append_nil, Bool.false_eq_true, show pos + (A.length - pos) = A.length by (clear * - hpos; omega)]
    obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (A.length - pos - 1) pool (by (clear * - hav hrem; omega))
    set cs := (alloc (A.length - pos - 1) pool).1
    set p1 := (alloc (A.length - pos - 1) pool).2
    have hrel := release_perm cs p1
    have hndB : (A ++ cs ++ optL curCin ++ optL none).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have hp := hperm1.count_eq w
        simp only [List.count_append, optL_none, List.count_nil] at hp ⊢; (clear * - hp; omega))
    have hcs0 : AllZero cs s.basis :=
      AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
    have hB := exactMul2kp1Bank_spec A k pos A.length cs curCin none hndB hk hkl hpos (le_refl _)
      (by (clear * - hcsLen; omega)) q0 s m hcs0 hCin hInit
    refine ⟨hB.1, hB.2.1, AllZero.nil _, hrel.2.trans hperm1, fun q hq => ?_⟩
    simp only [keptWires_nil, List.append_nil] at hq
    exact hB.2.2.2 q (by simpa using hq)
  | cons e es ih =>
    obtain ⟨hpos_e, hbsz, hlt_e, hcap_e, hlay_es⟩ := hlay
    subst hpos_e
    set pos1 := e.pos + e.bsz
    dsimp only
    simp only [buildRevBanks, List.reverse_cons]
    rw [exactMul2kp1KBCLoop_append]
    set resHi := exactMul2kp1KBCLoop A k (buildRevBanks A.length pos1 (some e.kc) none es).reverse pool
    have hndHi : (A ++ optL (some e.kc) ++ keptWires es ++ pool).Nodup :=
      nodup_of_count_le hnd (fun w => by
        simp only [List.count_append, optL_some, keptWires_cons, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hkc_val : optBit (some e.kc) s.basis = div2kp1Carry k q0 pos1 := hKept e (by simp)
    have hKept_es : Div2kp1Kept k q0 es s.basis := fun e' he' => hKept e' (List.mem_cons_of_mem _ he')
    set p1Pool := resHi.2
    simp only [exactMul2kp1KBCLoop, ↓reduceIte, List.append_nil]
    obtain ⟨m1, m2, hrun⟩ := run_append2 resHi.1
      (exactMul2kp1Bank A k e.pos pos1 (alloc (e.bsz - 1) p1Pool).1 curCin (some e.kc)) m s
    rw [hrun]
    set s1 := run resHi.1 m1 s
    have hHi := ih pos1 (some e.kc) pool hndHi (by (clear * - hkl; omega)) hlay_es hav s m1 hpool hkc_val hInit hKept_es
    have hp1Len : p1Pool.length = es.length + pool.length := by
      have := hHi.2.2.2.1.length_eq
      simp only [List.length_append, keptWires_length] at this; exact this
    obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (e.bsz - 1) p1Pool (by (clear * - hav hcap_e hp1Len; omega))
    set cs := (alloc (e.bsz - 1) p1Pool).1
    set p2 := (alloc (e.bsz - 1) p1Pool).2
    have hrel := release_perm cs p2
    have hrel1 := release1_perm e.kc (release cs p2)
    have hpermFin : List.Perm (release1 e.kc (release cs p2)) (keptWires (e :: es) ++ pool) := by
      have h1 : List.Perm (release cs p2) (keptWires es ++ pool) := (hrel.2.trans hpermCs).trans hHi.2.2.2.1
      simpa only [keptWires_cons, List.cons_append] using hrel1.2.trans (h1.cons e.kc)
    have hndLo : (A ++ cs ++ optL curCin ++ optL (some e.kc)).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have h3 := (hpermCs.trans hHi.2.2.2.1).count_eq w
        simp only [List.count_append, keptWires_cons, optL_some, count_cons_eq, List.count_nil] at h3 ⊢; (clear * - h3; omega))
    have hp1Zero : AllZero p1Pool s1.basis := by
      apply AllZero.of_perm hHi.2.2.2.1
      apply AllZero.append hHi.2.2.1
      exact hpool.congr (fun w hw => hHi.2.2.2.2 w (fun hm => by
        have hcnt := List.nodup_iff_count.mp hnd w
        have hsa := count_slice_le A pos1 A.length w
        have hw1 := List.count_pos_iff.mpr hw
        simp only [List.mem_append] at hm
        rcases hm with hm | hm
        · have hw2 := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - hcnt hsa hw1 hw2; omega)
        · have hw2 := List.count_pos_iff.mpr hm
          simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - hcnt hw1 hw2; omega)))
    have hcs0 : AllZero cs s1.basis :=
      AllZero.of_subset (fun w hw => hpermCs.subset (List.mem_append_left _ hw)) hp1Zero
    have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
    have hnotHi_A : ∀ i (hi : i < pos1), A[i] ∉ slice A pos1 A.length ++ keptWires es := by
      intro i hi hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        have hSlen : (slice A pos1 A.length).length = A.length - pos1 := slice_length_of_le A pos1 A.length (le_refl _)
        have hget : (slice A pos1 A.length)[j] = A[pos1 + j] := by unfold slice; simp
        rw [hget] at hjeq
        have hz3 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hi hz3; omega)
      · have hcnt := List.nodup_iff_count.mp hnd A[i]
        have h1 := List.count_pos_iff.mpr (List.getElem_mem (by (clear * - hi hlt_e; omega) : i < A.length))
        have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt; omega)
    have hnotHi_cin : ∀ w ∈ optL curCin, w ∉ slice A pos1 A.length ++ keptWires es := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsa := count_slice_le A pos1 A.length w
      have h1 := List.count_pos_iff.mpr hw
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt hsa; omega)
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt; omega)
    have hnotHi_kc : e.kc ∉ slice A pos1 A.length ++ keptWires es := by
      intro hm
      have hcnt := List.nodup_iff_count.mp hnd e.kc
      have hsa := count_slice_le A pos1 A.length e.kc
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt hsa; omega)
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega)
    have hCin1 : optBit curCin s1.basis = div2kp1Carry k q0 e.pos :=
      (optBit_congr curCin _ s.basis (fun w hw => hHi.2.2.2.2 w (hnotHi_cin w hw))).trans hCin
    have hInit1 : ∀ i (hi : i < pos1), s1.basis A[i] = natBit q0 i := fun i hi =>
      (hHi.2.2.2.2 A[i] (hnotHi_A i hi)).trans (hInit i (by (clear * - hi hlt_e; omega)))
    have hLo := exactMul2kp1Bank_spec A k e.pos pos1 cs curCin (some e.kc) hndLo hk hkl
      (by (clear * - hbsz; omega)) (by (clear * - hlt_e; omega)) (by (clear * - hcsLen; omega)) q0 s1 m2 hcs0 hCin1 hInit1
    have hnotLo_A : ∀ i (h1 : pos1 ≤ i) (h2 : i < A.length), A[i] ∉ slice A e.pos pos1 ++ optL (some e.kc) := by
      intro i h1 h2 hm
      simp only [List.mem_append, optL_some, List.mem_singleton] at hm
      rcases hm with hm | heq
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        have hSlen : (slice A e.pos pos1).length = e.bsz := by rw [slice_length]; (clear * - hlt_e; omega)
        have hget : (slice A e.pos pos1)[j] = A[e.pos + j] := by unfold slice; simp
        rw [hget] at hjeq
        have hz4 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - h1 hSlen hj hz4; omega)
      · have hcnt := List.nodup_iff_count.mp hnd e.kc
        have h1' := List.count_pos_iff.mpr (heq ▸ List.getElem_mem h2)
        simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1' hcnt; omega)
    have hnotLo_es : ∀ w ∈ keptWires es, w ∉ slice A e.pos pos1 ++ optL (some e.kc) := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsa := count_slice_le A e.pos pos1 w
      have h1 := List.count_pos_iff.mpr hw
      simp only [List.mem_append, optL_some, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt hsa; omega)
      · simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
    refine ⟨hLo.1.trans hHi.1, fun i h1 h2 => ?_, ?_, hpermFin, fun q hq => ?_⟩
    · by_cases hlt : i < pos1
      · exact hLo.2.1 i h1 hlt
      · rw [hLo.2.2.2 A[i] (hnotLo_A i (by (clear * - hlt; omega)) h2), hHi.2.1 i (by (clear * - hlt; omega)) h2]
    · apply AllZero.cons
      · rw [hLo.2.2.1 e.kc rfl, hHi.2.2.2.2 e.kc hnotHi_kc]
        simpa [optBit_some] using congrArg (· ^^ div2kp1Carry k q0 pos1) hkc_val |>.trans (Bool.xor_self _)
      · exact hHi.2.2.1.congr (fun w hw => hLo.2.2.2 w (hnotLo_es w hw))
    · simp only [List.mem_append, keptWires_cons, List.mem_cons, not_or] at hq
      have hq_not_lo : q ∉ slice A e.pos pos1 := fun hm =>
        hq.1 (by rw [slice_split A e.pos pos1 A.length (by (clear * -; omega)) (by (clear * - hlt_e; omega))]; exact List.mem_append_left _ hm)
      have hq_not_hi : q ∉ slice A pos1 A.length := fun hm =>
        hq.1 (by rw [slice_split A e.pos pos1 A.length (by (clear * -; omega)) (by (clear * - hlt_e; omega))]; exact List.mem_append_right _ hm)
      rw [hLo.2.2.2 q (by simp [hq_not_lo, hq.2.1]), hHi.2.2.2.2 q (by simp [hq_not_hi, hq.2.2])]

/-- **Exact `exactMul2kp1KBC` Hoare / State-Run Spec** (`mul3` at `k=1`, `mul9` at `k=3`). -/
theorem exactMul2kp1KBC_spec (A : List Wire) (k : Nat) (kept : List BankEntry) (pool : Pool)
    (hnd : (A ++ keptWires kept ++ pool).Nodup) (hk : 1 ≤ k) (hkA : k < A.length)
    (avMin : Nat) (hlay : KbcLayout k A.length avMin kept) (hav : avMin ≤ pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hKept : Div2kp1Kept k (regValue A s.basis) kept s.basis) :
    let res := exactMul2kp1KBC A k kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue A out.basis = ((2 ^ k + 1) * regValue A s.basis) % 2 ^ A.length ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ A ++ keptWires kept → out.basis q = s.basis q := by
  have hndAux : (A ++ optL none ++ keptWires kept ++ pool).Nodup := by simpa using hnd
  have hInit : ∀ i (hi : i < A.length), s.basis A[i] = natBit (regValue A s.basis) i :=
    fun i hi => natBit_eq_bitAt A i hi s.basis
  have h := exactMul2kp1KBC_aux A k k kept none pool hndAux hk (le_refl k) avMin hlay hav
    (regValue A s.basis) s m hpool (by rw [optBit_none, div2kp1Carry_base]) hInit hKept
  dsimp only [exactMul2kp1KBC] at h ⊢
  have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, fun q hq => h.2.2.2.2 q (fun hm => by
    simp only [List.mem_append, not_or] at hq
    rcases List.mem_append.mp hm with hm | hm
    · exact hq.1 (mem_of_mem_slice hm)
    · exact hq.2 hm)⟩
  apply regValue_eq_of_bits (Nat.mod_lt _ (Nat.two_pow_pos A.length))
  intro i hi
  have hbit : (run (exactMul2kp1KBCLoop A k (buildRevBanks A.length k none none kept).reverse pool).1 m s).basis A[i] =
      natBit ((2 ^ k + 1) * regValue A s.basis) i := by
    by_cases hlt : i < k
    · have hnot : A[i] ∉ slice A k A.length ++ keptWires kept := by
        intro hm
        simp only [List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have hSlen : (slice A k A.length).length = A.length - k := slice_length_of_le A k A.length (le_refl _)
          have hget : (slice A k A.length)[j] = A[k + j] := by unfold slice; simp
          rw [hget] at hjeq
          have hz5 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hlt hz5; omega)
        · have hcnt := List.nodup_iff_count.mp hnd A[i]
          have h1 := List.count_pos_iff.mpr (List.getElem_mem hi)
          have h2 := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
      rw [h.2.2.2.2 A[i] hnot, hInit i hi, div2kp1_low_bit k _ i hlt]
    · exact h.2.1 i (by (clear * - hlt; omega)) hi
  rw [hbit, ← mod_pow_eq_bit_mod _ i A.length hi]
  unfold natBit
  have h2 : (((2 ^ k + 1) * regValue A s.basis) % 2 ^ A.length / 2 ^ i) % 2 = 0 ∨
      (((2 ^ k + 1) * regValue A s.basis) % 2 ^ A.length / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  rcases h2 with h2 | h2 <;> simp [h2]

theorem exactDiv3KBC_spec (A : List Wire) (pool : Pool)
    (hnd : (A ++ pool).Nodup) (hA : 1 < A.length) (hcap : A.length - 1 ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := exactDiv3KBC A pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (3 * regValue A out.basis) % 2 ^ A.length = regValue A s.basis ∧
    Div2kp1Kept 1 (regValue A out.basis) res.2.1 out.basis ∧
    KbcLayout 1 A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ A ++ keptWires res.2.1 → out.basis q = s.basis q :=
  exactDiv2kp1KBC_spec A 1 pool hnd (le_refl 1) hA hcap s m hpool

theorem exactMul3KBC_spec (A : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (A ++ keptWires kept ++ pool).Nodup) (hA : 1 < A.length)
    (avMin : Nat) (hlay : KbcLayout 1 A.length avMin kept) (hav : avMin ≤ pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hKept : Div2kp1Kept 1 (regValue A s.basis) kept s.basis) :
    let res := exactMul3KBC A kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue A out.basis = (3 * regValue A s.basis) % 2 ^ A.length ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ A ++ keptWires kept → out.basis q = s.basis q :=
  exactMul2kp1KBC_spec A 1 kept pool hnd (le_refl 1) hA avMin hlay hav s m hpool hKept

theorem exactDiv9KBC_spec (A : List Wire) (pool : Pool)
    (hnd : (A ++ pool).Nodup) (hA : 3 < A.length) (hcap : A.length - 3 ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := exactDiv9KBC A pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (9 * regValue A out.basis) % 2 ^ A.length = regValue A s.basis ∧
    Div2kp1Kept 3 (regValue A out.basis) res.2.1 out.basis ∧
    KbcLayout 3 A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ A ++ keptWires res.2.1 → out.basis q = s.basis q :=
  exactDiv2kp1KBC_spec A 3 pool hnd (by (clear * -; omega)) hA hcap s m hpool

theorem exactMul9KBC_spec (A : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (A ++ keptWires kept ++ pool).Nodup) (hA : 3 < A.length)
    (avMin : Nat) (hlay : KbcLayout 3 A.length avMin kept) (hav : avMin ≤ pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hKept : Div2kp1Kept 3 (regValue A s.basis) kept s.basis) :
    let res := exactMul9KBC A kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue A out.basis = (9 * regValue A s.basis) % 2 ^ A.length ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ A ++ keptWires kept → out.basis q = s.basis q :=
  exactMul2kp1KBC_spec A 3 kept pool hnd (by (clear * -; omega)) hA avMin hlay hav s m hpool hKept

/-! ## Section 3B: Exact Signed Two's-Complement Division / Multiplication by `2^k - 1` (`div15` at `k=4`) -/

/-- Exact borrow entering bit `pos` in `(2^k - 1) * q0 ≡ a0 (mod 2^W)`. -/
def div2km1Borrow (k q0 pos : Nat) : Bool :=
  decide (2 ^ k * (q0 % 2 ^ (pos - k)) < q0 % 2 ^ pos)

/-- Kept-borrow invariant for `exactDiv2km1KBC` / `exactMul2km1KBC`. -/
def Div2km1Kept (k q0 : Nat) (kept : List BankEntry) (b : BasisState) : Prop :=
  ∀ e ∈ kept, b e.kc = div2km1Borrow k q0 (e.pos + e.bsz)

theorem Div2km1Kept.congr {k q0 : Nat} {kept : List BankEntry} {b1 b2 : BasisState}
    (h : ∀ w ∈ keptWires kept, b1 w = b2 w) (hk : Div2km1Kept k q0 kept b1) :
    Div2km1Kept k q0 kept b2 := fun e he =>
  (h e.kc (List.mem_map_of_mem he)).symm.trans (hk e he)

/-- Bundled KBC kept-borrow invariant for `exactDiv2km1KBC` / `exactMul2km1KBC` (L8 alias). -/
def Div2km1KeptValid (k W vQ : Nat) (kept : List BankEntry) (minPool : Nat)
    (b : BasisState) : Prop :=
  KbcLayout 0 W minPool kept ∧ Div2km1Kept k vQ kept b

theorem Div2km1KeptValid_congr {k W vQ : Nat} {kept : List BankEntry} {minPool : Nat}
    {b1 b2 : BasisState} (h : ∀ w ∈ keptWires kept, b2 w = b1 w)
    (hv : Div2km1KeptValid k W vQ kept minPool b1) :
    Div2km1KeptValid k W vQ kept minPool b2 :=
  ⟨hv.1, hv.2.congr (fun w hw => (h w hw).symm)⟩

/-- Signed exact-quotient uniqueness lemma for `div_{2^k - 1}` (`div15` at `k=4`). -/
theorem exactDiv2km1_signed_eq (k W a0 q0 : Nat) (x : Int) (hk : 1 ≤ k)
    (hq0 : q0 < 2 ^ W) (hmod : ((2 ^ k - 1) * q0) % 2 ^ W = a0)
    (hdiv : ((a0 : Int) - ((2 ^ k - 1 : Nat) : Int) * x) % (2 ^ W : Int) = 0) :
    (q0 : Int) = x % (2 ^ W : Int) := by
  have hodd : (2 ^ k - 1) % 2 = 1 := by
    cases k with
    | zero => (clear * - hk; omega)
    | succ k' =>
      have hp : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; ring
      have hpos : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
      (clear * - hpos; omega)
  have hcop : Nat.Coprime (2 ^ k - 1) (2 ^ W) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by (clear * - hodd; omega))
  set y : Nat := (x % (2 ^ W : Int)).toNat
  have hpowPos : (0 : Int) < (2 ^ W : Int) := by positivity
  have hy_eq : (y : Int) = x % (2 ^ W : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hpowPos))
  have hy_lt : y < 2 ^ W := by
    have h1 : (y : Int) < (2 ^ W : Int) := by rw [hy_eq]; exact Int.emod_lt_of_pos x hpowPos
    exact_mod_cast h1
  have hcongInt : (((2 ^ k - 1) * q0 : Nat) : Int) % (2 ^ W : Int) =
      (((2 ^ k - 1) * y : Nat) : Int) % (2 ^ W : Int) := by
    have h1 : (((2 ^ k - 1) * q0 : Nat) : Int) % (2 ^ W : Int) = (a0 : Int) := by
      have : (((2 ^ k - 1) * q0 : Nat) : Int) % (2 ^ W : Int) =
          ((((2 ^ k - 1) * q0) % 2 ^ W : Nat) : Int) := by
        exact_mod_cast rfl
      rw [this, hmod]
    rw [h1]
    have h2 : (((2 ^ k - 1) * y : Nat) : Int) % (2 ^ W : Int) =
        (((2 ^ k - 1 : Nat) : Int) * x) % (2 ^ W : Int) := by
      push_cast
      rw [hy_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h2]
    have ha_lt : a0 < 2 ^ W := by rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
    have hsub0 : (2 ^ W : Int) ∣ ((a0 : Int) - ((2 ^ k - 1 : Nat) : Int) * x) :=
      Int.dvd_of_emod_eq_zero hdiv
    obtain ⟨t, ht⟩ := hsub0
    have haeq : (a0 : Int) = ((2 ^ k - 1 : Nat) : Int) * x + (2 ^ W : Int) * t := by linarith
    have hmod_a : (a0 : Int) % (2 ^ W : Int) = (a0 : Int) :=
      Int.emod_eq_of_lt (by (clear * -; omega)) (by exact_mod_cast ha_lt)
    rw [← hmod_a, haeq, Int.add_mul_emod_self_left]
  have hcongNat : ((2 ^ k - 1) * q0) % 2 ^ W = ((2 ^ k - 1) * y) % 2 ^ W := by
    exact_mod_cast hcongInt
  have hqeq : q0 ≡ y [MOD 2 ^ W] := Nat.ModEq.cancel_left_of_coprime hcop.symm hcongNat
  rw [Nat.ModEq, Nat.mod_eq_of_lt hq0, Nat.mod_eq_of_lt hy_lt] at hqeq
  rw [hqeq, hy_eq]

private theorem div2km1Borrow_zero (k q0 : Nat) : div2km1Borrow k q0 0 = false := by
  simp [div2km1Borrow, Nat.mod_one]

private theorem carry2km1Bit_optBit (a : Bool) (qp : Option Bool) (cin : Option Wire) (b : BasisState) :
    carry2km1Bit a qp (cin.map b) = carry2km1Bit a qp (some (optBit cin b)) := by
  cases cin with
  | none =>
    cases qp with
    | none => cases a <;> rfl
    | some v => cases v <;> cases a <;> rfl
  | some ci => rfl

private theorem div2km1_step_bits (k q0 n : Nat) (hk : 1 ≤ k) :
    let qpOpt : Option Bool := if n < k then none else some (natBit q0 (n - k))
    let qpVal : Bool := if n < k then false else natBit q0 (n - k)
    natBit ((2 ^ k - 1) * q0) n = (natBit q0 n ^^ qpVal ^^ div2km1Borrow k q0 n) ∧
    div2km1Borrow k q0 (n + 1) = carry2km1Bit (natBit q0 n) qpOpt (some (div2km1Borrow k q0 n)) := by
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  -- Exact mod-2^m relation over Int:
  -- 2^k * (q0 % 2^(m - k)) - (q0 % 2^m) + (b m) * 2^m = ((2^k - 1) * q0) % 2^m
  have hmod_int : ∀ m,
      ((2 ^ k * (q0 % 2 ^ (m - k)) : Nat) : Int) - ((q0 % 2 ^ m : Nat) : Int) +
      ((div2km1Borrow k q0 m).toNat : Int) * (2 : Int) ^ m =
      ((((2 ^ k - 1) * q0) % 2 ^ m : Nat) : Int) := by
    intro m
    set lhs : Int := ((2 ^ k * (q0 % 2 ^ (m - k)) : Nat) : Int) - ((q0 % 2 ^ m : Nat) : Int) +
      ((div2km1Borrow k q0 m).toNat : Int) * (2 : Int) ^ m
    have hbounds : 0 ≤ lhs ∧ lhs < (2 : Int) ^ m := by
      dsimp only [lhs]; unfold div2km1Borrow
      have hq_lt : q0 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
      have hhi_lt : 2 ^ k * (q0 % 2 ^ (m - k)) < 2 ^ m := by
        by_cases hmk : m < k
        · have : m - k = 0 := by (clear * - hmk; omega)
          rw [this, Nat.pow_zero, Nat.mod_one, Nat.mul_zero]; exact Nat.two_pow_pos m
        · have hp : 2 ^ k * 2 ^ (m - k) = 2 ^ m := by rw [← Nat.pow_add, show k + (m - k) = m by (clear * - hmk; omega)]
          rw [← hp]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos k)
      have hq_i : ((q0 % 2 ^ m : Nat) : Int) < (2 : Int) ^ m := by exact_mod_cast hq_lt
      have hhi_i : ((2 ^ k * (q0 % 2 ^ (m - k)) : Nat) : Int) < (2 : Int) ^ m := by exact_mod_cast hhi_lt
      by_cases hlt : 2 ^ k * (q0 % 2 ^ (m - k)) < q0 % 2 ^ m
      · have hlt_i : ((2 ^ k * (q0 % 2 ^ (m - k)) : Nat) : Int) < ((q0 % 2 ^ m : Nat) : Int) := by exact_mod_cast hlt
        simp only [hlt, decide_true, Bool.toNat_true, Nat.cast_one, one_mul]; (clear * - hlt hq_i; omega)
      · have hge_i : ((q0 % 2 ^ m : Nat) : Int) ≤ ((2 ^ k * (q0 % 2 ^ (m - k)) : Nat) : Int) := by
          exact_mod_cast Nat.le_of_not_lt hlt
        simp only [hlt, decide_false, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]; (clear * - hhi_i hlt; omega)
    have hdvd : ((2 : Int) ^ m) ∣ ((((2 ^ k - 1) * q0 : Nat) : Int) - lhs) := by
      have hmul : (((2 ^ k - 1) * q0 : Nat) : Int) = (2 : Int) ^ k * (q0 : Int) - (q0 : Int) := by
        have : ((2 ^ k - 1 : Nat) : Int) = (2 : Int) ^ k - 1 := by
          rw [Nat.cast_sub hk1]; push_cast; rfl
        push_cast [this]; ring
      have hq1 : (q0 : Int) = ((q0 % 2 ^ m : Nat) : Int) + (2 : Int) ^ m * ((q0 / 2 ^ m : Nat) : Int) := by
        exact_mod_cast (Nat.mod_add_div q0 (2 ^ m)).symm
      have hq2 : ((2 : Int) ^ m) ∣ ((2 : Int) ^ k * (q0 : Int) - ((2 ^ k * (q0 % 2 ^ (m - k)) : Nat) : Int)) := by
        by_cases hmk : m < k
        · have : m - k = 0 := by (clear * - hmk; omega)
          rw [this]; simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.cast_zero, sub_zero]
          have hd : (2 : Int) ^ m ∣ (2 : Int) ^ k := pow_dvd_pow 2 (by (clear * - hmk; omega))
          exact dvd_mul_of_dvd_left hd _
        · have hqm : (q0 : Int) = ((q0 % 2 ^ (m - k) : Nat) : Int) +
              (2 : Int) ^ (m - k) * ((q0 / 2 ^ (m - k) : Nat) : Int) := by
            exact_mod_cast (Nat.mod_add_div q0 (2 ^ (m - k))).symm
          have hp : (2 : Int) ^ k * (2 : Int) ^ (m - k) = (2 : Int) ^ m := by
            rw [← pow_add, show k + (m - k) = m by (clear * - hmk; omega)]
          refine ⟨((q0 / 2 ^ (m - k) : Nat) : Int), ?_⟩
          push_cast
          calc (2 : Int) ^ k * (q0 : Int) - (2 : Int) ^ k * ((q0 % 2 ^ (m - k) : Nat) : Int)
              = (2 : Int) ^ k * ((q0 : Int) - ((q0 % 2 ^ (m - k) : Nat) : Int)) := by ring
            _ = (2 : Int) ^ k * ((2 : Int) ^ (m - k) * ((q0 / 2 ^ (m - k) : Nat) : Int)) := by
                rw [hqm]; ring
            _ = ((2 : Int) ^ k * (2 : Int) ^ (m - k)) * ((q0 / 2 ^ (m - k) : Nat) : Int) := by ring
            _ = (2 : Int) ^ m * ((q0 / 2 ^ (m - k) : Nat) : Int) := by rw [hp]
      obtain ⟨t, ht⟩ := hq2
      refine ⟨t - ((q0 / 2 ^ m : Nat) : Int) - ((div2km1Borrow k q0 m).toNat : Int), ?_⟩
      dsimp only [lhs]
      rw [hmul]; linarith
    obtain ⟨t, ht⟩ := hdvd
    have heq : (((2 ^ k - 1) * q0 : Nat) : Int) = lhs + (2 : Int) ^ m * t := by linarith
    have hmodEq : ((((2 ^ k - 1) * q0) % 2 ^ m : Nat) : Int) =
        (((2 ^ k - 1) * q0 : Nat) : Int) % (2 : Int) ^ m := by exact_mod_cast rfl
    rw [hmodEq, heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hbounds.1 hbounds.2]
  have hn0 := hmod_int n
  have hn1 := hmod_int (n + 1)
  have ha_step : ((((2 ^ k - 1) * q0) % 2 ^ (n + 1) : Nat) : Int) =
      ((((2 ^ k - 1) * q0) % 2 ^ n : Nat) : Int) +
      ((natBit ((2 ^ k - 1) * q0) n).toNat : Int) * (2 : Int) ^ n := by
    exact_mod_cast mod_pow_succ_eq ((2 ^ k - 1) * q0) n
  have hq_step : ((q0 % 2 ^ (n + 1) : Nat) : Int) =
      ((q0 % 2 ^ n : Nat) : Int) + ((natBit q0 n).toNat : Int) * (2 : Int) ^ n := by
    exact_mod_cast mod_pow_succ_eq q0 n
  have hpow1 : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by rw [pow_succ]; ring
  have h2pos : (0 : Int) < (2 : Int) ^ n := by positivity
  by_cases hnk : n < k
  · simp only [hnk, ↓reduceIte, Bool.xor_false]
    have hsub0 : n - k = 0 := by (clear * - hnk; omega)
    have hsub1 : n + 1 - k = 0 := by (clear * - hnk; omega)
    rw [hsub0] at hn0
    rw [hsub1, ha_step, hq_step, hpow1] at hn1
    simp only [Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.cast_zero, zero_sub] at hn0 hn1
    have hdiff : (-((natBit q0 n).toNat : Int) - ((div2km1Borrow k q0 n).toNat : Int) +
        2 * ((div2km1Borrow k q0 (n + 1)).toNat : Int) -
        ((natBit ((2 ^ k - 1) * q0) n).toNat : Int)) * (2 : Int) ^ n = 0 := by linarith
    have hcoef : -((natBit q0 n).toNat : Int) - ((div2km1Borrow k q0 n).toNat : Int) +
        2 * ((div2km1Borrow k q0 (n + 1)).toNat : Int) =
        ((natBit ((2 ^ k - 1) * q0) n).toNat : Int) := by
      have := (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt h2pos); linarith
    cases h1 : natBit q0 n <;> cases h2 : div2km1Borrow k q0 n <;>
      cases h3 : div2km1Borrow k q0 (n + 1) <;> cases h4 : natBit ((2 ^ k - 1) * q0) n <;>
      simp [h1, h2, h3, h4, carry2km1Bit] at hcoef ⊢
  · simp only [hnk, ↓reduceIte]
    have hsub1 : n + 1 - k = (n - k) + 1 := by (clear * - hnk; omega)
    have hpk : (2 : Int) ^ k * (2 : Int) ^ (n - k) = (2 : Int) ^ n := by
      rw [← pow_add, show k + (n - k) = n by (clear * - hnk; omega)]
    have hqk_step : ((2 ^ k * (q0 % 2 ^ (n + 1 - k)) : Nat) : Int) =
        ((2 ^ k * (q0 % 2 ^ (n - k)) : Nat) : Int) +
        ((natBit q0 (n - k)).toNat : Int) * (2 : Int) ^ n := by
      rw [hsub1, mod_pow_succ_eq q0 (n - k)]
      push_cast
      calc (2 : Int) ^ k * (((q0 % 2 ^ (n - k) : Nat) : Int) + ((natBit q0 (n - k)).toNat : Int) * (2 : Int) ^ (n - k))
          = (2 : Int) ^ k * ((q0 % 2 ^ (n - k) : Nat) : Int) +
            ((natBit q0 (n - k)).toNat : Int) * ((2 : Int) ^ k * (2 : Int) ^ (n - k)) := by ring
        _ = (2 : Int) ^ k * ((q0 % 2 ^ (n - k) : Nat) : Int) +
            ((natBit q0 (n - k)).toNat : Int) * (2 : Int) ^ n := by rw [hpk]
    rw [hqk_step, ha_step, hq_step, hpow1] at hn1
    have hdiff : (((natBit q0 (n - k)).toNat : Int) - ((natBit q0 n).toNat : Int) -
        ((div2km1Borrow k q0 n).toNat : Int) +
        2 * ((div2km1Borrow k q0 (n + 1)).toNat : Int) -
        ((natBit ((2 ^ k - 1) * q0) n).toNat : Int)) * (2 : Int) ^ n = 0 := by linarith
    have hcoef : ((natBit q0 (n - k)).toNat : Int) - ((natBit q0 n).toNat : Int) -
        ((div2km1Borrow k q0 n).toNat : Int) +
        2 * ((div2km1Borrow k q0 (n + 1)).toNat : Int) =
        ((natBit ((2 ^ k - 1) * q0) n).toNat : Int) := by
      have := (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt h2pos); linarith
    cases h1 : natBit q0 n <;> cases h2 : natBit q0 (n - k) <;>
      cases h3 : div2km1Borrow k q0 n <;> cases h4 : div2km1Borrow k q0 (n + 1) <;>
      cases h5 : natBit ((2 ^ k - 1) * q0) n <;>
      simp [h1, h2, h3, h4, h5, carry2km1Bit] at hcoef ⊢

/-- Pure borrow recurrence along `(Qopts, Aseg)` for `2^k - 1` banks. -/
private def borrow2km1Chain (qVal : Wire → Bool) : List (Option Wire) → List Wire → Bool → Bool
  | qpOpt :: qps, a :: as, b0 =>
      borrow2km1Chain qVal qps as (carry2km1Bit (qVal a) (qpOpt.map qVal) (some b0))
  | _, _, b0 => b0

private def div2km1UpdProg (a : Wire) (qpOpt cin : Option Wire) : Program :=
  (match qpOpt with | some qp => [.CX qp a] | none => []) ++
  (match cin with | some ci => [.CX ci a] | none => [])

private theorem div2km1UpdProg_run (a : Wire) (qpOpt cin : Option Wire)
    (hqp : ∀ qp, qpOpt = some qp → qp ≠ a)
    (hci : ∀ ci, cin = some ci → ci ≠ a)
    (s : State) (m : List Bool) :
    run (div2km1UpdProg a qpOpt cin) m s =
      ⟨s.phase, writeBit s.basis a (s.basis a ^^ optBit qpOpt s.basis ^^ optBit cin s.basis)⟩ := by
  cases qpOpt with
  | none =>
    cases cin with
    | none => cases s; simp [div2km1UpdProg, run, optBit, writeBit_id]
    | some ci =>
      simp [div2km1UpdProg, run, optBit]
  | some qp =>
    cases cin with
    | none =>
      simp [div2km1UpdProg, run, optBit]
    | some ci =>
      have hca := hci ci rfl
      simp only [div2km1UpdProg, List.cons_append, List.nil_append, run, optBit_some,
        writeBit_self, writeBit_of_ne _ _ hca]
      apply State.extensionality; · rfl
      · funext w; by_cases hw : w = a
        · subst hw; simp [writeBit_self]
        · simp [writeBit_of_ne _ _ hw]

private theorem exactDiv2km1BankAux_spec (qVal : Wire → Bool)
    (Qopts : List (Option Wire)) (Aseg carries : List Wire) (cin cout : Option Wire)
    (hndA : (Aseg ++ carries ++ optL cin ++ optL cout).Nodup)
    (hAne : 1 ≤ Aseg.length)
    (hlen : Aseg.length ≤ Qopts.length)
    (hprior : ∀ j (hj : j < Aseg.length) (qp : Wire), Qopts[j] = some qp → qp ∉ Aseg.drop j)
    (hqDisj : ∀ j (hj : j < Aseg.length) (qp : Wire), Qopts[j] = some qp →
      qp ∉ carries ++ optL cin ++ optL cout)
    (hcsLen : Aseg.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hQinit : ∀ j (hj : j < Aseg.length) (qp : Wire), Qopts[j] = some qp →
      qp ∉ Aseg → s.basis qp = qVal qp)
    (hAinit : ∀ j (hj : j < Aseg.length),
      s.basis Aseg[j] =
        (qVal Aseg[j] ^^ optBit Qopts[j] qVal ^^
          borrow2km1Chain qVal (Qopts.take j) (Aseg.take j) (optBit cin s.basis))) :
    let out := run (exactDiv2km1BankAux Qopts Aseg carries cin cout) m s
    out.phase = s.phase ∧
    (∀ w ∈ Aseg, out.basis w = qVal w) ∧
    (∀ co, cout = some co →
      out.basis co = (s.basis co ^^ borrow2km1Chain qVal Qopts Aseg (optBit cin s.basis))) ∧
    ∀ q, q ∉ Aseg ++ optL cout → out.basis q = s.basis q := by
  induction Aseg generalizing Qopts carries cin s m with
  | nil => simp at hAne
  | cons a rest ih =>
    cases Qopts with
    | nil => simp at hlen
    | cons qpOpt qps =>
      have hqp_not_A : ∀ qp, qpOpt = some qp → qp ∉ a :: rest := fun qp hqp => by
        simpa using hprior 0 (by simp) qp hqp
      have hqp_ne_a : ∀ qp, qpOpt = some qp → qp ≠ a := fun qp hqp h =>
        hqp_not_A qp hqp (by simp [h])
      have hqp_disj0 : ∀ qp, qpOpt = some qp → qp ∉ carries ++ optL cin ++ optL cout := fun qp hqp => by
        simpa using hqDisj 0 (by simp) qp hqp
      have hqp_val : optBit qpOpt s.basis = optBit qpOpt qVal := by
        cases qpOpt with
        | none => rfl
        | some qp => exact hQinit 0 (by simp) qp rfl (hqp_not_A qp rfl)
      have hqp_map : qpOpt.map s.basis = qpOpt.map qVal := by
        cases qpOpt with
        | none => rfl
        | some qp => simp only [Option.map_some, hQinit 0 (by simp) qp rfl (hqp_not_A qp rfl)]
      have ha_val : s.basis a = (qVal a ^^ optBit qpOpt qVal ^^ optBit cin s.basis) := by
        simpa [borrow2km1Chain] using hAinit 0 (by simp)
      cases rest with
      | nil =>
        have hci_a : ∀ c, cin = some c → c ≠ a := fun c hc => ne_of_nodup_count hndA (fun w => by
          simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        cases cout with
        | none =>
          have hunf : exactDiv2km1BankAux (qpOpt :: qps) [a] carries cin none =
              div2km1UpdProg a qpOpt cin := by
            cases qpOpt <;> cases cin <;> simp [exactDiv2km1BankAux, div2km1UpdProg]
          rw [hunf, div2km1UpdProg_run a qpOpt cin hqp_ne_a hci_a s m]
          refine ⟨rfl, fun w hw => ?_, (fun _ h => by cases h), fun q hq => ?_⟩
          · simp only [List.mem_singleton] at hw; subst hw
            dsimp only; rw [writeBit_self, ha_val, hqp_val]
            cases qVal w <;> cases optBit qpOpt qVal <;> cases optBit cin s.basis <;> rfl
          · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
            exact writeBit_of_ne _ _ hq
        | some co =>
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hunf : exactDiv2km1BankAux (qpOpt :: qps) [a] carries cin (some co) =
              div2km1UpdProg a qpOpt cin ++ carryStep2km1 a qpOpt cin co := rfl
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, hrun⟩ := run_append2 (div2km1UpdProg a qpOpt cin) (carryStep2km1 a qpOpt cin co) m s
          rw [hrun]
          set s1 := run (div2km1UpdProg a qpOpt cin) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis a (qVal a)⟩ := by
            dsimp only [s1]
            rw [div2km1UpdProg_run a qpOpt cin hqp_ne_a hci_a s m1, ha_val, hqp_val]
            congr 1; congr 1
            cases qVal a <;> cases optBit qpOpt qVal <;> cases optBit cin s.basis <;> rfl
          have hstep := carryStep2km1_run a qpOpt cin co hac
            (fun q hq => ⟨hqp_ne_a q hq, fun h => hqp_disj0 q hq (by simp [h])⟩)
            (fun c hc => ⟨hci_a c hc,
              ne_of_nodup_count hndA (fun w => by
                simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)),
              fun q hq h => hqp_disj0 q hq (by simp [hc, h])⟩) s1 m2
          rw [hstep]
          have hqp_map1 : qpOpt.map s1.basis = qpOpt.map qVal := by
            cases qpOpt with
            | none => rfl
            | some qp =>
              simp only [Option.map_some]
              rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ (hqp_ne_a qp rfl)]
              exact congrArg some (hQinit 0 (by simp) qp rfl (hqp_not_A qp rfl))
          have hci_eq1 : optBit cin s1.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci => rw [optBit_some, optBit_some, hs1]; exact writeBit_of_ne _ _ (hci_a ci rfl)
          refine ⟨by rw [hs1], fun w hw => ?_, fun co' hco' => ?_, fun q hq => ?_⟩
          · simp only [List.mem_singleton] at hw; subst hw
            dsimp only; rw [writeBit_of_ne _ _ hac, hs1]; exact writeBit_self _ _ _
          · cases hco'; dsimp only
            rw [writeBit_self, carry2km1Bit_optBit, hqp_map1, hci_eq1, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hac.symm, writeBit_self]
            cases qps <;> simp [borrow2km1Chain]
          · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
            dsimp only; rw [writeBit_of_ne _ _ hq.2, hs1]; exact writeBit_of_ne _ _ hq.1
      | cons a' as =>
        cases carries with
        | nil => simp at hcsLen
        | cons co cs =>
          have hlen' : (a' :: as).length ≤ qps.length := by
            simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)
          have hco0 : s.basis co = false := hc0 co (by simp)
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hci_a : ∀ c, cin = some c → c ≠ a := fun c hc => ne_of_nodup_count hndA (fun w => by
            simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hci_co : ∀ c, cin = some c → c ≠ co := fun c hc => ne_of_nodup_count hndA (fun w => by
            simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hunf : exactDiv2km1BankAux (qpOpt :: qps) (a :: a' :: as) (co :: cs) cin cout =
              div2km1UpdProg a qpOpt cin ++ carryStep2km1 a qpOpt cin co ++
              exactDiv2km1BankAux qps (a' :: as) cs (some co) cout ++
              carryMeas2km1 a qpOpt cin co := by
            cases qpOpt <;> cases cin <;> simp [exactDiv2km1BankAux, div2km1UpdProg, List.append_assoc]
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4 (div2km1UpdProg a qpOpt cin)
            (carryStep2km1 a qpOpt cin co)
            (exactDiv2km1BankAux qps (a' :: as) cs (some co) cout)
            (carryMeas2km1 a qpOpt cin co) m s
          rw [hrun]
          set s1 := run (div2km1UpdProg a qpOpt cin) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis a (qVal a)⟩ := by
            dsimp only [s1]
            rw [div2km1UpdProg_run a qpOpt cin hqp_ne_a hci_a s m1, ha_val, hqp_val]
            congr 1; congr 1
            cases qVal a <;> cases optBit qpOpt qVal <;> cases optBit cin s.basis <;> rfl
          set s2 := run (carryStep2km1 a qpOpt cin co) m2 s1
          have hqp_map1 : qpOpt.map s1.basis = qpOpt.map qVal := by
            cases qpOpt with
            | none => rfl
            | some qp =>
              simp only [Option.map_some]
              rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ (hqp_ne_a qp rfl)]
              exact congrArg some (hQinit 0 (by simp) qp rfl (hqp_not_A qp rfl))
          have hci_eq1 : optBit cin s1.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci => rw [optBit_some, optBit_some, hs1]; exact writeBit_of_ne _ _ (hci_a ci rfl)
          have hs2 : s2 = ⟨s.phase, writeBit (writeBit s.basis a (qVal a)) co
              (carry2km1Bit (qVal a) (qpOpt.map qVal) (some (optBit cin s.basis)))⟩ := by
            dsimp only [s2]
            rw [carryStep2km1_run a qpOpt cin co hac
              (fun q hq => ⟨hqp_ne_a q hq, fun h => hqp_disj0 q hq (by simp [h])⟩)
              (fun c hc => ⟨hci_a c hc, hci_co c hc, fun q hq h => hqp_disj0 q hq (by simp [hc, h])⟩) s1 m2,
              carry2km1Bit_optBit, hqp_map1, hci_eq1, hs1]
            dsimp only; rw [writeBit_self, writeBit_of_ne _ _ hac.symm, hco0, Bool.false_xor]
          have hndNext : ((a' :: as) ++ cs ++ optL (some co) ++ optL cout).Nodup :=
            nodup_of_count_le hndA (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hpriorNext : ∀ j (hj : j < (a' :: as).length) (qp : Wire),
              qps[j] = some qp → qp ∉ (a' :: as).drop j := fun j hj qp hqp => by
            simpa using hprior (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) qp hqp
          have hqDisjNext : ∀ j (hj : j < (a' :: as).length) (qp : Wire),
              qps[j] = some qp → qp ∉ cs ++ optL (some co) ++ optL cout := by
            intro j hj qp hqp hm
            have hd := hqDisj (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) qp hqp
            simp only [List.mem_append, optL_some, List.mem_singleton] at hd hm
            rcases hm with (hm | heq) | hm
            · exact hd (Or.inl (Or.inl (List.mem_cons_of_mem _ hm)))
            · exact hd (Or.inl (Or.inl (heq ▸ List.mem_cons_self)))
            · exact hd (Or.inr hm)
          have hcs2 : AllZero cs s2.basis := fun w hw => by
            have hwa : w ≠ a := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            have hwc : w ≠ co := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            rw [hs2]; dsimp only; rw [writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa]
            exact hc0 w (List.mem_cons_of_mem _ hw)
          have hQinitNext : ∀ j (hj : j < (a' :: as).length) (qp : Wire),
              qps[j] = some qp → qp ∉ a' :: as → s2.basis qp = qVal qp := by
            intro j hj qp hqp hnot
            have hqc : qp ≠ co := fun h => hqDisjNext j hj qp hqp (by simp [h])
            rw [hs2]; dsimp only; rw [writeBit_of_ne _ _ hqc]
            by_cases hqa : qp = a
            · rw [hqa, writeBit_self]
            · rw [writeBit_of_ne _ _ hqa]
              simpa using hQinit (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) qp hqp (by simp [hqa, hnot])
          have hAinitNext : ∀ j (hj : j < (a' :: as).length),
              s2.basis (a' :: as)[j] =
                (qVal (a' :: as)[j] ^^ optBit qps[j] qVal ^^
                  borrow2km1Chain qVal (qps.take j) ((a' :: as).take j) (optBit (some co) s2.basis)) := by
            intro j hj
            have hwa : (a' :: as)[j] ≠ a := fun h => by
              have hcnt := List.nodup_iff_count.mp hndA a
              have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem hj)
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt h1; (clear * - h1 hcnt; omega)
            have hwc : (a' :: as)[j] ≠ co := fun h => by
              have hcnt := List.nodup_iff_count.mp hndA co
              have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem hj)
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt h1; (clear * - h1 hcnt; omega)
            rw [hs2]; dsimp only
            rw [writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa, optBit_some, writeBit_self]
            have h0 := hAinit (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega))
            simpa [borrow2km1Chain] using h0
          set s3 := run (exactDiv2km1BankAux qps (a' :: as) cs (some co) cout) m3 s2
          have hrec := ih qps cs (some co) hndNext (by simp) hlen'
            hpriorNext hqDisjNext (by simp only [List.length_cons] at hcsLen ⊢; (clear * - hcsLen; omega))
            s2 m3 hcs2 hQinitNext hAinitNext
          have ha_not_rec : a ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hco_not_rec : co ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqp_not_rec : ∀ qp, qpOpt = some qp → qp ∉ (a' :: as) ++ optL cout := fun qp hqp hm => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hqp_not_A qp hqp (List.mem_cons_of_mem _ hm)
            · exact hqp_disj0 qp hqp (by simp [hm])
          have hs3_a : s3.basis a = qVal a := by
            rw [hrec.2.2.2 a ha_not_rec, hs2]; dsimp only; rw [writeBit_of_ne _ _ hac, writeBit_self]
          have hs3_qp : qpOpt.map s3.basis = qpOpt.map qVal := by
            cases qpOpt with
            | none => rfl
            | some qp =>
              simp only [Option.map_some]
              rw [hrec.2.2.2 qp (hqp_not_rec qp rfl), hs2]; dsimp only
              rw [writeBit_of_ne _ _ (fun h => hqp_disj0 qp rfl (by simp [h])),
                  writeBit_of_ne _ _ (hqp_ne_a qp rfl)]
              exact congrArg some (hQinit 0 (by simp) qp rfl (hqp_not_A qp rfl))
          have hs3_cin : optBit cin s3.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci =>
              have hci_not_rec : ci ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
                simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
              rw [optBit_some, optBit_some, hrec.2.2.2 ci hci_not_rec, hs2]; dsimp only
              rw [writeBit_of_ne _ _ (hci_co ci rfl), writeBit_of_ne _ _ (hci_a ci rfl)]
          have hs3_co : s3.basis co = carry2km1Bit (s3.basis a) (qpOpt.map s3.basis) (cin.map s3.basis) := by
            rw [carry2km1Bit_optBit, hs3_a, hs3_qp, hs3_cin, hrec.2.2.2 co hco_not_rec, hs2]; dsimp only
            rw [writeBit_self]
          have hpeel := measureX_carry2km1_peel a qpOpt cin co hac
            (fun q hq h => hqp_disj0 q hq (by simp [h])) hci_co s3 m4 hs3_co
          rw [hpeel]
          refine ⟨hrec.1.trans (by rw [hs2]), fun w hw => ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw
            · dsimp only; rw [writeBit_of_ne _ _ hac, hs3_a]
            · have hwc : w ≠ co := fun h => hco_not_rec (h ▸ List.mem_append_left _ hw)
              dsimp only; rw [writeBit_of_ne _ _ hwc]; exact hrec.2.1 w hw
          · have hne : cOut ≠ co := fun h => hco_not_rec (by simp [hcOut, h])
            have hneA : cOut ≠ a := fun h => ha_not_rec (by simp [hcOut, h])
            dsimp only; rw [writeBit_of_ne _ _ hne, hrec.2.2.1 cOut hcOut, hs2]; dsimp only
            rw [writeBit_of_ne _ _ hne, writeBit_of_ne _ _ hneA, optBit_some, writeBit_self]
            rfl
          · simp only [List.cons_append, List.mem_cons, not_or] at hq
            have hq_not_rec : q ∉ (a' :: as) ++ optL cout := by
              simp only [List.cons_append, List.mem_cons, not_or]; exact hq.2
            by_cases hqc' : q = co
            · subst hqc'; dsimp only; rw [writeBit_self, hco0]
            · dsimp only; rw [writeBit_of_ne _ _ hqc', hrec.2.2.2 q hq_not_rec, hs2]; dsimp only
              rw [writeBit_of_ne _ _ hqc', writeBit_of_ne _ _ hq.1]

private theorem exactMul2km1BankAux_spec (qVal : Wire → Bool)
    (Qopts : List (Option Wire)) (Aseg carries : List Wire) (cin cout : Option Wire)
    (hndA : (Aseg ++ carries ++ optL cin ++ optL cout).Nodup)
    (hAne : 1 ≤ Aseg.length)
    (hlen : Aseg.length ≤ Qopts.length)
    (hprior : ∀ j (hj : j < Aseg.length) (qp : Wire), Qopts[j] = some qp → qp ∉ Aseg.drop j)
    (hqDisj : ∀ j (hj : j < Aseg.length) (qp : Wire), Qopts[j] = some qp →
      qp ∉ carries ++ optL cin ++ optL cout)
    (hcsLen : Aseg.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hQinit : ∀ j (hj : j < Aseg.length) (qp : Wire), Qopts[j] = some qp → s.basis qp = qVal qp)
    (hAinit : ∀ w ∈ Aseg, s.basis w = qVal w) :
    let out := run (exactMul2km1BankAux Qopts Aseg carries cin cout) m s
    out.phase = s.phase ∧
    (∀ j (hj : j < Aseg.length),
      out.basis Aseg[j] =
        (qVal Aseg[j] ^^ optBit Qopts[j] qVal ^^
          borrow2km1Chain qVal (Qopts.take j) (Aseg.take j) (optBit cin s.basis))) ∧
    (∀ co, cout = some co →
      out.basis co = (s.basis co ^^ borrow2km1Chain qVal Qopts Aseg (optBit cin s.basis))) ∧
    ∀ q, q ∉ Aseg ++ optL cout → out.basis q = s.basis q := by
  induction Aseg generalizing Qopts carries cin s m with
  | nil => simp at hAne
  | cons a rest ih =>
    cases Qopts with
    | nil => simp at hlen
    | cons qpOpt qps =>
      have hqp_not_A : ∀ qp, qpOpt = some qp → qp ∉ a :: rest := fun qp hqp => by
        simpa using hprior 0 (by simp) qp hqp
      have hqp_ne_a : ∀ qp, qpOpt = some qp → qp ≠ a := fun qp hqp h =>
        hqp_not_A qp hqp (by simp [h])
      have hqp_disj0 : ∀ qp, qpOpt = some qp → qp ∉ carries ++ optL cin ++ optL cout := fun qp hqp => by
        simpa using hqDisj 0 (by simp) qp hqp
      have hqp_val : optBit qpOpt s.basis = optBit qpOpt qVal := by
        cases qpOpt with
        | none => rfl
        | some qp => exact hQinit 0 (by simp) qp rfl
      have hqp_map : qpOpt.map s.basis = qpOpt.map qVal := by
        cases qpOpt with
        | none => rfl
        | some qp => simp only [Option.map_some, hQinit 0 (by simp) qp rfl]
      have ha_val : s.basis a = qVal a := hAinit a (by simp)
      cases rest with
      | nil =>
        have hci_a : ∀ c, cin = some c → c ≠ a := fun c hc => ne_of_nodup_count hndA (fun w => by
          simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        cases cout with
        | none =>
          have hunf : exactMul2km1BankAux (qpOpt :: qps) [a] carries cin none =
              div2km1UpdProg a qpOpt cin := by
            cases qpOpt <;> cases cin <;> simp [exactMul2km1BankAux, div2km1UpdProg]
          rw [hunf, div2km1UpdProg_run a qpOpt cin hqp_ne_a hci_a s m]
          refine ⟨rfl, fun j hj => ?_, (fun _ h => by cases h), fun q hq => ?_⟩
          · have hj0 : j = 0 := by simp at hj; (clear * - hj; omega)
            subst hj0; simp only [List.getElem_cons_zero]
            rw [writeBit_self, ha_val, hqp_val]; simp [borrow2km1Chain]
          · simp only [optL_none, List.append_nil, List.mem_singleton] at hq
            exact writeBit_of_ne _ _ hq
        | some co =>
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hci_co : ∀ c, cin = some c → c ≠ co := fun c hc => ne_of_nodup_count hndA (fun w => by
            simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hunf : exactMul2km1BankAux (qpOpt :: qps) [a] carries cin (some co) =
              carryStep2km1 a qpOpt cin co ++ div2km1UpdProg a qpOpt cin := rfl
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, hrun⟩ := run_append2 (carryStep2km1 a qpOpt cin co) (div2km1UpdProg a qpOpt cin) m s
          rw [hrun]
          set s1 := run (carryStep2km1 a qpOpt cin co) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis co
              (s.basis co ^^ carry2km1Bit (qVal a) (qpOpt.map qVal) (some (optBit cin s.basis)))⟩ := by
            dsimp only [s1]
            rw [carryStep2km1_run a qpOpt cin co hac
              (fun q hq => ⟨hqp_ne_a q hq, fun h => hqp_disj0 q hq (by simp [h])⟩)
              (fun c hc => ⟨hci_a c hc, hci_co c hc, fun q hq h => hqp_disj0 q hq (by simp [hc, h])⟩) s m1,
              carry2km1Bit_optBit, ha_val, hqp_map]
          rw [div2km1UpdProg_run a qpOpt cin hqp_ne_a hci_a s1 m2]
          have hqp_val1 : optBit qpOpt s1.basis = optBit qpOpt qVal := by
            cases qpOpt with
            | none => rfl
            | some qp =>
              rw [optBit_some, optBit_some, hs1]; dsimp only
              rw [writeBit_of_ne _ _ (fun h => hqp_disj0 qp rfl (by simp [h]))]
              exact hQinit 0 (by simp) qp rfl
          have hci_val1 : optBit cin s1.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci => rw [optBit_some, optBit_some, hs1]; exact writeBit_of_ne _ _ (hci_co ci rfl)
          refine ⟨by rw [hs1], fun j hj => ?_, fun co' hco' => ?_, fun q hq => ?_⟩
          · have hj0 : j = 0 := by simp at hj; (clear * - hj; omega)
            subst hj0; simp only [List.getElem_cons_zero]
            rw [writeBit_self, hqp_val1, hci_val1, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hac, ha_val]; simp [borrow2km1Chain]
          · cases hco'; dsimp only; rw [writeBit_of_ne _ _ hac.symm, hs1]; dsimp only
            rw [writeBit_self]
            cases qps <;> simp [borrow2km1Chain]
          · simp only [optL_some, List.mem_append, List.mem_singleton, not_or] at hq
            dsimp only; rw [writeBit_of_ne _ _ hq.1, hs1]; exact writeBit_of_ne _ _ hq.2
      | cons a' as =>
        cases carries with
        | nil => simp at hcsLen
        | cons co cs =>
          have hlen' : (a' :: as).length ≤ qps.length := by
            simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)
          have hco0 : s.basis co = false := hc0 co (by simp)
          have hac : a ≠ co := ne_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hci_a : ∀ c, cin = some c → c ≠ a := fun c hc => ne_of_nodup_count hndA (fun w => by
            simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hci_co : ∀ c, cin = some c → c ≠ co := fun c hc => ne_of_nodup_count hndA (fun w => by
            simp only [hc, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hunf : exactMul2km1BankAux (qpOpt :: qps) (a :: a' :: as) (co :: cs) cin cout =
              carryStep2km1 a qpOpt cin co ++
              exactMul2km1BankAux qps (a' :: as) cs (some co) cout ++
              carryMeas2km1 a qpOpt cin co ++
              div2km1UpdProg a qpOpt cin := by
            cases qpOpt <;> cases cin <;> simp [exactMul2km1BankAux, div2km1UpdProg, List.append_assoc]
          dsimp only
          rw [hunf]
          obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4 (carryStep2km1 a qpOpt cin co)
            (exactMul2km1BankAux qps (a' :: as) cs (some co) cout)
            (carryMeas2km1 a qpOpt cin co) (div2km1UpdProg a qpOpt cin) m s
          rw [hrun]
          set s1 := run (carryStep2km1 a qpOpt cin co) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis co
              (carry2km1Bit (qVal a) (qpOpt.map qVal) (some (optBit cin s.basis)))⟩ := by
            dsimp only [s1]
            rw [carryStep2km1_run a qpOpt cin co hac
              (fun q hq => ⟨hqp_ne_a q hq, fun h => hqp_disj0 q hq (by simp [h])⟩)
              (fun c hc => ⟨hci_a c hc, hci_co c hc, fun q hq h => hqp_disj0 q hq (by simp [hc, h])⟩) s m1,
              carry2km1Bit_optBit, ha_val, hqp_map, hco0, Bool.false_xor]
          have hndNext : ((a' :: as) ++ cs ++ optL (some co) ++ optL cout).Nodup :=
            nodup_of_count_le hndA (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hpriorNext : ∀ j (hj : j < (a' :: as).length) (qp : Wire),
              qps[j] = some qp → qp ∉ (a' :: as).drop j := fun j hj qp hqp => by
            simpa using hprior (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) qp hqp
          have hqDisjNext : ∀ j (hj : j < (a' :: as).length) (qp : Wire),
              qps[j] = some qp → qp ∉ cs ++ optL (some co) ++ optL cout := by
            intro j hj qp hqp hm
            have hd := hqDisj (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) qp hqp
            simp only [List.mem_append, optL_some, List.mem_singleton] at hd hm
            rcases hm with (hm | heq) | hm
            · exact hd (Or.inl (Or.inl (List.mem_cons_of_mem _ hm)))
            · exact hd (Or.inl (Or.inl (heq ▸ List.mem_cons_self)))
            · exact hd (Or.inr hm)
          have hcs1 : AllZero cs s1.basis := fun w hw => by
            have hwc : w ≠ co := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]; exact hc0 w (List.mem_cons_of_mem _ hw)
          have hQinitNext : ∀ j (hj : j < (a' :: as).length) (qp : Wire),
              qps[j] = some qp → s1.basis qp = qVal qp := fun j hj qp hqp => by
            have hwc : qp ≠ co := fun h => hqDisjNext j hj qp hqp (by simp [h])
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]
            simpa using hQinit (j + 1) (by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)) qp hqp
          have hAinitNext : ∀ w ∈ a' :: as, s1.basis w = qVal w := fun w hw => by
            have hwc : w ≠ co := fun h => by
              subst h; have hcnt := List.nodup_iff_count.mp hndA w
              have h1 := List.count_pos_iff.mpr hw
              simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt h1; (clear * - h1 hcnt; omega)
            rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]; exact hAinit w (List.mem_cons_of_mem _ hw)
          set s2 := run (exactMul2km1BankAux qps (a' :: as) cs (some co) cout) m2 s1
          have hrec := ih qps cs (some co) hndNext (by simp) hlen'
            hpriorNext hqDisjNext (by simp only [List.length_cons] at hcsLen ⊢; (clear * - hcsLen; omega))
            s1 m2 hcs1 hQinitNext hAinitNext
          have ha_not_rec : a ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hco_not_rec : co ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hqp_not_rec : ∀ qp, qpOpt = some qp → qp ∉ (a' :: as) ++ optL cout := fun qp hqp hm => by
            rcases List.mem_append.mp hm with hm | hm
            · exact hqp_not_A qp hqp (List.mem_cons_of_mem _ hm)
            · exact hqp_disj0 qp hqp (by simp [hm])
          have hs2_a : s2.basis a = qVal a := by
            rw [hrec.2.2.2 a ha_not_rec, hs1]; dsimp only; rw [writeBit_of_ne _ _ hac, ha_val]
          have hs2_qp : qpOpt.map s2.basis = qpOpt.map qVal := by
            cases qpOpt with
            | none => rfl
            | some qp =>
              simp only [Option.map_some]
              rw [hrec.2.2.2 qp (hqp_not_rec qp rfl), hs1]; dsimp only
              rw [writeBit_of_ne _ _ (fun h => hqp_disj0 qp rfl (by simp [h]))]
              exact congrArg some (hQinit 0 (by simp) qp rfl)
          have hs2_cin : optBit cin s2.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci =>
              have hci_not_rec : ci ∉ (a' :: as) ++ optL cout := not_mem_of_nodup_count hndA (fun w => by
                simp only [optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
              rw [optBit_some, optBit_some, hrec.2.2.2 ci hci_not_rec, hs1]
              exact writeBit_of_ne _ _ (hci_co ci rfl)
          have hs2_co : s2.basis co = carry2km1Bit (s2.basis a) (qpOpt.map s2.basis) (cin.map s2.basis) := by
            rw [carry2km1Bit_optBit, hs2_a, hs2_qp, hs2_cin, hrec.2.2.2 co hco_not_rec, hs1]; dsimp only
            rw [writeBit_self]
          set s3 := run (carryMeas2km1 a qpOpt cin co) m3 s2
          have hs3 : s3 = ⟨s2.phase, writeBit s2.basis co false⟩ :=
            measureX_carry2km1_peel a qpOpt cin co hac
              (fun q hq h => hqp_disj0 q hq (by simp [h])) hci_co s2 m3 hs2_co
          have hqp_val3 : optBit qpOpt s3.basis = optBit qpOpt qVal := by
            cases qpOpt with
            | none => rfl
            | some qp =>
              rw [optBit_some, optBit_some, hs3]; dsimp only
              rw [writeBit_of_ne _ _ (fun h => hqp_disj0 qp rfl (by simp [h]))]
              simpa [Option.map_some] using hs2_qp
          have hci_val3 : optBit cin s3.basis = optBit cin s.basis := by
            cases cin with
            | none => rfl
            | some ci =>
              rw [optBit_some, optBit_some, hs3]; dsimp only
              rw [writeBit_of_ne _ _ (hci_co ci rfl)]; exact hs2_cin
          rw [div2km1UpdProg_run a qpOpt cin hqp_ne_a hci_a s3 m4]
          refine ⟨by rw [hs3, hrec.1, hs1], fun j hj => ?_, fun cOut hcOut => ?_, fun q hq => ?_⟩
          · cases j with
            | zero =>
              simp only [List.getElem_cons_zero]
              rw [writeBit_self, hqp_val3, hci_val3, hs3]; dsimp only
              rw [writeBit_of_ne _ _ hac, hs2_a]; simp [borrow2km1Chain]
            | succ k =>
              have hk : k < (a' :: as).length := by simp only [List.length_cons] at hj ⊢; (clear * - hj; omega)
              have hwa : (a' :: as)[k] ≠ a := fun h => ha_not_rec (h ▸ List.mem_append_left _ (List.getElem_mem hk))
              have hwc : (a' :: as)[k] ≠ co := fun h => hco_not_rec (h ▸ List.mem_append_left _ (List.getElem_mem hk))
              simp only [List.getElem_cons_succ]
              rw [writeBit_of_ne _ _ hwa, hs3]; dsimp only
              rw [writeBit_of_ne _ _ hwc, hrec.2.1 k hk, hs1]; dsimp only
              rw [optBit_some, writeBit_self]; rfl
          · have hneA : cOut ≠ a := fun h => ha_not_rec (by simp [hcOut, h])
            have hneC : cOut ≠ co := fun h => hco_not_rec (by simp [hcOut, h])
            dsimp only; rw [writeBit_of_ne _ _ hneA, hs3]; dsimp only
            rw [writeBit_of_ne _ _ hneC, hrec.2.2.1 cOut hcOut, hs1]; dsimp only
            rw [writeBit_of_ne _ _ hneC, optBit_some, writeBit_self]; rfl
          · simp only [List.cons_append, List.mem_cons, not_or] at hq
            have hq_not_rec : q ∉ (a' :: as) ++ optL cout := by
              simp only [List.cons_append, List.mem_cons, not_or]; exact hq.2
            dsimp only; rw [writeBit_of_ne _ _ hq.1, hs3]; dsimp only
            by_cases hqc' : q = co
            · subst hqc'; rw [writeBit_self, hco0]
            · rw [writeBit_of_ne _ _ hqc', hrec.2.2.2 q hq_not_rec, hs1]; exact writeBit_of_ne _ _ hqc'

private theorem qopts2km1_length (A : List Wire) (k lo : Nat) (hlo : lo ≤ A.length) :
    A.length - lo ≤ (qopts2km1 A k lo).length := by
  unfold qopts2km1
  split <;> simp <;> (clear * -; omega)

private theorem qopts2km1_getElem (A : List Wire) (k lo j : Nat) (hlo : lo + j < A.length) :
    ∀ (hj : j < (qopts2km1 A k lo).length),
      (qopts2km1 A k lo)[j] =
        if lo + j < k then none else some A[lo + j - k] := by
  intro hj
  unfold qopts2km1
  by_cases hlk : lo < k
  · simp only [hlk, ↓reduceIte]
    by_cases hjk : lo + j < k
    · have h1 : j < (List.replicate (k - lo) (none : Option Wire)).length := by simp; (clear * - hjk; omega)
      simp only [hjk, ↓reduceIte, List.getElem_append_left h1, List.getElem_replicate]
    · have h1 : ¬(j < (List.replicate (k - lo) (none : Option Wire)).length) := by simp; (clear * - hjk; omega)
      simp only [hjk, ↓reduceIte, List.getElem_append_right (Nat.le_of_not_lt h1),
        List.length_replicate, List.getElem_map]
      congr 1; congr 1; (clear * - hlk; omega)
  · have hjk : ¬(lo + j < k) := by (clear * - hlk; omega)
    simp only [hlk, hjk, ↓reduceIte, List.getElem_map, List.getElem_drop]
    congr 1; congr 1; (clear * - hlk; omega)

private theorem borrow2km1Chain_eq_borrow {A : List Wire} (hnd : A.Nodup) (k q0 lo : Nat)
    (hk : 1 ≤ k) :
    ∀ len, lo + len ≤ A.length →
      borrow2km1Chain (wireTarget A q0) ((qopts2km1 A k lo).take len) (slice A lo (lo + len))
        (div2km1Borrow k q0 lo) = div2km1Borrow k q0 (lo + len) := by
  intro len
  induction len generalizing lo with
  | zero => intro _; simp [slice, borrow2km1Chain]
  | succ m ih =>
    intro hle
    have h1 : lo < A.length := by (clear * - hle; omega)
    have hQlen0 : 0 < (qopts2km1 A k lo).length := by
      have := qopts2km1_length A k lo (by (clear * - hle; omega)); omega
    have hQtail : (qopts2km1 A k lo).tail = qopts2km1 A k (lo + 1) := by
      unfold qopts2km1
      by_cases hlk : lo < k
      · by_cases hlk1 : lo + 1 < k
        · simp only [hlk, hlk1, ↓reduceIte]
          rw [show k - lo = (k - (lo + 1)) + 1 by (clear * - hlk; omega), List.replicate_succ, List.cons_append, List.tail_cons]
        · have heq : lo + 1 = k := by (clear * - hlk hlk1; omega)
          simp only [hlk, hlk1, ↓reduceIte, show k - lo = 1 by (clear * - hlk hlk1; omega), List.replicate_one,
            List.cons_append, List.nil_append, List.tail_cons, show lo + 1 - k = 0 by (clear * - hlk; omega), List.drop_zero]
      · have hlk1 : ¬(lo + 1 < k) := by (clear * - hlk; omega)
        simp only [hlk, hlk1, ↓reduceIte]
        have hd : lo - k < A.length := by (clear * - hle; omega)
        rw [List.drop_eq_getElem_cons hd, List.map_cons, List.tail_cons, show lo - k + 1 = lo + 1 - k by (clear * - hlk; omega)]
    have hQcons : (qopts2km1 A k lo).take (m + 1) =
        (qopts2km1 A k lo)[0] :: (qopts2km1 A k (lo + 1)).take m := by
      have hlist : ∀ (L : List (Option Wire)) (hl : 0 < L.length), L.take (m + 1) = L[0] :: L.tail.take m := by
        intro L hl; cases L with | nil => simp at hl | cons _ _ => rfl
      rw [hlist _ hQlen0, hQtail]
    have hslice : slice A lo (lo + (m + 1)) = A[lo] :: slice A (lo + 1) (lo + 1 + m) := by
      unfold slice
      rw [show lo + (m + 1) - lo = m + 1 by (clear * -; omega), show lo + 1 + m - (lo + 1) = m by (clear * -; omega),
          List.drop_eq_getElem_cons h1, List.take_succ_cons]
    rw [hQcons, hslice]
    simp only [borrow2km1Chain, wireTarget_getElem hnd q0 lo h1, qopts2km1_getElem A k lo 0 (by (clear * - hle; omega)) hQlen0,
      Nat.add_zero]
    have hmap : (if lo < k then none else some A[lo - k]).map (wireTarget A q0) =
        if lo < k then none else some (natBit q0 (lo - k)) := by
      by_cases hlk : lo < k
      · simp [hlk]
      · simp only [hlk, ↓reduceIte, Option.map_some, wireTarget_getElem hnd q0 (lo - k) (by (clear * - hle; omega))]
    rw [hmap, ← (div2km1_step_bits k q0 lo hk).2]
    have hrec := ih (lo + 1) (by (clear * - hle; omega))
    simpa only [show lo + 1 + m = lo + (m + 1) by (clear * -; omega)] using hrec

private theorem borrow2km1Chain_drop_eq {A : List Wire} (hnd : A.Nodup) (k q0 lo hi : Nat)
    (hk : 1 ≤ k) (hlo : lo ≤ hi) (hhi : hi ≤ A.length) :
    borrow2km1Chain (wireTarget A q0) (qopts2km1 A k lo) (slice A lo hi) (div2km1Borrow k q0 lo) =
      div2km1Borrow k q0 hi := by
  have htake : ∀ (Q : List (Option Wire)) (B : List Wire) (c0 : Bool), B.length ≤ Q.length →
      borrow2km1Chain (wireTarget A q0) Q B c0 =
      borrow2km1Chain (wireTarget A q0) (Q.take B.length) B c0 := by
    intro Q B
    induction B generalizing Q with
    | nil => intro c0 _; cases Q <;> simp [borrow2km1Chain]
    | cons b bs ih =>
      intro c0 hle
      cases Q with
      | nil => simp at hle
      | cons q qs =>
        simp only [List.length_cons, List.take_succ_cons, borrow2km1Chain]
        exact ih qs _ (by simp only [List.length_cons] at hle; (clear * - hle; omega))
  have hlenB : (slice A lo hi).length = hi - lo := slice_length_of_le A lo hi hhi
  have hQlen := qopts2km1_length A k lo (by (clear * - hhi hlo; omega))
  rw [htake _ _ _ (by (clear * - hQlen hhi hlenB; omega)), hlenB]
  have heq : lo + (hi - lo) = hi := by (clear * - hlo; omega)
  have h := borrow2km1Chain_eq_borrow hnd k q0 lo hk (hi - lo) (by (clear * - hhi hlo; omega))
  simpa only [heq] using h

private theorem exactDiv2km1Bank_spec (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire)
    (hnd : (A ++ carries ++ optL cin ++ optL cout).Nodup)
    (hk : 1 ≤ k) (hlo : lo < hi) (hhi : hi ≤ A.length)
    (hcsLen : hi - lo - 1 ≤ carries.length)
    (q0 : Nat) (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hCin : optBit cin s.basis = div2km1Borrow k q0 lo)
    (hLow : ∀ i (hi' : i < lo), s.basis A[i] = natBit q0 i)
    (hSeg : ∀ i (h1 : lo ≤ i) (h2 : i < hi), s.basis A[i] = natBit ((2 ^ k - 1) * q0) i) :
    let out := run (exactDiv2km1Bank A k lo hi carries cin cout) m s
    out.phase = s.phase ∧
    (∀ i (h1 : lo ≤ i) (h2 : i < hi), out.basis A[i] = natBit q0 i) ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ div2km1Borrow k q0 hi)) ∧
    ∀ q, q ∉ slice A lo hi ++ optL cout → out.basis q = s.basis q := by
  have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hSlen : (slice A lo hi).length = hi - lo := slice_length_of_le A lo hi hhi
  have hndA : (slice A lo hi ++ carries ++ optL cin ++ optL cout).Nodup :=
    nodup_of_count_le hnd (fun w => by have h1 := count_slice_le A lo hi w; simp only [List.count_append]; (clear * - h1; omega))
  have hQlen : (slice A lo hi).length ≤ (qopts2km1 A k lo).length := by
    have := qopts2km1_length A k lo (by (clear * - hhi hlo; omega)); omega
  have hSget : ∀ j (hj : j < (slice A lo hi).length), (slice A lo hi)[j] = A[lo + j] := fun j hj => by
    unfold slice; simp
  have hprior : ∀ j (hj : j < (slice A lo hi).length) (qp : Wire),
      (qopts2km1 A k lo)[j] = some qp → qp ∉ (slice A lo hi).drop j := by
    intro j hj qp hqp hm
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ] at hqp
    by_cases hjk : lo + j < k
    · simp [hjk] at hqp
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hqp
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hm
      have hidx : lo + (j + t) < A.length := by simp only [List.length_drop, hSlen] at ht; (clear * - hhi ht; omega)
      have hget : ((slice A lo hi).drop j)[t] = A[lo + (j + t)] := by simp [slice, Nat.add_assoc]
      rw [hget, ← hqp] at hteq
      have hz6 := (List.Nodup.getElem_inj_iff hAnd).mp hteq; (clear * - hjk hk hz6; omega)
  have hqDisj : ∀ j (hj : j < (slice A lo hi).length) (qp : Wire),
      (qopts2km1 A k lo)[j] = some qp → qp ∉ carries ++ optL cin ++ optL cout := by
    intro j hj qp hqp hm
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ] at hqp
    by_cases hjk : lo + j < k
    · simp [hjk] at hqp
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hqp
      have hmemA : qp ∈ A := hqp ▸ List.getElem_mem (by (clear * - hSlen hhi hj; omega))
      have hcnt := List.nodup_iff_count.mp hnd qp
      have h1 := List.count_pos_iff.mpr hmemA
      have h2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt h2; (clear * - h1 h2 hcnt; omega)
  have hQinit : ∀ j (hj : j < (slice A lo hi).length) (qp : Wire),
      (qopts2km1 A k lo)[j] = some qp → qp ∉ slice A lo hi → s.basis qp = wireTarget A q0 qp := by
    intro j hj qp hqp hnot
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ] at hqp
    by_cases hjk : lo + j < k
    · simp [hjk] at hqp
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hqp
      subst hqp
      have hlt_lo : lo + j - k < lo := by
        by_contra hge
        have ht : lo + j - k - lo < (slice A lo hi).length := by (clear * - hj; omega)
        apply hnot
        have hmem : (slice A lo hi)[lo + j - k - lo] ∈ slice A lo hi := List.getElem_mem ht
        have heq : (slice A lo hi)[lo + j - k - lo] = A[lo + j - k] := by rw [hSget]; congr 1; (clear * - hge; omega)
        exact heq ▸ hmem
      rw [hLow (lo + j - k) hlt_lo, wireTarget_getElem hAnd q0 (lo + j - k) (by (clear * - hSlen hhi hj; omega))]
  have hAinit : ∀ j (hj : j < (slice A lo hi).length),
      s.basis (slice A lo hi)[j] =
        (wireTarget A q0 (slice A lo hi)[j] ^^ optBit (qopts2km1 A k lo)[j] (wireTarget A q0) ^^
          borrow2km1Chain (wireTarget A q0) ((qopts2km1 A k lo).take j) ((slice A lo hi).take j)
            (optBit cin s.basis)) := by
    intro j hj
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [hSget j hj, wireTarget_getElem hAnd q0 (lo + j) (by (clear * - hSlen hhi hj; omega)),
        qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ, hCin]
    have htk : (slice A lo hi).take j = slice A lo (lo + j) := by
      unfold slice; rw [List.take_take, Nat.min_eq_left (by (clear * - hSlen hj; omega)), show lo + j - lo = j by (clear * -; omega)]
    rw [htk, borrow2km1Chain_eq_borrow hAnd k q0 lo hk j (by (clear * - hSlen hhi hj; omega)), hSeg (lo + j) (by (clear * -; omega)) (by (clear * - hSlen hj; omega))]
    have hst := (div2km1_step_bits k q0 (lo + j) hk).1
    by_cases hjk : lo + j < k
    · simp only [hjk, ↓reduceIte, optBit_none] at hst ⊢; exact hst
    · simp only [hjk, ↓reduceIte, optBit_some, wireTarget_getElem hAnd q0 (lo + j - k) (by (clear * - hSlen hhi hj; omega))] at hst ⊢
      exact hst
  have haux := exactDiv2km1BankAux_spec (wireTarget A q0) (qopts2km1 A k lo) (slice A lo hi)
    carries cin cout hndA (by (clear * - hSlen hlo; omega)) hQlen hprior hqDisj (by (clear * - hSlen hcsLen; omega)) s m hc0 hQinit hAinit
  dsimp only [exactDiv2km1Bank]
  refine ⟨haux.1, fun i h1 h2 => ?_, fun co hco => ?_, haux.2.2.2⟩
  · have hmem : A[i] ∈ slice A lo hi := by
      have hj : i - lo < (slice A lo hi).length := by (clear * - h2 hSlen hlo; omega)
      have heq : (slice A lo hi)[i - lo] = A[i] := by rw [hSget]; congr 1; (clear * - h1; omega)
      exact heq ▸ List.getElem_mem hj
    rw [haux.2.1 A[i] hmem, wireTarget_getElem hAnd q0 i (by (clear * - h2 hhi; omega))]
  · rw [haux.2.2.1 co hco, hCin, borrow2km1Chain_drop_eq hAnd k q0 lo hi hk (by (clear * - hlo; omega)) hhi]

private theorem exactMul2km1Bank_spec (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire)
    (hnd : (A ++ carries ++ optL cin ++ optL cout).Nodup)
    (hk : 1 ≤ k) (hlo : lo < hi) (hhi : hi ≤ A.length)
    (hcsLen : hi - lo - 1 ≤ carries.length)
    (q0 : Nat) (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hCin : optBit cin s.basis = div2km1Borrow k q0 lo)
    (hInit : ∀ i (hi' : i < hi), s.basis A[i] = natBit q0 i) :
    let out := run (exactMul2km1Bank A k lo hi carries cin cout) m s
    out.phase = s.phase ∧
    (∀ i (h1 : lo ≤ i) (h2 : i < hi), out.basis A[i] = natBit ((2 ^ k - 1) * q0) i) ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ div2km1Borrow k q0 hi)) ∧
    ∀ q, q ∉ slice A lo hi ++ optL cout → out.basis q = s.basis q := by
  have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hSlen : (slice A lo hi).length = hi - lo := slice_length_of_le A lo hi hhi
  have hndA : (slice A lo hi ++ carries ++ optL cin ++ optL cout).Nodup :=
    nodup_of_count_le hnd (fun w => by have h1 := count_slice_le A lo hi w; simp only [List.count_append]; (clear * - h1; omega))
  have hQlen : (slice A lo hi).length ≤ (qopts2km1 A k lo).length := by
    have := qopts2km1_length A k lo (by (clear * - hhi hlo; omega)); omega
  have hSget : ∀ j (hj : j < (slice A lo hi).length), (slice A lo hi)[j] = A[lo + j] := fun j hj => by
    unfold slice; simp
  have hprior : ∀ j (hj : j < (slice A lo hi).length) (qp : Wire),
      (qopts2km1 A k lo)[j] = some qp → qp ∉ (slice A lo hi).drop j := by
    intro j hj qp hqp hm
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ] at hqp
    by_cases hjk : lo + j < k
    · simp [hjk] at hqp
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hqp
      obtain ⟨t, ht, hteq⟩ := List.mem_iff_getElem.mp hm
      have hidx : lo + (j + t) < A.length := by simp only [List.length_drop, hSlen] at ht; (clear * - hhi ht; omega)
      have hget : ((slice A lo hi).drop j)[t] = A[lo + (j + t)] := by simp [slice, Nat.add_assoc]
      rw [hget, ← hqp] at hteq
      have hz7 := (List.Nodup.getElem_inj_iff hAnd).mp hteq; (clear * - hjk hk hz7; omega)
  have hqDisj : ∀ j (hj : j < (slice A lo hi).length) (qp : Wire),
      (qopts2km1 A k lo)[j] = some qp → qp ∉ carries ++ optL cin ++ optL cout := by
    intro j hj qp hqp hm
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ] at hqp
    by_cases hjk : lo + j < k
    · simp [hjk] at hqp
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hqp
      have hmemA : qp ∈ A := hqp ▸ List.getElem_mem (by (clear * - hSlen hhi hj; omega))
      have hcnt := List.nodup_iff_count.mp hnd qp
      have h1 := List.count_pos_iff.mpr hmemA
      have h2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt h2; (clear * - h1 h2 hcnt; omega)
  have hQinit : ∀ j (hj : j < (slice A lo hi).length) (qp : Wire),
      (qopts2km1 A k lo)[j] = some qp → s.basis qp = wireTarget A q0 qp := by
    intro j hj qp hqp
    have hjQ : j < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    rw [qopts2km1_getElem A k lo j (by (clear * - hSlen hhi hj; omega)) hjQ] at hqp
    by_cases hjk : lo + j < k
    · simp [hjk] at hqp
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hqp
      subst hqp
      rw [hInit (lo + j - k) (by (clear * - hSlen hj; omega)), wireTarget_getElem hAnd q0 (lo + j - k) (by (clear * - hSlen hhi hj; omega))]
  have hAinit : ∀ w ∈ slice A lo hi, s.basis w = wireTarget A q0 w := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    rw [hSget j hj, hInit (lo + j) (by (clear * - hSlen hj; omega)), wireTarget_getElem hAnd q0 (lo + j) (by (clear * - hSlen hhi hj; omega))]
  have haux := exactMul2km1BankAux_spec (wireTarget A q0) (qopts2km1 A k lo) (slice A lo hi)
    carries cin cout hndA (by (clear * - hSlen hlo; omega)) hQlen hprior hqDisj (by (clear * - hSlen hcsLen; omega)) s m hc0 hQinit hAinit
  dsimp only [exactMul2km1Bank]
  refine ⟨haux.1, fun i h1 h2 => ?_, fun co hco => ?_, haux.2.2.2⟩
  · have hj : i - lo < (slice A lo hi).length := by (clear * - h2 hSlen hlo; omega)
    have hjQ : i - lo < (qopts2km1 A k lo).length := Nat.lt_of_lt_of_le hj hQlen
    have hbit := haux.2.1 (i - lo) hj
    have hidxA : A[lo + (i - lo)]'(by (clear * - h2 hhi hlo; omega)) = A[i] := by congr 1; (clear * - h1; omega)
    rw [hSget (i - lo) hj, hidxA] at hbit
    have hopt : (if lo + (i - lo) < k then none else some (A[lo + (i - lo) - k]'(by (clear * - h2 hhi hlo; omega)))) =
        (if i < k then none else some (A[i - k]'(by (clear * - h2 hhi; omega)))) := by
      by_cases hik : i < k
      · simp [show lo + (i - lo) < k by (clear * - h1 hik; omega), hik]
      · simp only [show ¬(lo + (i - lo) < k) by (clear * - hik; omega), hik, ↓reduceIte, Option.some.injEq]
        congr 1; (clear * - h1; omega)
    rw [hbit, wireTarget_getElem hAnd q0 i (by (clear * - h2 hhi; omega)),
        qopts2km1_getElem A k lo (i - lo) (by (clear * - h2 hhi hlo; omega)) hjQ, hopt, hCin]
    have htk : (slice A lo hi).take (i - lo) = slice A lo (lo + (i - lo)) := by
      unfold slice; rw [List.take_take, Nat.min_eq_left (by (clear * - h2; omega)), show lo + (i - lo) - lo = i - lo by (clear * -; omega)]
    rw [htk, borrow2km1Chain_eq_borrow hAnd k q0 lo hk (i - lo) (by (clear * - h2 hhi hlo; omega)), show lo + (i - lo) = i by (clear * - h1; omega)]
    have hst := (div2km1_step_bits k q0 i hk).1
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte, optBit_none] at hst ⊢; exact hst.symm
    · simp only [hik, ↓reduceIte, optBit_some, wireTarget_getElem hAnd q0 (i - k) (by (clear * - h2 hhi; omega))] at hst ⊢
      exact hst.symm
  · rw [haux.2.2.1 co hco, hCin, borrow2km1Chain_drop_eq hAnd k q0 lo hi hk (by (clear * - hlo; omega)) hhi]

private theorem exactDiv2km1KBCAux_spec (fuel : Nat) (A : List Wire) (k pos : Nat)
    (curCin : Option Wire) (pool : Pool)
    (hnd : (A ++ optL curCin ++ pool).Nodup)
    (hk : 1 ≤ k) (hpos : pos < A.length)
    (hfuel : A.length - pos ≤ fuel) (hcap : A.length - pos ≤ kbcCap pool.length)
    (q0 : Nat) (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hCin : optBit curCin s.basis = div2km1Borrow k q0 pos)
    (hLow : ∀ i (hi : i < pos), s.basis A[i] = natBit q0 i)
    (hHi : ∀ i (h1 : pos ≤ i) (h2 : i < A.length), s.basis A[i] = natBit ((2 ^ k - 1) * q0) i) :
    let res := exactDiv2km1KBCAux fuel A k pos curCin pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (∀ i (hi : i < A.length), out.basis A[i] = natBit q0 i) ∧
    Div2km1Kept k q0 res.2.1 out.basis ∧
    KbcLayout pos A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ slice A pos A.length ++ keptWires res.2.1 → out.basis q = s.basis q := by
  induction fuel generalizing pos curCin pool s m with
  | zero => (clear * - hfuel hpos; omega)
  | succ f ih =>
    have hnotge : ¬(pos ≥ A.length) := by (clear * - hpos; omega)
    dsimp only
    unfold exactDiv2km1KBCAux
    simp only [hnotge, ↓reduceIte]
    by_cases hrem : A.length - pos - 1 ≤ pool.length
    · simp only [hrem, ↓reduceIte]
      obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (A.length - pos - 1) pool hrem
      set cs := (alloc (A.length - pos - 1) pool).1
      set p1 := (alloc (A.length - pos - 1) pool).2
      have hrel := release_perm cs p1
      have hpermFin : List.Perm (release cs p1) pool := hrel.2.trans hperm1
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
      have hndB : (A ++ cs ++ optL curCin ++ optL none).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have hp := hperm1.count_eq w
          simp only [List.count_append, optL_none, List.count_nil] at hp ⊢; (clear * - hp; omega))
      have hB := exactDiv2km1Bank_spec A k pos A.length cs curCin none hndB hk hpos (le_refl _)
        (by (clear * - hcsLen; omega)) q0 s m hcs0 hCin hLow hHi
      refine ⟨hB.1, fun i hi => ?_, fun _ hm => by simp at hm, ?_, ?_, fun q hq => ?_⟩
      · by_cases hlt : i < pos
        · have hnot : A[i] ∉ slice A pos A.length ++ optL none := by
            intro hm; simp only [optL_none, List.append_nil] at hm
            obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
            have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
            have hSlen : (slice A pos A.length).length = A.length - pos := slice_length_of_le A pos A.length (le_refl _)
            have hget : (slice A pos A.length)[j] = A[pos + j] := by unfold slice; simp
            rw [hget] at hjeq
            have hz8 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hlt hz8; omega)
          rw [hB.2.2.2 A[i] hnot, hLow i hlt]
        · exact hB.2.1 i (by (clear * - hlt; omega)) hi
      · simp only [KbcLayout, hrel.1]; exact ⟨hpos, by (clear * - hcsLen; omega)⟩
      · simpa only [keptWires_nil, List.nil_append] using hpermFin
      · simp only [keptWires_nil, List.append_nil] at hq
        exact hB.2.2.2 q (by simpa using hq)
    · simp only [hrem, ↓reduceIte]
      have hav2 : 2 ≤ pool.length := by
        by_contra hlt
        have : pool.length = 0 ∨ pool.length = 1 := by (clear * - hlt; omega)
        rcases this with h0 | h1
        · rw [h0, kbcCap_zero] at hcap; (clear * - hcap hrem; omega)
        · rw [h1] at hcap; simp [kbcCap] at hcap; (clear * - h1 hcap hrem; omega)
      set bsz := pool.length
      obtain ⟨hp1Len, hperm1⟩ := alloc1_perm pool (by (clear * - hav2; omega))
      set kc := (alloc1 pool).1
      set p1 := (alloc1 pool).2
      obtain ⟨hcsLen, hp2Len, hperm2⟩ := alloc_perm (bsz - 1) p1 (by (clear * - hp1Len; omega))
      set cs := (alloc (bsz - 1) p1).1
      set p2 := (alloc (bsz - 1) p1).2
      have hrel := release_perm cs p2
      set p3 := release cs p2
      have hp3Len : p3.length = bsz - 1 := by (clear * - hcsLen hp1Len hp2Len hrel; omega)
      have hp3Perm : List.Perm (kc :: p3) pool := ((hrel.2.trans hperm2).cons kc).trans hperm1
      have hkc0 : s.basis kc = false := hpool kc (hp3Perm.subset (by simp))
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => hperm1.subset (List.mem_cons_of_mem _ (hperm2.subset (List.mem_append_left _ hw)))) hpool
      have hndB : (A ++ cs ++ optL curCin ++ optL (some kc)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := hperm1.count_eq w; have h2 := hperm2.count_eq w
          simp only [List.count_append, count_cons_eq, optL_some, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega))
      let prg1 := exactDiv2km1Bank A k pos (pos + bsz) cs curCin (some kc)
      let res2 := exactDiv2km1KBCAux f A k (pos + bsz) (some kc) p3
      obtain ⟨m1, m2, hrun⟩ := run_append2 prg1 res2.1 m s
      rw [hrun]
      set s1 := run prg1 m1 s
      have hB := exactDiv2km1Bank_spec A k pos (pos + bsz) cs curCin (some kc) hndB hk
        (by (clear * - hav2; omega)) (by (clear * - hrem; omega)) (by (clear * - hcsLen; omega)) q0 s m1 hcs0 hCin hLow (fun i h1 h2 => hHi i h1 (by (clear * - h2 hrem; omega)))
      have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
      have hA_not_seg : ∀ i (hi : i < A.length), (i < pos ∨ pos + bsz ≤ i) →
          A[i] ∉ slice A pos (pos + bsz) ++ optL (some kc) := by
        intro i hi hor hm
        simp only [List.mem_append, optL_some, List.mem_singleton] at hm
        rcases hm with hm | heq
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have hSlen : (slice A pos (pos + bsz)).length = bsz := by rw [slice_length]; (clear * - hrem; omega)
          have hget : (slice A pos (pos + bsz))[j] = A[pos + j] := by unfold slice; simp
          rw [hget] at hjeq
          have hz9 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hSlen hj hor hz9; omega)
        · have hcnt := List.nodup_iff_count.mp hnd kc
          have h1 := List.count_pos_iff.mpr (heq ▸ List.getElem_mem hi)
          have h2 := List.count_pos_iff.mpr (hp3Perm.subset (by simp) : kc ∈ pool)
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
      have hndRec : (A ++ optL (some kc) ++ p3).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have hp := hp3Perm.count_eq w
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at hp ⊢; (clear * - hp; omega))
      have hp3Zero : AllZero p3 s1.basis := fun w hw => by
        have hnot : w ∉ slice A pos (pos + bsz) ++ optL (some kc) := by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have hp := hp3Perm.count_eq w
          have h1 := List.count_pos_iff.mpr hw
          have hsa := count_slice_le A pos (pos + bsz) w
          simp only [List.mem_append, optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append, count_cons_eq] at hcnt hp; (clear * - h1 h2 hcnt hp hsa; omega)
          · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; (clear * - h1 hcnt hp; omega)
        rw [hB.2.2.2 w hnot]
        exact hpool w (hp3Perm.subset (List.mem_cons_of_mem _ hw))
      have hkc1 : optBit (some kc) s1.basis = div2km1Borrow k q0 (pos + bsz) := by
        rw [optBit_some, hB.2.2.1 kc rfl, hkc0, Bool.false_xor]
      have hLow1 : ∀ i (hi : i < pos + bsz), s1.basis A[i] = natBit q0 i := fun i hi => by
        by_cases hlt : i < pos
        · rw [hB.2.2.2 A[i] (hA_not_seg i (by (clear * - hi hrem; omega)) (Or.inl hlt)), hLow i hlt]
        · exact hB.2.1 i (by (clear * - hlt; omega)) hi
      have hHi1 : ∀ i (h1 : pos + bsz ≤ i) (h2 : i < A.length),
          s1.basis A[i] = natBit ((2 ^ k - 1) * q0) i := fun i h1 h2 => by
        rw [hB.2.2.2 A[i] (hA_not_seg i h2 (Or.inr h1)), hHi i (by (clear * - h1; omega)) h2]
      have hcapNext : A.length - (pos + bsz) ≤ kbcCap p3.length := by
        rw [hp3Len]; have := kbcCap_step bsz (by (clear * - hav2; omega)); omega
      have hrec := ih (pos + bsz) (some kc) p3 hndRec (by (clear * - hrem; omega)) (by (clear * - hav2 hfuel; omega)) hcapNext
        s1 m2 hp3Zero hkc1 hLow1 hHi1
      have hpermFin : List.Perm (kc :: keptWires res2.2.1 ++ res2.2.2) pool := by
        rw [List.cons_append]; exact (hrec.2.2.2.2.1.cons kc).trans hp3Perm
      have hlenFin : res2.2.2.length + res2.2.1.length = bsz - 1 := by
        have := hrec.2.2.2.2.1.length_eq
        dsimp only [res2] at this ⊢
        simp only [List.length_append, keptWires_length, hp3Len] at this; omega
      have hkc_not_rec : kc ∉ slice A (pos + bsz) A.length ++ keptWires res2.2.1 := by
        intro hm
        have hcnt := List.nodup_iff_count.mp hndRec kc
        have hp2 := hrec.2.2.2.2.1.count_eq kc
        have hsa := count_slice_le A (pos + bsz) A.length kc
        simp only [List.mem_append] at hm
        rcases hm with hm | hm
        · have h2 := List.count_pos_iff.mpr hm
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt hsa; omega)
        · have h2 := List.count_pos_iff.mpr hm
          dsimp only [res2] at h2 hp2
          simp only [List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp2; (clear * - h2 hcnt hp2; omega)
      refine ⟨hrec.1.trans hB.1, hrec.2.1, fun e he => ?_, ?_, hpermFin, fun q hq => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · rw [hrec.2.2.2.2.2 kc hkc_not_rec]; simpa using hkc1
        · exact hrec.2.2.1 e he
      · dsimp only [KbcLayout]
        refine ⟨rfl, by (clear * - hav2; omega), by (clear * - hrem; omega), ?_, hrec.2.2.2.1⟩
        change bsz - 1 ≤ res2.2.2.length + res2.2.1.length; (clear * - hlenFin; omega)
      · simp only [List.mem_append, keptWires_cons, List.mem_cons, not_or] at hq
        have hq_not_lo : q ∉ slice A pos (pos + bsz) := fun hm =>
          hq.1 (by rw [slice_split A pos (pos + bsz) A.length (by (clear * -; omega)) (by (clear * - hrem; omega))]; exact List.mem_append_left _ hm)
        have hq_not_hi : q ∉ slice A (pos + bsz) A.length := fun hm =>
          hq.1 (by rw [slice_split A pos (pos + bsz) A.length (by (clear * -; omega)) (by (clear * - hrem; omega))]; exact List.mem_append_right _ hm)
        have hrec_fr := hrec.2.2.2.2.2 q (by simp [hq_not_hi, hq.2.2])
        rw [hrec_fr, hB.2.2.2 q (by simp [hq_not_lo, hq.2.1])]

/-- **Exact `exactDiv2km1KBC` Hoare / State-Run Spec** (`div15` at `k=4`). -/
theorem exactDiv2km1KBC_spec (A : List Wire) (k : Nat) (pool : Pool)
    (hnd : (A ++ pool).Nodup) (hk : 1 ≤ k) (hkA : k ≤ A.length)
    (hcap : A.length ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := exactDiv2km1KBC A k pool
    let out := run res.1 m s
    let a0 := regValue A s.basis
    let q0 := regValue A out.basis
    out.phase = s.phase ∧
    ((2 ^ k - 1) * q0) % 2 ^ A.length = a0 ∧
    Div2km1Kept k q0 res.2.1 out.basis ∧
    KbcLayout 0 A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ A ++ keptWires res.2.1 → out.basis q = s.basis q := by
  have hodd : (2 ^ k - 1) % 2 = 1 := by
    cases k with
    | zero => (clear * - hk; omega)
    | succ k' =>
      have hp : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ]; ring
      have hpos : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
      (clear * - hpos; omega)
  obtain ⟨q0, hq0_lt, hq0_mod⟩ := exists_odd_mul_mod_pow (2 ^ k - 1) hodd A.length (regValue A s.basis) (regValue_lt A s.basis)
  have hndAux : (A ++ optL none ++ pool).Nodup := by simpa using hnd
  have hHi : ∀ i (h1 : 0 ≤ i) (h2 : i < A.length), s.basis A[i] = natBit ((2 ^ k - 1) * q0) i := fun i _ h2 => by
    rw [natBit_eq_bitAt A i h2 s.basis, ← hq0_mod, mod_pow_eq_bit_mod _ i A.length h2]
  have h := exactDiv2km1KBCAux_spec A.length A k 0 none pool hndAux hk (by (clear * - hk hkA; omega)) (by (clear * -; omega)) (by (clear * - hcap; omega))
    q0 s m hpool (by rw [optBit_none, div2km1Borrow_zero]) (fun _ hi => by (clear * -; omega)) hHi
  dsimp only [exactDiv2km1KBC] at h ⊢
  have hregQ : regValue A (run (exactDiv2km1KBCAux A.length A k 0 none pool).1 m s).basis = q0 := by
    apply regValue_eq_of_bits hq0_lt
    intro i hi
    rw [h.2.1 i hi]; unfold natBit
    have h2 : (q0 / 2 ^ i) % 2 = 0 ∨ (q0 / 2 ^ i) % 2 = 1 := by (clear * -; omega)
    rcases h2 with h2 | h2 <;> simp [h2]
  rw [hregQ]
  refine ⟨h.1, hq0_mod, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun q hq => h.2.2.2.2.2 q (fun hm => by
    simp only [List.mem_append, not_or] at hq
    rcases List.mem_append.mp hm with hm | hm
    · exact hq.1 (mem_of_mem_slice hm)
    · exact hq.2 hm)⟩

private theorem exactMul2km1KBCLoop_append (A : List Wire) (k : Nat) (l1 l2 : List RevBank) (pool : Pool) :
    exactMul2km1KBCLoop A k (l1 ++ l2) pool =
      let r1 := exactMul2km1KBCLoop A k l1 pool
      let r2 := exactMul2km1KBCLoop A k l2 r1.2
      (r1.1 ++ r2.1, r2.2) := by
  induction l1 generalizing pool with
  | nil => simp [exactMul2km1KBCLoop]
  | cons bk bks ih =>
    simp only [List.cons_append, exactMul2km1KBCLoop, ih, List.append_assoc]

private theorem exactMul2km1KBC_aux (A : List Wire) (k pos : Nat) (kept : List BankEntry)
    (curCin : Option Wire) (pool : Pool)
    (hnd : (A ++ optL curCin ++ keptWires kept ++ pool).Nodup)
    (hk : 1 ≤ k)
    (avMin : Nat) (hlay : KbcLayout pos A.length avMin kept) (hav : avMin ≤ pool.length)
    (q0 : Nat) (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hCin : optBit curCin s.basis = div2km1Borrow k q0 pos)
    (hInit : ∀ i (hi : i < A.length), s.basis A[i] = natBit q0 i)
    (hKept : Div2km1Kept k q0 kept s.basis) :
    let res := exactMul2km1KBCLoop A k (buildRevBanks A.length pos curCin none kept).reverse pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (∀ i (h1 : pos ≤ i) (h2 : i < A.length), out.basis A[i] = natBit ((2 ^ k - 1) * q0) i) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ slice A pos A.length ++ keptWires kept → out.basis q = s.basis q := by
  induction kept generalizing pos curCin pool s m with
  | nil =>
    obtain ⟨hpos, hrem⟩ := hlay
    dsimp only
    simp only [buildRevBanks, hpos, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
      exactMul2km1KBCLoop, List.append_nil, Bool.false_eq_true, show pos + (A.length - pos) = A.length by (clear * - hpos; omega)]
    obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (A.length - pos - 1) pool (by (clear * - hav hrem; omega))
    set cs := (alloc (A.length - pos - 1) pool).1
    set p1 := (alloc (A.length - pos - 1) pool).2
    have hrel := release_perm cs p1
    have hndB : (A ++ cs ++ optL curCin ++ optL none).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have hp := hperm1.count_eq w
        simp only [List.count_append, optL_none, List.count_nil] at hp ⊢; (clear * - hp; omega))
    have hcs0 : AllZero cs s.basis :=
      AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
    have hB := exactMul2km1Bank_spec A k pos A.length cs curCin none hndB hk hpos (le_refl _)
      (by (clear * - hcsLen; omega)) q0 s m hcs0 hCin hInit
    refine ⟨hB.1, hB.2.1, AllZero.nil _, hrel.2.trans hperm1, fun q hq => ?_⟩
    simp only [keptWires_nil, List.append_nil] at hq
    exact hB.2.2.2 q (by simpa using hq)
  | cons e es ih =>
    obtain ⟨hpos_e, hbsz, hlt_e, hcap_e, hlay_es⟩ := hlay
    subst hpos_e
    set pos1 := e.pos + e.bsz
    dsimp only
    simp only [buildRevBanks, List.reverse_cons]
    rw [exactMul2km1KBCLoop_append]
    set resHi := exactMul2km1KBCLoop A k (buildRevBanks A.length pos1 (some e.kc) none es).reverse pool
    have hndHi : (A ++ optL (some e.kc) ++ keptWires es ++ pool).Nodup :=
      nodup_of_count_le hnd (fun w => by
        simp only [List.count_append, optL_some, keptWires_cons, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hkc_val : optBit (some e.kc) s.basis = div2km1Borrow k q0 pos1 := hKept e (by simp)
    have hKept_es : Div2km1Kept k q0 es s.basis := fun e' he' => hKept e' (List.mem_cons_of_mem _ he')
    set p1Pool := resHi.2
    simp only [exactMul2km1KBCLoop, ↓reduceIte, List.append_nil]
    obtain ⟨m1, m2, hrun⟩ := run_append2 resHi.1
      (exactMul2km1Bank A k e.pos pos1 (alloc (e.bsz - 1) p1Pool).1 curCin (some e.kc)) m s
    rw [hrun]
    set s1 := run resHi.1 m1 s
    have hHi := ih pos1 (some e.kc) pool hndHi hlay_es hav s m1 hpool hkc_val hInit hKept_es
    have hp1Len : p1Pool.length = es.length + pool.length := by
      have := hHi.2.2.2.1.length_eq
      simp only [List.length_append, keptWires_length] at this; exact this
    obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (e.bsz - 1) p1Pool (by (clear * - hav hcap_e hp1Len; omega))
    set cs := (alloc (e.bsz - 1) p1Pool).1
    set p2 := (alloc (e.bsz - 1) p1Pool).2
    have hrel := release_perm cs p2
    have hrel1 := release1_perm e.kc (release cs p2)
    have hpermFin : List.Perm (release1 e.kc (release cs p2)) (keptWires (e :: es) ++ pool) := by
      have h1 : List.Perm (release cs p2) (keptWires es ++ pool) := (hrel.2.trans hpermCs).trans hHi.2.2.2.1
      simpa only [keptWires_cons, List.cons_append] using hrel1.2.trans (h1.cons e.kc)
    have hndLo : (A ++ cs ++ optL curCin ++ optL (some e.kc)).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have h3 := (hpermCs.trans hHi.2.2.2.1).count_eq w
        simp only [List.count_append, keptWires_cons, optL_some, count_cons_eq, List.count_nil] at h3 ⊢; (clear * - h3; omega))
    have hp1Zero : AllZero p1Pool s1.basis := by
      apply AllZero.of_perm hHi.2.2.2.1
      apply AllZero.append hHi.2.2.1
      exact hpool.congr (fun w hw => hHi.2.2.2.2 w (fun hm => by
        have hcnt := List.nodup_iff_count.mp hnd w
        have hsa := count_slice_le A pos1 A.length w
        have hw1 := List.count_pos_iff.mpr hw
        simp only [List.mem_append] at hm
        rcases hm with hm | hm
        · have hw2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at hcnt; (clear * - hcnt hsa hw1 hw2; omega)
        · have hw2 := List.count_pos_iff.mpr hm
          simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - hcnt hw1 hw2; omega)))
    have hcs0 : AllZero cs s1.basis :=
      AllZero.of_subset (fun w hw => hpermCs.subset (List.mem_append_left _ hw)) hp1Zero
    have hAnd : A.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
    have hnotHi_A : ∀ i (hi : i < pos1), A[i] ∉ slice A pos1 A.length ++ keptWires es := by
      intro i hi hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        have hSlen : (slice A pos1 A.length).length = A.length - pos1 := slice_length_of_le A pos1 A.length (le_refl _)
        have hget : (slice A pos1 A.length)[j] = A[pos1 + j] := by unfold slice; simp
        rw [hget] at hjeq
        have hz10 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - hi hz10; omega)
      · have hcnt := List.nodup_iff_count.mp hnd A[i]
        have h1 := List.count_pos_iff.mpr (List.getElem_mem (by (clear * - hi hlt_e; omega) : i < A.length))
        have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt; omega)
    have hnotHi_cin : ∀ w ∈ optL curCin, w ∉ slice A pos1 A.length ++ keptWires es := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsa := count_slice_le A pos1 A.length w
      have h1 := List.count_pos_iff.mpr hw
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt hsa; omega)
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt; omega)
    have hnotHi_kc : e.kc ∉ slice A pos1 A.length ++ keptWires es := by
      intro hm
      have hcnt := List.nodup_iff_count.mp hnd e.kc
      have hsa := count_slice_le A pos1 A.length e.kc
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt hsa; omega)
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega)
    have hCin1 : optBit curCin s1.basis = div2km1Borrow k q0 e.pos :=
      (optBit_congr curCin _ s.basis (fun w hw => hHi.2.2.2.2 w (hnotHi_cin w hw))).trans hCin
    have hInit1 : ∀ i (hi : i < pos1), s1.basis A[i] = natBit q0 i := fun i hi =>
      (hHi.2.2.2.2 A[i] (hnotHi_A i hi)).trans (hInit i (by (clear * - hi hlt_e; omega)))
    have hLo := exactMul2km1Bank_spec A k e.pos pos1 cs curCin (some e.kc) hndLo hk
      (by (clear * - hbsz; omega)) (by (clear * - hlt_e; omega)) (by (clear * - hcsLen; omega)) q0 s1 m2 hcs0 hCin1 hInit1
    have hnotLo_A : ∀ i (h1 : pos1 ≤ i) (h2 : i < A.length), A[i] ∉ slice A e.pos pos1 ++ optL (some e.kc) := by
      intro i h1 h2 hm
      simp only [List.mem_append, optL_some, List.mem_singleton] at hm
      rcases hm with hm | heq
      · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
        have hSlen : (slice A e.pos pos1).length = e.bsz := by rw [slice_length]; (clear * - hlt_e; omega)
        have hget : (slice A e.pos pos1)[j] = A[e.pos + j] := by unfold slice; simp
        rw [hget] at hjeq
        have hz11 := (List.Nodup.getElem_inj_iff hAnd).mp hjeq; (clear * - h1 hSlen hj hz11; omega)
      · have hcnt := List.nodup_iff_count.mp hnd e.kc
        have h1' := List.count_pos_iff.mpr (heq ▸ List.getElem_mem h2)
        simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1' hcnt; omega)
    have hnotLo_es : ∀ w ∈ keptWires es, w ∉ slice A e.pos pos1 ++ optL (some e.kc) := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsa := count_slice_le A e.pos pos1 w
      have h1 := List.count_pos_iff.mpr hw
      simp only [List.mem_append, optL_some, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · have h2 := List.count_pos_iff.mpr hm
        simp only [List.count_append, keptWires_cons, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt hsa; omega)
      · simp only [List.count_append, keptWires_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
    refine ⟨hLo.1.trans hHi.1, fun i h1 h2 => ?_, ?_, hpermFin, fun q hq => ?_⟩
    · by_cases hlt : i < pos1
      · exact hLo.2.1 i h1 hlt
      · rw [hLo.2.2.2 A[i] (hnotLo_A i (by (clear * - hlt; omega)) h2), hHi.2.1 i (by (clear * - hlt; omega)) h2]
    · apply AllZero.cons
      · rw [hLo.2.2.1 e.kc rfl, hHi.2.2.2.2 e.kc hnotHi_kc]
        simpa [optBit_some] using congrArg (· ^^ div2km1Borrow k q0 pos1) hkc_val |>.trans (Bool.xor_self _)
      · exact hHi.2.2.1.congr (fun w hw => hLo.2.2.2 w (hnotLo_es w hw))
    · simp only [List.mem_append, keptWires_cons, List.mem_cons, not_or] at hq
      have hq_not_lo : q ∉ slice A e.pos pos1 := fun hm =>
        hq.1 (by rw [slice_split A e.pos pos1 A.length (by (clear * -; omega)) (by (clear * - hlt_e; omega))]; exact List.mem_append_left _ hm)
      have hq_not_hi : q ∉ slice A pos1 A.length := fun hm =>
        hq.1 (by rw [slice_split A e.pos pos1 A.length (by (clear * -; omega)) (by (clear * - hlt_e; omega))]; exact List.mem_append_right _ hm)
      rw [hLo.2.2.2 q (by simp [hq_not_lo, hq.2.1]), hHi.2.2.2.2 q (by simp [hq_not_hi, hq.2.2])]

/-- **Exact `exactMul2km1KBC` Hoare / State-Run Spec** (`mul15` at `k=4`). -/
theorem exactMul2km1KBC_spec (A : List Wire) (k : Nat) (kept : List BankEntry) (pool : Pool)
    (hnd : (A ++ keptWires kept ++ pool).Nodup) (hk : 1 ≤ k) (hkA : k ≤ A.length)
    (avMin : Nat) (hlay : KbcLayout 0 A.length avMin kept) (hav : avMin ≤ pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hKept : Div2km1Kept k (regValue A s.basis) kept s.basis) :
    let res := exactMul2km1KBC A k kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue A out.basis = ((2 ^ k - 1) * regValue A s.basis) % 2 ^ A.length ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ A ++ keptWires kept → out.basis q = s.basis q := by
  have hndAux : (A ++ optL none ++ keptWires kept ++ pool).Nodup := by simpa using hnd
  have hInit : ∀ i (hi : i < A.length), s.basis A[i] = natBit (regValue A s.basis) i :=
    fun i hi => natBit_eq_bitAt A i hi s.basis
  have h := exactMul2km1KBC_aux A k 0 kept none pool hndAux hk avMin hlay hav
    (regValue A s.basis) s m hpool (by rw [optBit_none, div2km1Borrow_zero]) hInit hKept
  dsimp only [exactMul2km1KBC] at h ⊢
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, fun q hq => h.2.2.2.2 q (by simpa [slice_zero_length] using hq)⟩
  apply regValue_eq_of_bits (Nat.mod_lt _ (Nat.two_pow_pos A.length))
  intro i hi
  rw [h.2.1 i (Nat.zero_le i) hi, ← mod_pow_eq_bit_mod _ i A.length hi]
  unfold natBit
  have h2 : (((2 ^ k - 1) * regValue A s.basis) % 2 ^ A.length / 2 ^ i) % 2 = 0 ∨
      (((2 ^ k - 1) * regValue A s.basis) % 2 ^ A.length / 2 ^ i) % 2 = 1 := by (clear * -; omega)
  rcases h2 with h2 | h2 <;> simp [h2]

theorem exactDiv15KBC_spec (A : List Wire) (pool : Pool)
    (hnd : (A ++ pool).Nodup) (hA : 4 ≤ A.length) (hcap : A.length ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := exactDiv15KBC A pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    (15 * regValue A out.basis) % 2 ^ A.length = regValue A s.basis ∧
    Div2km1Kept 4 (regValue A out.basis) res.2.1 out.basis ∧
    KbcLayout 0 A.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ A ++ keptWires res.2.1 → out.basis q = s.basis q :=
  exactDiv2km1KBC_spec A 4 pool hnd (by (clear * -; omega)) hA hcap s m hpool

theorem exactMul15KBC_spec (A : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (A ++ keptWires kept ++ pool).Nodup) (hA : 4 ≤ A.length)
    (avMin : Nat) (hlay : KbcLayout 0 A.length avMin kept) (hav : avMin ≤ pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hKept : Div2km1Kept 4 (regValue A s.basis) kept s.basis) :
    let res := exactMul15KBC A kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue A out.basis = (15 * regValue A s.basis) % 2 ^ A.length ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ A ++ keptWires kept → out.basis q = s.basis q :=
  exactMul2km1KBC_spec A 4 kept pool hnd (by (clear * -; omega)) hA avMin hlay hav s m hpool hKept

/-! ## Section 4: Direct `0-liveT` Signed Triangular Leaf Squarers (`rawMakeSquare`, `rawClearSquare`, `signedDiagSub`/`Add`, `directSquareMake`/`Clear`) -/

private theorem signedRawValue_even (xs : List Wire) (b : BasisState) :
    2 ∣ signedRawValue xs b := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons c xs ih =>
    cases xs with
    | nil => exact ⟨(b c).toNat, rfl⟩
    | cons d tail =>
      simp only [signedRawValue]
      exact ⟨signedDeltaValue c (d :: tail) b + 2 * signedRawValue (d :: tail) b, by ring⟩

private theorem signedRawValue_congr (xs : List Wire) (b1 b2 : BasisState)
    (h : ∀ w ∈ xs, b1 w = b2 w) : signedRawValue xs b1 = signedRawValue xs b2 := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases xs with
    | nil => simp [signedRawValue, h c (by simp)]
    | cons d tail =>
      simp only [signedRawValue]
      have hrest : ∀ w ∈ d :: tail, b1 w = b2 w := fun w hw => h w (List.mem_cons_of_mem _ hw)
      have hdelta : signedDeltaValue c (d :: tail) b1 = signedDeltaValue c (d :: tail) b2 := by
        simp only [signedDeltaValue, h c (by simp), regValue_congr (d :: tail) b1 b2 hrest]
      rw [hdelta, ih hrest]

private theorem signedRawValue_div2_step (c d : Wire) (tail : List Wire) (b : BasisState) :
    signedRawValue (c :: d :: tail) b / 2 =
      signedDeltaValue c (d :: tail) b + 4 * (signedRawValue (d :: tail) b / 2) := by
  obtain ⟨r, hr⟩ := signedRawValue_even (d :: tail) b
  simp only [signedRawValue, hr]
  have h1 : 2 * signedDeltaValue c (d :: tail) b + 4 * (2 * r) =
      2 * (signedDeltaValue c (d :: tail) b + 4 * r) := by ring
  rw [h1, Nat.mul_div_cancel_left _ (by (clear * -; omega)), Nat.mul_div_cancel_left _ (by (clear * -; omega))]

private theorem signedDeltaValue_lt (c : Wire) (rest : List Wire) (b : BasisState) :
    signedDeltaValue c rest b ≤ 2 ^ rest.length := by
  have hlt := regValue_lt rest b
  unfold signedDeltaValue
  cases b c
  · simp only [Bool.false_eq_true, ↓reduceIte]; (clear * - hlt; omega)
  · simp only [↓reduceIte]; (clear * - hlt; omega)

private theorem row0InitLoop_run (c0 : Wire) (rest ws : List Wire)
    (hnd : (c0 :: rest ++ ws).Nodup) (hlen : rest.length = ws.length)
    (s : State) (m : List Bool) :
    let out := run (row0InitLoop c0 rest ws) m s
    out.phase = s.phase ∧
    (∀ i (hi : i < ws.length), out.basis ws[i] = (s.basis ws[i] ^^ !(s.basis rest[i] ^^ s.basis c0))) ∧
    ∀ q, q ∉ ws → out.basis q = s.basis q := by
  induction rest generalizing ws s m with
  | nil =>
    cases ws with
    | nil => exact ⟨rfl, fun _ hi => by simp at hi, fun _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hcw : c0 ≠ w := ne_of_nodup_count hnd (fun u => by
        simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hrw : r ≠ w := ne_of_nodup_count hnd (fun u => by
        simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hw_ws : w ∉ ws' := not_mem_of_nodup_count hnd (fun u => by
        simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hndNext : (c0 :: rs ++ ws').Nodup := nodup_of_count_le hnd (fun u => by
        simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hunf : row0InitLoop c0 (r :: rs) (w :: ws') = [.CX r w, .X w, .CX c0 w] ++ row0InitLoop c0 rs ws' := rfl
      dsimp only
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 [.CX r w, .X w, .CX c0 w] (row0InitLoop c0 rs ws') m s
      rw [hrun]
      set s1 := run [.CX r w, .X w, .CX c0 w] m1 s
      have hs1 : s1 = ⟨s.phase, writeBit s.basis w (s.basis w ^^ !(s.basis r ^^ s.basis c0))⟩ := by
        simp only [s1, run, writeBit_self, writeBit_of_ne _ _ hrw, writeBit_of_ne _ _ hcw]
        apply State.extensionality; · rfl
        · funext u; by_cases hu : u = w
          · subst hu; simp only [writeBit_self]
            cases s.basis u <;> cases s.basis r <;> cases s.basis c0 <;> rfl
          · simp [writeBit_of_ne _ _ hu]
      have hrec := ih ws' hndNext (by simp only [List.length_cons] at hlen; (clear * - hlen; omega)) s1 m2
      refine ⟨hrec.1.trans (by rw [hs1]), fun i hi => ?_, fun q hq => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [hrec.2.2 w hw_ws, hs1]; exact writeBit_self _ _ _
        | succ k =>
          have hk : k < ws'.length := by simp only [List.length_cons] at hi; (clear * - hi; omega)
          have hkR : k < rs.length := by simp only [List.length_cons] at hlen; (clear * - hk hlen; omega)
          have hwk : ws'[k] ≠ w := fun h => hw_ws (h ▸ List.getElem_mem hk)
          have hrk : rs[k] ≠ w := fun h => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem hkR)
            simp only [List.cons_append, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          simp only [List.getElem_cons_succ]
          rw [hrec.2.1 k hk, hs1]; dsimp only
          rw [writeBit_of_ne _ _ hwk, writeBit_of_ne _ _ hrk, writeBit_of_ne _ _ hcw]
      · simp only [List.mem_cons, not_or] at hq
        rw [hrec.2.2 q hq.2, hs1]; exact writeBit_of_ne _ _ hq.1

private theorem row0AndChain_spec (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire)
    (hnd : (kin :: rowMid ++ [rLast] ++ cs).Nodup)
    (hmid : 1 ≤ rowMid.length) (hcs : rowMid.length - 1 ≤ cs.length)
    (s : State) (m : List Bool) (hc0 : AllZero cs s.basis) (hlast0 : s.basis rLast = false) :
    let out := run (row0AndChain kin rowMid rLast cs) m s
    out.phase = s.phase ∧
    regValue (rowMid ++ [rLast]) out.basis = regValue rowMid s.basis + (s.basis kin).toNat ∧
    ∀ q, q ∉ rowMid ++ [rLast] → out.basis q = s.basis q := by
  induction rowMid generalizing kin cs s m with
  | nil => simp at hmid
  | cons rj rs ih =>
    have hkr : kin ≠ rj := ne_of_nodup_count hnd (fun w => by
      simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hkl : kin ≠ rLast := ne_of_nodup_count hnd (fun w => by
      simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hrl : rj ≠ rLast := ne_of_nodup_count hnd (fun w => by
      simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases rs with
    | nil =>
      simp only [row0AndChain, List.singleton_append]
      refine ⟨rfl, ?_, fun q hq => ?_⟩
      · simp only [run, regValue_cons_eq, regValue_singleton_eq, regValue_nil_eq, Nat.mul_zero,
          Nat.add_zero, hlast0, Bool.false_xor, writeBit_self,
          writeBit_of_ne _ _ hkr, writeBit_of_ne _ _ hrl, writeBit_of_ne _ _ hrl.symm,
          writeBit_of_ne _ _ hkl]
        cases s.basis kin <;> cases s.basis rj <;> rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
        simp only [run, writeBit_of_ne _ _ hq.1, writeBit_of_ne _ _ hq.2]
    | cons r' rs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hco0 : s.basis co = false := hc0 co (by simp)
        have hkc : kin ≠ co := ne_of_nodup_count hnd (fun w => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrc : rj ≠ co := ne_of_nodup_count hnd (fun w => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hlc : rLast ≠ co := ne_of_nodup_count hnd (fun w => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        dsimp only
        unfold row0AndChain
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX kin rj co]
          (row0AndChain co (r' :: rs') rLast cs') [.measureX co [] [.CZ kin rj], .CX kin rj] m s
        rw [hrun]
        set s1 := run [.CCX kin rj co] m1 s
        have hs1 : s1 = ⟨s.phase, writeBit s.basis co (s.basis kin && s.basis rj)⟩ := by
          simp [s1, run, hco0]
        have hndNext : (co :: (r' :: rs') ++ [rLast] ++ cs').Nodup :=
          nodup_of_count_le hnd (fun w => by
            simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hcs1 : AllZero cs' s1.basis := fun w hw => by
          have hwc : w ≠ co := fun h => by
            subst h; have hcnt := List.nodup_iff_count.mp hnd w
            have h1 := List.count_pos_iff.mpr hw
            simp only [List.cons_append, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hwc]; exact hc0 w (List.mem_cons_of_mem _ hw)
        have hlast1 : s1.basis rLast = false := by
          rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hlc, hlast0]
        set s2 := run (row0AndChain co (r' :: rs') rLast cs') m2 s1
        have hrec := ih co cs' hndNext (by simp) (by simp only [List.length_cons] at hcs ⊢; (clear * - hcs; omega))
          s1 m2 hcs1 hlast1
        have hnotRec : ∀ w, (w = kin ∨ w = rj ∨ w = co) → w ∉ (r' :: rs') ++ [rLast] := by
          intro w hw hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have h2 := List.count_pos_iff.mpr hm
          simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt h2
          rcases hw with rfl | rfl | rfl <;> (simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h2 hcnt; omega))
        have hs2_co : s2.basis co = (s2.basis kin && s2.basis rj) := by
          rw [hrec.2.2 co (hnotRec co (Or.inr (Or.inr rfl))),
              hrec.2.2 kin (hnotRec kin (Or.inl rfl)),
              hrec.2.2 rj (hnotRec rj (Or.inr (Or.inl rfl))), hs1]; dsimp only
          rw [writeBit_self, writeBit_of_ne _ _ hkc, writeBit_of_ne _ _ hrc]
        have hbwd_split : ([.measureX co [] [.CZ kin rj], .CX kin rj] : Program) =
            [.measureX co [] [.CZ kin rj]] ++ [.CX kin rj] := rfl
        rw [hbwd_split]
        obtain ⟨m3a, m3b, hrun3⟩ := run_append2 [.measureX co [] [.CZ kin rj]] [.CX kin rj] m3 s2
        rw [hrun3, measureX_and_peel' kin rj co hkc hrc s2 m3a hs2_co]
        simp only [run, writeBit_of_ne _ _ hrc, writeBit_of_ne _ _ hkc]
        have hs2_kin : s2.basis kin = s.basis kin := by
          rw [hrec.2.2 kin (hnotRec kin (Or.inl rfl)), hs1]; exact writeBit_of_ne _ _ hkc
        have hs2_rj : s2.basis rj = s.basis rj := by
          rw [hrec.2.2 rj (hnotRec rj (Or.inr (Or.inl rfl))), hs1]; exact writeBit_of_ne _ _ hrc
        have htail_s3 : regValue ((r' :: rs') ++ [rLast])
            (writeBit (writeBit s2.basis co false) rj (s2.basis rj ^^ s2.basis kin)) =
            regValue (r' :: rs') s.basis + (s.basis kin && s.basis rj).toNat := by
          have h1 : regValue ((r' :: rs') ++ [rLast])
              (writeBit (writeBit s2.basis co false) rj (s2.basis rj ^^ s2.basis kin)) =
              regValue ((r' :: rs') ++ [rLast]) s2.basis :=
            regValue_congr _ _ _ (fun w hw => by
              have hwr : w ≠ rj := fun h => hnotRec rj (Or.inr (Or.inl rfl)) (h ▸ hw)
              have hwc : w ≠ co := fun h => hnotRec co (Or.inr (Or.inr rfl)) (h ▸ hw)
              rw [writeBit_of_ne _ _ hwr, writeBit_of_ne _ _ hwc])
          have h2 : regValue (r' :: rs') s1.basis = regValue (r' :: rs') s.basis :=
            regValue_congr _ _ _ (fun w hw => by
              have hwc : w ≠ co := fun h => hnotRec co (Or.inr (Or.inr rfl)) (h ▸ List.mem_append_left _ hw)
              rw [hs1]; exact writeBit_of_ne _ _ hwc)
          rw [h1, hrec.2.1, h2, hs1]; dsimp only; rw [writeBit_self]
        refine ⟨hrec.1.trans (by rw [hs1]), ?_, fun q hq => ?_⟩
        · rw [List.cons_append, regValue_cons_eq, htail_s3, writeBit_self, hs2_rj, hs2_kin]
          conv_rhs => rw [regValue_cons_eq]
          cases s.basis kin <;> cases s.basis rj <;> simp <;> (clear * -; omega)
        · simp only [List.cons_append, List.mem_cons, not_or] at hq
          have hq_not_rec : q ∉ (r' :: rs') ++ [rLast] := by
            simp only [List.cons_append, List.mem_cons, not_or]; exact hq.2
          rw [writeBit_of_ne _ _ hq.1]
          by_cases hqc : q = co
          · subst hqc; rw [writeBit_self, hco0]
          · rw [writeBit_of_ne _ _ hqc, hrec.2.2 q hq_not_rec, hs1]; exact writeBit_of_ne _ _ hqc

private theorem rawMakeRows_spec (xs dstSlice : List Wire) (pool : Pool)
    (hnd : (xs ++ dstSlice ++ pool).Nodup)
    (hx : 1 ≤ xs.length) (hd : 2 * xs.length - 1 ≤ dstSlice.length)
    (hp : xs.length - 2 ≤ pool.length)
    (s : State) (m : List Bool)
    (hhi0 : AllZero (dstSlice.drop (xs.length - 1)) s.basis)
    (hpool : AllZero pool s.basis) :
    let res := rawMakeRows xs dstSlice pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dstSlice out.basis = regValue dstSlice s.basis + signedRawValue xs s.basis / 2 ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dstSlice → out.basis q = s.basis q := by
  induction xs generalizing dstSlice pool s m with
  | nil => simp at hx
  | cons ci rest ih =>
    cases rest with
    | nil =>
      cases dstSlice with
      | nil => simp at hd
      | cons dTop ds =>
        have hxd : ci ≠ dTop := ne_of_nodup_count hnd (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hd0 : s.basis dTop = false := hhi0 dTop (by simp)
        simp only [rawMakeRows, signedRawValue, run]
        refine ⟨trivial, ?_, List.Perm.refl _, fun q hq => ?_⟩
        · have hds : regValue ds (writeBit s.basis dTop (s.basis dTop ^^ s.basis ci)) = regValue ds s.basis :=
            regValue_congr ds _ _ (fun w hw => by
              have hne : w ≠ dTop := fun h => by
                subst h; have hcnt := List.nodup_iff_count.mp hnd w
                have h1 := List.count_pos_iff.mpr hw
                simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
              exact writeBit_of_ne _ _ hne)
          rw [regValue_cons_eq, regValue_cons_eq, hds, writeBit_self, hd0, Bool.false_xor,
              Bool.toNat_false, Nat.zero_add, Nat.mul_div_cancel_left _ (by (clear * -; omega))]
          (clear * -; omega)
        · simp only [List.mem_cons, not_or] at hq
          exact writeBit_of_ne _ _ hq.1
    | cons x' xs' =>
      set rest := x' :: xs'
      set k := rest.length
      have hk1 : 1 ≤ k := by simp [k, rest]
      have hdst_ge : 2 * k + 1 ≤ dstSlice.length := by
        simp only [List.length_cons, k, rest] at hd ⊢; (clear * - hd; omega)
      set row := dstSlice.take (k + 1)
      set rowLo := row.take k
      have hrowLen : row.length = k + 1 := by simp [row, k, rest] at hd ⊢; (clear * - hd; omega)
      have hrowLoLen : rowLo.length = k := by simp [rowLo, hrowLen]
      have hrow_split : row = rowLo ++ [row[k]'(by (clear * - hrowLen; omega))] := by
        have h1 := (List.take_append_drop k row).symm
        have h2 : row.drop k = [row[k]'(by (clear * - hrowLen; omega))] := by
          rw [List.drop_eq_getElem_cons (by (clear * - hrowLen; omega)), List.drop_eq_nil_of_le (by (clear * - hrowLen; omega))]
        rw [h2] at h1; exact h1
      have hrowTop_eq : (row.drop k).headD 0 = row[k]'(by (clear * - hrowLen; omega)) := by
        rw [List.drop_eq_getElem_cons (by (clear * - hrowLen; omega))]; rfl
      set rowTop := (row.drop k).headD 0
      obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (k - 1) pool (by simp [k, rest] at hp ⊢; (clear * - hp; omega))
      set cs := (alloc (k - 1) pool).1
      set p1 := (alloc (k - 1) pool).2
      have hrel := release_perm cs p1
      have hp2Perm : List.Perm (release cs p1) pool := hrel.2.trans hperm1
      set pRow : Program :=
        W4_Toom4_Square.xorWhenFalse ci rowLo ++
        addGidney rest rowLo cs (some ci) (some rowTop) ++
        W4_Toom4_Square.xorWhenFalse ci row
      set resRest := rawMakeRows rest (dstSlice.drop 2) (release cs p1)
      dsimp only
      have hunf : rawMakeRows (ci :: rest) dstSlice pool = (pRow ++ resRest.1, resRest.2) := rfl
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 pRow resRest.1 m s
      rw [hrun]
      obtain ⟨m1a, m1b, m1c, hrunRow⟩ := run_append3 (W4_Toom4_Square.xorWhenFalse ci rowLo)
        (addGidney rest rowLo cs (some ci) (some rowTop)) (W4_Toom4_Square.xorWhenFalse ci row) m1 s
      have hndRow : (ci :: row).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_take_le dstSlice (k + 1) w
        simp only [row, List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
      have hndRowLo : (ci :: rowLo).Nodup := nodup_of_count_le hndRow (fun w => by
        have h1 := count_take_le row k w
        simp only [rowLo, count_cons_eq]; (clear * - h1; omega))
      have hndAdd : (rest ++ rowLo ++ cs ++ optL (some ci) ++ optL (some rowTop)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_take_le dstSlice (k + 1) w
          have h2 : rowLo.count w + [rowTop].count w = row.count w := by
            have := congrArg (List.count w) hrow_split
            simp only [List.count_append, rowTop, hrowTop_eq] at this ⊢; exact this.symm
          have h3 := hperm1.count_eq w
          simp only [rest, row, List.count_append, count_cons_eq, optL_some, List.count_nil] at h2 h3 ⊢; (clear * - h1 h2 h3; omega))
      set s1a := run (W4_Toom4_Square.xorWhenFalse ci rowLo) m1a s
      have h1a := xorWhenFalse_spec ci rowLo hndRowLo s m1a
      have hcs0 : AllZero cs s1a.basis := fun w hw => by
        have hwn : w ∉ rowLo := fun hm => by
          have hcnt := List.nodup_iff_count.mp hndAdd w
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
        rw [h1a.2.2 w hwn]; exact hpool w (hperm1.subset (List.mem_append_left _ hw))
      set s1b := run (addGidney rest rowLo cs (some ci) (some rowTop)) m1b s1a
      have h1b := addGidney_spec rest rowLo cs (some ci) (some rowTop) hndAdd (by (clear * - hk1 hrowLoLen; omega)) (by (clear * - hrowLoLen; omega))
        (by (clear * - hcsLen hrowLoLen; omega)) s1a m1b hcs0
      set s1 := run pRow m1 s
      have hs1_eq : s1 = run (W4_Toom4_Square.xorWhenFalse ci row) m1c s1b := hrunRow
      have h1c := xorWhenFalse_spec ci row hndRow s1b m1c
      have hrowTop0 : s.basis rowTop = false := by
        have hmem : rowTop ∈ dstSlice.drop k := by
          have hget : rowTop = dstSlice[k]'(by (clear * - hdst_ge; omega)) := by
            rw [hrowTop_eq]; simp [row]
          rw [hget]
          have h0 : 0 < (dstSlice.drop k).length := by simp; (clear * - hdst_ge; omega)
          have heq : (dstSlice.drop k)[0] = dstSlice[k]'(by (clear * - hdst_ge; omega)) := by simp
          exact heq ▸ List.getElem_mem h0
        exact hhi0 rowTop (by simpa [k, rest] using hmem)
      have hrowLo_lt : regValue rowLo s.basis < 2 ^ k := by
        rw [← hrowLoLen]; exact regValue_lt rowLo s.basis
      have hrest_lt : regValue rest s.basis < 2 ^ k := regValue_lt rest s.basis
      have hdisj_rowLo : ∀ w, (w ∈ rest ∨ w = ci ∨ w = rowTop) → w ∉ rowLo := by
        intro w hw hm
        have hcnt := List.nodup_iff_count.mp hndAdd w
        have h1 := List.count_pos_iff.mpr hm
        simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at hcnt
        rcases hw with hw | rfl | rfl
        · have hz12 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz12; omega)
        · simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
        · simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
      have hrest1a : regValue rest s1a.basis = regValue rest s.basis :=
        regValue_congr rest _ _ (fun w hw => h1a.2.2 w (hdisj_rowLo w (Or.inl hw)))
      have hci1a : s1a.basis ci = s.basis ci := h1a.2.2 ci (hdisj_rowLo ci (Or.inr (Or.inl rfl)))
      have htop1a : s1a.basis rowTop = false := (h1a.2.2 rowTop (hdisj_rowLo rowTop (Or.inr (Or.inr rfl)))).trans hrowTop0
      have hci1b : s1b.basis ci = s.basis ci := by
        have hci_not : ci ∉ rowLo ++ optL (some rowTop) := by
          intro hm; simp only [List.mem_append, optL_some, List.mem_singleton] at hm
          rcases hm with hm | heq
          · exact hdisj_rowLo ci (Or.inr (Or.inl rfl)) hm
          · have hcnt := List.nodup_iff_count.mp hndAdd ci
            simp only [heq, List.count_append, optL_some, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - hcnt; omega)
        rw [h1b.2.2.2 ci hci_not, hci1a]
      have hrow_s1b : regValue row s1b.basis =
          regValue rowLo s1a.basis + regValue rest s.basis + (s.basis ci).toNat := by
        conv_lhs => rw [hrow_split, regValue_append_eq]
        rw [hrowLoLen, ← hrowTop_eq, regValue_singleton_eq]
        rw [h1b.2.1, h1b.2.2.1 rowTop rfl, hrowLoLen, hrest1a, optVal_some, hci1a, htop1a, Bool.false_xor]
        set S := regValue rowLo s1a.basis + regValue rest s.basis + (s.basis ci).toNat
        have hS_lt : S < 2 * 2 ^ k := by
          have hz13 : regValue rowLo s1a.basis < 2 ^ k := by rw [← hrowLoLen]; exact regValue_lt _ _
          have hz14 : (s.basis ci).toNat ≤ 1 := by cases s.basis ci <;> decide
          (clear * - hrest_lt hz13 hz14; omega)
        by_cases hge : 2 ^ k ≤ S
        · simp only [hge, decide_true, Bool.toNat_true, Nat.mul_one]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by (clear * - hS_lt; omega))]; (clear * - hge; omega)
        · simp only [hge, decide_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
          rw [Nat.mod_eq_of_lt (by (clear * - hge; omega))]
      have hrow_s1 : regValue row s1.basis =
          regValue rowLo s.basis + signedDeltaValue ci rest s.basis := by
        rw [hs1_eq, h1c.2.1, hci1b, hrow_s1b, h1a.2.1, hrowLen, hrowLoLen]
        unfold signedDeltaValue
        have hk_eq : rest.length = k := rfl
        rw [hk_eq]
        cases s.basis ci
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
          have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
          (clear * - hrest_lt hrowLo_lt; omega)
        · simp only [↓reduceIte, Bool.toNat_true]; (clear * -; omega)
      have hs1_frame : ∀ q, q ∉ row → s1.basis q = s.basis q := fun q hq => by
        have hq_lo : q ∉ rowLo := fun hm => hq (List.mem_of_mem_take hm)
        have hq_top : q ≠ rowTop := fun h => hq (h ▸ (by rw [hrowTop_eq]; exact List.getElem_mem (by (clear * - hrowLen; omega))))
        rw [hs1_eq, h1c.2.2 q hq, h1b.2.2.2 q (by simp [hq_lo, hq_top]), h1a.2.2 q hq_lo]
      have hs1_phase : s1.phase = s.phase := by
        rw [hs1_eq]; exact h1c.1.trans (h1b.1.trans h1a.1)
      have hdrop_zero1 : AllZero (dstSlice.drop (k + 1)) s1.basis := fun w hw => by
        have hwn : w ∉ row := fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have ht := count_take_add_drop dstSlice (k + 1) w
          have h1 := List.count_pos_iff.mpr hm; have h2 := List.count_pos_iff.mpr hw
          simp only [row, List.count_append] at hcnt h1; (clear * - h1 h2 hcnt ht; omega)
        rw [hs1_frame w hwn]
        have hsub : w ∈ dstSlice.drop k := by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          have h1 : j + 1 < (dstSlice.drop k).length := by simp at hj ⊢; (clear * - hj; omega)
          have heq : (dstSlice.drop k)[j + 1] = (dstSlice.drop (k + 1))[j] := by
            simp only [List.getElem_drop]; congr 1; (clear * -; omega)
          exact heq ▸ List.getElem_mem h1
        exact hhi0 w (by simpa [k, rest] using hsub)
      have hndNext : (rest ++ dstSlice.drop 2 ++ release cs p1).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_drop_le dstSlice 2 w; have h2 := hp2Perm.count_eq w
          simp only [List.count_append, count_cons_eq] at h2 ⊢; (clear * - h1 h2; omega))
      have hp2Zero : AllZero (release cs p1) s1.basis := fun w hw => by
        have hw_pool : w ∈ pool := hp2Perm.subset hw
        have hwn : w ∉ row := fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw_pool; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
        rw [hs1_frame w hwn]; exact hpool w hw_pool
      have hrec := ih (dstSlice.drop 2) (release cs p1) hndNext hk1 (by simp [k, rest] at hd ⊢; (clear * - hd; omega))
        (by rw [hp2Perm.length_eq]; simp [k, rest] at hp ⊢; (clear * - hp; omega)) s1 m2
        (by rw [List.drop_drop, show 2 + (rest.length - 1) = k + 1 by (clear * - hk1; omega)]; exact hdrop_zero1) hp2Zero
      have hdst_s1 : regValue dstSlice s1.basis = regValue dstSlice s.basis + signedDeltaValue ci rest s.basis := by
        have hsp1 : dstSlice = row ++ dstSlice.drop (k + 1) := (List.take_append_drop (k + 1) dstSlice).symm
        have hsp0 : dstSlice = dstSlice.take k ++ dstSlice.drop k := (List.take_append_drop k dstSlice).symm
        have htk : dstSlice.take k = rowLo := by simp [rowLo, row, List.take_take, Nat.min_eq_left (by (clear * -; omega) : k ≤ k + 1)]
        have hz0 : regValue (dstSlice.drop k) s.basis = 0 :=
          (allZero_iff_regValue_zero _ _).mp (by simpa [k, rest] using hhi0)
        have hz1 : regValue (dstSlice.drop (k + 1)) s1.basis = 0 :=
          (allZero_iff_regValue_zero _ _).mp hdrop_zero1
        conv_lhs => rw [hsp1, regValue_append_eq]
        conv_rhs => rw [hsp0, regValue_append_eq]
        rw [hz1, hz0, htk, hrow_s1, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
      have hrest_s1 : signedRawValue rest s1.basis = signedRawValue rest s.basis :=
        signedRawValue_congr rest _ _ (fun w hw => hs1_frame w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
          simp only [List.count_append, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt; omega)))
      refine ⟨hrec.1.trans hs1_phase, ?_, hrec.2.2.1.trans hp2Perm, fun q hq => ?_⟩
      · have hsp2 : dstSlice = dstSlice.take 2 ++ dstSlice.drop 2 := (List.take_append_drop 2 dstSlice).symm
        have htk2Len : (dstSlice.take 2).length = 2 := by simp; (clear * - hdst_ge hk1; omega)
        have htk2_eq : regValue (dstSlice.take 2) (run resRest.1 m2 s1).basis = regValue (dstSlice.take 2) s1.basis :=
          regValue_congr _ _ _ (fun w hw => hrec.2.2.2 w (fun hm => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have ht := count_take_add_drop dstSlice 2 w
            have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt ht; omega)))
        conv_lhs => rw [hsp2, regValue_append_eq]
        rw [htk2Len, htk2_eq, hrec.2.1, hrest_s1]
        have hbase : regValue (dstSlice.take 2) s1.basis + 2 ^ 2 * regValue (dstSlice.drop 2) s1.basis =
            regValue dstSlice s1.basis := by
          conv_rhs => rw [hsp2, regValue_append_eq, htk2Len]
        rw [signedRawValue_div2_step ci x' xs' s.basis]
        have : 2 ^ 2 * (regValue (dstSlice.drop 2) s1.basis + signedRawValue rest s.basis / 2) =
            2 ^ 2 * regValue (dstSlice.drop 2) s1.basis + 4 * (signedRawValue rest s.basis / 2) := by ring
        rw [this, ← Nat.add_assoc, hbase, hdst_s1]; dsimp only [rest]; (clear * -; omega)
      · rw [hrec.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm)),
            hs1_frame q (fun hm => hq (List.mem_of_mem_take hm))]

private def rawMakeRow0Pair (c0 : Wire) (rest dstFrom1 : List Wire) (pool : Pool) : Program × Pool :=
  let k0 := rest.length
  let row0 := dstFrom1.take (k0 + 1)
  let pre := row0InitLoop c0 rest (row0.take k0)
  if k0 = 1 then
    match row0 with
    | w0 :: w1 :: _ => (pre ++ [Instr.CX w0 w1, Instr.X w0], pool)
    | _ => (pre, pool)
  else
    let (cs, p1') := alloc (k0 - 2) pool
    let w0 := row0.headD 0
    let rowMid := (row0.drop 1).take (k0 - 1)
    let rLast := (row0.drop k0).headD 0
    let body := row0AndChain w0 rowMid rLast cs ++ [Instr.X w0]
    (pre ++ body, release cs p1')

private theorem rawMakeSquare_unfold (c0 : Wire) (rest dstFrom1 : List Wire) (pool : Pool) :
    rawMakeSquare (c0 :: rest) dstFrom1 pool =
      let r0 := rawMakeRow0Pair c0 rest dstFrom1 pool
      let r1 := rawMakeRows rest (dstFrom1.drop 2) r0.2
      (r0.1 ++ r1.1, r1.2) := by
  dsimp only [rawMakeSquare, rawMakeRow0Pair]; rfl

/-- **Exact `rawMakeSquare` Hoare / State-Run Spec**. -/
theorem rawMakeSquare_spec (xs dstFrom1 : List Wire) (pool : Pool)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (hx : 2 ≤ xs.length) (hd : 2 * xs.length - 1 ≤ dstFrom1.length)
    (hp : xs.length - 2 ≤ pool.length)
    (s : State) (m : List Bool) (hd0 : AllZero dstFrom1 s.basis) (hpool : AllZero pool s.basis) :
    let res := rawMakeSquare xs dstFrom1 pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dstFrom1 out.basis = signedRawValue xs s.basis / 2 ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dstFrom1 → out.basis q = s.basis q := by
  cases xs with
  | nil => simp at hx
  | cons c0 rest0 =>
    cases rest0 with
    | nil => simp at hx
    | cons r0 rs0 =>
      set rest := r0 :: rs0
      set k0 := rest.length
      have hk0 : 1 ≤ k0 := by simp [k0, rest]
      set row0 := dstFrom1.take (k0 + 1)
      have hrow0Len : row0.length = k0 + 1 := by simp [row0, k0, rest] at hd ⊢; (clear * - hd; omega)
      have hrow0LoLen : (row0.take k0).length = k0 := by simp [hrow0Len]
      set pre := row0InitLoop c0 rest (row0.take k0)
      have hndPre : (c0 :: rest ++ row0.take k0).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_take_le row0 k0 w; have h2 := count_take_le dstFrom1 (k0 + 1) w
        simp only [List.cons_append, List.count_append, count_cons_eq, row0] at h1 h2 ⊢; (clear * - h1 h2; omega))
      -- Split `rawMakeSquare` into `pRow0` and `pRest`
      set pRow0Pair : Program × Pool := rawMakeRow0Pair c0 rest dstFrom1 pool
      set resRest := rawMakeRows rest (dstFrom1.drop 2) pRow0Pair.2
      have hunf : rawMakeSquare (c0 :: rest) dstFrom1 pool = (pRow0Pair.1 ++ resRest.1, resRest.2) :=
        rawMakeSquare_unfold c0 rest dstFrom1 pool
      dsimp only
      rw [hunf]
      dsimp only
      obtain ⟨m1, m2, hrun⟩ := run_append2 pRow0Pair.1 resRest.1 m s
      rw [hrun]
      set s1 := run pRow0Pair.1 m1 s
      have hpRow0 : s1.phase = s.phase ∧
          regValue row0 s1.basis = signedDeltaValue c0 rest s.basis ∧
          List.Perm pRow0Pair.2 pool ∧
          ∀ q, q ∉ row0 → s1.basis q = s.basis q := by
        by_cases hk1 : k0 = 1
        · have hrs0 : rs0 = [] := List.eq_nil_of_length_eq_zero (by
            simp only [k0, rest, List.length_cons] at hk1; (clear * - hk1; omega))
          obtain ⟨w0, w1, hrow0_eq⟩ : ∃ w0 w1, row0 = [w0, w1] := by
            cases h : row0 with
            | nil => rw [h] at hrow0Len; simp [hk1] at hrow0Len
            | cons a l =>
              cases l with
              | nil => rw [h] at hrow0Len; simp [hk1] at hrow0Len
              | cons b l2 =>
                have hl2 : l2 = [] := List.eq_nil_of_length_eq_zero (by
                  rw [h] at hrow0Len; simp only [hk1, List.length_cons] at hrow0Len; (clear * - hrow0Len; omega))
                exact ⟨a, b, by rw [hl2]⟩
          have hp0_eq : pRow0Pair = (pre ++ ([Instr.CX w0 w1, Instr.X w0] : Program), pool) := by
            dsimp only [pRow0Pair, rawMakeRow0Pair]
            change (if k0 = 1 then match row0 with | w0 :: w1 :: _ => (pre ++ ([Instr.CX w0 w1, Instr.X w0] : Program), pool) | _ => (pre, pool) else _) = _
            simp only [hk1, ↓reduceIte, hrow0_eq]
          have hw0_mem : w0 ∈ row0 := by rw [hrow0_eq]; simp
          have hw1_mem : w1 ∈ row0 := by rw [hrow0_eq]; simp
          have hw01 : w0 ≠ w1 := by
            have hndR : row0.Nodup := nodup_of_count_le hnd (fun w => by
              have h1 := count_take_le dstFrom1 (k0 + 1) w; simp only [row0, List.count_append]; (clear * - h1; omega))
            rw [hrow0_eq] at hndR; exact (List.nodup_cons.mp hndR).1 |> fun h => fun heq => h (by simp [heq])
          have hs1_run : s1 = run (pre ++ [.CX w0 w1, .X w0]) m1 s := by simp only [s1, hp0_eq]
          obtain ⟨m1a, m1b, hrun1⟩ := run_append2 pre [.CX w0 w1, .X w0] m1 s
          rw [hs1_run, hrun1]
          set sa := run pre m1a s
          have hpre := row0InitLoop_run c0 rest (row0.take k0) hndPre (by (clear * - hrow0LoLen; omega)) s m1a
          have hw0_sa : sa.basis w0 = !(s.basis r0 ^^ s.basis c0) := by
            have h0 := hpre.2.1 0 (by (clear * - hk0 hrow0LoLen; omega))
            have hgetW : (row0.take k0)[0]'(by (clear * - hk0 hrow0LoLen; omega)) = w0 := by simp [hrow0_eq, hk1]
            have hgetR : rest[0]'(by (clear * - hk0; omega)) = r0 := rfl
            rw [hgetW, hgetR, hd0 w0 (List.mem_of_mem_take hw0_mem), Bool.false_xor] at h0
            exact h0
          have hw1_sa : sa.basis w1 = false := by
            have hw1_not : w1 ∉ row0.take k0 := by simp [hrow0_eq, hk1, hw01.symm]
            rw [hpre.2.2 w1 hw1_not, hd0 w1 (List.mem_of_mem_take hw1_mem)]
          refine ⟨hpre.1, ?_, by rw [hp0_eq], fun q hq => ?_⟩
          · rw [hrow0_eq]
            simp only [run, regValue_cons_eq, regValue_singleton_eq, regValue_nil_eq, Nat.mul_zero,
              Nat.add_zero, writeBit_self, writeBit_of_ne _ _ hw01, writeBit_of_ne _ _ hw01.symm,
              hw0_sa, hw1_sa, Bool.false_xor]
            simp only [signedDeltaValue, rest, hrs0, regValue_singleton_eq, List.length_singleton, Nat.pow_one]
            cases s.basis c0 <;> cases s.basis r0 <;> rfl
          · rw [hrow0_eq] at hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
            simp only [run, writeBit_of_ne _ _ hq.1, writeBit_of_ne _ _ hq.2]
            exact hpre.2.2 q (fun hm => by rw [hrow0_eq, hk1] at hm; simp at hm; exact hq.1 hm)
        · have hk2 : 2 ≤ k0 := by (clear * - hk0 hk1; omega)
          obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (k0 - 2) pool (by simp [k0, rest] at hp ⊢; (clear * - hp; omega))
          set cs := (alloc (k0 - 2) pool).1
          set p1' := (alloc (k0 - 2) pool).2
          have hrel := release_perm cs p1'
          set w0 := row0.headD 0
          set rowMid := (row0.drop 1).take (k0 - 1)
          set rLast := (row0.drop k0).headD 0
          have hp0_eq : pRow0Pair = (pre ++ (row0AndChain w0 rowMid rLast cs ++ [.X w0]), release cs p1') := by
            dsimp only [pRow0Pair, rawMakeRow0Pair, k0, row0, pre, cs, p1', w0, rowMid, rLast]
            have hk1' : rest.length ≠ 1 := hk1
            simp only [hk1', ↓reduceIte]
          have hrow0_decomp : row0 = (w0 :: rowMid) ++ [rLast] := by
            have h0 : row0 = w0 :: row0.drop 1 := by
              cases h : row0 with
              | nil => rw [h] at hrow0Len; simp only [List.length_nil] at hrow0Len; (clear * - hrow0Len; omega)
              | cons a l => simp [w0, h]
            have h1 : row0.drop 1 = rowMid ++ [rLast] := by
              have hsp := (List.take_append_drop (k0 - 1) (row0.drop 1)).symm
              have hrow0_k : k0 < row0.length := by (clear * - hrow0Len; omega)
              have hdr : (row0.drop 1).drop (k0 - 1) = [rLast] := by
                rw [List.drop_drop, show 1 + (k0 - 1) = k0 by (clear * - hk0; omega),
                    List.drop_eq_getElem_cons hrow0_k, List.drop_eq_nil_of_le (by (clear * - hrow0Len; omega))]
                dsimp only [rLast]
                rw [headD_eq_getElem_zero (by simp [hrow0Len])]
                simp
              rw [hdr] at hsp; exact hsp
            rw [h0, h1, List.cons_append]
          have hrow0Lo_decomp : row0.take k0 = w0 :: rowMid := by
            have h1 := congrArg (List.take k0) hrow0_decomp
            have hml : rowMid.length = k0 - 1 := by simp [rowMid, hrow0Len]
            rw [List.take_left' (by simp [hml]; (clear * - hk0; omega))] at h1
            exact h1
          have hs1_run : s1 = run (pre ++ row0AndChain w0 rowMid rLast cs ++ [.X w0]) m1 s := by
            simp only [s1, hp0_eq, List.append_assoc]
          obtain ⟨m1a, m1b, m1c, hrun1⟩ := run_append3 pre (row0AndChain w0 rowMid rLast cs) [.X w0] m1 s
          rw [hs1_run, hrun1]
          set sa := run pre m1a s
          have hpre := row0InitLoop_run c0 rest (row0.take k0) hndPre (by (clear * - hrow0LoLen; omega)) s m1a
          have hndChain : (w0 :: rowMid ++ [rLast] ++ cs).Nodup := nodup_of_count_le hnd (fun w => by
            have h1 := count_take_le dstFrom1 (k0 + 1) w
            have h2 := hperm1.count_eq w
            rw [← hrow0_decomp]
            simp only [cs, p1', row0, List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
          have hcs_sa : AllZero cs sa.basis := fun w hw => by
            have hwn : w ∉ row0.take k0 := fun hm => by
              have hcnt := List.nodup_iff_count.mp hnd w
              have h1 := List.count_pos_iff.mpr (hperm1.subset (List.mem_append_left _ hw))
              have h2 := List.count_pos_iff.mpr (List.mem_of_mem_take (List.mem_of_mem_take hm))
              simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
            rw [hpre.2.2 w hwn]; exact hpool w (hperm1.subset (List.mem_append_left _ hw))
          have hr_mem : rLast ∈ row0 := by rw [hrow0_decomp]; simp
          have hlast_sa : sa.basis rLast = false := by
            have hr_not : rLast ∉ row0.take k0 := by
              rw [hrow0Lo_decomp]
              exact not_mem_of_nodup_count hndChain (fun w => by
                simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
            rw [hpre.2.2 rLast hr_not]
            exact hd0 rLast (List.mem_of_mem_take hr_mem)
          set sb := run (row0AndChain w0 rowMid rLast cs) m1b sa
          have hchain := row0AndChain_spec w0 rowMid rLast cs hndChain (by simp [rowMid, hrow0Len]; (clear * - hk0 hk1; omega))
            (by dsimp only [cs] at hcsLen ⊢; simp [rowMid, hrow0Len, hcsLen]; (clear * -; omega)) sa m1b hcs_sa hlast_sa
          have hw0_not_mid : w0 ∉ rowMid ++ [rLast] := (List.nodup_cons.mp (nodup_of_count_le hndChain (fun w => by
            simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * -; omega)))).1
          have hpre_val : regValue (row0.take k0) sa.basis =
              if s.basis c0 then regValue rest s.basis else 2 ^ k0 - 1 - regValue rest s.basis := by
            have hlt : (if s.basis c0 then regValue rest s.basis else 2 ^ k0 - 1 - regValue rest s.basis) < 2 ^ (row0.take k0).length := by
              rw [hrow0LoLen]; have hltR : regValue rest s.basis < 2 ^ k0 := regValue_lt rest s.basis; split <;> (clear * - hltR; omega)
            apply regValue_eq_of_bits hlt
            intro i hi
            have hiR : i < k0 := by (clear * - hi hrow0LoLen; omega)
            rw [hpre.2.1 i hi, hd0 (row0.take k0)[i] (List.mem_of_mem_take (List.mem_of_mem_take (List.getElem_mem hi))),
                Bool.false_xor, regValue_getElem_eq rest i hiR s.basis]
            cases hc : s.basis c0
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
              have hcomp := regValue_getElem_eq rest i hiR (fun w => !s.basis w)
              rw [regValue_complement rest s.basis] at hcomp
              have h2 : ((2 ^ rest.length - 1 - regValue rest s.basis) / 2 ^ i) % 2 = 0 ∨
                  ((2 ^ rest.length - 1 - regValue rest s.basis) / 2 ^ i) % 2 = 1 := by (clear * -; omega)
              rw [← regValue_getElem_eq rest i hiR s.basis]
              change (!s.basis rest[i]).toNat = _
              rw [hcomp]
              dsimp only [k0]
              rcases h2 with h2 | h2 <;> simp [h2]
            · simp only [↓reduceIte, Bool.xor_true, Bool.not_not]
              have h2 : (regValue rest s.basis / 2 ^ i) % 2 = 0 ∨ (regValue rest s.basis / 2 ^ i) % 2 = 1 := by (clear * -; omega)
              rcases h2 with h2 | h2 <;> simp [h2]
          refine ⟨hchain.1.trans hpre.1, ?_, by rw [hp0_eq]; exact hrel.2.trans hperm1, fun q hq => ?_⟩
          · conv_lhs => rw [hrow0_decomp, List.cons_append, regValue_cons_eq]
            have hmid_c : regValue (rowMid ++ [rLast]) (writeBit sb.basis w0 (!sb.basis w0)) =
                regValue (rowMid ++ [rLast]) sb.basis :=
              regValue_congr _ _ _ (fun w hw => writeBit_of_ne _ _ (fun h => hw0_not_mid (h ▸ hw)))
            simp only [run]
            rw [hmid_c, writeBit_self, hchain.2.1, hchain.2.2 w0 hw0_not_mid]
            have hdecomp0 : regValue (row0.take k0) sa.basis =
                (sa.basis w0).toNat + 2 * regValue rowMid sa.basis := by
              rw [hrow0Lo_decomp, regValue_cons_eq]
            have hinc : (!sa.basis w0).toNat + 2 * (regValue rowMid sa.basis + (sa.basis w0).toNat) =
                regValue (row0.take k0) sa.basis + 1 := by
              rw [hdecomp0]; cases sa.basis w0 <;> simp <;> (clear * -; omega)
            rw [hinc, hpre_val]
            unfold signedDeltaValue
            have hltR : regValue rest s.basis < 2 ^ k0 := regValue_lt rest s.basis
            rw [show rest.length = k0 from rfl]
            cases s.basis c0
            · simp only [Bool.false_eq_true, ↓reduceIte]; (clear * - hltR; omega)
            · simp only [↓reduceIte]
          · rw [hrow0_decomp, List.cons_append, List.mem_cons, not_or] at hq
            simp only [run, writeBit_of_ne _ _ hq.1]
            rw [hchain.2.2 q hq.2, hpre.2.2 q (fun hm => by
              rw [hrow0Lo_decomp] at hm
              rcases List.mem_cons.mp hm with rfl | hm
              · exact hq.1 rfl
              · exact hq.2 (List.mem_append_left _ hm))]
      -- Now run `rawMakeRows rest (dstFrom1.drop 2) pRow0Pair.2`
      have hndNext : (rest ++ dstFrom1.drop 2 ++ pRow0Pair.2).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_drop_le dstFrom1 2 w; have h2 := hpRow0.2.2.1.count_eq w
          simp only [List.count_append, count_cons_eq] at h2 ⊢; (clear * - h1 h2; omega))
      have hdrop_zero1 : AllZero ((dstFrom1.drop 2).drop (rest.length - 1)) s1.basis := fun w hw => by
        rw [List.drop_drop, show 2 + (rest.length - 1) = k0 + 1 by (clear * - hk0; omega)] at hw
        have hwn : w ∉ row0 := fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have ht := count_take_add_drop dstFrom1 (k0 + 1) w
          have h1 := List.count_pos_iff.mpr hm; have h2 := List.count_pos_iff.mpr hw
          simp only [row0, List.count_append] at hcnt h1; (clear * - h1 h2 hcnt ht; omega)
        rw [hpRow0.2.2.2 w hwn]; exact hd0 w (List.mem_of_mem_drop hw)
      have hp1Zero : AllZero pRow0Pair.2 s1.basis := fun w hw => by
        have hw_pool : w ∈ pool := hpRow0.2.2.1.subset hw
        have hwn : w ∉ row0 := fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw_pool; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
        rw [hpRow0.2.2.2 w hwn]; exact hpool w hw_pool
      have hrec := rawMakeRows_spec rest (dstFrom1.drop 2) pRow0Pair.2 hndNext hk0
        (by simp [k0, rest] at hd ⊢; (clear * - hd; omega)) (by rw [hpRow0.2.2.1.length_eq]; simp [k0, rest] at hp ⊢; (clear * - hp; omega))
        s1 m2 hdrop_zero1 hp1Zero
      have hdst_s1 : regValue dstFrom1 s1.basis = signedDeltaValue c0 rest s.basis := by
        have hsp : dstFrom1 = row0 ++ dstFrom1.drop (k0 + 1) := (List.take_append_drop (k0 + 1) dstFrom1).symm
        have hz : regValue (dstFrom1.drop (k0 + 1)) s1.basis = 0 := by
          rw [← allZero_iff_regValue_zero]
          simpa [List.drop_drop, show 2 + (rest.length - 1) = k0 + 1 by (clear * - hk0; omega)] using hdrop_zero1
        conv_lhs => rw [hsp, regValue_append_eq]
        rw [hz, hpRow0.2.1, Nat.mul_zero, Nat.add_zero]
      have hrest_s1 : signedRawValue rest s1.basis = signedRawValue rest s.basis :=
        signedRawValue_congr rest _ _ (fun w hw => hpRow0.2.2.2 w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
          simp only [List.count_append, count_cons_eq] at hcnt; (clear * - h1 h2 hcnt; omega)))
      refine ⟨hrec.1.trans hpRow0.1, ?_, hrec.2.2.1.trans hpRow0.2.2.1, fun q hq => ?_⟩
      · have hsp2 : dstFrom1 = dstFrom1.take 2 ++ dstFrom1.drop 2 := (List.take_append_drop 2 dstFrom1).symm
        have htk2Len : (dstFrom1.take 2).length = 2 := by simp; (clear * - hd hx; omega)
        have htk2_eq : regValue (dstFrom1.take 2) (run resRest.1 m2 s1).basis = regValue (dstFrom1.take 2) s1.basis :=
          regValue_congr _ _ _ (fun w hw => hrec.2.2.2 w (fun hm => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have ht := count_take_add_drop dstFrom1 2 w
            have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt ht; omega)))
        conv_lhs => rw [hsp2, regValue_append_eq]
        rw [htk2Len, htk2_eq, hrec.2.1, hrest_s1]
        have hbase : regValue (dstFrom1.take 2) s1.basis + 2 ^ 2 * regValue (dstFrom1.drop 2) s1.basis =
            regValue dstFrom1 s1.basis := by
          conv_rhs => rw [hsp2, regValue_append_eq, htk2Len]
        rw [signedRawValue_div2_step c0 r0 rs0 s.basis]
        have : 2 ^ 2 * (regValue (dstFrom1.drop 2) s1.basis + signedRawValue rest s.basis / 2) =
            2 ^ 2 * regValue (dstFrom1.drop 2) s1.basis + 4 * (signedRawValue rest s.basis / 2) := by ring
        rw [this, ← Nat.add_assoc, hbase, hdst_s1]
      · rw [hrec.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm)),
            hpRow0.2.2.2 q (fun hm => hq (List.mem_of_mem_take hm))]

private theorem clearRowInner_fwd_step (cin r w co : Wire)
    (hcr : cin ≠ r) (hcw : cin ≠ w) (hcc : cin ≠ co) (hrw : r ≠ w) (hrc : r ≠ co) (hwc : w ≠ co)
    (s : State) (m : List Bool) (hco0 : s.basis co = false) :
    run [.CX cin r, .CX cin w, .CCX r w co, .CX cin co, .CX cin r] m s =
      ⟨s.phase, writeBit (writeBit s.basis w (s.basis w ^^ s.basis cin)) co
        (s.basis cin ^^ ((s.basis r ^^ s.basis cin) && (s.basis w ^^ s.basis cin)))⟩ := by
  simp only [run, hco0, Bool.false_xor, writeBit_self,
    writeBit_of_ne _ _ hcr, writeBit_of_ne _ _ hcr.symm,
    writeBit_of_ne _ _ hcw, writeBit_of_ne _ _ hcw.symm,
    writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hcc.symm,
    writeBit_of_ne _ _ hrw, writeBit_of_ne _ _ hrw.symm,
    writeBit_of_ne _ _ hrc, writeBit_of_ne _ _ hrc.symm,
    writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwc.symm]
  apply State.extensionality; · rfl
  · funext q
    by_cases hq1 : q = co
    · subst hq1
      simp only [writeBit_self, writeBit_of_ne _ _ hrc.symm, writeBit_of_ne _ _ hwc.symm]
      cases s.basis cin <;> cases s.basis r <;> cases s.basis w <;> rfl
    · by_cases hq2 : q = w
      · subst hq2
        simp only [writeBit_self, writeBit_of_ne _ _ hq1, writeBit_of_ne _ _ hrw.symm]
      · by_cases hq3 : q = r
        · subst hq3
          simp only [writeBit_self, writeBit_of_ne _ _ hq1, writeBit_of_ne _ _ hq2]
          cases s.basis q <;> cases s.basis cin <;> rfl
        · simp [writeBit_of_ne _ _ hq1, writeBit_of_ne _ _ hq2, writeBit_of_ne _ _ hq3]

private theorem clearRowInner_spec (rest row cs : List Wire) (cin : Wire)
    (hnd : (cin :: rest ++ row ++ cs).Nodup)
    (hr : 1 ≤ rest.length) (hrow : row.length = rest.length + 1) (hcs : rest.length - 1 ≤ cs.length)
    (u : Nat) (hu : u < 2 ^ rest.length)
    (s : State) (m : List Bool) (hc0 : AllZero cs s.basis)
    (hlo : regValue (row.take rest.length) s.basis =
      2 ^ rest.length - 1 - (u + regValue rest s.basis + (s.basis cin).toNat) % 2 ^ rest.length)
    (htop : s.basis (row[rest.length]'(by omega)) =
      decide (2 ^ rest.length ≤ u + regValue rest s.basis + (s.basis cin).toNat)) :
    let out := run (clearRowInner rest row cs cin) m s
    out.phase = s.phase ∧
    regValue (row.take rest.length) out.basis = u ∧
    out.basis (row[rest.length]'(by omega)) = false ∧
    ∀ q, q ∉ row → out.basis q = s.basis q := by
  induction rest generalizing row cs cin u s m with
  | nil => simp at hr
  | cons r rs ih =>
    cases row with
    | nil => simp at hrow
    | cons w ws =>
      cases ws with
      | nil => simp at hrow
      | cons w' ws' =>
        have hcr : cin ≠ r := ne_of_nodup_count hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hcw : cin ≠ w := ne_of_nodup_count hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrw : r ≠ w := ne_of_nodup_count hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        cases rs with
        | nil =>
          have hws' : ws' = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons, List.length_nil] at hrow; (clear * - hrow; omega))
          subst hws'
          have hrw' : r ≠ w' := ne_of_nodup_count hnd (fun q => by
            simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hww' : w ≠ w' := ne_of_nodup_count hnd (fun q => by
            simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hcw' : cin ≠ w' := ne_of_nodup_count hnd (fun q => by
            simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hu2 : u = 0 ∨ u = 1 := by simp at hu; (clear * - hu; omega)
          have hlo1 : s.basis w = !(decide (u = 1) ^^ s.basis r ^^ s.basis cin) := by
            simp only [List.length_singleton, List.take_succ_cons, List.take_zero, regValue_singleton_eq,
              Nat.pow_one] at hlo
            rcases hu2 with rfl | rfl <;> cases hw : s.basis w <;> cases hr : s.basis r <;>
              cases hc : s.basis cin <;> simp [hw, hr, hc] at hlo ⊢
          have htop1 : s.basis w' = maj3 (decide (u = 1)) (s.basis r) (s.basis cin) := by
            simp only [List.length_singleton, List.getElem_cons_succ, List.getElem_cons_zero,
              regValue_singleton_eq, Nat.pow_one] at htop
            rw [htop]
            rcases hu2 with rfl | rfl <;> cases s.basis r <;> cases s.basis cin <;> rfl
          dsimp only
          have hunf : clearRowInner [r] [w, w'] cs cin =
              [.X w, .CX r w, .CX cin w] ++ [.measureX w' [] [.CZ r w, .CZ r cin, .CZ w cin]] := rfl
          rw [hunf]
          obtain ⟨m1, m2, hrun⟩ := run_append2 [.X w, .CX r w, .CX cin w]
            [.measureX w' [] [.CZ r w, .CZ r cin, .CZ w cin]] m s
          rw [hrun]
          set s1 := run [.X w, .CX r w, .CX cin w] m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis w (decide (u = 1))⟩ := by
            simp only [s1, run, writeBit_self, writeBit_of_ne _ _ hrw, writeBit_of_ne _ _ hcw, hlo1]
            apply State.extensionality; · rfl
            · funext q; by_cases hq : q = w
              · subst hq; simp only [writeBit_self]
                cases decide (u = 1) <;> cases s.basis r <;> cases s.basis cin <;> rfl
              · simp [writeBit_of_ne _ _ hq]
          have hs1_w' : s1.basis w' = maj3 (s1.basis r) (s1.basis w) (s1.basis cin) := by
            rw [hs1]; dsimp only
            rw [writeBit_of_ne _ _ hww'.symm, writeBit_of_ne _ _ hrw, writeBit_self,
                writeBit_of_ne _ _ hcw, htop1]
            cases decide (u = 1) <;> cases s.basis r <;> cases s.basis cin <;> rfl
          rw [measureX_maj_peel' r w cin w' hrw' hww' hcw' s1 m2 hs1_w']
          refine ⟨by rw [hs1], ?_, by dsimp only; exact writeBit_self _ _ _, fun q hq => ?_⟩
          · simp only [List.length_singleton, List.take_succ_cons, List.take_zero, regValue_singleton_eq]
            rw [writeBit_of_ne _ _ hww', hs1]; dsimp only; rw [writeBit_self]
            rcases hu2 with rfl | rfl <;> rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
            dsimp only; rw [writeBit_of_ne _ _ hq.2, hs1]; exact writeBit_of_ne _ _ hq.1
        | cons r' rs' =>
          cases cs with
          | nil => simp at hcs
          | cons co cs' =>
            set rest' := r' :: rs'
            set row' := w' :: ws'
            have hco0 : s.basis co = false := hc0 co (by simp)
            have hcc : cin ≠ co := ne_of_nodup_count hnd (fun q => by
              simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hrc : r ≠ co := ne_of_nodup_count hnd (fun q => by
              simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hwc : w ≠ co := ne_of_nodup_count hnd (fun q => by
              simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
            set u0 := decide (u % 2 = 1)
            set uHi := u / 2
            have hu_sp : u = u0.toNat + 2 * uHi := by
              dsimp only [u0, uHi]
              have h2 : u % 2 = 0 ∨ u % 2 = 1 := by (clear * -; omega)
              rcases h2 with h2 | h2 <;> simp [h2] <;> (clear * - h2; omega)
            have huHi_lt : uHi < 2 ^ rest'.length := by
              have hp : 2 ^ (r :: rest').length = 2 * 2 ^ rest'.length := by
                simp only [List.length_cons, Nat.pow_succ]; ring
              rw [hp] at hu; (clear * - hu; omega)
            -- Extract bit 0 and high bits of `row` from `hlo` and `htop`
            have harith := add_step_mod_carry_Sem34 (s.basis r) u0 (s.basis cin)
              (regValue rest' s.basis) uHi rest'.length
            have hsum_eq : u + regValue (r :: rest') s.basis + (s.basis cin).toNat =
                ((s.basis r).toNat + 2 * regValue rest' s.basis) + (u0.toNat + 2 * uHi) + (s.basis cin).toNat := by
              rw [← hu_sp, regValue_cons_eq]; (clear * -; omega)
            have hcomm : regValue rest' s.basis + uHi = uHi + regValue rest' s.basis := Nat.add_comm _ _
            have hbit0_s : s.basis w = !(u0 ^^ s.basis r ^^ s.basis cin) := by
              have hsp : regValue ((w :: row').take (r :: rest').length) s.basis =
                  (s.basis w).toNat + 2 * regValue (row'.take rest'.length) s.basis := by
                simp only [List.length_cons, List.take_succ_cons, regValue_cons_eq]
              have h1 := congrArg (· % 2) (hsp.symm.trans hlo)
              dsimp only at h1
              rw [Nat.add_mul_mod_self_left, hsum_eq] at h1
              have hpow : 2 ^ (r :: rest').length = 2 * 2 ^ rest'.length := by
                simp only [List.length_cons, Nat.pow_succ]; ring
              have hmod := harith.1
              rw [show (r :: rest').length = rest'.length + 1 from rfl, hmod, hcomm] at h1
              have hsub_mod : (2 ^ (rest'.length + 1) - 1 -
                  ((s.basis r ^^ u0 ^^ s.basis cin).toNat +
                    2 * ((uHi + regValue rest' s.basis + (maj3 (s.basis r) u0 (s.basis cin)).toNat) % 2 ^ rest'.length))) % 2 =
                  (!((s.basis r ^^ u0 ^^ s.basis cin))).toNat := by
                have hp2 : 2 ^ (rest'.length + 1) = 2 * 2 ^ rest'.length := by rw [Nat.pow_succ]; ring
                have hlt2 : (uHi + regValue rest' s.basis + (maj3 (s.basis r) u0 (s.basis cin)).toNat) % 2 ^ rest'.length < 2 ^ rest'.length :=
                  Nat.mod_lt _ (Nat.two_pow_pos _)
                cases (s.basis r ^^ u0 ^^ s.basis cin) <;> simp <;> (clear * -; omega)
              rw [hsub_mod] at h1
              cases hw : s.basis w <;> cases hu0 : u0 <;> cases hr : s.basis r <;> cases hc : s.basis cin <;> simp [hw, hu0, hr, hc] at h1 ⊢
            have hrow'_lo : regValue (row'.take rest'.length) s.basis =
                2 ^ rest'.length - 1 - (uHi + regValue rest' s.basis + (maj3 (s.basis r) u0 (s.basis cin)).toNat) % 2 ^ rest'.length := by
              have hsp : regValue ((w :: row').take (r :: rest').length) s.basis =
                  (s.basis w).toNat + 2 * regValue (row'.take rest'.length) s.basis := by
                simp only [List.length_cons, List.take_succ_cons, regValue_cons_eq]
              have h1 := congrArg (· / 2) (hsp.symm.trans hlo)
              dsimp only at h1
              have hltw : (s.basis w).toNat < 2 := by cases s.basis w <;> decide
              rw [Nat.add_mul_div_left _ _ (by (clear * -; omega)), Nat.div_eq_of_lt hltw, Nat.zero_add,
                  hsum_eq, show (r :: rest').length = rest'.length + 1 from rfl, harith.1, hcomm] at h1
              rw [h1]
              have hp2 : 2 ^ (rest'.length + 1) = 2 * 2 ^ rest'.length := by rw [Nat.pow_succ]; ring
              have hlt2 : (uHi + regValue rest' s.basis + (maj3 (s.basis r) u0 (s.basis cin)).toNat) % 2 ^ rest'.length < 2 ^ rest'.length :=
                Nat.mod_lt _ (Nat.two_pow_pos _)
              cases (s.basis r ^^ u0 ^^ s.basis cin) <;> simp <;> (clear * -; omega)
            have hrow'_top : s.basis (row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega))) =
                decide (2 ^ rest'.length ≤ uHi + regValue rest' s.basis + (maj3 (s.basis r) u0 (s.basis cin)).toNat) := by
              have h1 : (w :: row')[(r :: rest').length]'(by (clear * - hrow; omega)) = row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega)) := rfl
              rw [← h1, htop, hsum_eq, show (r :: rest').length = rest'.length + 1 from rfl, harith.2, hcomm]
            dsimp only
            unfold clearRowInner
            obtain ⟨m1, m2, m3, hrun⟩ := run_append3
              [.CX cin r, .CX cin w, .CCX r w co, .CX cin co, .CX cin r]
              (clearRowInner rest' row' cs' co)
              [.CX cin co, .measureX co [] [.CZ r w, .CZ cin w], .CX r w, .X w] m s
            rw [hrun]
            set s1 := run [.CX cin r, .CX cin w, .CCX r w co, .CX cin co, .CX cin r] m1 s
            have hs1_raw := clearRowInner_fwd_step cin r w co hcr hcw hcc hrw hrc hwc s m1 hco0
            have hco_val : (s.basis cin ^^ ((s.basis r ^^ s.basis cin) && (s.basis w ^^ s.basis cin))) =
                maj3 (s.basis r) u0 (s.basis cin) := by
              rw [hbit0_s]; cases u0 <;> cases s.basis r <;> cases s.basis cin <;> rfl
            have hw_val1 : (s.basis w ^^ s.basis cin) = !(u0 ^^ s.basis r) := by
              rw [hbit0_s]; cases u0 <;> cases s.basis r <;> cases s.basis cin <;> rfl
            have hs1 : s1 = ⟨s.phase, writeBit (writeBit s.basis w (!(u0 ^^ s.basis r))) co
                (maj3 (s.basis r) u0 (s.basis cin))⟩ := by
              dsimp only [s1]; rw [hs1_raw, hco_val, hw_val1]
            have hndNext : (co :: rest' ++ row' ++ cs').Nodup := nodup_of_count_le hnd (fun q => by
              simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hdisj1 : ∀ q, (q ∈ rest' ∨ q ∈ row' ∨ q ∈ cs') → q ≠ w ∧ q ≠ co := fun q hq => by
              have hcnt := List.nodup_iff_count.mp hnd q
              simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt
              constructor
              · intro heq; subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hcnt
                rcases hq with hq | hq | hq <;> (have hz15 := List.count_pos_iff.mpr hq; (clear * - hcnt hz15; omega))
              · intro heq; subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hcnt
                rcases hq with hq | hq | hq <;> (have hz16 := List.count_pos_iff.mpr hq; (clear * - hcnt hz16; omega))
            have hcs1 : AllZero cs' s1.basis := fun q hq => by
              have hd1 := hdisj1 q (Or.inr (Or.inr hq))
              rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hd1.2, writeBit_of_ne _ _ hd1.1]
              exact hc0 q (List.mem_cons_of_mem _ hq)
            have hrest'1 : regValue rest' s1.basis = regValue rest' s.basis :=
              regValue_congr rest' _ _ (fun q hq => by
                have hd1 := hdisj1 q (Or.inl hq)
                rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hd1.2, writeBit_of_ne _ _ hd1.1])
            have hrow'lo1 : regValue (row'.take rest'.length) s1.basis = regValue (row'.take rest'.length) s.basis :=
              regValue_congr _ _ _ (fun q hq => by
                have hd1 := hdisj1 q (Or.inr (Or.inl (List.mem_of_mem_take hq)))
                rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hd1.2, writeBit_of_ne _ _ hd1.1])
            have hrow'top1 : s1.basis (row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega))) =
                s.basis (row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega))) := by
              have hd1 := hdisj1 (row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega)))
                (Or.inr (Or.inl (List.getElem_mem _)))
              rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ hd1.2, writeBit_of_ne _ _ hd1.1]
            have hco1 : s1.basis co = maj3 (s.basis r) u0 (s.basis cin) := by
              rw [hs1]; exact writeBit_self _ _ _
            set s2 := run (clearRowInner rest' row' cs' co) m2 s1
            have hrec := ih row' cs' co hndNext (by simp [rest']) (by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega))
              (by simp [rest'] at hcs ⊢; (clear * - hcs; omega)) uHi huHi_lt s1 m2 hcs1
              (by rw [hrow'lo1, hrest'1, hco1]; exact hrow'_lo)
              (by rw [hrow'top1, hrest'1, hco1]; exact hrow'_top)
            have hnotRow' : ∀ q, (q = cin ∨ q = r ∨ q = w ∨ q = co) → q ∉ row' := fun q hq hm => by
              have hcnt := List.nodup_iff_count.mp hnd q
              have h1 := List.count_pos_iff.mpr hm
              simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt
              rcases hq with rfl | rfl | rfl | rfl <;> (simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega))
            have hbwd_split : ([.CX cin co, .measureX co [] [.CZ r w, .CZ cin w], .CX r w, .X w] : Program) =
                [.CX cin co] ++ [.measureX co [] [.CZ r w, .CZ cin w]] ++ [.CX r w, .X w] := rfl
            rw [hbwd_split]
            obtain ⟨m3a, m3b, m3c, hrun3⟩ := run_append3 [.CX cin co]
              [.measureX co [] [.CZ r w, .CZ cin w]] [.CX r w, .X w] m3 s2
            rw [hrun3]
            set s3a := run [.CX cin co] m3a s2
            have hs3a : s3a = ⟨s2.phase, writeBit s2.basis co (s2.basis co ^^ s2.basis cin)⟩ := rfl
            have hs2_cin : s2.basis cin = s.basis cin := by
              rw [hrec.2.2.2 cin (hnotRow' cin (Or.inl rfl)), hs1]; dsimp only
              rw [writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hcw]
            have hs2_r : s2.basis r = s.basis r := by
              rw [hrec.2.2.2 r (hnotRow' r (Or.inr (Or.inl rfl))), hs1]; dsimp only
              rw [writeBit_of_ne _ _ hrc, writeBit_of_ne _ _ hrw]
            have hs2_w : s2.basis w = !(u0 ^^ s.basis r) := by
              rw [hrec.2.2.2 w (hnotRow' w (Or.inr (Or.inr (Or.inl rfl)))), hs1]; dsimp only
              rw [writeBit_of_ne _ _ hwc, writeBit_self]
            have hs2_co : s2.basis co = maj3 (s.basis r) u0 (s.basis cin) := by
              rw [hrec.2.2.2 co (hnotRow' co (Or.inr (Or.inr (Or.inr rfl)))), hco1]
            have hs3a_co : s3a.basis co = ((s3a.basis r ^^ s3a.basis cin) && s3a.basis w) := by
              rw [hs3a]; dsimp only
              rw [writeBit_self, writeBit_of_ne _ _ hrc, writeBit_of_ne _ _ hcc, writeBit_of_ne _ _ hwc,
                  hs2_co, hs2_cin, hs2_r, hs2_w]
              cases u0 <;> cases s.basis r <;> cases s.basis cin <;> rfl
            rw [measureX_xor_and_peel r w cin co hrc hwc hcc s3a m3b hs3a_co]
            set s3b : State := ⟨s3a.phase, writeBit s3a.basis co false⟩
            have hs3b_eq : s3b = ⟨s2.phase, writeBit s2.basis co false⟩ := by
              dsimp only [s3b]; rw [hs3a]; apply State.extensionality; · rfl
              · funext q; by_cases hq : q = co
                · subst hq; simp [writeBit_self]
                · simp [writeBit_of_ne _ _ hq]
            change let out := run [.CX r w, .X w] m3c s3b; _
            rw [hs3b_eq]
            simp only [run, writeBit_self, writeBit_of_ne _ _ hrw, writeBit_of_ne _ _ hwc,
              writeBit_of_ne _ _ hrc, hs2_w, hs2_r]
            have hw_fin : (!(!(u0 ^^ s.basis r) ^^ s.basis r)) = u0 := by
              cases u0 <;> cases s.basis r <;> rfl
            refine ⟨hrec.1.trans (by rw [hs1]), ?_, ?_, fun q hq => ?_⟩
            · rw [List.length_cons, List.take_succ_cons, regValue_cons_eq]
              have htail_eq : regValue (row'.take rest'.length)
                  (writeBit (writeBit (writeBit s2.basis co false) w (!(u0 ^^ s.basis r) ^^ s.basis r))
                    w (!(!(u0 ^^ s.basis r) ^^ s.basis r))) = regValue (row'.take rest'.length) s2.basis :=
                regValue_congr _ _ _ (fun q hq => by
                  have hd1 := hdisj1 q (Or.inr (Or.inl (List.mem_of_mem_take hq)))
                  rw [writeBit_of_ne _ _ hd1.1, writeBit_of_ne _ _ hd1.1, writeBit_of_ne _ _ hd1.2])
              rw [htail_eq, writeBit_self, hw_fin, hrec.2.1, ← hu_sp]
            · have htop_idx : (w :: row')[(r :: rest').length]'(by (clear * - hrow; omega)) =
                  row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega)) := rfl
              have hd1 := hdisj1 (row'[rest'.length]'(by simp [row', rest'] at hrow ⊢; (clear * - hrow; omega)))
                (Or.inr (Or.inl (List.getElem_mem _)))
              rw [htop_idx, writeBit_of_ne _ _ hd1.1, writeBit_of_ne _ _ hd1.1, writeBit_of_ne _ _ hd1.2]
              exact hrec.2.2.1
            · simp only [List.mem_cons, not_or] at hq
              have hq' : q ∉ row' := by simp only [row', List.mem_cons, not_or]; exact hq.2
              rw [writeBit_of_ne _ _ hq.1, writeBit_of_ne _ _ hq.1]
              by_cases hqc : q = co
              · subst hqc; rw [writeBit_self, hco0]
              · rw [writeBit_of_ne _ _ hqc, hrec.2.2.2 q hq', hs1]; dsimp only
                rw [writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hq.1]

private theorem rawClearRows_spec (xs dstSlice : List Wire) (pool : Pool)
    (hnd : (xs ++ dstSlice ++ pool).Nodup)
    (hx : 1 ≤ xs.length) (hd : 2 * xs.length - 1 ≤ dstSlice.length)
    (hp : xs.length - 2 ≤ pool.length)
    (v : Nat) (hv : v < 2 ^ (xs.length - 1))
    (s : State) (m : List Bool)
    (hdv : regValue dstSlice s.basis = v + signedRawValue xs s.basis / 2)
    (hpool : AllZero pool s.basis) :
    let res := rawClearRows xs dstSlice pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dstSlice out.basis = v ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dstSlice → out.basis q = s.basis q := by
  induction xs generalizing dstSlice pool v s m with
  | nil => simp at hx
  | cons ci rest ih =>
    cases rest with
    | nil =>
      cases dstSlice with
      | nil => simp at hd
      | cons dTop ds =>
        have hv0 : v = 0 := by simp at hv; (clear * - hv; omega)
        subst hv0
        have hxd : ci ≠ dTop := ne_of_nodup_count hnd (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        simp only [signedRawValue, Nat.zero_add, Nat.mul_div_cancel_left _ (by (clear * -; omega) : 0 < 2),
          regValue_cons_eq] at hdv
        have hdTop_eq : s.basis dTop = s.basis ci := by
          cases hdT : s.basis dTop <;> cases hci : s.basis ci
          · rfl
          · simp [hdT, hci] at hdv
          · simp [hdT, hci] at hdv
          · rfl
        have hds0 : regValue ds s.basis = 0 := by
          cases hdT : s.basis dTop <;> cases hci : s.basis ci <;> simp [hdT, hci] at hdv <;> (clear * - hdv; omega)
        simp only [rawClearRows, run]
        refine ⟨trivial, ?_, List.Perm.refl _, fun q hq => ?_⟩
        · have hds : regValue ds (writeBit s.basis dTop (s.basis dTop ^^ s.basis ci)) = regValue ds s.basis :=
            regValue_congr ds _ _ (fun w hw => by
              have hne : w ≠ dTop := fun h => by
                subst h; have hcnt := List.nodup_iff_count.mp hnd w
                have h1 := List.count_pos_iff.mpr hw
                simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
              exact writeBit_of_ne _ _ hne)
          rw [regValue_cons_eq, hds, hds0, writeBit_self, hdTop_eq, Bool.xor_self]; rfl
        · simp only [List.mem_cons, not_or] at hq
          exact writeBit_of_ne _ _ hq.1
    | cons x' xs' =>
      set rest := x' :: xs'
      set k := rest.length
      have hk1 : 1 ≤ k := by simp [k, rest]
      have hdst_ge : 2 * k + 1 ≤ dstSlice.length := by
        simp only [List.length_cons, k, rest] at hd ⊢; (clear * - hd; omega)
      set resUp := rawClearRows rest (dstSlice.drop 2) pool
      set row := dstSlice.take (k + 1)
      set rowLo := row.take k
      have hrowLen : row.length = k + 1 := by simp [row, k, rest] at hd ⊢; (clear * - hd; omega)
      have hrowLoLen : rowLo.length = k := by simp [rowLo, hrowLen]
      set cs := (alloc (k - 1) resUp.2).1
      set p2 := (alloc (k - 1) resUp.2).2
      set pRow : Program :=
        W4_Toom4_Square.xorWhenFalse ci row ++
        notReg rowLo ++
        clearRowInner rest row cs ci ++
        W4_Toom4_Square.xorWhenFalse ci rowLo
      dsimp only
      have hunf : rawClearRows (ci :: rest) dstSlice pool = (resUp.1 ++ pRow, release cs p2) := rfl
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 resUp.1 pRow m s
      rw [hrun]
      -- Step 1: IH on `rawClearRows rest (dstSlice.drop 2) pool`
      have hndUp : (rest ++ dstSlice.drop 2 ++ pool).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_drop_le dstSlice 2 w
        simp only [List.count_append, count_cons_eq]; (clear * - h1; omega))
      have hdelta_le : signedDeltaValue ci rest s.basis ≤ 2 ^ k := signedDeltaValue_lt ci rest s.basis
      have hv_lt : v < 2 ^ k := by simpa [k, rest] using hv
      set vMid := v + signedDeltaValue ci rest s.basis
      have hvMid_lt : vMid < 2 ^ (k + 1) := by
        have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        (clear * - hdelta_le hv_lt; omega)
      have hvUp_lt : vMid / 4 < 2 ^ (rest.length - 1) := by
        have hp4 : 2 ^ (k + 1) = 4 * 2 ^ (rest.length - 1) := by
          have : k + 1 = (rest.length - 1) + 2 := by (clear * - hk1; omega)
          rw [this, Nat.pow_add]; ring
        (clear * - hdelta_le hp4 hv_lt; omega)
      have hdv_up : regValue (dstSlice.drop 2) s.basis = vMid / 4 + signedRawValue rest s.basis / 2 := by
        rw [regValue_drop_eq, hdv, signedRawValue_div2_step ci x' xs' s.basis]
        have h1 : v + (signedDeltaValue ci rest s.basis + 4 * (signedRawValue rest s.basis / 2)) =
            vMid + 2 ^ 2 * (signedRawValue rest s.basis / 2) := by dsimp only [vMid]; ring
        rw [h1, Nat.add_mul_div_left _ _ (by (clear * -; omega))]; rfl
      set s1 := run resUp.1 m1 s
      have hUp := ih (dstSlice.drop 2) pool hndUp hk1 (by simp [k, rest] at hd ⊢; (clear * - hd; omega))
        (by simp [k, rest] at hp ⊢; (clear * - hp; omega)) (vMid / 4) hvUp_lt s m1 hdv_up hpool
      have hresUpLen : resUp.2.length = pool.length := hUp.2.2.1.length_eq
      obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (k - 1) resUp.2 (by simp [k, rest, hresUpLen] at hp ⊢; (clear * - hp; omega))
      have hrel := release_perm cs p2
      have hpermFin : List.Perm (release cs p2) pool := (hrel.2.trans hpermCs).trans hUp.2.2.1
      -- After `rawClearRows rest`, `dstSlice` holds exact `vMid` (and `dstSlice.drop (k+1)` is 0!)
      have hdst_s1 : regValue dstSlice s1.basis = vMid := by
        have hsp : dstSlice = dstSlice.take 2 ++ dstSlice.drop 2 := (List.take_append_drop 2 dstSlice).symm
        have htk2Len : (dstSlice.take 2).length = 2 := by simp; (clear * - hdst_ge hk1; omega)
        have htk2_eq : regValue (dstSlice.take 2) s1.basis = regValue (dstSlice.take 2) s.basis :=
          regValue_congr _ _ _ (fun w hw => hUp.2.2.2 w (fun hm => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have ht := count_take_add_drop dstSlice 2 w
            have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt ht; omega)))
        have htk2_val : regValue (dstSlice.take 2) s.basis = vMid % 4 := by
          rw [regValue_take_eq, hdv, signedRawValue_div2_step ci x' xs' s.basis]
          have h1 : v + (signedDeltaValue ci rest s.basis + 4 * (signedRawValue rest s.basis / 2)) =
              vMid + 2 ^ 2 * (signedRawValue rest s.basis / 2) := by dsimp only [vMid]; ring
          rw [h1, Nat.add_mul_mod_self_left]; rfl
        conv_lhs => rw [hsp, regValue_append_eq]
        rw [htk2Len, htk2_eq, htk2_val, hUp.2.1]
        have := Nat.mod_add_div vMid 4; (clear * -; omega)
      have hrow_s1 : regValue row s1.basis = vMid := by
        rw [regValue_take_eq, hdst_s1, Nat.mod_eq_of_lt hvMid_lt]
      have hdrop_s1 : AllZero (dstSlice.drop (k + 1)) s1.basis := by
        rw [allZero_iff_regValue_zero, regValue_drop_eq, hdst_s1]
        exact Nat.div_eq_of_lt hvMid_lt
      have hxs_s1 : ∀ w ∈ ci :: rest, s1.basis w = s.basis w := fun w hw =>
        hUp.2.2.2 w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega))
      have hci1 : s1.basis ci = s.basis ci := hxs_s1 ci (by simp)
      have hrest1 : regValue rest s1.basis = regValue rest s.basis :=
        regValue_congr rest _ _ (fun w hw => hxs_s1 w (List.mem_cons_of_mem _ hw))
      -- Step 2: Run `pRow`
      obtain ⟨m2a, m2b, m2c, m2d, hrunRow⟩ := run_append4 (W4_Toom4_Square.xorWhenFalse ci row)
        (notReg rowLo) (clearRowInner rest row cs ci) (W4_Toom4_Square.xorWhenFalse ci rowLo) m2 s1
      rw [hrunRow]
      have hndRow : (ci :: row).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_take_le dstSlice (k + 1) w
        simp only [row, List.count_append, count_cons_eq]; (clear * - h1; omega))
      have hndRowLo : (ci :: rowLo).Nodup := nodup_of_count_le hndRow (fun w => by
        have h1 := count_take_le row k w
        simp only [rowLo, count_cons_eq]; (clear * - h1; omega))
      have hndRowLo' : rowLo.Nodup := (List.nodup_cons.mp hndRowLo).2
      have hndClr : (ci :: rest ++ row ++ cs).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_take_le dstSlice (k + 1) w
        have h2 := (hpermCs.trans hUp.2.2.1).count_eq w
        simp only [cs, p2, rest, row, List.cons_append, List.count_append, count_cons_eq] at h2 ⊢; (clear * - h1 h2; omega))
      set s2a := run (W4_Toom4_Square.xorWhenFalse ci row) m2a s1
      have h2a := xorWhenFalse_spec ci row hndRow s1 m2a
      set s2b := run (notReg rowLo) m2b s2a
      have h2b := notReg_spec rowLo hndRowLo' s2a m2b
      set u := if s.basis ci then v else 2 ^ k - 1 - v
      have hu_lt : u < 2 ^ k := by dsimp only [u]; split <;> (clear * - hv_lt; omega)
      have hrow_s2a : regValue row s2a.basis = u + regValue rest s.basis + (s.basis ci).toNat := by
        rw [h2a.2.1, hci1, hrow_s1, hrowLen]
        dsimp only [vMid, u]; unfold signedDeltaValue
        have hk_eq : rest.length = k := rfl
        rw [hk_eq]
        have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have hltR : regValue rest s.basis < 2 ^ k := regValue_lt rest s.basis
        cases s.basis ci
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]; (clear * - hltR hv_lt; omega)
        · simp only [↓reduceIte, Bool.toNat_true]; (clear * -; omega)
      have hdisj_row : ∀ w, (w ∈ ci :: rest ∨ w ∈ cs) → w ∉ row := fun w hw hm => by
        have hcnt := List.nodup_iff_count.mp hndClr w
        have h1 := List.count_pos_iff.mpr hm
        simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt
        rcases hw with hw | hw
        · rcases List.mem_cons.mp hw with rfl | hw
          · simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
          · have hz17 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz17; omega)
        · have hz18 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hz18; omega)
      have hcs_s2b : AllZero cs s2b.basis := fun w hw => by
        have hwn := hdisj_row w (Or.inr hw)
        have hw_pool : w ∈ pool := hUp.2.2.1.subset (hpermCs.subset (List.mem_append_left _ hw))
        have hw_not_dst : w ∉ dstSlice := fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw_pool; have h2 := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega)
        rw [h2b.2.2 w (fun hm => hwn (List.mem_of_mem_take hm)), h2a.2.2 w hwn,
            hUp.2.2.2 w (fun hm => hw_not_dst (List.mem_of_mem_drop hm)), hpool w hw_pool]
      have hrest_s2b : regValue rest s2b.basis = regValue rest s.basis :=
        (regValue_congr rest _ s1.basis (fun w hw => by
          have hwn := hdisj_row w (Or.inl (List.mem_cons_of_mem _ hw))
          rw [h2b.2.2 w (fun hm => hwn (List.mem_of_mem_take hm)), h2a.2.2 w hwn])).trans hrest1
      have hci_s2b : s2b.basis ci = s.basis ci := by
        have hwn := hdisj_row ci (Or.inl (by simp))
        rw [h2b.2.2 ci (fun hm => hwn (List.mem_of_mem_take hm)), h2a.2.2 ci hwn, hci1]
      have hrow_split : row = rowLo ++ [row[k]'(by (clear * - hrowLen; omega))] := by
        have h1 := (List.take_append_drop k row).symm
        have h2 : row.drop k = [row[k]'(by (clear * - hrowLen; omega))] := by
          rw [List.drop_eq_getElem_cons (by (clear * - hrowLen; omega)), List.drop_eq_nil_of_le (by (clear * - hrowLen; omega))]
        rw [h2] at h1; exact h1
      have htop_not_lo : row[k]'(by (clear * - hrowLen; omega)) ∉ rowLo := by
        intro hm
        have hndR : row.Nodup := (List.nodup_cons.mp hndRow).2
        rw [hrow_split] at hndR
        exact not_mem_of_nodup_append_left hndR hm (by simp)
      have hlo_s2a : regValue rowLo s2a.basis = (u + regValue rest s.basis + (s.basis ci).toNat) % 2 ^ k := by
        rw [regValue_take_eq, hrow_s2a]
      have htop_s2a : s2a.basis (row[k]'(by (clear * - hrowLen; omega))) =
          decide (2 ^ k ≤ u + regValue rest s.basis + (s.basis ci).toNat) := by
        have hsp := hrow_s2a
        conv_lhs at hsp => rw [hrow_split, regValue_append_eq]
        rw [hrowLoLen, regValue_singleton_eq] at hsp
        have hlt_lo : regValue rowLo s2a.basis < 2 ^ k := by rw [← hrowLoLen]; exact regValue_lt _ _
        have hlt_R := regValue_lt rest s.basis
        have hc_le : (s.basis ci).toNat ≤ 1 := by cases s.basis ci <;> decide
        by_cases hge : 2 ^ k ≤ u + regValue rest s.basis + (s.basis ci).toNat
        · simp only [hge, decide_true]
          cases hb : s2a.basis (row[k]'(by (clear * - hrowLen; omega)))
          · simp [hb] at hsp; (clear * - hge hlo_s2a hsp; omega)
          · rfl
        · simp only [hge, decide_false]
          cases hb : s2a.basis (row[k]'(by (clear * - hrowLen; omega)))
          · rfl
          · simp [hb] at hsp; (clear * - hge hsp; omega)
      set s2c := run (clearRowInner rest row cs ci) m2c s2b
      have h2c := clearRowInner_spec rest row cs ci hndClr hk1 hrowLen (by dsimp only [cs, k] at hcsLen ⊢; (clear * - hcsLen; omega)) u hu_lt s2b m2c hcs_s2b
        (by rw [h2b.2.1, hrowLoLen, hlo_s2a, hrest_s2b, hci_s2b])
        (by rw [h2b.2.2 _ htop_not_lo, htop_s2a, hrest_s2b, hci_s2b])
      set s2d := run (W4_Toom4_Square.xorWhenFalse ci rowLo) m2d s2c
      have h2d := xorWhenFalse_spec ci rowLo hndRowLo s2c m2d
      have hci_s2c : s2c.basis ci = s.basis ci := by
        rw [h2c.2.2.2 ci (hdisj_row ci (Or.inl (by simp))), hci_s2b]
      refine ⟨h2d.1.trans (h2c.1.trans (h2b.1.trans (h2a.1.trans hUp.1))), ?_, hpermFin, fun q hq => ?_⟩
      · have hsp1 : dstSlice = row ++ dstSlice.drop (k + 1) := (List.take_append_drop (k + 1) dstSlice).symm
        have hdrop_s2d : AllZero (dstSlice.drop (k + 1)) s2d.basis := fun w hw => by
          have hwn : w ∉ row := fun hm => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have ht := count_take_add_drop dstSlice (k + 1) w
            have h1 := List.count_pos_iff.mpr hm; have h2 := List.count_pos_iff.mpr hw
            simp only [row, List.count_append] at hcnt h1; (clear * - h1 h2 hcnt ht; omega)
          rw [h2d.2.2 w (fun hm => hwn (List.mem_of_mem_take hm)), h2c.2.2.2 w hwn,
              h2b.2.2 w (fun hm => hwn (List.mem_of_mem_take hm)), h2a.2.2 w hwn, hdrop_s1 w hw]
        have hrow_s2d : regValue row s2d.basis = v := by
          conv_lhs => rw [hrow_split, regValue_append_eq]
          rw [hrowLoLen, regValue_singleton_eq]
          rw [h2d.2.2 _ htop_not_lo, h2c.2.2.1, Bool.toNat_false, Nat.mul_zero, Nat.add_zero,
              h2d.2.1, hci_s2c, h2c.2.1, hrowLoLen]
          dsimp only [u]; cases s.basis ci <;> simp; (clear * - hv_lt; omega)
        conv_lhs => rw [hsp1, regValue_append_eq]
        rw [(allZero_iff_regValue_zero _ _).mp hdrop_s2d, hrow_s2d, Nat.mul_zero, Nat.add_zero]
      · have hq_not_row : q ∉ row := fun hm => hq (List.mem_of_mem_take hm)
        rw [h2d.2.2 q (fun hm => hq_not_row (List.mem_of_mem_take hm)), h2c.2.2.2 q hq_not_row,
            h2b.2.2 q (fun hm => hq_not_row (List.mem_of_mem_take hm)), h2a.2.2 q hq_not_row,
            hUp.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm))]

private theorem row0ClearMeasAcc_append (c0 : Wire) (rs ws wns : List Wire) (acc : Program) :
    row0ClearMeasAcc c0 rs ws wns acc = row0ClearMeasAcc c0 rs ws wns [] ++ acc := by
  induction rs generalizing ws wns acc with
  | nil => simp [row0ClearMeasAcc]
  | cons r rs ih =>
    cases ws with
    | nil => simp [row0ClearMeasAcc]
    | cons w ws =>
      cases wns with
      | nil => simp [row0ClearMeasAcc]
      | cons wn wns =>
        simp only [row0ClearMeasAcc]
        rw [ih ws wns (.measureX wn [] [.Z w, .CZ w r, .CZ w c0] :: acc),
            ih ws wns [.measureX wn [] [.Z w, .CZ w r, .CZ w c0]],
            List.append_assoc]; rfl

private theorem row0ClearMeasAcc_spec (c0 : Wire) (rs wList : List Wire)
    (hnd : (c0 :: rs ++ wList).Nodup) (hlen : wList.length = rs.length + 1)
    (s : State) (m : List Bool)
    (hrel : ∀ i (hi : i < rs.length),
      s.basis (wList[i + 1]'(by omega)) =
        (s.basis (wList[i]'(by omega)) && !(s.basis rs[i] ^^ s.basis c0))) :
    let out := run (row0ClearMeasAcc c0 rs (wList.take rs.length) (wList.drop 1) []) m s
    out.phase = s.phase ∧
    AllZero (wList.drop 1) out.basis ∧
    ∀ q, q ∉ wList.drop 1 → out.basis q = s.basis q := by
  induction rs generalizing wList s m with
  | nil =>
    cases wList with
    | nil => simp at hlen
    | cons w ws =>
      have hws : ws = [] := List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons, List.length_nil] at hlen; (clear * - hlen; omega))
      subst hws
      exact ⟨rfl, AllZero.nil _, fun _ _ => rfl⟩
  | cons r rs ih =>
    cases wList with
    | nil => simp at hlen
    | cons w ws =>
      cases ws with
      | nil => simp at hlen
      | cons wn wns =>
        have hndNext : (c0 :: rs ++ (wn :: wns)).Nodup := nodup_of_count_le hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * -; omega))
        have hrelNext : ∀ i (hi : i < rs.length),
            s.basis ((wn :: wns)[i + 1]'(by simp only [List.length_cons] at hlen ⊢; (clear * - hi hlen; omega))) =
              (s.basis ((wn :: wns)[i]'(by simp only [List.length_cons] at hlen ⊢; (clear * - hi hlen; omega))) &&
                !(s.basis rs[i] ^^ s.basis c0)) := fun i hi => by
          simpa using hrel (i + 1) (by simp only [List.length_cons]; (clear * - hi; omega))
        have hunf : row0ClearMeasAcc c0 (r :: rs) ((w :: wn :: wns).take (r :: rs).length)
            ((w :: wn :: wns).drop 1) [] =
            row0ClearMeasAcc c0 rs ((wn :: wns).take rs.length) ((wn :: wns).drop 1) [] ++
            [.measureX wn [] [.Z w, .CZ w r, .CZ w c0]] := by
          simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, List.drop_zero,
            row0ClearMeasAcc]
          exact row0ClearMeasAcc_append c0 rs ((wn :: wns).take rs.length) wns
            [.measureX wn [] [.Z w, .CZ w r, .CZ w c0]]
        dsimp only
        rw [hunf]
        obtain ⟨m1, m2, hrun⟩ := run_append2
          (row0ClearMeasAcc c0 rs ((wn :: wns).take rs.length) ((wn :: wns).drop 1) [])
          [.measureX wn [] [.Z w, .CZ w r, .CZ w c0]] m s
        rw [hrun]
        set s1 := run (row0ClearMeasAcc c0 rs ((wn :: wns).take rs.length) ((wn :: wns).drop 1) []) m1 s
        have hrec := ih (wn :: wns) hndNext (by simp only [List.length_cons] at hlen ⊢; (clear * - hlen; omega)) s m1 hrelNext
        have hnotWns : ∀ q, (q = c0 ∨ q = r ∨ q = w ∨ q = wn) → q ∉ wns := fun q hq hm => by
          have hcnt := List.nodup_iff_count.mp hnd q
          have h1 := List.count_pos_iff.mpr hm
          simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt
          rcases hq with rfl | rfl | rfl | rfl <;> (simp only [beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega))
        have hw_wn : w ≠ wn := ne_of_nodup_count hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hr_wn : r ≠ wn := ne_of_nodup_count hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hc_wn : c0 ≠ wn := ne_of_nodup_count hnd (fun q => by
          simp only [List.cons_append, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hs1_wn : s1.basis wn = (s1.basis w && !(s1.basis r ^^ s1.basis c0)) := by
          rw [hrec.2.2 wn (hnotWns wn (Or.inr (Or.inr (Or.inr rfl)))),
              hrec.2.2 w (hnotWns w (Or.inr (Or.inr (Or.inl rfl)))),
              hrec.2.2 r (hnotWns r (Or.inr (Or.inl rfl))),
              hrec.2.2 c0 (hnotWns c0 (Or.inl rfl))]
          simpa using hrel 0 (by simp)
        rw [measureX_row0_peel w r c0 wn hw_wn hr_wn hc_wn s1 m2 hs1_wn]
        refine ⟨hrec.1, ?_, fun q hq => ?_⟩
        · simp only [List.drop_succ_cons, List.drop_zero]
          apply AllZero.cons (writeBit_self _ _ _)
          intro q hq
          have hqne : q ≠ wn := fun h => hnotWns wn (Or.inr (Or.inr (Or.inr rfl))) (h ▸ hq)
          rw [writeBit_of_ne _ _ hqne]; exact hrec.2.1 q hq
        · simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, not_or] at hq
          dsimp only; rw [writeBit_of_ne _ _ hq.1, hrec.2.2 q hq.2]

/-- **Exact `rawClearSquare` Hoare / State-Run Spec**. -/
theorem rawClearSquare_spec (xs dstFrom1 : List Wire) (pool : Pool)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (hx : 2 ≤ xs.length) (hd : 2 * xs.length - 1 ≤ dstFrom1.length)
    (hp : xs.length - 2 ≤ pool.length)
    (s : State) (m : List Bool)
    (hdv : regValue dstFrom1 s.basis = signedRawValue xs s.basis / 2)
    (hpool : AllZero pool s.basis) :
    let res := rawClearSquare xs dstFrom1 pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    AllZero dstFrom1 out.basis ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dstFrom1 → out.basis q = s.basis q := by
  cases xs with
  | nil => simp at hx
  | cons c0 rest0 =>
    cases rest0 with
    | nil => simp at hx
    | cons r0 rs0 =>
      set rest := r0 :: rs0
      set k0 := rest.length
      have hk0 : 1 ≤ k0 := by simp [k0, rest]
      set resUp := rawClearRows rest (dstFrom1.drop 2) pool
      set row0 := dstFrom1.take (k0 + 1)
      have hrow0Len : row0.length = k0 + 1 := by simp [row0, k0, rest] at hd ⊢; (clear * - hd; omega)
      have hrow0_gt1 : 2 ≤ row0.length := by (clear * - hk0 hrow0Len; omega)
      set w0 := row0.headD 0
      set w1 := (row0.drop 1).headD 0
      have hw0_eq : w0 = row0[0]'(by (clear * - hrow0Len; omega)) := headD_eq_getElem_zero (by (clear * - hrow0Len; omega))
      have hw1_eq : w1 = row0[1]'(by (clear * - hk0 hrow0Len; omega)) := by
        dsimp only [w1]
        have h1 : 0 < (row0.drop 1).length := by simp [hrow0Len]; (clear * - hk0; omega)
        rw [headD_eq_getElem_zero h1]; simp
      have hr0_eq : rest.headD 0 = r0 := rfl
      set pRow0 : Program :=
        [.X w0] ++
        row0InitLoop c0 rest (row0.take k0) ++
        row0ClearMeasAcc c0 (rest.drop 1) ((row0.drop 1).take (k0 - 1)) (row0.drop 2) [] ++
        [.CX r0 w1, .X w1, .CX c0 w1]
      dsimp only
      have hunf : rawClearSquare (c0 :: rest) dstFrom1 pool = (resUp.1 ++ pRow0, resUp.2) := rfl
      rw [hunf]
      obtain ⟨m1, m2, hrun⟩ := run_append2 resUp.1 pRow0 m s
      rw [hrun]
      -- Step 1: `rawClearRows rest (dstFrom1.drop 2) pool`
      have hndUp : (rest ++ dstFrom1.drop 2 ++ pool).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_drop_le dstFrom1 2 w
        simp only [List.count_append, count_cons_eq]; (clear * - h1; omega))
      have hdelta_le : signedDeltaValue c0 rest s.basis ≤ 2 ^ k0 := signedDeltaValue_lt c0 rest s.basis
      have hvUp_lt : signedDeltaValue c0 rest s.basis / 4 < 2 ^ (rest.length - 1) := by
        have hp2 : 2 ^ k0 = 2 * 2 ^ (rest.length - 1) := by
          have : k0 = (rest.length - 1) + 1 := by (clear * - hk0; omega)
          rw [this, Nat.pow_succ]; ring
        have hpos : 1 ≤ 2 ^ (rest.length - 1) := Nat.one_le_two_pow
        (clear * - hdelta_le hp2 hpos; omega)
      have hdv_up : regValue (dstFrom1.drop 2) s.basis =
          signedDeltaValue c0 rest s.basis / 4 + signedRawValue rest s.basis / 2 := by
        rw [regValue_drop_eq, hdv, signedRawValue_div2_step c0 r0 rs0 s.basis]
        have h1 : signedDeltaValue c0 rest s.basis + 4 * (signedRawValue rest s.basis / 2) =
            signedDeltaValue c0 rest s.basis + 2 ^ 2 * (signedRawValue rest s.basis / 2) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by (clear * -; omega))]; rfl
      set s1 := run resUp.1 m1 s
      have hUp := rawClearRows_spec rest (dstFrom1.drop 2) pool hndUp hk0
        (by simp [k0, rest] at hd ⊢; (clear * - hd; omega)) (by simp [k0, rest] at hp ⊢; (clear * - hp; omega))
        (signedDeltaValue c0 rest s.basis / 4) hvUp_lt s m1 hdv_up hpool
      have hdst_s1 : regValue dstFrom1 s1.basis = signedDeltaValue c0 rest s.basis := by
        have hsp : dstFrom1 = dstFrom1.take 2 ++ dstFrom1.drop 2 := (List.take_append_drop 2 dstFrom1).symm
        have htk2Len : (dstFrom1.take 2).length = 2 := by simp; (clear * - hd hx; omega)
        have htk2_eq : regValue (dstFrom1.take 2) s1.basis = regValue (dstFrom1.take 2) s.basis :=
          regValue_congr _ _ _ (fun w hw => hUp.2.2.2 w (fun hm => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have ht := count_take_add_drop dstFrom1 2 w
            have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt ht; omega)))
        have htk2_val : regValue (dstFrom1.take 2) s.basis = signedDeltaValue c0 rest s.basis % 4 := by
          rw [regValue_take_eq, hdv, signedRawValue_div2_step c0 r0 rs0 s.basis]
          have h1 : signedDeltaValue c0 rest s.basis + 4 * (signedRawValue rest s.basis / 2) =
              signedDeltaValue c0 rest s.basis + 2 ^ 2 * (signedRawValue rest s.basis / 2) := by ring
          rw [h1, Nat.add_mul_mod_self_left]; rfl
        conv_lhs => rw [hsp, regValue_append_eq]
        rw [htk2Len, htk2_eq, htk2_val, hUp.2.1]
        have := Nat.mod_add_div (signedDeltaValue c0 rest s.basis) 4; (clear * -; omega)
      have hrow0_s1 : regValue row0 s1.basis = signedDeltaValue c0 rest s.basis := by
        have hlt : signedDeltaValue c0 rest s.basis < 2 ^ (k0 + 1) := by
          have hp2 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; ring
          have hpos : 0 < 2 ^ k0 := Nat.two_pow_pos k0
          (clear * - hdelta_le hpos; omega)
        rw [regValue_take_eq, hdst_s1, Nat.mod_eq_of_lt hlt]
      have hdrop_s1 : AllZero (dstFrom1.drop (k0 + 1)) s1.basis := by
        rw [allZero_iff_regValue_zero, regValue_drop_eq, hdst_s1]
        have hlt : signedDeltaValue c0 rest s.basis < 2 ^ (k0 + 1) := by
          have hp2 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [Nat.pow_succ]; ring
          have hpos : 0 < 2 ^ k0 := Nat.two_pow_pos k0
          (clear * - hdelta_le hpos; omega)
        exact Nat.div_eq_of_lt hlt
      have hxs_s1 : ∀ w ∈ c0 :: rest, s1.basis w = s.basis w := fun w hw =>
        hUp.2.2.2 w (fun hm => by
          have hcnt := List.nodup_iff_count.mp hnd w
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
          simp only [List.count_append] at hcnt; (clear * - h1 h2 hcnt; omega))
      -- Let `T = if c0 then regValue rest s.basis else 2^k0 - 1 - regValue rest s.basis`, so `regValue row0 s1 = T + 1`!
      set T := if s.basis c0 then regValue rest s.basis else 2 ^ k0 - 1 - regValue rest s.basis
      have hltR : regValue rest s.basis < 2 ^ k0 := regValue_lt rest s.basis
      have hT_lt : T < 2 ^ k0 := by dsimp only [T]; split <;> (clear * - hltR; omega)
      have hrow0_T1 : regValue row0 s1.basis = T + 1 := by
        rw [hrow0_s1]; dsimp only [T]; unfold signedDeltaValue
        have hk_eq : rest.length = k0 := rfl
        rw [hk_eq]
        cases s.basis c0
        · simp only [Bool.false_eq_true, ↓reduceIte]; (clear * - hltR; omega)
        · simp only [↓reduceIte]
      have hT_bit : ∀ i (hi : i < k0), natBit T i = !(s.basis rest[i] ^^ s.basis c0) := fun i hi => by
        dsimp only [T]
        cases hc : s.basis c0
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
          have hcomp := regValue_getElem_eq rest i hi (fun w => !s.basis w)
          rw [regValue_complement rest s.basis] at hcomp
          exact hcomp.symm
        · simp only [↓reduceIte, Bool.xor_true, Bool.not_not]
          exact (regValue_getElem_eq rest i hi s.basis).symm
      -- Bit characterization of `T + 1`:
      -- bit `i` (`0 ≤ i < k0`) is `natBit T i ^^ decide (T % 2^i = 2^i - 1)`,
      -- bit `k0` is `decide (T = 2^k0 - 1)`!
      have hT1_bits : ∀ i (hi : i ≤ k0),
          s1.basis (row0[i]'(by (clear * - hi hrow0Len; omega))) =
            if hlt : i < k0 then natBit T i ^^ decide (T % 2 ^ i = 2 ^ i - 1)
            else decide (T % 2 ^ k0 = 2 ^ k0 - 1) := by
        intro i hi
        rw [regValue_getElem_eq row0 i (by (clear * - hi hrow0Len; omega)) s1.basis, hrow0_T1]
        have hsp := Nat.mod_add_div T (2 ^ i)
        have hlt_m : T % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
        have hdiv_T1 : (T + 1) / 2 ^ i = T / 2 ^ i + (decide (T % 2 ^ i = 2 ^ i - 1)).toNat := by
          have h1 : T + 1 = (T % 2 ^ i + 1) + 2 ^ i * (T / 2 ^ i) := by linarith
          rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
          by_cases heq : T % 2 ^ i = 2 ^ i - 1
          · have h2 : T % 2 ^ i + 1 = 2 ^ i := by have := Nat.two_pow_pos i; (clear * - heq; omega)
            rw [h2, Nat.div_self (Nat.two_pow_pos i)]; simp [heq]; (clear * -; omega)
          · rw [Nat.div_eq_of_lt (by (clear * - heq; omega))]; simp [heq]
        rw [hdiv_T1]
        by_cases hlt : i < k0
        · simp only [hlt, ↓reduceDIte]
          unfold natBit
          have h2 : (T / 2 ^ i) % 2 = 0 ∨ (T / 2 ^ i) % 2 = 1 := by (clear * -; omega)
          by_cases heq : T % 2 ^ i = 2 ^ i - 1
          · rcases h2 with h2 | h2 <;> simp [heq, h2] <;> (clear * - h2; omega)
          · rcases h2 with h2 | h2 <;> simp [heq, h2]
        · have heq_k : i = k0 := by (clear * - hi hlt; omega)
          subst heq_k
          simp only [hlt, ↓reduceDIte, Nat.div_eq_of_lt hT_lt, Nat.zero_add]
          by_cases heq : T % 2 ^ k0 = 2 ^ k0 - 1 <;> simp [heq]
      -- Step 2: Run `pRow0` in 4 stages!
      obtain ⟨m2a, m2b, m2c, m2d, hrunP0⟩ := run_append4 [.X w0]
        (row0InitLoop c0 rest (row0.take k0))
        (row0ClearMeasAcc c0 (rest.drop 1) ((row0.drop 1).take (k0 - 1)) (row0.drop 2) [])
        [.CX r0 w1, .X w1, .CX c0 w1] m2 s1
      rw [hrunP0]
      set s2a := run [.X w0] m2a s1
      have hs2a : s2a = ⟨s1.phase, writeBit s1.basis w0 (!s1.basis w0)⟩ := rfl
      have hndRow0 : (c0 :: rest ++ row0).Nodup := nodup_of_count_le hnd (fun w => by
        have h1 := count_take_le dstFrom1 (k0 + 1) w
        simp only [row0, List.cons_append, List.count_append, count_cons_eq]; (clear * - h1; omega))
      have hndInit : (c0 :: rest ++ row0.take k0).Nodup := nodup_of_count_le hndRow0 (fun w => by
        have h1 := count_take_le row0 k0 w
        simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * - h1; omega))
      set s2b := run (row0InitLoop c0 rest (row0.take k0)) m2b s2a
      have h2b := row0InitLoop_run c0 rest (row0.take k0) hndInit (by simp [hrow0Len, k0]) s2a m2b
      have hw0_not_xs : ∀ w ∈ c0 :: rest, w ≠ w0 := fun w hw heq => by
        subst heq; have hcnt := List.nodup_iff_count.mp hndRow0 w0
        have h1 := List.count_pos_iff.mpr hw
        have h2 := List.count_pos_iff.mpr (hw0_eq ▸ List.getElem_mem (by (clear * - hrow0Len; omega) : 0 < row0.length))
        simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt h1; (clear * - h1 h2 hcnt; omega)
      have hxs_s2a : ∀ w ∈ c0 :: rest, s2a.basis w = s.basis w := fun w hw => by
        rw [hs2a]; dsimp only; rw [writeBit_of_ne _ _ (hw0_not_xs w hw), hxs_s1 w hw]
      have hxs_s2b : ∀ w ∈ c0 :: rest, s2b.basis w = s.basis w := fun w hw => by
        have hwn : w ∉ row0.take k0 := fun hm => by
          have hcnt := List.nodup_iff_count.mp hndInit w
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm
          simp only [List.cons_append, List.count_append, count_cons_eq] at hcnt h1; (clear * - h1 h2 hcnt; omega)
        rw [h2b.2.2 w hwn, hxs_s2a w hw]
      have hrow0_s2b : ∀ i (hi : i ≤ k0),
          s2b.basis (row0[i]'(by (clear * - hi hrow0Len; omega))) =
            if i = 0 then false else decide (T % 2 ^ i = 2 ^ i - 1) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have hget : (row0.take k0)[0]'(by simp [hrow0Len]; (clear * - hk0; omega)) = w0 := by
            rw [hw0_eq]; simp
          have hb := h2b.2.1 0 (by simp [hrow0Len]; (clear * - hk0; omega))
          rw [hget] at hb
          rw [← hw0_eq, hb, hs2a]; dsimp only
          rw [writeBit_self, writeBit_of_ne _ _ (hw0_not_xs rest[0] (List.mem_cons_of_mem _ (List.getElem_mem (by (clear * - hk0; omega))))),
              writeBit_of_ne _ _ (hw0_not_xs c0 (by simp)), hxs_s1 _ (List.mem_cons_of_mem _ (List.getElem_mem (by (clear * - hk0; omega)))),
              hxs_s1 c0 (by simp), hw0_eq, hT1_bits 0 (Nat.zero_le k0), hT_bit 0 (by (clear * - hk0; omega))]
          simp only [show 0 < k0 by (clear * - hk0; omega), ↓reduceDIte, Nat.pow_zero, Nat.mod_one, Nat.sub_self, decide_true, Bool.xor_true,
            Bool.not_not, Bool.xor_self, ↓reduceIte]
        · simp only [hi0, ↓reduceIte]
          have hne0 : row0[i]'(by (clear * - hi hrow0Len; omega)) ≠ w0 := by
            rw [hw0_eq]; intro h
            have hndR : row0.Nodup := nodup_of_count_le hndRow0 (fun w => by
              simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * -; omega))
            have hz19 := (List.Nodup.getElem_inj_iff hndR).mp h; (clear * - hi0 hz19; omega)
          by_cases hlt : i < k0
          · have hget : (row0.take k0)[i]'(by simp [hrow0Len]; (clear * - hlt; omega)) = row0[i]'(by (clear * - hi hrow0Len; omega)) := by simp
            have hb := h2b.2.1 i (by simp [hrow0Len]; (clear * - hlt; omega))
            rw [hget] at hb
            rw [hb, hxs_s2a _ (List.mem_cons_of_mem _ (List.getElem_mem hlt)), hxs_s2a c0 (by simp),
                hs2a]; dsimp only
            rw [writeBit_of_ne _ _ hne0, hT1_bits i hi, hT_bit i hlt]
            simp only [hlt, ↓reduceDIte]
            cases !(s.basis rest[i] ^^ s.basis c0) <;> cases decide (T % 2 ^ i = 2 ^ i - 1) <;> rfl
          · have heq_k : i = k0 := by (clear * - hi hlt; omega)
            subst heq_k
            have hnot_tk : row0[k0]'(by (clear * - hrow0Len; omega)) ∉ row0.take k0 := fun hm => by
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
              have hget : (row0.take k0)[j] = row0[j]'(by simp [hrow0Len] at hj; (clear * - hj hrow0Len; omega)) := by simp
              rw [hget] at hjeq
              have hndR : row0.Nodup := nodup_of_count_le hndRow0 (fun w => by
                simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * -; omega))
              have hz20 := (List.Nodup.getElem_inj_iff hndR).mp hjeq
              simp [hrow0Len] at hj; (clear * - hj hz20; omega)
            rw [h2b.2.2 _ hnot_tk, hs2a]; dsimp only
            rw [writeBit_of_ne _ _ hne0, hT1_bits k0 (le_refl k0)]
            simp
      -- Step 2c: `row0ClearMeasAcc`
      have hndMeas : (c0 :: rest.drop 1 ++ row0.drop 1).Nodup := nodup_of_count_le hndRow0 (fun w => by
        have h1 := count_drop_le rest 1 w; have h2 := count_drop_le row0 1 w
        simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * - h1 h2; omega))
      have hrelMeas : ∀ i (hi : i < (rest.drop 1).length),
          s2b.basis ((row0.drop 1)[i + 1]'(by simp [hrow0Len] at hi ⊢; (clear * - hi; omega))) =
            (s2b.basis ((row0.drop 1)[i]'(by simp [hrow0Len] at hi ⊢; (clear * - hi; omega))) &&
              !(s2b.basis (rest.drop 1)[i] ^^ s2b.basis c0)) := by
        intro i hi
        have hi' : i + 1 < k0 := by simp [k0] at hi; (clear * - hi; omega)
        have hget1 : (row0.drop 1)[i + 1]'(by simp [hrow0Len] at hi ⊢; (clear * - hi'; omega)) = row0[i + 2]'(by (clear * - hi' hrow0Len; omega)) := by
          simp [Nat.add_assoc]
        have hget0 : (row0.drop 1)[i]'(by simp [hrow0Len] at hi ⊢; (clear * - hi'; omega)) = row0[i + 1]'(by (clear * - hi' hrow0Len; omega)) := by
          simp [Nat.add_comm]
        have hgetR : (rest.drop 1)[i] = rest[i + 1]'(by (clear * - hi'; omega)) := by simp [Nat.add_comm]
        rw [hget1, hget0, hgetR, hrow0_s2b (i + 2) (by (clear * - hi'; omega)), hrow0_s2b (i + 1) (by (clear * - hi'; omega)),
            hxs_s2b _ (List.mem_cons_of_mem _ (List.getElem_mem hi')), hxs_s2b c0 (by simp), ← hT_bit (i + 1) hi']
        simp only [show i + 2 ≠ 0 by (clear * -; omega), show i + 1 ≠ 0 by (clear * -; omega), ↓reduceIte]
        rw [mod_pow_succ_eq T (i + 1)]
        have hp2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by rw [Nat.pow_succ]; ring
        have hlt_m : T % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hpos : 0 < 2 ^ (i + 1) := Nat.two_pow_pos _
        by_cases heq : T % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 <;> cases htb : natBit T (i + 1)
        · simp only [heq, decide_true, Bool.toNat_false, Nat.zero_mul, Nat.add_zero, Bool.and_false]
          exact decide_eq_false (by (clear * - hlt_m hp2; omega))
        · simp only [heq, decide_true, Bool.toNat_true, Nat.one_mul, Bool.and_true]
          exact decide_eq_true (by (clear * - hp2; omega))
        · simp only [heq, decide_false, Bool.toNat_false, Nat.zero_mul, Nat.add_zero, Bool.false_and]
          exact decide_eq_false (by (clear * - hp2; omega))
        · simp only [heq, decide_false, Bool.toNat_true, Nat.one_mul, Bool.false_and]
          exact decide_eq_false (by (clear * - heq hp2; omega))
      have hmeas_eq : row0ClearMeasAcc c0 (rest.drop 1) ((row0.drop 1).take (k0 - 1)) (row0.drop 2) [] =
          row0ClearMeasAcc c0 (rest.drop 1) ((row0.drop 1).take (rest.drop 1).length) ((row0.drop 1).drop 1) [] := by
        simp [k0]
      rw [hmeas_eq]
      set s2c := run (row0ClearMeasAcc c0 (rest.drop 1) ((row0.drop 1).take (rest.drop 1).length) ((row0.drop 1).drop 1) []) m2c s2b
      have h2c := row0ClearMeasAcc_spec c0 (rest.drop 1) (row0.drop 1) hndMeas (by simp [hrow0Len, k0]; (clear * - hk0; omega))
        s2b m2c hrelMeas
      -- Step 2d: `[.CX r0 w1, .X w1, .CX c0 w1]` clears `w1`!
      have hr0_w1 : r0 ≠ w1 := by
        rw [hw1_eq]; intro h
        have hcnt := List.nodup_iff_count.mp hndRow0 r0
        have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem (by (clear * - hk0 hrow0Len; omega) : 1 < row0.length))
        simp only [rest, List.cons_append, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
      have hc0_w1 : c0 ≠ w1 := by
        rw [hw1_eq]; intro h
        have hcnt := List.nodup_iff_count.mp hndRow0 c0
        have h1 := List.count_pos_iff.mpr (h ▸ List.getElem_mem (by (clear * - hk0 hrow0Len; omega) : 1 < row0.length))
        simp only [List.cons_append, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
      have hw0_w1 : w0 ≠ w1 := by
        rw [hw0_eq, hw1_eq]; intro h
        have hndR : row0.Nodup := nodup_of_count_le hndRow0 (fun w => by
          simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * -; omega))
        have hz21 := (List.Nodup.getElem_inj_iff hndR).mp h; (clear * - hz21; omega)
      have hnot_dr2 : ∀ w, (w = c0 ∨ w = r0 ∨ w = w0 ∨ w = w1) → w ∉ (row0.drop 1).drop 1 := by
        intro w hw hm
        rw [List.drop_drop] at hm
        have hndR : row0.Nodup := nodup_of_count_le hndRow0 (fun u => by
          simp only [List.cons_append, List.count_append, count_cons_eq]; (clear * -; omega))
        rcases hw with rfl | rfl | rfl | rfl
        · have hcnt := List.nodup_iff_count.mp hndRow0 w
          have h1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
          simp only [List.cons_append, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
        · have hcnt := List.nodup_iff_count.mp hndRow0 w
          have h1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
          simp only [rest, List.cons_append, List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; (clear * - h1 hcnt; omega)
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have hget : (row0.drop 2)[j] = row0[2 + j]'(by simp at hj; (clear * - hj; omega)) := by simp
          rw [hget, hw0_eq] at hjeq
          have hz22 := (List.Nodup.getElem_inj_iff hndR).mp hjeq; (clear * - hz22; omega)
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          have hget : (row0.drop 2)[j] = row0[2 + j]'(by simp at hj; (clear * - hj; omega)) := by simp
          rw [hget, hw1_eq] at hjeq
          have hz23 := (List.Nodup.getElem_inj_iff hndR).mp hjeq; (clear * - hz23; omega)
      have hs2c_w1 : s2c.basis w1 = !(s.basis r0 ^^ s.basis c0) := by
        rw [h2c.2.2 w1 (hnot_dr2 w1 (Or.inr (Or.inr (Or.inr rfl)))), hw1_eq, hrow0_s2b 1 (by (clear * - hk0; omega))]
        simp only [one_ne_zero, ↓reduceIte, Nat.pow_one]
        have h0 := hT_bit 0 (by (clear * - hk0; omega))
        dsimp only [rest] at h0
        simp only [List.getElem_cons_zero] at h0
        unfold natBit at h0
        simp only [Nat.pow_zero, Nat.div_one] at h0
        have h2 : T % 2 = 0 ∨ T % 2 = 1 := by (clear * -; omega)
        rw [← h0]
      have hs2c_r0 : s2c.basis r0 = s.basis r0 :=
        (h2c.2.2 r0 (hnot_dr2 r0 (Or.inr (Or.inl rfl)))).trans (hxs_s2b r0 (by simp [rest]))
      have hs2c_c0 : s2c.basis c0 = s.basis c0 :=
        (h2c.2.2 c0 (hnot_dr2 c0 (Or.inl rfl))).trans (hxs_s2b c0 (by simp))
      set s2d := run [.CX r0 w1, .X w1, .CX c0 w1] m2d s2c
      have hs2d : s2d = ⟨s2c.phase, writeBit s2c.basis w1 false⟩ := by
        simp only [s2d, run, writeBit_self, writeBit_of_ne _ _ hr0_w1, writeBit_of_ne _ _ hc0_w1,
          hs2c_w1, hs2c_r0, hs2c_c0]
        apply State.extensionality; · rfl
        · funext q; by_cases hq : q = w1
          · subst hq; simp only [writeBit_self]
            cases s.basis r0 <;> cases s.basis c0 <;> rfl
          · simp [writeBit_of_ne _ _ hq]
      refine ⟨by rw [hs2d, h2c.1, h2b.1, hs2a, hUp.1], ?_, hUp.2.2.1, fun q hq => ?_⟩
      · have hsp : dstFrom1 = row0 ++ dstFrom1.drop (k0 + 1) := (List.take_append_drop (k0 + 1) dstFrom1).symm
        rw [hsp]
        apply AllZero.append
        · intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          cases i with
          | zero =>
            rw [← hw0_eq, hs2d]; dsimp only
            rw [writeBit_of_ne _ _ hw0_w1, h2c.2.2 w0 (hnot_dr2 w0 (Or.inr (Or.inr (Or.inl rfl)))), hw0_eq]
            simpa using hrow0_s2b 0 (Nat.zero_le k0)
          | succ j =>
            cases j with
            | zero => rw [← hw1_eq, hs2d]; exact writeBit_self _ _ _
            | succ l =>
              have hmem : row0[l + 2] ∈ (row0.drop 1).drop 1 := by
                rw [List.drop_drop]
                have hl : l < (row0.drop 2).length := by simp at hi ⊢; (clear * - hi; omega)
                have hget : (row0.drop 2)[l] = row0[l + 2]'(by (clear * - hi; omega)) := by
                  simp only [List.getElem_drop]; congr 1; (clear * -; omega)
                exact hget ▸ List.getElem_mem hl
              have hne1 : row0[l + 2] ≠ w1 := fun h => hnot_dr2 w1 (Or.inr (Or.inr (Or.inr rfl))) (h ▸ hmem)
              rw [hs2d]; dsimp only; rw [writeBit_of_ne _ _ hne1]; exact h2c.2.1 _ hmem
        · intro w hw
          have hwn : w ∉ row0 := fun hm => by
            have hcnt := List.nodup_iff_count.mp hnd w
            have ht := count_take_add_drop dstFrom1 (k0 + 1) w
            have h1 := List.count_pos_iff.mpr hm; have h2 := List.count_pos_iff.mpr hw
            simp only [row0, List.count_append] at hcnt h1; (clear * - h1 h2 hcnt ht; omega)
          have hne0 : w ≠ w0 := fun h => hwn (h ▸ (hw0_eq ▸ List.getElem_mem (by (clear * - hrow0Len; omega))))
          have hne1 : w ≠ w1 := fun h => hwn (h ▸ (hw1_eq ▸ List.getElem_mem (by (clear * - hk0 hrow0Len; omega))))
          rw [hs2d]; dsimp only
          rw [writeBit_of_ne _ _ hne1, h2c.2.2 w (fun hm => hwn (List.mem_of_mem_drop (List.mem_of_mem_drop hm))),
              h2b.2.2 w (fun hm => hwn (List.mem_of_mem_take hm)), hs2a]; dsimp only
          rw [writeBit_of_ne _ _ hne0, hdrop_s1 w hw]
      · have hq_not_row0 : q ∉ row0 := fun hm => hq (List.mem_of_mem_take hm)
        have hne0 : q ≠ w0 := fun h => hq_not_row0 (h ▸ (hw0_eq ▸ List.getElem_mem (by (clear * - hrow0Len; omega))))
        have hne1 : q ≠ w1 := fun h => hq_not_row0 (h ▸ (hw1_eq ▸ List.getElem_mem (by (clear * - hk0 hrow0Len; omega))))
        rw [hs2d]; dsimp only
        rw [writeBit_of_ne _ _ hne1, h2c.2.2 q (fun hm => hq_not_row0 (List.mem_of_mem_drop (List.mem_of_mem_drop hm))),
            h2b.2.2 q (fun hm => hq_not_row0 (List.mem_of_mem_take hm)), hs2a]; dsimp only
        rw [writeBit_of_ne _ _ hne0, hUp.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm))]

/-- **Exact `signedDiagSub` Hoare / State-Run Spec** (from `dst = signedRawValue xs`, leaves `dst = X^2`). -/
theorem signedDiagSub_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup)
    (hx : 2 ≤ xs.length) (hd : dst.length = 2 * xs.length)
    (hp : 3 * xs.length - 3 ≤ pool.length)
    (s : State) (m : List Bool)
    (hd0 : s.basis (dst.headD 0) = false)
    (hpool : AllZero pool s.basis) :
    let res := W4_Toom4_Square.signedDiagSub xs dst pool
    let out := run res.1 m s
    let X := regValue xs s.basis
    out.phase = s.phase ∧
    regValue dst out.basis = (regValue dst s.basis + 2 ^ (2 * xs.length) - signedDiagValue X xs.length) % 2 ^ (2 * xs.length) ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  have hx_cons : xs = xs.headD 0 :: xs.drop 1 := by
    cases xs with | nil => simp at hx | cons _ _ => rfl
  have hd_cons : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp only [List.length_nil] at hd; (clear * - hd hx; omega) | cons _ _ => rfl
  set n := xs.length
  set x0 := xs.headD 0
  set d0 := dst.headD 0
  obtain ⟨hmaskLen, hp1Len, hperm1⟩ := alloc_perm (n - 1) pool (by (clear * - hp; omega))
  set mask := (alloc (n - 1) pool).1
  set p1 := (alloc (n - 1) pool).2
  obtain ⟨hcsLen, hp2Len, hperm2⟩ := alloc_perm (2 * n - 2) p1 (by (clear * - hp hp1Len; omega))
  set cs := (alloc (2 * n - 2) p1).1
  set p2 := (alloc (2 * n - 2) p1).2
  set src := xs.drop 1 ++ mask
  have hrelCs := release_perm cs p2
  have hrelMask := release_perm mask (release cs p2)
  have hpermFin : List.Perm (release mask (release cs p2)) pool :=
    (hrelMask.2.trans ((hrelCs.2.trans hperm2).append_left mask)).trans hperm1
  have hpermMC : List.Perm (mask ++ cs ++ p2) pool := by
    rw [List.append_assoc]; exact (hperm2.append_left mask).trans hperm1
  dsimp only
  have hunf : W4_Toom4_Square.signedDiagSub xs dst pool =
      (([.CX x0 d0] : Program) ++ copyReg (xs.take (n - 1)) mask ++ notReg mask ++
        subGidney src (dst.drop 1) cs (some x0) none ++ (notReg mask ++ copyReg (xs.take (n - 1)) mask),
       release mask (release cs p2)) := by
    dsimp only [W4_Toom4_Square.signedDiagSub, n, x0, d0, mask, p1, cs, p2, src]
    simp only [List.append_assoc]
  rw [hunf]
  obtain ⟨m1, m2, m3, m4, m5, hrunA⟩ := run_append5 ([.CX x0 d0] : Program)
    (copyReg (xs.take (n - 1)) mask) (notReg mask)
    (subGidney src (dst.drop 1) cs (some x0) none)
    (notReg mask ++ copyReg (xs.take (n - 1)) mask) m s
  rw [hrunA]
  obtain ⟨m5a, m5b, hrun5⟩ := run_append2 (notReg mask) (copyReg (xs.take (n - 1)) mask) m5 _
  rw [hrun5]
  -- Disjointness lemmas
  have hndCopy : (xs.take (n - 1) ++ mask).Nodup := nodup_of_count_le hnd (fun w => by
    have h1 := count_take_le xs (n - 1) w; have h2 := hpermMC.count_eq w
    simp only [List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
  have hndMask : mask.Nodup := nodup_of_count_le hndCopy (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndSub : (src ++ dst.drop 1 ++ cs ++ optL (some x0) ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 : [x0].count w + (xs.drop 1).count w = xs.count w := by
        have := congrArg (List.count w) hx_cons
        simp only [count_cons_eq, List.count_nil] at this ⊢; omega
      have h2 := count_drop_le dst 1 w
      have h3 := hpermMC.count_eq w
      simp only [src, List.count_append, optL_some, optL_none, count_cons_eq, List.count_nil] at h1 h3 ⊢; (clear * - h1 h2 h3; omega))
  have hdisj_d0 : ∀ w, (w ∈ xs ∨ w ∈ dst.drop 1 ∨ w ∈ pool) → w ≠ d0 := fun w hw heq => by
    subst heq; have hcnt := List.nodup_iff_count.mp hnd d0
    have hdsp := congrArg (List.count d0) hd_cons
    simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hdsp
    rcases hw with hw | hw | hw <;> (have hz24 := List.count_pos_iff.mpr hw; (clear * - hcnt hdsp hz24; omega))
  have hdisj_mask : ∀ w, (w ∈ xs ∨ w ∈ dst ∨ w ∈ cs) → w ∉ mask := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have hp := hpermMC.count_eq w
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt hp
    rcases hw with hw | hw | hw <;> (have hz25 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hp hz25; omega))
  have hdisj_dr1 : ∀ w, (w ∈ xs ∨ w = d0 ∨ w ∈ pool) → w ∉ dst.drop 1 := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have hdsp := congrArg (List.count w) hd_cons
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq] at hcnt hdsp
    rcases hw with hw | rfl | hw
    · have hz26 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hdsp hz26; omega)
    · simp only [beq_self_eq_true, ↓reduceIte] at hdsp; (clear * - h1 hcnt hdsp; omega)
    · have hz27 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hdsp hz27; omega)
  set s1 := run [.CX x0 d0] m1 s
  have hs1 : s1 = ⟨s.phase, writeBit s.basis d0 (s.basis x0)⟩ := by simp [s1, run, hd0]
  have hmask0 : AllZero mask s1.basis := fun w hw => by
    have hw_pool : w ∈ pool := hpermMC.subset (List.mem_append_left _ (List.mem_append_left _ hw))
    rw [hs1]; dsimp only; rw [writeBit_of_ne _ _ (hdisj_d0 w (Or.inr (Or.inr hw_pool))), hpool w hw_pool]
  set s2 := run (copyReg (xs.take (n - 1)) mask) m2 s1
  have h2 := copyReg_zero_spec (xs.take (n - 1)) mask hndCopy (by simp [hmaskLen]) s1 m2 hmask0
  set s3 := run (notReg mask) m3 s2
  have h3 := notReg_spec mask hndMask s2 m3
  have hcs3 : AllZero cs s3.basis := fun w hw => by
    have hw_pool : w ∈ pool := hpermMC.subset (List.mem_append_left _ (List.mem_append_right _ hw))
    rw [h3.2.2 w (hdisj_mask w (Or.inr (Or.inr hw))), h2.2.2 w (hdisj_mask w (Or.inr (Or.inr hw))),
        hs1]; dsimp only; rw [writeBit_of_ne _ _ (hdisj_d0 w (Or.inr (Or.inr hw_pool))), hpool w hw_pool]
  set s4 := run (subGidney src (dst.drop 1) cs (some x0) none) m4 s3
  have h4 := subGidney_spec src (dst.drop 1) cs (some x0) none hndSub (by simp [hd]; (clear * - hx; omega))
    (by simp [src, hd, hmaskLen]; (clear * -; omega)) (by simp [hd, hcsLen]; (clear * -; omega)) s3 m4 hcs3
  set s5a := run (notReg mask) m5a s4
  have h5a := notReg_spec mask hndMask s4 m5a
  have hmask4 : regValue mask s4.basis = 2 ^ (n - 1) - 1 - regValue (xs.take (n - 1)) s.basis := by
    have hxs_s1 : regValue (xs.take (n - 1)) s1.basis = regValue (xs.take (n - 1)) s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [hs1]; exact writeBit_of_ne _ _ (hdisj_d0 w (Or.inl (List.mem_of_mem_take hw))))
    have hm_eq : regValue mask s4.basis = regValue mask s3.basis :=
      regValue_congr mask _ _ (fun w hw => h4.2.2.2 w (by
        simp only [optL_none, List.append_nil]
        exact hdisj_dr1 w (Or.inr (Or.inr (hpermMC.subset (List.mem_append_left _ (List.mem_append_left _ hw)))))))
    rw [hm_eq, h3.2.1, h2.2.1, hxs_s1, hmaskLen]
  have hxs_s5a : regValue (xs.take (n - 1)) s5a.basis = regValue (xs.take (n - 1)) s.basis :=
    regValue_congr _ _ _ (fun w hw => by
      have hwx : w ∈ xs := List.mem_of_mem_take hw
      rw [h5a.2.2 w (hdisj_mask w (Or.inl hwx)),
          h4.2.2.2 w (by simp only [optL_none, List.append_nil]; exact hdisj_dr1 w (Or.inl hwx)),
          h3.2.2 w (hdisj_mask w (Or.inl hwx)),
          h2.2.2 w (hdisj_mask w (Or.inl hwx)), hs1]
      exact writeBit_of_ne _ _ (hdisj_d0 w (Or.inl hwx)))
  have hmask5a : regValue mask s5a.basis = regValue (xs.take (n - 1)) s5a.basis := by
    rw [h5a.2.1, hmask4, hxs_s5a, hmaskLen]
    have hlt : regValue (xs.take (n - 1)) s.basis < 2 ^ (n - 1) := by
      have hlenT : (xs.take (n - 1)).length = n - 1 := by simp [n]
      conv_rhs => rw [← hlenT]
      exact regValue_lt _ _
    (clear * - hlt; omega)
  set s5b := run (copyReg (xs.take (n - 1)) mask) m5b s5a
  have h5b := copyReg_uncompute_spec (xs.take (n - 1)) mask hndCopy (by simp [hmaskLen]) s5a m5b hmask5a
  -- Compute final `regValue dst s5b.basis`
  have hx0_s3 : s3.basis x0 = s.basis x0 := by
    have hx0m : x0 ∈ xs := hx_cons ▸ by simp
    rw [h3.2.2 x0 (hdisj_mask x0 (Or.inl hx0m)), h2.2.2 x0 (hdisj_mask x0 (Or.inl hx0m)), hs1]
    exact writeBit_of_ne _ _ (hdisj_d0 x0 (Or.inl hx0m))
  have hsrc3 : regValue src s3.basis = regValue (xs.drop 1) s.basis + 2 ^ (n - 1) * (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)) := by
    dsimp only [src]; rw [regValue_append_eq]
    have hxdr3 : regValue (xs.drop 1) s3.basis = regValue (xs.drop 1) s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hwx : w ∈ xs := List.mem_of_mem_drop hw
        rw [h3.2.2 w (hdisj_mask w (Or.inl hwx)), h2.2.2 w (hdisj_mask w (Or.inl hwx)), hs1]
        exact writeBit_of_ne _ _ (hdisj_d0 w (Or.inl hwx)))
    have hmask3 : regValue mask s3.basis = 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1) := by
      have hxs_s1 : regValue (xs.take (n - 1)) s1.basis = regValue (xs.take (n - 1)) s.basis :=
        regValue_congr _ _ _ (fun w hw => by
          rw [hs1]; exact writeBit_of_ne _ _ (hdisj_d0 w (Or.inl (List.mem_of_mem_take hw))))
      rw [h3.2.1, h2.2.1, hxs_s1, hmaskLen, regValue_take_eq]
    rw [hxdr3, hmask3]; simp [n]
  have hdiag_eq : signedDiagValue (regValue xs s.basis) n = (s.basis x0).toNat + 2 * regValue src s3.basis := by
    have hn0 : n ≠ 0 := by (clear * - hx; omega)
    simp only [signedDiagValue, hn0, ↓reduceIte, hsrc3]
    have hx_val : regValue xs s.basis = (s.basis x0).toNat + 2 * regValue (xs.drop 1) s.basis := by
      conv_lhs => rw [hx_cons, regValue_cons_eq]
    have hp : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by (clear * - hx; omega)]
      rw [Nat.pow_succ]; ring
    calc regValue xs s.basis + (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)) * 2 ^ n
        = ((s.basis x0).toNat + 2 * regValue (xs.drop 1) s.basis) +
            (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)) * (2 * 2 ^ (n - 1)) := by rw [← hx_val, hp]
      _ = (s.basis x0).toNat + 2 * (regValue (xs.drop 1) s.basis +
            2 ^ (n - 1) * (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1))) := by ring
  refine ⟨h5b.1.trans (h5a.1.trans (h4.1.trans (h3.1.trans (h2.1.trans (by rw [hs1]))))), ?_, hpermFin, fun q hq => ?_⟩
  · have hd0_s5b : s5b.basis d0 = s.basis x0 := by
      have hd0m : d0 ∈ dst := hd_cons ▸ by simp
      rw [h5b.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))),
          h5a.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))),
          h4.2.2.2 d0 (by simp only [optL_none, List.append_nil]; exact hdisj_dr1 d0 (Or.inr (Or.inl rfl))),
          h3.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))),
          h2.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))), hs1]; exact writeBit_self _ _ _
    have hdr1_s5b : regValue (dst.drop 1) s5b.basis = regValue (dst.drop 1) s4.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hwd : w ∈ dst := List.mem_of_mem_drop hw
        rw [h5b.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd))), h5a.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd)))])
    have hdr1_s3 : regValue (dst.drop 1) s3.basis = regValue (dst.drop 1) s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hwd : w ∈ dst := List.mem_of_mem_drop hw
        rw [h3.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd))),
            h2.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd))), hs1]
        exact writeBit_of_ne _ _ (hdisj_d0 w (Or.inr (Or.inl hw))))
    have hdst_s : regValue dst s.basis = 2 * regValue (dst.drop 1) s.basis := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]
      rw [hd0, Bool.toNat_false, Nat.zero_add]
    conv_lhs => rw [hd_cons, regValue_cons_eq]
    rw [hd0_s5b, hdr1_s5b, h4.2.1, hdr1_s3, optVal_some, hx0_s3, hdst_s, hdiag_eq]
    have hlenD1 : (dst.drop 1).length = 2 * n - 1 := by simp [hd, n]
    rw [hlenD1]
    have hp2n : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by (clear * - hx; omega)]
      rw [Nat.pow_succ]; ring
    set R := regValue (dst.drop 1) s.basis
    set S := regValue src s3.basis
    set M := 2 ^ (2 * n - 1)
    have hR_lt : R < M := by dsimp only [R, M]; rw [← hlenD1]; exact regValue_lt _ _
    have hS_lt : S < M := by
      have hsrcLen : src.length = 2 * n - 2 := by simp [src, hmaskLen]; (clear * -; omega)
      have h1 := regValue_lt src s3.basis
      rw [hsrcLen] at h1
      have hpow : 2 ^ (2 * n - 2) ≤ M := Nat.pow_le_pow_right (by (clear * -; omega)) (by (clear * -; omega))
      (clear * - h1 hpow; omega)
    rw [hp2n]
    cases hx0 : s.basis x0
    · simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_add]
      by_cases hle : S ≤ R
      · rw [Nat.mod_eq_sub_mod (by (clear * - hle; omega)), Nat.mod_eq_of_lt (by (clear * - hR_lt; omega)),
            Nat.mod_eq_sub_mod (by (clear * - hle; omega)), Nat.mod_eq_of_lt (by (clear * - hR_lt; omega))]; (clear * -; omega)
      · rw [Nat.mod_eq_of_lt (by (clear * - hR_lt hle; omega)), Nat.mod_eq_of_lt (by (clear * - hR_lt hle; omega))]; (clear * -; omega)
    · simp only [Bool.toNat_true]
      by_cases hle : S + 1 ≤ R
      · rw [Nat.mod_eq_sub_mod (by (clear * - hle; omega)), Nat.mod_eq_of_lt (by (clear * - hR_lt; omega)),
            Nat.mod_eq_sub_mod (by (clear * - hle; omega)), Nat.mod_eq_of_lt (by (clear * - hR_lt; omega))]; (clear * - hle; omega)
      · rw [Nat.mod_eq_of_lt (by (clear * - hR_lt hle; omega)), Nat.mod_eq_of_lt (by (clear * - hR_lt hle; omega))]; (clear * - hS_lt; omega)
  · by_cases hqm : q ∈ mask
    · have hq_pool : q ∈ pool := hpermMC.subset (List.mem_append_left _ (List.mem_append_left _ hqm))
      rw [h5b.2.1 q hqm, hpool q hq_pool]
    · have hq_d0 : q ≠ d0 := fun h => hq (h ▸ (hd_cons ▸ by simp))
      have hq_dr1 : q ∉ dst.drop 1 := fun hm => hq (List.mem_of_mem_drop hm)
      rw [h5b.2.2 q hqm, h5a.2.2 q hqm, h4.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr1),
          h3.2.2 q hqm, h2.2.2 q hqm, hs1]; exact writeBit_of_ne _ _ hq_d0

/-- **Exact `signedDiagAdd` Hoare / State-Run Spec** (inverse of `signedDiagSub`). -/
theorem signedDiagAdd_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup)
    (hx : 2 ≤ xs.length) (hd : dst.length = 2 * xs.length)
    (hp : 3 * xs.length - 3 ≤ pool.length)
    (s : State) (m : List Bool)
    (hd0 : s.basis (dst.headD 0) = s.basis (xs.headD 0))
    (hpool : AllZero pool s.basis) :
    let res := W4_Toom4_Square.signedDiagAdd xs dst pool
    let out := run res.1 m s
    let X := regValue xs s.basis
    out.phase = s.phase ∧
    regValue dst out.basis = (regValue dst s.basis + signedDiagValue X xs.length) % 2 ^ (2 * xs.length) ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  have hx_cons : xs = xs.headD 0 :: xs.drop 1 := by
    cases xs with | nil => simp at hx | cons _ _ => rfl
  have hd_cons : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp only [List.length_nil] at hd; (clear * - hd hx; omega) | cons _ _ => rfl
  set n := xs.length
  set x0 := xs.headD 0
  set d0 := dst.headD 0
  obtain ⟨hmaskLen, hp1Len, hperm1⟩ := alloc_perm (n - 1) pool (by (clear * - hp; omega))
  set mask := (alloc (n - 1) pool).1
  set p1 := (alloc (n - 1) pool).2
  obtain ⟨hcsLen, hp2Len, hperm2⟩ := alloc_perm (2 * n - 2) p1 (by (clear * - hp hp1Len; omega))
  set cs := (alloc (2 * n - 2) p1).1
  set p2 := (alloc (2 * n - 2) p1).2
  set src := xs.drop 1 ++ mask
  have hrelCs := release_perm cs p2
  have hrelMask := release_perm mask (release cs p2)
  have hpermFin : List.Perm (release mask (release cs p2)) pool :=
    (hrelMask.2.trans ((hrelCs.2.trans hperm2).append_left mask)).trans hperm1
  have hpermMC : List.Perm (mask ++ cs ++ p2) pool := by
    rw [List.append_assoc]; exact (hperm2.append_left mask).trans hperm1
  dsimp only
  have hunf : W4_Toom4_Square.signedDiagAdd xs dst pool =
      (copyReg (xs.take (n - 1)) mask ++ notReg mask ++
        addGidney src (dst.drop 1) cs (some x0) none ++ (notReg mask ++ copyReg (xs.take (n - 1)) mask) ++
        ([.CX x0 d0] : Program),
       release mask (release cs p2)) := by
    dsimp only [W4_Toom4_Square.signedDiagAdd, n, x0, d0, mask, p1, cs, p2, src]
    simp only [List.append_assoc]
  rw [hunf]
  obtain ⟨m1, m2, m3, m4, m5, hrunA⟩ := run_append5 (copyReg (xs.take (n - 1)) mask) (notReg mask)
    (addGidney src (dst.drop 1) cs (some x0) none)
    (notReg mask ++ copyReg (xs.take (n - 1)) mask) ([.CX x0 d0] : Program) m s
  rw [hrunA]
  obtain ⟨m4a, m4b, hrun4⟩ := run_append2 (notReg mask) (copyReg (xs.take (n - 1)) mask) m4 _
  rw [hrun4]
  have hndCopy : (xs.take (n - 1) ++ mask).Nodup := nodup_of_count_le hnd (fun w => by
    have h1 := count_take_le xs (n - 1) w; have h2 := hpermMC.count_eq w
    simp only [List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
  have hndMask : mask.Nodup := nodup_of_count_le hndCopy (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hndAdd : (src ++ dst.drop 1 ++ cs ++ optL (some x0) ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1 : [x0].count w + (xs.drop 1).count w = xs.count w := by
        have := congrArg (List.count w) hx_cons
        simp only [count_cons_eq, List.count_nil] at this ⊢; omega
      have h2 := count_drop_le dst 1 w; have h3 := hpermMC.count_eq w
      simp only [src, List.count_append, optL_some, optL_none, count_cons_eq, List.count_nil] at h1 h3 ⊢; (clear * - h1 h2 h3; omega))
  have hdisj_d0 : ∀ w, (w ∈ xs ∨ w ∈ dst.drop 1 ∨ w ∈ pool) → w ≠ d0 := fun w hw heq => by
    subst heq; have hcnt := List.nodup_iff_count.mp hnd d0
    have hdsp := congrArg (List.count d0) hd_cons
    simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hdsp
    rcases hw with hw | hw | hw <;> (have hz28 := List.count_pos_iff.mpr hw; (clear * - hcnt hdsp hz28; omega))
  have hdisj_mask : ∀ w, (w ∈ xs ∨ w ∈ dst ∨ w ∈ cs) → w ∉ mask := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w; have hp := hpermMC.count_eq w
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt hp
    rcases hw with hw | hw | hw <;> (have hz29 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hp hz29; omega))
  have hdisj_dr1 : ∀ w, (w ∈ xs ∨ w = d0 ∨ w ∈ pool) → w ∉ dst.drop 1 := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w; have hdsp := congrArg (List.count w) hd_cons
    have h1 := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq] at hcnt hdsp
    rcases hw with hw | rfl | hw
    · have hz30 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hdsp hz30; omega)
    · simp only [beq_self_eq_true, ↓reduceIte] at hdsp; (clear * - h1 hcnt hdsp; omega)
    · have hz31 := List.count_pos_iff.mpr hw; (clear * - h1 hcnt hdsp hz31; omega)
  have hmask0 : AllZero mask s.basis := fun w hw =>
    hpool w (hpermMC.subset (List.mem_append_left _ (List.mem_append_left _ hw)))
  set s1 := run (copyReg (xs.take (n - 1)) mask) m1 s
  have h1 := copyReg_zero_spec (xs.take (n - 1)) mask hndCopy (by simp [hmaskLen]) s m1 hmask0
  set s2 := run (notReg mask) m2 s1
  have h2 := notReg_spec mask hndMask s1 m2
  have hcs2 : AllZero cs s2.basis := fun w hw => by
    have hw_pool : w ∈ pool := hpermMC.subset (List.mem_append_left _ (List.mem_append_right _ hw))
    rw [h2.2.2 w (hdisj_mask w (Or.inr (Or.inr hw))), h1.2.2 w (hdisj_mask w (Or.inr (Or.inr hw))), hpool w hw_pool]
  set s3 := run (addGidney src (dst.drop 1) cs (some x0) none) m3 s2
  have h3 := addGidney_spec src (dst.drop 1) cs (some x0) none hndAdd (by simp [hd]; (clear * - hx; omega))
    (by simp [src, hd, hmaskLen]; (clear * -; omega)) (by simp [hd, hcsLen]; (clear * -; omega)) s2 m3 hcs2
  set s4a := run (notReg mask) m4a s3
  have h4a := notReg_spec mask hndMask s3 m4a
  have hmask3 : regValue mask s3.basis = 2 ^ (n - 1) - 1 - regValue (xs.take (n - 1)) s.basis := by
    have hm_eq : regValue mask s3.basis = regValue mask s2.basis :=
      regValue_congr mask _ _ (fun w hw => h3.2.2.2 w (by
        simp only [optL_none, List.append_nil]
        exact hdisj_dr1 w (Or.inr (Or.inr (hpermMC.subset (List.mem_append_left _ (List.mem_append_left _ hw)))))))
    rw [hm_eq, h2.2.1, h1.2.1, hmaskLen]
  have hxs_s4a : regValue (xs.take (n - 1)) s4a.basis = regValue (xs.take (n - 1)) s.basis :=
    regValue_congr _ _ _ (fun w hw => by
      have hwx : w ∈ xs := List.mem_of_mem_take hw
      rw [h4a.2.2 w (hdisj_mask w (Or.inl hwx)),
          h3.2.2.2 w (by simp only [optL_none, List.append_nil]; exact hdisj_dr1 w (Or.inl hwx)),
          h2.2.2 w (hdisj_mask w (Or.inl hwx)), h1.2.2 w (hdisj_mask w (Or.inl hwx))])
  have hmask4a : regValue mask s4a.basis = regValue (xs.take (n - 1)) s4a.basis := by
    rw [h4a.2.1, hmask3, hxs_s4a, hmaskLen]
    have hlt : regValue (xs.take (n - 1)) s.basis < 2 ^ (n - 1) := by
      have hlenT : (xs.take (n - 1)).length = n - 1 := by simp [n]
      conv_rhs => rw [← hlenT]
      exact regValue_lt _ _
    (clear * - hlt; omega)
  set s4b := run (copyReg (xs.take (n - 1)) mask) m4b s4a
  have h4b := copyReg_uncompute_spec (xs.take (n - 1)) mask hndCopy (by simp [hmaskLen]) s4a m4b hmask4a
  set s5 := run [.CX x0 d0] m5 s4b
  have hs5 : s5 = ⟨s4b.phase, writeBit s4b.basis d0 (s4b.basis d0 ^^ s4b.basis x0)⟩ := rfl
  have hx0_s2 : s2.basis x0 = s.basis x0 := by
    have hx0m : x0 ∈ xs := hx_cons ▸ by simp
    rw [h2.2.2 x0 (hdisj_mask x0 (Or.inl hx0m)), h1.2.2 x0 (hdisj_mask x0 (Or.inl hx0m))]
  have hx0_s4b : s4b.basis x0 = s.basis x0 := by
    have hx0m : x0 ∈ xs := hx_cons ▸ by simp
    rw [h4b.2.2 x0 (hdisj_mask x0 (Or.inl hx0m)), h4a.2.2 x0 (hdisj_mask x0 (Or.inl hx0m)),
        h3.2.2.2 x0 (by simp only [optL_none, List.append_nil]; exact hdisj_dr1 x0 (Or.inl hx0m)), hx0_s2]
  have hd0_s4b : s4b.basis d0 = s.basis x0 := by
    have hd0m : d0 ∈ dst := hd_cons ▸ by simp
    rw [h4b.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))), h4a.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))),
        h3.2.2.2 d0 (by simp only [optL_none, List.append_nil]; exact hdisj_dr1 d0 (Or.inr (Or.inl rfl))),
        h2.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))), h1.2.2 d0 (hdisj_mask d0 (Or.inr (Or.inl hd0m))), hd0]
  have hsrc2 : regValue src s2.basis = regValue (xs.drop 1) s.basis + 2 ^ (n - 1) * (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)) := by
    dsimp only [src]; rw [regValue_append_eq]
    have hxdr2 : regValue (xs.drop 1) s2.basis = regValue (xs.drop 1) s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hwx : w ∈ xs := List.mem_of_mem_drop hw
        rw [h2.2.2 w (hdisj_mask w (Or.inl hwx)), h1.2.2 w (hdisj_mask w (Or.inl hwx))])
    rw [hxdr2, h2.2.1, h1.2.1, hmaskLen, regValue_take_eq]; simp [n]
  have hdiag_eq : signedDiagValue (regValue xs s.basis) n = (s.basis x0).toNat + 2 * regValue src s2.basis := by
    have hn0 : n ≠ 0 := by (clear * - hx; omega)
    simp only [signedDiagValue, hn0, ↓reduceIte, hsrc2]
    have hx_val : regValue xs s.basis = (s.basis x0).toNat + 2 * regValue (xs.drop 1) s.basis := by
      conv_lhs => rw [hx_cons, regValue_cons_eq]
    have hp : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by (clear * - hx; omega)]
      rw [Nat.pow_succ]; ring
    calc regValue xs s.basis + (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)) * 2 ^ n
        = ((s.basis x0).toNat + 2 * regValue (xs.drop 1) s.basis) +
            (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)) * (2 * 2 ^ (n - 1)) := by rw [← hx_val, hp]
      _ = (s.basis x0).toNat + 2 * (regValue (xs.drop 1) s.basis +
            2 ^ (n - 1) * (2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1))) := by ring
  refine ⟨by rw [hs5, h4b.1, h4a.1, h3.1, h2.1, h1.1], ?_, hpermFin, fun q hq => ?_⟩
  · have hdr1_s5 : regValue (dst.drop 1) s5.basis = regValue (dst.drop 1) s3.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hwd : w ∈ dst := List.mem_of_mem_drop hw
        rw [hs5]; dsimp only
        rw [writeBit_of_ne _ _ (hdisj_d0 w (Or.inr (Or.inl hw))),
            h4b.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd))),
            h4a.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd)))])
    have hdr1_s2 : regValue (dst.drop 1) s2.basis = regValue (dst.drop 1) s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hwd : w ∈ dst := List.mem_of_mem_drop hw
        rw [h2.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd))), h1.2.2 w (hdisj_mask w (Or.inr (Or.inl hwd)))])
    have hdst_s : regValue dst s.basis = (s.basis x0).toNat + 2 * regValue (dst.drop 1) s.basis := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]; rw [hd0]
    conv_lhs => rw [hd_cons, regValue_cons_eq]
    rw [hdr1_s5, h3.2.1, hdr1_s2, optVal_some, hx0_s2, hdst_s, hdiag_eq]
    have hd0_s5 : s5.basis d0 = false := by
      rw [hs5]; dsimp only; rw [writeBit_self, hd0_s4b, hx0_s4b, Bool.xor_self]
    rw [hd0_s5, Bool.toNat_false, Nat.zero_add]
    have hlenD1 : (dst.drop 1).length = 2 * n - 1 := by simp [hd, n]
    rw [hlenD1]
    have hp2n : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by (clear * - hx; omega)]
      rw [Nat.pow_succ]; ring
    rw [hp2n, show (s.basis x0).toNat + 2 * regValue (dst.drop 1) s.basis + ((s.basis x0).toNat + 2 * regValue src s2.basis) =
      2 * (regValue (dst.drop 1) s.basis + regValue src s2.basis + (s.basis x0).toNat) by (clear * -; omega)]
    rw [Nat.mul_mod_mul_left]
  · by_cases hqm : q ∈ mask
    · have hq_pool : q ∈ pool := hpermMC.subset (List.mem_append_left _ (List.mem_append_left _ hqm))
      rw [hs5]; dsimp only
      rw [writeBit_of_ne _ _ (hdisj_d0 q (Or.inr (Or.inr hq_pool))), h4b.2.1 q hqm, hpool q hq_pool]
    · have hq_d0 : q ≠ d0 := fun h => hq (h ▸ (hd_cons ▸ by simp))
      have hq_dr1 : q ∉ dst.drop 1 := fun hm => hq (List.mem_of_mem_drop hm)
      rw [hs5]; dsimp only
      rw [writeBit_of_ne _ _ hq_d0, h4b.2.2 q hqm, h4a.2.2 q hqm,
          h3.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr1),
          h2.2.2 q hqm, h1.2.2 q hqm]

/-- **Exact `directSquareMake` (Even, `odd = false`) Hoare / State-Run Spec**. -/
theorem directSquareMake_even_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hd : dst.length = 2 * xs.length) (hp : 3 * xs.length - 3 ≤ pool.length)
    (s : State) (m : List Bool) (hd0 : AllZero dst s.basis) (hpool : AllZero pool s.basis) :
    let res := directSquareMake xs dst false pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dst out.basis = (regValue xs s.basis) ^ 2 ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  dsimp only [directSquareMake]
  simp only [Bool.not_false, ↓reduceIte]
  set r1 := rawMakeSquare xs (dst.drop 1) pool
  set r2 := W4_Toom4_Square.signedDiagSub xs dst r1.2
  obtain ⟨m1, m2, hrun⟩ := run_append2 r1.1 r2.1 m s
  rw [hrun]
  have hnd1 : (xs ++ dst.drop 1 ++ pool).Nodup := nodup_of_count_le hnd (fun w => by
    have h1 := count_drop_le dst 1 w; simp only [List.count_append]; (clear * - h1; omega))
  set s1 := run r1.1 m1 s
  have h1 := rawMakeSquare_spec xs (dst.drop 1) pool hnd1 hx (by simp [hd]) (by (clear * - hp; omega)) s m1
    (AllZero.of_subset (fun w hw => List.mem_of_mem_drop hw) hd0) hpool
  have hnd2 : (xs ++ dst ++ r1.2).Nodup := nodup_of_count_le hnd (fun w => by
    have hp1 := h1.2.2.1.count_eq w; dsimp only [r1] at hp1 ⊢; simp only [List.count_append] at hp1 ⊢; (clear * - hp1; omega))
  have hd_cons : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp only [List.length_nil] at hd; (clear * - hd hx; omega) | cons _ _ => rfl
  have hd0_not_dr1 : dst.headD 0 ∉ dst.drop 1 := by
    have hndD : dst.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
    rw [hd_cons] at hndD; exact (List.nodup_cons.mp hndD).1
  have hd0_s1 : s1.basis (dst.headD 0) = false := by
    rw [h1.2.2.2 (dst.headD 0) hd0_not_dr1, hd0 (dst.headD 0) (hd_cons ▸ by simp)]
  have hp1_s1 : AllZero r1.2 s1.basis := fun w hw => by
    have hw_pool : w ∈ pool := h1.2.2.1.subset hw
    have hwn : w ∉ dst.drop 1 := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [h1.2.2.2 w hwn, hpool w hw_pool]
  have h2 := signedDiagSub_spec xs dst r1.2 hnd2 hx hd (by rw [h1.2.2.1.length_eq]; exact hp) s1 m2 hd0_s1 hp1_s1
  have hxs1 : regValue xs s1.basis = regValue xs s.basis :=
    regValue_congr xs _ _ (fun w hw => h1.2.2.2 w (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)))
  have hdst_s1 : regValue dst s1.basis = signedRawValue xs s.basis := by
    conv_lhs => rw [hd_cons, regValue_cons_eq]
    rw [hd0_s1, Bool.toNat_false, Nat.zero_add, h1.2.1]
    obtain ⟨t, ht⟩ := signedRawValue_even xs s.basis
    rw [ht, Nat.mul_div_cancel_left _ (by (clear * -; omega))]
  have hraw := signedRawValue_correct xs s.basis (List.ne_nil_of_length_pos (by (clear * - hx; omega)))
  have hsq_lt : (regValue xs s.basis) ^ 2 < 2 ^ (2 * xs.length) := by
    have hlt := regValue_lt xs s.basis
    have hp2 : 2 ^ (2 * xs.length) = (2 ^ xs.length) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
    rw [hp2]; nlinarith
  refine ⟨h2.1.trans h1.1, ?_, h2.2.2.1.trans h1.2.2.1, fun q hq => ?_⟩
  · rw [h2.2.1, hxs1, hdst_s1, hraw]
    rw [show (regValue xs s.basis) ^ 2 + signedDiagValue (regValue xs s.basis) xs.length + 2 ^ (2 * xs.length) -
        signedDiagValue (regValue xs s.basis) xs.length = (regValue xs s.basis) ^ 2 + 2 ^ (2 * xs.length) by (clear * - h2; omega)]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsq_lt]
  · rw [h2.2.2.2 q hq, h1.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm))]

/-- **Exact `directSquareClear` (Even, `odd = false`) Hoare / State-Run Spec**. -/
theorem directSquareClear_even_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hd : dst.length = 2 * xs.length) (hp : 3 * xs.length - 3 ≤ pool.length)
    (s : State) (m : List Bool)
    (hdv : regValue dst s.basis = (regValue xs s.basis) ^ 2) (hpool : AllZero pool s.basis) :
    let res := directSquareClear xs dst false pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  dsimp only [directSquareClear]
  simp only [Bool.not_false, ↓reduceIte]
  set r1 := W4_Toom4_Square.signedDiagAdd xs dst pool
  set r2 := rawClearSquare xs (dst.drop 1) r1.2
  obtain ⟨m1, m2, hrun⟩ := run_append2 r1.1 r2.1 m s
  rw [hrun]
  have hx_cons : xs = xs.headD 0 :: xs.drop 1 := by
    cases xs with | nil => simp at hx | cons _ _ => rfl
  have hd_cons : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp only [List.length_nil] at hd; (clear * - hd hx; omega) | cons _ _ => rfl
  have hd0_eq : s.basis (dst.headD 0) = s.basis (xs.headD 0) := by
    have h1 : regValue dst s.basis % 2 = (s.basis (dst.headD 0)).toNat := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]
      rw [Nat.add_mul_mod_self_left]; cases s.basis (dst.headD 0) <;> rfl
    have h2 : regValue xs s.basis % 2 = (s.basis (xs.headD 0)).toNat := by
      conv_lhs => rw [hx_cons, regValue_cons_eq]
      rw [Nat.add_mul_mod_self_left]; cases s.basis (xs.headD 0) <;> rfl
    have hsq : ((regValue xs s.basis) ^ 2) % 2 = regValue xs s.basis % 2 := by
      have hm : regValue xs s.basis % 2 = 0 ∨ regValue xs s.basis % 2 = 1 := by (clear * -; omega)
      rw [Nat.pow_two, Nat.mul_mod]; rcases hm with hm | hm <;> simp [hm]
    rw [← hdv, h1] at hsq
    rw [h2] at hsq
    cases hA : s.basis (dst.headD 0) <;> cases hB : s.basis (xs.headD 0)
    · rfl
    · rw [hA, hB] at hsq; simp at hsq
    · rw [hA, hB] at hsq; simp at hsq
    · rfl
  set s1 := run r1.1 m1 s
  have h1 := signedDiagAdd_spec xs dst pool hnd hx hd hp s m1 hd0_eq hpool
  have hraw := signedRawValue_correct xs s.basis (List.ne_nil_of_length_pos (by (clear * - hx; omega)))
  have hraw_lt := signedRawValue_bound xs s.basis (by (clear * - hx; omega))
  have hdst_s1 : regValue dst s1.basis = signedRawValue xs s.basis := by
    rw [h1.2.1, hdv, ← hraw, Nat.mod_eq_of_lt hraw_lt]
  have hxs_s1 : ∀ w ∈ xs, s1.basis w = s.basis w := fun w hw => h1.2.2.2 w (fun hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega))
  have hraw_s1 : signedRawValue xs s1.basis = signedRawValue xs s.basis :=
    signedRawValue_congr xs _ _ hxs_s1
  have hd0_s1 : s1.basis (dst.headD 0) = false := by
    have h1' : regValue dst s1.basis % 2 = (s1.basis (dst.headD 0)).toNat := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]
      rw [Nat.add_mul_mod_self_left]; cases s1.basis (dst.headD 0) <;> rfl
    obtain ⟨t, ht⟩ := signedRawValue_even xs s.basis
    rw [hdst_s1, ht, Nat.mul_mod_right] at h1'
    cases hA : s1.basis (dst.headD 0)
    · rfl
    · rw [hA] at h1'; simp at h1'
  have hdr1_s1 : regValue (dst.drop 1) s1.basis = signedRawValue xs s1.basis / 2 := by
    rw [hraw_s1, regValue_drop_eq, hdst_s1]; rfl
  have hnd2 : (xs ++ dst.drop 1 ++ r1.2).Nodup := nodup_of_count_le hnd (fun w => by
    have h1' := count_drop_le dst 1 w; have hp1 := h1.2.2.1.count_eq w
    dsimp only [r1] at hp1 ⊢; simp only [List.count_append] at hp1 ⊢; (clear * - h1' hp1; omega))
  have hp1_s1 : AllZero r1.2 s1.basis := fun w hw => by
    have hw_pool : w ∈ pool := h1.2.2.1.subset hw
    have hwn : w ∉ dst := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [h1.2.2.2 w hwn, hpool w hw_pool]
  have h2 := rawClearSquare_spec xs (dst.drop 1) r1.2 hnd2 hx (by simp [hd])
    (by rw [h1.2.2.1.length_eq]; (clear * - hp; omega)) s1 m2 hdr1_s1 hp1_s1
  have hd0_not_dr1 : dst.headD 0 ∉ dst.drop 1 := by
    have hndD : dst.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; (clear * -; omega))
    rw [hd_cons] at hndD; exact (List.nodup_cons.mp hndD).1
  refine ⟨h2.1.trans h1.1, ?_, h2.2.2.1.trans h1.2.2.1, fun q hq => ?_⟩
  · rw [hd_cons]
    exact AllZero.cons ((h2.2.2.2 (dst.headD 0) hd0_not_dr1).trans hd0_s1) h2.2.1
  · rw [h2.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm)), h1.2.2.2 q hq]

/-- **Exact `directSquareMake` (Odd Full, `odd = true`, `dst.length = 2*m + 2`) Hoare / State-Run Spec**. -/
theorem directSquareMake_oddFull_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hd : dst.length = 2 * xs.length + 2) (hp : xs.length - 1 ≤ pool.length)
    (s : State) (m : List Bool) (hd0 : AllZero dst s.basis) (hpool : AllZero pool s.basis) :
    let res := directSquareMake xs dst true pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dst out.basis = (2 * regValue xs s.basis + 1) ^ 2 ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  set n := xs.length
  have hd' : dst.length = 2 * xs.length + 2 := hd
  dsimp only [directSquareMake]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd']
  set r1 := rawMakeSquare xs (dst.drop 3) pool
  set cs := (alloc (n - 1) r1.2).1
  set pool2 := (alloc (n - 1) r1.2).2
  set rLo := xs.take (n - 1)
  set p2 : Program := notReg rLo ++ subGidney rLo (dst.drop (2 + n)) cs none none ++ notReg rLo ++ [.X (dst.headD 0)]
  obtain ⟨m1, m2, hrun⟩ := run_append2 r1.1 p2 m s
  rw [hrun]
  have hnd1 : (xs ++ dst.drop 3 ++ pool).Nodup := nodup_of_count_le hnd (fun w => by
    have h1 := count_drop_le dst 3 w; simp only [List.count_append]; (clear * - h1; omega))
  set s1 := run r1.1 m1 s
  have h1 := rawMakeSquare_spec xs (dst.drop 3) pool hnd1 hx (by simp [hd]; (clear * -; omega)) (by (clear * - hp; omega)) s m1
    (AllZero.of_subset (fun w hw => List.mem_of_mem_drop hw) hd0) hpool
  obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (n - 1) r1.2 (by rw [h1.2.2.1.length_eq]; exact hp)
  have hrel := release_perm cs pool2
  have hpermFin : List.Perm (release cs pool2) pool := (hrel.2.trans hpermCs).trans h1.2.2.1
  obtain ⟨m2a, m2b, m2c, m2d, hrun2⟩ := run_append4 (notReg rLo)
    (subGidney rLo (dst.drop (2 + n)) cs none none) (notReg rLo) [.X (dst.headD 0)] m2 s1
  rw [hrun2]
  have hndrLo : rLo.Nodup := nodup_of_count_le hnd (fun w => by
    have h1' := count_take_le xs (n - 1) w; simp only [rLo, List.count_append]; (clear * - h1'; omega))
  have hndSub : (rLo ++ dst.drop (2 + n) ++ cs ++ optL none ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1' := count_take_le xs (n - 1) w; have h2' := count_drop_le dst (2 + n) w
      have h3' := (hpermCs.trans h1.2.2.1).count_eq w
      dsimp only [cs, pool2, r1] at h3' ⊢
      simp only [rLo, optL_none, List.count_append, List.count_nil] at h3' ⊢; (clear * - h1' h2' h3'; omega))
  set s2a := run (notReg rLo) m2a s1
  have h2a := notReg_spec rLo hndrLo s1 m2a
  have hcs_s2a : AllZero cs s2a.basis := fun w hw => by
    have hw_pool : w ∈ pool := h1.2.2.1.subset (hpermCs.subset (List.mem_append_left _ hw))
    have hwn_xs : w ∉ rLo := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    have hwn_dst : w ∉ dst.drop 3 := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [h2a.2.2 w hwn_xs, h1.2.2.2 w hwn_dst, hpool w hw_pool]
  set s2b := run (subGidney rLo (dst.drop (2 + n)) cs none none) m2b s2a
  have h2b := subGidney_spec rLo (dst.drop (2 + n)) cs none none hndSub (by simp [hd]; (clear * - hx; omega))
    (by simp [rLo, hd, n]; (clear * -; omega)) (by dsimp only [cs, n] at hcsLen ⊢; simp [hd, hcsLen]; (clear * -; omega)) s2a m2b hcs_s2a
  set s2c := run (notReg rLo) m2c s2b
  have h2c := notReg_spec rLo hndrLo s2b m2c
  set s2d := run [.X (dst.headD 0)] m2d s2c
  have hs2d : s2d = ⟨s2c.phase, writeBit s2c.basis (dst.headD 0) (!s2c.basis (dst.headD 0))⟩ := rfl
  -- Compute values
  have hxs_s1 : regValue rLo s1.basis = regValue xs s.basis % 2 ^ (n - 1) := by
    rw [regValue_congr rLo _ s.basis (fun w hw => h1.2.2.2 w (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr (List.mem_of_mem_take hw); have h2' := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega))), regValue_take_eq]
  have hdst_s1 : regValue dst s1.basis = 4 * signedRawValue xs s.basis := by
    have hsp : dst = dst.take 3 ++ dst.drop 3 := (List.take_append_drop 3 dst).symm
    have htk3_0 : AllZero (dst.take 3) s1.basis := fun w hw => by
      have hwn : w ∉ dst.drop 3 := fun hm => by
        have hcnt := List.nodup_iff_count.mp hnd w
        have ht := count_take_add_drop dst 3 w
        have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
        simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt ht; omega)
      rw [h1.2.2.2 w hwn, hd0 w (List.mem_of_mem_take hw)]
    conv_lhs => rw [hsp, regValue_append_eq]
    rw [(allZero_iff_regValue_zero _ _).mp htk3_0, Nat.zero_add,
        show (dst.take 3).length = 3 by simp [hd]; (clear * - hx; omega), h1.2.1]
    obtain ⟨t, ht⟩ := signedRawValue_even xs s.basis
    rw [ht, Nat.mul_div_cancel_left _ (by (clear * -; omega))]; ring
  have hraw := signedRawValue_correct xs s.basis (List.ne_nil_of_length_pos (by (clear * - hx; omega)))
  have hdiag := oddLeaf_signedDiag_identity (regValue xs s.basis) n (by (clear * - hx; omega))
  have hcomp_val : regValue rLo s2a.basis = 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1) := by
    rw [h2a.2.1, hxs_s1]; simp [rLo, n]
  have hdst_s2a : regValue dst s2a.basis = 4 * signedRawValue xs s.basis :=
    (regValue_congr dst _ s1.basis (fun w hw => h2a.2.2 w (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)))).trans hdst_s1
  have hdst_s2c : regValue dst s2c.basis = 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis) := by
    have hsp : dst = dst.take (2 + n) ++ dst.drop (2 + n) := (List.take_append_drop (2 + n) dst).symm
    have htkLen : (dst.take (2 + n)).length = 2 + n := by simp [hd]; (clear * -; omega)
    have hdrLen : (dst.drop (2 + n)).length = n := by simp [hd]; (clear * -; omega)
    have hnot_rLo : ∀ w ∈ dst, w ∉ rLo := fun w hw hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    have htk_eq : regValue (dst.take (2 + n)) s2c.basis = regValue (dst.take (2 + n)) s2a.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [h2c.2.2 w (hnot_rLo w (List.mem_of_mem_take hw)),
            h2b.2.2.2 w (by
              simp only [optL_none, List.append_nil]
              intro hm; have hcnt := List.nodup_iff_count.mp hnd w
              have ht := count_take_add_drop dst (2 + n) w
              have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
              simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt ht; omega))])
    have hdr_eq : regValue (dst.drop (2 + n)) s2c.basis = regValue (dst.drop (2 + n)) s2b.basis :=
      regValue_congr _ _ _ (fun w hw => h2c.2.2 w (hnot_rLo w (List.mem_of_mem_drop hw)))
    set C := 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)
    set Q := 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis)
    have h4raw : 4 * signedRawValue xs s.basis = Q + 2 ^ (2 + n) * C := by
      rw [hraw, hdiag]; dsimp only [Q, C]
      have hp : 4 * 2 ^ n = 2 ^ (2 + n) := by rw [Nat.pow_add]
      calc 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis + C * 2 ^ n)
          = Q + C * (4 * 2 ^ n) := by dsimp only [Q]; ring
        _ = Q + 2 ^ (2 + n) * C := by rw [hp]; ring
    have hQ_lt : Q < 2 ^ (2 + n) * 2 ^ n := by
      have hlt := regValue_lt xs s.basis
      have hp : 2 ^ (2 + n) * 2 ^ n = 4 * (2 ^ n) ^ 2 := by rw [Nat.pow_add]; ring
      rw [hp]; dsimp only [Q]; nlinarith
    have hQdiv_lt : Q / 2 ^ (2 + n) < 2 ^ n :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (2 + n))).mpr (by linarith)
    have hC_lt : C < 2 ^ n := by
      have hz32 : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by (clear * -; omega)) (by (clear * - hx; omega))
      (clear * - hz32; omega)
    have hdr_s2a : regValue (dst.drop (2 + n)) s2a.basis = Q / 2 ^ (2 + n) + C := by
      rw [regValue_drop_eq, hdst_s2a, h4raw, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (2 + n))]
    have htk_s2a : regValue (dst.take (2 + n)) s2a.basis = Q % 2 ^ (2 + n) := by
      rw [regValue_take_eq, hdst_s2a, h4raw, Nat.add_mul_mod_self_left]
    conv_lhs => rw [hsp, regValue_append_eq]
    rw [htkLen, htk_eq, htk_s2a, hdr_eq, h2b.2.1, hdrLen, hdr_s2a, hcomp_val, optVal_none, Nat.add_zero]
    have hsub : (Q / 2 ^ (2 + n) + C + 2 ^ n - C) % 2 ^ n = Q / 2 ^ (2 + n) := by
      rw [show Q / 2 ^ (2 + n) + C + 2 ^ n - C = Q / 2 ^ (2 + n) + 2 ^ n by (clear * - hC_lt hdr_s2a; omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hQdiv_lt]
    rw [hsub]; exact Nat.mod_add_div Q (2 ^ (2 + n))
  have hd_cons : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp only [List.length_nil] at hd; (clear * - hd; omega) | cons _ _ => rfl
  have hd0_s2c : s2c.basis (dst.headD 0) = false := by
    have h1' : regValue dst s2c.basis % 2 = (s2c.basis (dst.headD 0)).toNat := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]
      rw [Nat.add_mul_mod_self_left]; cases s2c.basis (dst.headD 0) <;> rfl
    rw [hdst_s2c] at h1'
    have h0 : (4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis)) % 2 = 0 := by (clear * -; omega)
    rw [h0] at h1'
    cases hA : s2c.basis (dst.headD 0)
    · rfl
    · rw [hA] at h1'; simp at h1'
  refine ⟨by rw [hs2d, h2c.1, h2b.1, h2a.1, h1.1], ?_, hpermFin, fun q hq => ?_⟩
  · have hdr1_s2d : regValue (dst.drop 1) s2d.basis = regValue (dst.drop 1) s2c.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hne : w ≠ dst.headD 0 := fun h => by
          have hndD : dst.Nodup := nodup_of_count_le hnd (fun u => by simp only [List.count_append]; (clear * -; omega))
          rw [hd_cons] at hndD; exact (List.nodup_cons.mp hndD).1 (h ▸ hw)
        rw [hs2d]; exact writeBit_of_ne _ _ hne)
    conv_lhs => rw [hd_cons, regValue_cons_eq]
    rw [hs2d]; dsimp only; rw [writeBit_self, hd0_s2c, Bool.not_false, Bool.toNat_true]
    have hbase : 2 * regValue (dst.drop 1) s2c.basis = regValue dst s2c.basis := by
      conv_rhs => rw [hd_cons, regValue_cons_eq]; rw [hd0_s2c, Bool.toNat_false, Nat.zero_add]
    have : regValue (dst.drop 1) (writeBit s2c.basis (dst.headD 0) true) = regValue (dst.drop 1) s2c.basis := by
      rw [hs2d, hd0_s2c] at hdr1_s2d; exact hdr1_s2d
    rw [this, hbase, hdst_s2c, oddLeaf_arith]; ring
  · have hq_d0 : q ≠ dst.headD 0 := fun h => hq (h ▸ (hd_cons ▸ by simp))
    have hq_dr : q ∉ dst.drop (2 + n) := fun hm => hq (List.mem_of_mem_drop hm)
    have hq_dr3 : q ∉ dst.drop 3 := fun hm => hq (List.mem_of_mem_drop hm)
    rw [hs2d]; dsimp only; rw [writeBit_of_ne _ _ hq_d0]
    by_cases hqr : q ∈ rLo
    · dsimp only [s2c]; rw [notReg_run rLo hndrLo s2b m2c]; dsimp only; simp only [hqr, ↓reduceIte]
      rw [h2b.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr)]
      dsimp only [s2a]; rw [notReg_run rLo hndrLo s1 m2a]; dsimp only
      simp only [hqr, ↓reduceIte, Bool.not_not]
      exact h1.2.2.2 q hq_dr3
    · rw [h2c.2.2 q hqr, h2b.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr),
          h2a.2.2 q hqr, h1.2.2.2 q hq_dr3]

/-- **Exact `directSquareClear` (Odd Full, `odd = true`, `dst.length = 2*m + 2`) Hoare / State-Run Spec**. -/
theorem directSquareClear_oddFull_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hd : dst.length = 2 * xs.length + 2) (hp : xs.length - 1 ≤ pool.length)
    (s : State) (m : List Bool)
    (hdv : regValue dst s.basis = (2 * regValue xs s.basis + 1) ^ 2) (hpool : AllZero pool s.basis) :
    let res := directSquareClear xs dst true pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  set n := xs.length
  have hd' : dst.length = 2 * xs.length + 2 := hd
  dsimp only [directSquareClear]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd']
  obtain ⟨hcsLen, hp1Len, hpermCs⟩ := alloc_perm (n - 1) pool hp
  set cs := (alloc (n - 1) pool).1
  set pool1 := (alloc (n - 1) pool).2
  set rLo := xs.take (n - 1)
  have hrel := release_perm cs pool1
  have hp2Perm : List.Perm (release cs pool1) pool := hrel.2.trans hpermCs
  set p1 : Program := [.X (dst.headD 0)] ++ notReg rLo ++ addGidney rLo (dst.drop (2 + n)) cs none none ++ notReg rLo
  set r2 := rawClearSquare xs (dst.drop 3) (release cs pool1)
  obtain ⟨m1, m2, hrun⟩ := run_append2 p1 r2.1 m s
  rw [hrun]
  obtain ⟨m1a, m1b, m1c, m1d, hrun1⟩ := run_append4 [.X (dst.headD 0)] (notReg rLo)
    (addGidney rLo (dst.drop (2 + n)) cs none none) (notReg rLo) m1 s
  rw [hrun1]
  have hd_cons : dst = dst.headD 0 :: dst.drop 1 := by
    cases dst with | nil => simp only [List.length_nil] at hd; (clear * - hd; omega) | cons _ _ => rfl
  have hd0_mem : dst.headD 0 ∈ dst := by rw [hd_cons]; simp
  have hndrLo : rLo.Nodup := nodup_of_count_le hnd (fun w => by
    have h1' := count_take_le xs (n - 1) w; simp only [rLo, List.count_append]; (clear * - h1'; omega))
  have hndAdd : (rLo ++ dst.drop (2 + n) ++ cs ++ optL none ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1' := count_take_le xs (n - 1) w; have h2' := count_drop_le dst (2 + n) w
      have h3' := hpermCs.count_eq w
      simp only [rLo, optL_none, List.count_append, List.count_nil] at h3' ⊢; (clear * - h1' h2' h3'; omega))
  have hd0_true : s.basis (dst.headD 0) = true := by
    have h1' : regValue dst s.basis % 2 = (s.basis (dst.headD 0)).toNat := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]
      rw [Nat.add_mul_mod_self_left]; cases s.basis (dst.headD 0) <;> rfl
    rw [hdv, oddLeaf_arith] at h1'
    have hodd : (4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis) + 1) % 2 = 1 := by (clear * -; omega)
    rw [hodd] at h1'
    cases hA : s.basis (dst.headD 0)
    · rw [hA] at h1'; simp at h1'
    · rfl
  set s1a := run [.X (dst.headD 0)] m1a s
  have hs1a : s1a = ⟨s.phase, writeBit s.basis (dst.headD 0) false⟩ := by
    dsimp only [s1a, run]; rw [hd0_true]; rfl
  set s1b := run (notReg rLo) m1b s1a
  have h1b := notReg_spec rLo hndrLo s1a m1b
  have hcs_s1b : AllZero cs s1b.basis := fun w hw => by
    have hw_pool : w ∈ pool := hpermCs.subset (List.mem_append_left _ hw)
    have hwn_xs : w ∉ rLo := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    have hne : w ≠ dst.headD 0 := fun h => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (h ▸ hd0_mem)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [h1b.2.2 w hwn_xs, hs1a]; dsimp only; rw [writeBit_of_ne _ _ hne, hpool w hw_pool]
  set s1c := run (addGidney rLo (dst.drop (2 + n)) cs none none) m1c s1b
  have h1c := addGidney_spec rLo (dst.drop (2 + n)) cs none none hndAdd (by simp [hd]; (clear * - hx; omega))
    (by simp [rLo, hd]; (clear * -; omega)) (by simp [hd, hcsLen]; (clear * -; omega)) s1b m1c hcs_s1b
  set s1d := run (notReg rLo) m1d s1c
  have h1d := notReg_spec rLo hndrLo s1c m1d
  have hdst_s1a : regValue dst s1a.basis = 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis) := by
    have hdr1 : regValue (dst.drop 1) s1a.basis = regValue (dst.drop 1) s.basis :=
      regValue_congr _ _ _ (fun w hw => by
        have hne : w ≠ dst.headD 0 := fun h => by
          have hndD : dst.Nodup := nodup_of_count_le hnd (fun u => by simp only [List.count_append]; (clear * -; omega))
          rw [hd_cons] at hndD; exact (List.nodup_cons.mp hndD).1 (h ▸ hw)
        rw [hs1a]; exact writeBit_of_ne _ _ hne)
    have horig : regValue dst s.basis = 1 + 2 * regValue (dst.drop 1) s.basis := by
      conv_lhs => rw [hd_cons, regValue_cons_eq]; rw [hd0_true, Bool.toNat_true]
    conv_lhs => rw [hd_cons, regValue_cons_eq]
    rw [hdr1, hs1a]; dsimp only; rw [writeBit_self, Bool.toNat_false, Nat.zero_add]
    rw [oddLeaf_arith] at hdv; (clear * - hdv horig; omega)
  have hnot_rLo : ∀ w ∈ dst, w ∉ rLo := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
  have hdst_s1b : regValue dst s1b.basis = 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis) :=
    (regValue_congr dst _ s1a.basis (fun w hw => h1b.2.2 w (hnot_rLo w hw))).trans hdst_s1a
  have hcomp_val : regValue rLo s1b.basis = 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1) := by
    have hrLo_s1a : regValue rLo s1a.basis = regValue xs s.basis % 2 ^ (n - 1) := by
      rw [regValue_congr rLo _ s.basis (fun w hw => by
        have hne : w ≠ dst.headD 0 := fun h => hnot_rLo w (h ▸ (hd_cons ▸ by simp)) hw
        rw [hs1a]; exact writeBit_of_ne _ _ hne), regValue_take_eq]
    rw [h1b.2.1, hrLo_s1a]; simp [rLo, n]
  have hraw := signedRawValue_correct xs s.basis (List.ne_nil_of_length_pos (by (clear * - hx; omega)))
  have hdiag := oddLeaf_signedDiag_identity (regValue xs s.basis) n (by (clear * - hx; omega))
  have hdst_s1d : regValue dst s1d.basis = 4 * signedRawValue xs s.basis := by
    have hsp : dst = dst.take (2 + n) ++ dst.drop (2 + n) := (List.take_append_drop (2 + n) dst).symm
    have htkLen : (dst.take (2 + n)).length = 2 + n := by simp [hd]; (clear * -; omega)
    have hdrLen : (dst.drop (2 + n)).length = n := by simp [hd]; (clear * -; omega)
    have htk_eq : regValue (dst.take (2 + n)) s1d.basis = regValue (dst.take (2 + n)) s1b.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [h1d.2.2 w (hnot_rLo w (List.mem_of_mem_take hw)), h1c.2.2.2 w (by
          simp only [optL_none, List.append_nil]; intro hm
          have hcnt := List.nodup_iff_count.mp hnd w; have ht := count_take_add_drop dst (2 + n) w
          have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt ht; omega))])
    have hdr_eq : regValue (dst.drop (2 + n)) s1d.basis = regValue (dst.drop (2 + n)) s1c.basis :=
      regValue_congr _ _ _ (fun w hw => h1d.2.2 w (hnot_rLo w (List.mem_of_mem_drop hw)))
    set C := 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)
    set Q := 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis)
    have h4raw : 4 * signedRawValue xs s.basis = Q + 2 ^ (2 + n) * C := by
      rw [hraw, hdiag]; dsimp only [Q, C]
      have hp' : 4 * 2 ^ n = 2 ^ (2 + n) := by rw [Nat.pow_add]
      calc 4 * ((regValue xs s.basis) ^ 2 + regValue xs s.basis + C * 2 ^ n)
          = Q + C * (4 * 2 ^ n) := by dsimp only [Q]; ring
        _ = Q + 2 ^ (2 + n) * C := by rw [hp']; ring
    have hraw_lt : signedRawValue xs s.basis < 2 ^ (2 * n) := signedRawValue_bound xs s.basis (by (clear * - hx; omega))
    have h4raw_lt : 4 * signedRawValue xs s.basis < 2 ^ (2 + n) * 2 ^ n := by
      have hp' : 2 ^ (2 + n) * 2 ^ n = 4 * 2 ^ (2 * n) := by
        rw [← Nat.pow_add, show 2 + n + n = 2 + 2 * n by (clear * -; omega), Nat.pow_add]
      rw [hp']; (clear * - hraw_lt; omega)
    have hsum_lt : Q / 2 ^ (2 + n) + C < 2 ^ n := by
      have h1' : 2 ^ (2 + n) * (Q / 2 ^ (2 + n) + C) ≤ Q + 2 ^ (2 + n) * C := by
        rw [Nat.mul_add]; have hz33 := Nat.mod_add_div Q (2 ^ (2 + n)); (clear * - hz33; omega)
      have h2' : 2 ^ (2 + n) * (Q / 2 ^ (2 + n) + C) < 2 ^ (2 + n) * 2 ^ n := by linarith
      exact Nat.lt_of_mul_lt_mul_left h2'
    conv_lhs => rw [hsp, regValue_append_eq]
    rw [htkLen, htk_eq, hdr_eq, h1c.2.1, hdrLen, regValue_take_eq, regValue_drop_eq, hdst_s1b,
        hcomp_val, optVal_none, Nat.add_zero, Nat.mod_eq_of_lt hsum_lt, h4raw]
    have := Nat.mod_add_div Q (2 ^ (2 + n)); linarith
  have hframe1 : ∀ q, q ∉ dst → s1d.basis q = s.basis q := fun q hq => by
    have hq_d0 : q ≠ dst.headD 0 := fun h => hq (h ▸ hd0_mem)
    have hq_dr : q ∉ dst.drop (2 + n) := fun hm => hq (List.mem_of_mem_drop hm)
    by_cases hqr : q ∈ rLo
    · dsimp only [s1d]; rw [notReg_run rLo hndrLo s1c m1d]; dsimp only; simp only [hqr, ↓reduceIte]
      rw [h1c.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr)]
      dsimp only [s1b]; rw [notReg_run rLo hndrLo s1a m1b]; dsimp only
      simp only [hqr, ↓reduceIte, Bool.not_not, hs1a]; exact writeBit_of_ne _ _ hq_d0
    · rw [h1d.2.2 q hqr, h1c.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr),
          h1b.2.2 q hqr, hs1a]; exact writeBit_of_ne _ _ hq_d0
  have hxs_s1d : ∀ w ∈ xs, s1d.basis w = s.basis w := fun w hw => hframe1 w (fun hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega))
  have hraw_s1d : signedRawValue xs s1d.basis = signedRawValue xs s.basis :=
    signedRawValue_congr xs _ _ hxs_s1d
  have htk3_s1d : AllZero (dst.take 3) s1d.basis := by
    rw [allZero_iff_regValue_zero, regValue_take_eq, hdst_s1d]
    obtain ⟨t, ht⟩ := signedRawValue_even xs s.basis
    rw [ht]; show (4 * (2 * t)) % 8 = 0; (clear * -; omega)
  have hdr3_s1d : regValue (dst.drop 3) s1d.basis = signedRawValue xs s1d.basis / 2 := by
    rw [hraw_s1d, regValue_drop_eq, hdst_s1d]
    obtain ⟨t, ht⟩ := signedRawValue_even xs s.basis
    rw [ht]; show (4 * (2 * t)) / 8 = (2 * t) / 2; (clear * -; omega)
  have hnd2 : (xs ++ dst.drop 3 ++ release cs pool1).Nodup := nodup_of_count_le hnd (fun w => by
    have h1' := count_drop_le dst 3 w; have hp2 := hp2Perm.count_eq w
    simp only [List.count_append] at hp2 ⊢; (clear * - h1' hp2; omega))
  have hp2_s1d : AllZero (release cs pool1) s1d.basis := fun w hw => by
    have hw_pool : w ∈ pool := hp2Perm.subset hw
    have hwn : w ∉ dst := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [hframe1 w hwn, hpool w hw_pool]
  have h2 := rawClearSquare_spec xs (dst.drop 3) (release cs pool1) hnd2 hx (by simp [hd]; (clear * -; omega))
    (by rw [hp2Perm.length_eq]; (clear * - hp; omega)) s1d m2 hdr3_s1d hp2_s1d
  refine ⟨h2.1.trans (h1d.1.trans (h1c.1.trans (h1b.1.trans (by rw [hs1a])))), ?_, h2.2.2.1.trans hp2Perm, fun q hq => ?_⟩
  · have hsp : dst = dst.take 3 ++ dst.drop 3 := (List.take_append_drop 3 dst).symm
    rw [hsp]
    apply AllZero.append _ h2.2.1
    exact htk3_s1d.congr (fun w hw => h2.2.2.2 w (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w; have ht := count_take_add_drop dst 3 w
      have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt ht; omega)))
  · rw [h2.2.2.2 q (fun hm => hq (List.mem_of_mem_drop hm)), hframe1 q hq]

/-- **Exact `directSquareMake` (Odd Stripped, `odd = true`, `dst.length = 2*m - 1`) Hoare / State-Run Spec**. -/
theorem directSquareMake_oddStripped_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hd : dst.length = 2 * xs.length - 1) (hp : xs.length - 1 ≤ pool.length)
    (s : State) (m : List Bool) (hd0 : AllZero dst s.basis) (hpool : AllZero pool s.basis) :
    let res := directSquareMake xs dst true pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dst out.basis = ((regValue xs s.basis) ^ 2 + regValue xs s.basis) / 2 ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  set n := xs.length
  have hne_full : dst.length ≠ 2 * xs.length + 2 := by (clear * - hd; omega)
  dsimp only [directSquareMake]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_full]
  set r1 := rawMakeSquare xs dst pool
  set cs := (alloc (n - 1) r1.2).1
  set pool2 := (alloc (n - 1) r1.2).2
  set rLo := xs.take (n - 1)
  set p2 : Program := notReg rLo ++ subGidney rLo (dst.drop (n - 1)) cs none none ++ notReg rLo
  obtain ⟨m1, m2, hrun⟩ := run_append2 r1.1 p2 m s
  rw [hrun]
  set s1 := run r1.1 m1 s
  have h1 := rawMakeSquare_spec xs dst pool hnd hx (by (clear * - hd; omega)) (by (clear * - hp; omega)) s m1 hd0 hpool
  obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (n - 1) r1.2 (by rw [h1.2.2.1.length_eq]; exact hp)
  have hrel := release_perm cs pool2
  have hpermFin : List.Perm (release cs pool2) pool := (hrel.2.trans hpermCs).trans h1.2.2.1
  obtain ⟨m2a, m2b, m2c, hrun2⟩ := run_append3 (notReg rLo)
    (subGidney rLo (dst.drop (n - 1)) cs none none) (notReg rLo) m2 s1
  rw [hrun2]
  have hndrLo : rLo.Nodup := nodup_of_count_le hnd (fun w => by
    have h1' := count_take_le xs (n - 1) w; simp only [rLo, List.count_append]; (clear * - h1'; omega))
  have hndSub : (rLo ++ dst.drop (n - 1) ++ cs ++ optL none ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1' := count_take_le xs (n - 1) w; have h2' := count_drop_le dst (n - 1) w
      have h3' := (hpermCs.trans h1.2.2.1).count_eq w
      dsimp only [cs, pool2, r1] at h3' ⊢
      simp only [rLo, optL_none, List.count_append, List.count_nil] at h3' ⊢; (clear * - h1' h2' h3'; omega))
  set s2a := run (notReg rLo) m2a s1
  have h2a := notReg_spec rLo hndrLo s1 m2a
  have hcs_s2a : AllZero cs s2a.basis := fun w hw => by
    have hw_pool : w ∈ pool := h1.2.2.1.subset (hpermCs.subset (List.mem_append_left _ hw))
    have hwn_xs : w ∉ rLo := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    have hwn_dst : w ∉ dst := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [h2a.2.2 w hwn_xs, h1.2.2.2 w hwn_dst, hpool w hw_pool]
  set s2b := run (subGidney rLo (dst.drop (n - 1)) cs none none) m2b s2a
  have h2b := subGidney_spec rLo (dst.drop (n - 1)) cs none none hndSub (by simp [hd]; (clear * - hx; omega))
    (by simp [rLo, hd, n]; (clear * -; omega)) (by dsimp only [cs, n] at hcsLen ⊢; simp [hd, hcsLen]; (clear * -; omega)) s2a m2b hcs_s2a
  set s2c := run (notReg rLo) m2c s2b
  have h2c := notReg_spec rLo hndrLo s2b m2c
  have hnot_rLo : ∀ w ∈ dst, w ∉ rLo := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
  have hxs_s1 : regValue rLo s1.basis = regValue xs s.basis % 2 ^ (n - 1) := by
    rw [regValue_congr rLo _ s.basis (fun w hw => h1.2.2.2 w (fun hm => hnot_rLo w hm hw)), regValue_take_eq]
  have hcomp_val : regValue rLo s2a.basis = 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1) := by
    rw [h2a.2.1, hxs_s1]; simp [rLo, n]
  have hdst_s2a : regValue dst s2a.basis = signedRawValue xs s.basis / 2 :=
    (regValue_congr dst _ s1.basis (fun w hw => h2a.2.2 w (hnot_rLo w hw))).trans h1.2.1
  have hraw := signedRawValue_correct xs s.basis (List.ne_nil_of_length_pos (by (clear * - hx; omega)))
  have hdiag := oddLeaf_signedDiag_identity (regValue xs s.basis) n (by (clear * - hx; omega))
  have heven_sq := oddLeaf_even_sq_add (regValue xs s.basis)
  refine ⟨h2c.1.trans (h2b.1.trans (h2a.1.trans h1.1)), ?_, hpermFin, fun q hq => ?_⟩
  · have hsp : dst = dst.take (n - 1) ++ dst.drop (n - 1) := (List.take_append_drop (n - 1) dst).symm
    have htkLen : (dst.take (n - 1)).length = n - 1 := by simp [hd]; (clear * -; omega)
    have hdrLen : (dst.drop (n - 1)).length = n := by simp [hd]; (clear * -; omega)
    have htk_eq : regValue (dst.take (n - 1)) s2c.basis = regValue (dst.take (n - 1)) s2a.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [h2c.2.2 w (hnot_rLo w (List.mem_of_mem_take hw)), h2b.2.2.2 w (by
          simp only [optL_none, List.append_nil]; intro hm
          have hcnt := List.nodup_iff_count.mp hnd w; have ht := count_take_add_drop dst (n - 1) w
          have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt ht; omega))])
    have hdr_eq : regValue (dst.drop (n - 1)) s2c.basis = regValue (dst.drop (n - 1)) s2b.basis :=
      regValue_congr _ _ _ (fun w hw => h2c.2.2 w (hnot_rLo w (List.mem_of_mem_drop hw)))
    set C := 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)
    set Q := ((regValue xs s.basis) ^ 2 + regValue xs s.basis) / 2
    have hraw2 : signedRawValue xs s.basis / 2 = Q + 2 ^ (n - 1) * C := by
      obtain ⟨q, hq_eq⟩ := heven_sq
      have hQ_eq : Q = q := by dsimp only [Q]; rw [hq_eq, Nat.mul_div_cancel_left _ (by (clear * -; omega))]
      have hp' : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by (clear * - hx; omega)]
        rw [Nat.pow_succ]; ring
      rw [hraw, hdiag, hq_eq, hp', hQ_eq]
      have h1' : 2 * q + C * (2 * 2 ^ (n - 1)) = 2 * (q + 2 ^ (n - 1) * C) := by ring
      rw [h1', Nat.mul_div_cancel_left _ (by (clear * -; omega))]
    have hQ_lt : Q < 2 ^ (n - 1) * 2 ^ n := by
      have hlt : regValue xs s.basis < 2 ^ n := regValue_lt xs s.basis
      have hp' : 2 * (2 ^ (n - 1) * 2 ^ n) = (2 ^ n) ^ 2 := by
        have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by
          conv_rhs => rw [show n = (n - 1) + 1 by (clear * - hx; omega)]
          rw [Nat.pow_succ]; ring
        calc 2 * (2 ^ (n - 1) * 2 ^ n) = (2 * 2 ^ (n - 1)) * 2 ^ n := by ring
          _ = 2 ^ n * 2 ^ n := by rw [h2n]
          _ = (2 ^ n) ^ 2 := by rw [Nat.pow_two]
      obtain ⟨q, hq_eq⟩ := heven_sq
      have hQ_eq : Q = q := by dsimp only [Q]; rw [hq_eq, Nat.mul_div_cancel_left _ (by (clear * -; omega))]
      rw [hQ_eq]; nlinarith
    have hQdiv_lt : Q / 2 ^ (n - 1) < 2 ^ n :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (n - 1))).mpr (by linarith)
    have hdr_s2a : regValue (dst.drop (n - 1)) s2a.basis = Q / 2 ^ (n - 1) + C := by
      rw [regValue_drop_eq, hdst_s2a, hraw2, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (n - 1))]
    have htk_s2a : regValue (dst.take (n - 1)) s2a.basis = Q % 2 ^ (n - 1) := by
      rw [regValue_take_eq, hdst_s2a, hraw2, Nat.add_mul_mod_self_left]
    conv_lhs => rw [hsp, regValue_append_eq]
    rw [htkLen, htk_eq, htk_s2a, hdr_eq, h2b.2.1, hdrLen, hdr_s2a, hcomp_val, optVal_none, Nat.add_zero]
    have hsub : (Q / 2 ^ (n - 1) + C + 2 ^ n - C) % 2 ^ n = Q / 2 ^ (n - 1) := by
      rw [show Q / 2 ^ (n - 1) + C + 2 ^ n = Q / 2 ^ (n - 1) + 2 ^ n + C by ring,
          Nat.add_sub_cancel, Nat.add_mod_right, Nat.mod_eq_of_lt hQdiv_lt]
    dsimp only [C] at hsub; rw [hsub]; exact Nat.mod_add_div Q (2 ^ (n - 1))
  · have hq_dr : q ∉ dst.drop (n - 1) := fun hm => hq (List.mem_of_mem_drop hm)
    by_cases hqr : q ∈ rLo
    · dsimp only [s2c]; rw [notReg_run rLo hndrLo s2b m2c]; dsimp only; simp only [hqr, ↓reduceIte]
      rw [h2b.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr)]
      dsimp only [s2a]; rw [notReg_run rLo hndrLo s1 m2a]; dsimp only
      simp only [hqr, ↓reduceIte, Bool.not_not]
      exact h1.2.2.2 q hq
    · rw [h2c.2.2 q hqr, h2b.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr),
          h2a.2.2 q hqr, h1.2.2.2 q hq]

/-- **Exact `directSquareClear` (Odd Stripped, `odd = true`, `dst.length = 2*m - 1`) Hoare / State-Run Spec**. -/
theorem directSquareClear_oddStripped_spec (xs dst : List Wire) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hd : dst.length = 2 * xs.length - 1) (hp : xs.length - 1 ≤ pool.length)
    (s : State) (m : List Bool)
    (hdv : regValue dst s.basis = ((regValue xs s.basis) ^ 2 + regValue xs s.basis) / 2)
    (hpool : AllZero pool s.basis) :
    let res := directSquareClear xs dst true pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    List.Perm res.2 pool ∧
    ∀ q, q ∉ dst → out.basis q = s.basis q := by
  set n := xs.length
  have hne_full : dst.length ≠ 2 * xs.length + 2 := by (clear * - hd; omega)
  dsimp only [directSquareClear]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne_full]
  obtain ⟨hcsLen, hp1Len, hpermCs⟩ := alloc_perm (n - 1) pool hp
  set cs := (alloc (n - 1) pool).1
  set pool1 := (alloc (n - 1) pool).2
  set rLo := xs.take (n - 1)
  have hrel := release_perm cs pool1
  have hp2Perm : List.Perm (release cs pool1) pool := hrel.2.trans hpermCs
  set p1 : Program := notReg rLo ++ addGidney rLo (dst.drop (n - 1)) cs none none ++ notReg rLo
  set r2 := rawClearSquare xs dst (release cs pool1)
  obtain ⟨m1, m2, hrun⟩ := run_append2 p1 r2.1 m s
  rw [hrun]
  obtain ⟨m1a, m1b, m1c, hrun1⟩ := run_append3 (notReg rLo)
    (addGidney rLo (dst.drop (n - 1)) cs none none) (notReg rLo) m1 s
  rw [hrun1]
  have hndrLo : rLo.Nodup := nodup_of_count_le hnd (fun w => by
    have h1' := count_take_le xs (n - 1) w; simp only [rLo, List.count_append]; (clear * - h1'; omega))
  have hndAdd : (rLo ++ dst.drop (n - 1) ++ cs ++ optL none ++ optL none).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have h1' := count_take_le xs (n - 1) w; have h2' := count_drop_le dst (n - 1) w
      have h3' := hpermCs.count_eq w
      simp only [rLo, optL_none, List.count_append, List.count_nil] at h3' ⊢; (clear * - h1' h2' h3'; omega))
  set s1a := run (notReg rLo) m1a s
  have h1a := notReg_spec rLo hndrLo s m1a
  have hcs_s1a : AllZero cs s1a.basis := fun w hw => by
    have hw_pool : w ∈ pool := hpermCs.subset (List.mem_append_left _ hw)
    have hwn_xs : w ∉ rLo := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [h1a.2.2 w hwn_xs, hpool w hw_pool]
  set s1b := run (addGidney rLo (dst.drop (n - 1)) cs none none) m1b s1a
  have h1b := addGidney_spec rLo (dst.drop (n - 1)) cs none none hndAdd (by simp [hd]; (clear * - hx; omega))
    (by simp [rLo, hd]; (clear * -; omega)) (by simp [hd, hcsLen]; (clear * -; omega)) s1a m1b hcs_s1a
  set s1c := run (notReg rLo) m1c s1b
  have h1c := notReg_spec rLo hndrLo s1b m1c
  have hnot_rLo : ∀ w ∈ dst, w ∉ rLo := fun w hw hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
  have hcomp_val : regValue rLo s1a.basis = 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1) := by
    rw [h1a.2.1, regValue_take_eq]; simp [rLo, n]
  have hdst_s1a : regValue dst s1a.basis = ((regValue xs s.basis) ^ 2 + regValue xs s.basis) / 2 :=
    (regValue_congr dst _ s.basis (fun w hw => h1a.2.2 w (hnot_rLo w hw))).trans hdv
  have hraw := signedRawValue_correct xs s.basis (List.ne_nil_of_length_pos (by (clear * - hx; omega)))
  have hdiag := oddLeaf_signedDiag_identity (regValue xs s.basis) n (by (clear * - hx; omega))
  have heven_sq := oddLeaf_even_sq_add (regValue xs s.basis)
  have hdst_s1c : regValue dst s1c.basis = signedRawValue xs s.basis / 2 := by
    have hsp : dst = dst.take (n - 1) ++ dst.drop (n - 1) := (List.take_append_drop (n - 1) dst).symm
    have htkLen : (dst.take (n - 1)).length = n - 1 := by simp [hd]; (clear * -; omega)
    have hdrLen : (dst.drop (n - 1)).length = n := by simp [hd]; (clear * -; omega)
    have htk_eq : regValue (dst.take (n - 1)) s1c.basis = regValue (dst.take (n - 1)) s1a.basis :=
      regValue_congr _ _ _ (fun w hw => by
        rw [h1c.2.2 w (hnot_rLo w (List.mem_of_mem_take hw)), h1b.2.2.2 w (by
          simp only [optL_none, List.append_nil]; intro hm
          have hcnt := List.nodup_iff_count.mp hnd w; have ht := count_take_add_drop dst (n - 1) w
          have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
          simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt ht; omega))])
    have hdr_eq : regValue (dst.drop (n - 1)) s1c.basis = regValue (dst.drop (n - 1)) s1b.basis :=
      regValue_congr _ _ _ (fun w hw => h1c.2.2 w (hnot_rLo w (List.mem_of_mem_drop hw)))
    set C := 2 ^ (n - 1) - 1 - regValue xs s.basis % 2 ^ (n - 1)
    set Q := ((regValue xs s.basis) ^ 2 + regValue xs s.basis) / 2
    have hraw2 : signedRawValue xs s.basis / 2 = Q + 2 ^ (n - 1) * C := by
      obtain ⟨q, hq_eq⟩ := heven_sq
      have hQ_eq : Q = q := by dsimp only [Q]; rw [hq_eq, Nat.mul_div_cancel_left _ (by (clear * -; omega))]
      have hp' : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by (clear * - hx; omega)]
        rw [Nat.pow_succ]; ring
      rw [hraw, hdiag, hq_eq, hp', hQ_eq]
      have h1' : 2 * q + C * (2 * 2 ^ (n - 1)) = 2 * (q + 2 ^ (n - 1) * C) := by ring
      rw [h1', Nat.mul_div_cancel_left _ (by (clear * -; omega))]
    have hraw_lt : signedRawValue xs s.basis < 2 ^ (2 * n) := signedRawValue_bound xs s.basis (by (clear * - hx; omega))
    have hraw2_lt : signedRawValue xs s.basis / 2 < 2 ^ (n - 1) * 2 ^ n := by
      have hp' : 2 * (2 ^ (n - 1) * 2 ^ n) = 2 ^ (2 * n) := by
        rw [← Nat.pow_add, show 2 * 2 ^ (n - 1 + n) = 2 ^ (n - 1 + n + 1) by rw [Nat.pow_succ]; ring,
            show n - 1 + n + 1 = 2 * n by (clear * - hx; omega)]
      (clear * - hp' hraw_lt; omega)
    have hsum_lt : Q / 2 ^ (n - 1) + C < 2 ^ n := by
      have h1' : 2 ^ (n - 1) * (Q / 2 ^ (n - 1) + C) ≤ Q + 2 ^ (n - 1) * C := by
        rw [Nat.mul_add]; have hz34 := Nat.mod_add_div Q (2 ^ (n - 1)); (clear * - hz34; omega)
      have h2' : 2 ^ (n - 1) * (Q / 2 ^ (n - 1) + C) < 2 ^ (n - 1) * 2 ^ n := by linarith
      exact Nat.lt_of_mul_lt_mul_left h2'
    conv_lhs => rw [hsp, regValue_append_eq]
    rw [htkLen, htk_eq, hdr_eq, h1b.2.1, hdrLen, regValue_take_eq, regValue_drop_eq, hdst_s1a,
        hcomp_val, optVal_none, Nat.add_zero, Nat.mod_eq_of_lt hsum_lt, hraw2]
    have := Nat.mod_add_div Q (2 ^ (n - 1)); linarith
  have hframe1 : ∀ q, q ∉ dst → s1c.basis q = s.basis q := fun q hq => by
    have hq_dr : q ∉ dst.drop (n - 1) := fun hm => hq (List.mem_of_mem_drop hm)
    by_cases hqr : q ∈ rLo
    · dsimp only [s1c]; rw [notReg_run rLo hndrLo s1b m1c]; dsimp only; simp only [hqr, ↓reduceIte]
      rw [h1b.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr)]
      dsimp only [s1a]; rw [notReg_run rLo hndrLo s m1a]; dsimp only
      simp only [hqr, ↓reduceIte, Bool.not_not]
    · rw [h1c.2.2 q hqr, h1b.2.2.2 q (by simp only [optL_none, List.append_nil]; exact hq_dr), h1a.2.2 q hqr]
  have hxs_s1c : ∀ w ∈ xs, s1c.basis w = s.basis w := fun w hw => hframe1 w (fun hm => by
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1' := List.count_pos_iff.mpr hw; have h2' := List.count_pos_iff.mpr hm
    simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega))
  have hraw_s1c : signedRawValue xs s1c.basis = signedRawValue xs s.basis :=
    signedRawValue_congr xs _ _ hxs_s1c
  have hnd2 : (xs ++ dst ++ release cs pool1).Nodup := nodup_of_count_le hnd (fun w => by
    have hp2 := hp2Perm.count_eq w; simp only [List.count_append] at hp2 ⊢; (clear * - hp2; omega))
  have hp2_s1c : AllZero (release cs pool1) s1c.basis := fun w hw => by
    have hw_pool : w ∈ pool := hp2Perm.subset hw
    have hwn : w ∉ dst := fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd w
      have h1' := List.count_pos_iff.mpr hw_pool; have h2' := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hcnt; (clear * - h1' h2' hcnt; omega)
    rw [hframe1 w hwn, hpool w hw_pool]
  have h2 := rawClearSquare_spec xs dst (release cs pool1) hnd2 hx (by (clear * - hd; omega))
    (by rw [hp2Perm.length_eq]; (clear * - hp; omega)) s1c m2 (by rw [hraw_s1c]; exact hdst_s1c) hp2_s1c
  refine ⟨h2.1.trans (h1c.1.trans (h1b.1.trans h1a.1)), h2.2.1, h2.2.2.1.trans hp2Perm, fun q hq => ?_⟩
  rw [h2.2.2.2 q hq, hframe1 q hq]

/-! ### Unified `directSqTarget` Wrappers for Fold-Stage Interface -/

/-- Unified target value for `directSquareMake` / `directSquareClear` (L8 alias). -/
def directSqTarget (v m : Nat) (odd : Bool) (dstLen : Nat) : Nat :=
  if !odd then v * v
  else if dstLen = 2 * m + 2 then (2 * v + 1) * (2 * v + 1)
  else (v * v + v) / 2

theorem directSquareMake_spec (xs dst : List Wire) (odd : Bool) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hmode : (!odd ∧ dst.length = 2 * xs.length) ∨
             (odd ∧ dst.length = 2 * xs.length + 2) ∨
             (odd ∧ dst.length = 2 * xs.length - 1))
    (hp : (if !odd then 3 * xs.length - 3 else xs.length - 1) ≤ pool.length)
    (s : State) (m : List Bool) (hd0 : AllZero dst s.basis) (hpool : AllZero pool s.basis) :
    let res := directSquareMake xs dst odd pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dst out.basis = directSqTarget (regValue xs s.basis) xs.length odd dst.length ∧
    List.Perm res.2 pool ∧
    BasisEqOff dst out.basis s.basis := by
  rcases hmode with ⟨hodd, hd⟩ | ⟨hodd, hd⟩ | ⟨hodd, hd⟩
  · have hof : odd = false := by cases odd <;> simp at hodd ⊢
    subst hof
    have h := directSquareMake_even_spec xs dst pool hnd hx hd (by simpa using hp) s m hd0 hpool
    simpa [directSqTarget, Nat.pow_two, BasisEqOff] using h
  · subst hodd
    have h := directSquareMake_oddFull_spec xs dst pool hnd hx hd (by simpa using hp) s m hd0 hpool
    simpa [directSqTarget, hd, Nat.pow_two, BasisEqOff] using h
  · subst hodd
    have hne : dst.length ≠ 2 * xs.length + 2 := by (clear * - hd; omega)
    have h := directSquareMake_oddStripped_spec xs dst pool hnd hx hd (by simpa using hp) s m hd0 hpool
    simpa [directSqTarget, hne, Nat.pow_two, BasisEqOff] using h

theorem directSquareClear_spec (xs dst : List Wire) (odd : Bool) (pool : Pool)
    (hnd : (xs ++ dst ++ pool).Nodup) (hx : 2 ≤ xs.length)
    (hmode : (!odd ∧ dst.length = 2 * xs.length) ∨
             (odd ∧ dst.length = 2 * xs.length + 2) ∨
             (odd ∧ dst.length = 2 * xs.length - 1))
    (hp : (if !odd then 3 * xs.length - 3 else xs.length - 1) ≤ pool.length)
    (s : State) (m : List Bool)
    (hdv : regValue dst s.basis = directSqTarget (regValue xs s.basis) xs.length odd dst.length)
    (hpool : AllZero pool s.basis) :
    let res := directSquareClear xs dst odd pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    List.Perm res.2 pool ∧
    BasisEqOff dst out.basis s.basis := by
  rcases hmode with ⟨hodd, hd⟩ | ⟨hodd, hd⟩ | ⟨hodd, hd⟩
  · have hof : odd = false := by cases odd <;> simp at hodd ⊢
    subst hof
    have h := directSquareClear_even_spec xs dst pool hnd hx hd (by simpa using hp) s m
      (by simpa [directSqTarget, Nat.pow_two] using hdv) hpool
    simpa [BasisEqOff] using h
  · subst hodd
    have h := directSquareClear_oddFull_spec xs dst pool hnd hx hd (by simpa using hp) s m
      (by simpa [directSqTarget, hd, Nat.pow_two] using hdv) hpool
    simpa [BasisEqOff] using h
  · subst hodd
    have hne : dst.length ≠ 2 * xs.length + 2 := by (clear * - hd; omega)
    have h := directSquareClear_oddStripped_spec xs dst pool hnd hx hd (by simpa using hp) s m
      (by simpa [directSqTarget, hne, Nat.pow_two] using hdv) hpool
    simpa [BasisEqOff] using h

end ECDSAAdd.Entrant.W4_Toom4_Sem
end

