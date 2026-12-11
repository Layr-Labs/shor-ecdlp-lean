/-
Ported from public Apache-2.0 `ecdsafail-lean` (`ECDSAAdd/Submission/Entrant/MainT4.lean`,
derived from dadon `64ac5eb0`, jungjipdo `8e2ce1db`, ercumentyildirim `786ace0d`,
kaankolcu `49924f52`, and Toom-4 square proofs) into `ShorECDLP.Submission.Entrant.Toom4`
for `cryptography.consulting`.
-/
import ShorECDLP.Submission.Entrant.Toom4.SemLow

set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option autoImplicit false

section
-- Section: W4_Toom4_Sem56

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Sem56`: Zero-Sorry Hoare / State-Run Specifications for Sections 5 & 6 of `W4_Toom4_Square`

Unconditional (`0 sorry`, `0 decide +kernel`, `0 native_decide`, strict `-s 6144 -DwarningAsError=true`)
specifications for all Section 5 & 6 gadgets:
- Section 5A: `cuccaroAddCtrl`, `cuccaroLtCtrl`
- Section 5B: `andChainFlat`, `andChain1LvlLoop`, `andChainUnblocksLoop`, `andChainKbank`,
  `andChainKbankUnblocks`, `andChainKbankRev`
- Section 5C: `dec1BankFwd`, `uncompDec1Bout`, `uncompDec1BoutKbank`, `dec1Kbank1LvlFwd/Rev`, `dec1Kbank`
- Section 5D: `addFlagConstK`, `subFlagConstK`, `carryOutFlagConstK`
- Section 5E: `banks22FwdLoop`, `banks22RevLoop`, `subFlagC256`, `qprogTqCtrl`
- Section 6: `carry977Loop`, `toggleCarry977`, `toggleLoGeBody`, `normalizeWloModP`, `normalizeWloModPRev`

Explicit collision-free namespace `ECDSAAdd.Entrant.W4_Toom4_Sem56`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem56

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

/-! ## Section 0: Local Tape-Splitting, Single-Gate & Basic Register Helpers -/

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

theorem notReg_spec (A : List Wire) (hnd : A.Nodup) (s : State) (m : List Bool) :
    run (notReg A) m s = ⟨s.phase, fun w => if w ∈ A then !s.basis w else s.basis w⟩ := by
  induction A generalizing s with
  | nil => simp [notReg]
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp hnd
    rw [notReg, run_X_cons, ih has]
    congr 1; funext w
    by_cases hwa : w = a
    · subst hwa; simp [ha]
    · simp [hwa, writeBit_of_ne _ _ hwa]

private theorem regValue_not_step (v B : Nat) (hv : v < B) (bit : Bool) :
    (!bit).toNat + 2 * (B - 1 - v) = 2 * B - 1 - (bit.toNat + 2 * v) := by
  cases bit <;> simp <;> omega

theorem regValue_not_all (A : List Wire) (b b' : BasisState)
    (h : ∀ w ∈ A, b' w = !b w) :
    regValue A b' = 2 ^ A.length - 1 - regValue A b := by
  induction A with
  | nil => simp [regValue]
  | cons a as ih =>
    rw [regValue_cons_eq, regValue_cons_eq, List.length_cons, Nat.pow_succ',
      h a (by simp), ih (fun w hw => h w (by simp [hw]))]
    exact regValue_not_step (regValue as b) (2 ^ as.length) (regValue_lt as b) (b a)

theorem fanOut_spec (c : Wire) (B : List Wire) (hnd : (c :: B).Nodup) (s : State) (m : List Bool) :
    run (fanOut c B) m s =
      ⟨s.phase, fun w => if w ∈ B then s.basis w ^^ s.basis c else s.basis w⟩ := by
  induction B generalizing s with
  | nil => simp [fanOut]
  | cons b bs ih =>
    have hc : c ∉ b :: bs := (List.nodup_cons.mp hnd).1
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have hbs : (c :: bs).Nodup := List.nodup_cons.mpr ⟨fun h => hc (by simp [h]), (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    have hb_not : b ∉ bs := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    rw [fanOut, run_CX_cons, ih hbs]
    congr 1; funext w
    simp only [writeBit_of_ne _ _ hcb]
    by_cases hwb : w = b
    · subst hwb; simp [hb_not]
    · simp [hwb, writeBit_of_ne _ _ hwb]

theorem regValue_xor_flag (B : List Wire) (f : Bool) (b b' : BasisState)
    (h : ∀ w ∈ B, b' w = (b w ^^ f)) :
    regValue B b' = if f then 2 ^ B.length - 1 - regValue B b else regValue B b := by
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (regValue_eq_iff B b' b).mpr (fun w hw => by simpa using h w hw)
  · simp only [↓reduceIte]
    exact regValue_not_all B b b' (fun w hw => by simpa using h w hw)

/-- Boolean AND of all wires in `ws` under basis state `b`. -/
def allBits (ws : List Wire) (b : BasisState) : Bool :=
  ws.all b

@[simp] theorem allBits_nil (b : BasisState) : allBits [] b = true := rfl
@[simp] theorem allBits_cons (w : Wire) (ws : List Wire) (b : BasisState) :
    allBits (w :: ws) b = (b w && allBits ws b) := by
  simp [allBits]
@[simp] theorem allBits_append (l1 l2 : List Wire) (b : BasisState) :
    allBits (l1 ++ l2) b = (allBits l1 b && allBits l2 b) := by
  simp [allBits]

theorem allBits_congr (ws : List Wire) (b1 b2 : BasisState)
    (h : ∀ w ∈ ws, b1 w = b2 w) : allBits ws b1 = allBits ws b2 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [allBits_cons, h w (by simp), ih (fun q hq => h q (by simp [hq]))]

private theorem allBits_regValue_step (v B : Nat) (hv : v < B) (bit : Bool) :
    (bit = true ∧ v = B - 1) ↔ bit.toNat + 2 * v = 2 * B - 1 := by
  cases bit <;> simp <;> (clear * - hv; omega)

theorem allBits_eq_true_iff_regValue_max (ws : List Wire) (b : BasisState) :
    allBits ws b = true ↔ regValue ws b = 2 ^ ws.length - 1 := by
  induction ws with
  | nil => simp [regValue]
  | cons w ws ih =>
    simp only [allBits_cons, Bool.and_eq_true, regValue_cons_eq, List.length_cons, Nat.pow_succ', ih]
    exact allBits_regValue_step (regValue ws b) (2 ^ ws.length) (regValue_lt ws b) (b w)

theorem allBits_eq_decide_regValue_max (ws : List Wire) (b : BasisState) :
    allBits ws b = decide (regValue ws b = 2 ^ ws.length - 1) := by
  cases hv : allBits ws b
  · symm; apply decide_eq_false
    intro h; rw [← allBits_eq_true_iff_regValue_max] at h; rw [hv] at h; cases h
  · symm; exact decide_eq_true ((allBits_eq_true_iff_regValue_max ws b).mp hv)

private theorem regValue_zero_iff_not_all (ws : List Wire) (b : BasisState) :
    regValue ws b = 0 ↔ ∀ w ∈ ws, b w = false :=
  regValue_zero ws b

private theorem mem_not_mem_of_nodup {l l1 l2 : List Wire} (h : l.Nodup)
    (hle : ∀ q, l1.count q + l2.count q ≤ l.count q) {w : Wire} (hw : w ∈ l1) : w ∉ l2 := by
  intro hw2
  have hc := List.nodup_iff_count.mp h w
  have h1 : 0 < l1.count w := List.count_pos_iff.mpr hw
  have h2 : 0 < l2.count w := List.count_pos_iff.mpr hw2
  have hz1 := hle w; (clear * - h1 h2 hc hz1; omega)

private theorem ne_of_mem_not_mem {l l1 : List Wire} {a : Wire} (h : l.Nodup)
    (hle : ∀ q, l1.count q + ([a] : List Wire).count q ≤ l.count q) {w : Wire} (hw : w ∈ l1) : w ≠ a := by
  intro heq; subst heq
  exact mem_not_mem_of_nodup h hle hw (by simp)

/-! ## Section 5A: Cuccaro Controlled Adder & Comparator (`cuccaroAddCtrl`, `cuccaroLtCtrl`) -/

private theorem cuccaroMaj_run (c b a : Wire) (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a)
    (s : State) (m : List Bool) :
    run (W4_Toom4_Square.cuccaroMaj c b a) m s =
      ⟨s.phase,
        writeBit (writeBit (writeBit s.basis b (s.basis b ^^ s.basis a))
          c (s.basis c ^^ s.basis a))
          a (maj3 (s.basis c) (s.basis b) (s.basis a))⟩ := by
  simp only [W4_Toom4_Square.cuccaroMaj, run_CX_cons, run_CCX_cons, run_nil]
  congr 1; funext q
  by_cases hqa : q = a
  · subst hqa
    simp only [writeBit_self, writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
      writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hba.symm,
      writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm, maj3]
    cases s.basis c <;> cases s.basis b <;> cases s.basis q <;> rfl
  · by_cases hqc : q = c
    · subst hqc
      simp only [writeBit_of_ne _ _ hqa, writeBit_self, writeBit_of_ne _ _ hcb,
        writeBit_of_ne _ _ hcb.symm, writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hba.symm]
    · by_cases hqb : q = b
      · subst hqb
        simp only [writeBit_of_ne _ _ hqa, writeBit_of_ne _ _ hqc, writeBit_self]
      · simp only [writeBit_of_ne _ _ hqa, writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hqb]

private theorem cuccaroMajInv_run (c b a : Wire) (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a)
    (sc sb sa : Bool) (s : State) (m : List Bool)
    (hc : s.basis c = (sc ^^ sa)) (hb : s.basis b = (sb ^^ sa)) (ha : s.basis a = maj3 sc sb sa) :
    run (cuccaroMajInv c b a) m s =
      ⟨s.phase, writeBit (writeBit (writeBit s.basis a sa) c sc) b sb⟩ := by
  simp only [cuccaroMajInv, run_CX_cons, run_CCX_cons, run_nil]
  congr 1; funext q
  have ha1 : (s.basis a ^^ (s.basis c && s.basis b)) = sa := by
    rw [ha, hc, hb]; cases sc <;> cases sb <;> cases sa <;> rfl
  simp only [ha1]
  by_cases hqb : q = b
  · subst hqb
    simp only [writeBit_self, writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hca.symm,
      writeBit_of_ne _ _ hcb.symm, writeBit_of_ne _ _ hba.symm, hb]
    cases sb <;> cases sa <;> rfl
  · by_cases hqc : q = c
    · subst hqc
      simp only [writeBit_of_ne _ _ hqb, writeBit_self, writeBit_of_ne _ _ hca,
        writeBit_of_ne _ _ hca.symm, hc]
      cases sc <;> cases sa <;> rfl
    · by_cases hqa : q = a
      · subst hqa
        simp only [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc, writeBit_self]
      · simp only [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hqa]

private theorem cuccaroGUma_run (G c b a : Wire)
    (hGc : G ≠ c) (hGb : G ≠ b) (hGa : G ≠ a) (hcb : c ≠ b) (hca : c ≠ a) (hba : b ≠ a)
    (sc sb sa : Bool) (s : State) (m : List Bool)
    (hc : s.basis c = (sc ^^ sa)) (hb : s.basis b = (sb ^^ sa)) (ha : s.basis a = maj3 sc sb sa) :
    run (cuccaroGUma G c b a) m s =
      ⟨s.phase,
        writeBit (writeBit (writeBit s.basis a sa) c sc)
          b (sb ^^ (s.basis G && (sa ^^ sc)))⟩ := by
  simp only [cuccaroGUma, run_CX_cons, run_CCX_cons, run_nil]
  congr 1; funext q
  have ha1 : (s.basis a ^^ (s.basis c && s.basis b)) = sa := by
    rw [ha, hc, hb]; cases sc <;> cases sb <;> cases sa <;> rfl
  simp only [ha1]
  by_cases hqb : q = b
  · subst hqb
    simp only [writeBit_self, writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hba.symm,
      writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
      writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
      writeBit_of_ne _ _ hGa, writeBit_of_ne _ _ hGb, writeBit_of_ne _ _ hGc, hc, hb]
    cases s.basis G <;> cases sc <;> cases sb <;> cases sa <;> rfl
  · by_cases hqc : q = c
    · subst hqc
      simp only [writeBit_of_ne _ _ hqb, writeBit_self, writeBit_of_ne _ _ hca,
        writeBit_of_ne _ _ hca.symm, writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
        writeBit_of_ne _ _ hba.symm, hc]
      cases sc <;> cases sa <;> rfl
    · by_cases hqa : q = a
      · subst hqa
        simp only [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc, writeBit_self]
      · simp only [writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc, writeBit_of_ne _ _ hqa]

private theorem add_bit_step_arith (a0 b0 c0 : Bool) (Ahi Bhi M : Nat) (hM : 0 < M) :
    let sum0 := b0.toNat + a0.toNat + c0.toNat
    let c1 := (maj3 c0 b0 a0).toNat
    (b0 ^^ (a0 ^^ c0)).toNat + 2 * ((Bhi + Ahi + c1) % M) =
      (b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat) % (2 * M) ∧
    decide (M ≤ Bhi + Ahi + c1) =
      decide (2 * M ≤ b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat) := by
  dsimp only
  have h1 : (b0 ^^ (a0 ^^ c0)).toNat + 2 * (maj3 c0 b0 a0).toNat = b0.toNat + a0.toNat + c0.toNat := by
    cases a0 <;> cases b0 <;> cases c0 <;> rfl
  have hlt2 : (b0 ^^ (a0 ^^ c0)).toNat < 2 := by cases (b0 ^^ (a0 ^^ c0)) <;> decide
  set s0 := (b0 ^^ (a0 ^^ c0)).toNat
  set c1 := (maj3 c0 b0 a0).toNat
  have htot : b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat = s0 + 2 * (Bhi + Ahi + c1) := by
    (clear * - h1; omega)
  rw [htot]
  have hmod : (s0 + 2 * (Bhi + Ahi + c1)) % (2 * M) = s0 + 2 * ((Bhi + Ahi + c1) % M) := by
    have hdiv := Nat.mod_add_div (Bhi + Ahi + c1) M
    have hltM : (Bhi + Ahi + c1) % M < M := Nat.mod_lt _ hM
    have hrew : s0 + 2 * (Bhi + Ahi + c1) =
        (s0 + 2 * ((Bhi + Ahi + c1) % M)) + (2 * M) * ((Bhi + Ahi + c1) / M) := by
      have hz2 : 2 * (Bhi + Ahi + c1) = 2 * ((Bhi + Ahi + c1) % M) + (2 * M) * ((Bhi + Ahi + c1) / M) := by
        calc 2 * (Bhi + Ahi + c1)
            = 2 * ((Bhi + Ahi + c1) % M + M * ((Bhi + Ahi + c1) / M)) := by rw [hdiv]
          _ = 2 * ((Bhi + Ahi + c1) % M) + (2 * M) * ((Bhi + Ahi + c1) / M) := by ring
      (clear * - hz2; omega)
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by (clear * - hlt2 hltM; omega))]
  refine ⟨hmod.symm, ?_⟩
  by_cases hge : M ≤ Bhi + Ahi + c1
  · simp [hge, show 2 * M ≤ s0 + 2 * (Bhi + Ahi + c1) by (clear * - hge; omega)]
  · simp [hge, show ¬ (2 * M ≤ s0 + 2 * (Bhi + Ahi + c1)) by (clear * - hge hlt2; omega)]

private def ccxOpt (G a : Wire) (cout : Option Wire) : Program :=
  match cout with
  | some co => [.CCX G a co]
  | none => []

private theorem cuccaroAddCtrlAux_single (G a b cin : Wire) (cout : Option Wire) :
    cuccaroAddCtrlAux G [a] [b] cin cout =
      W4_Toom4_Square.cuccaroMaj cin b a ++ ccxOpt G a cout ++ cuccaroGUma G cin b a := by
  cases cout <;> rfl

theorem cuccaroAddCtrlAux_spec (G : Wire) (A B : List Wire) (cin : Wire) (cout : Option Wire)
    (hlen : A.length = B.length) (hne : 1 ≤ A.length)
    (hnd : (G :: cin :: (A ++ B ++ optL cout)).Nodup)
    (s : State) (m : List Bool) :
    let s' := run (cuccaroAddCtrlAux G A B cin cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (if s.basis G then (regValue B s.basis + regValue A s.basis + (s.basis cin).toNat) % 2 ^ B.length
       else regValue B s.basis) ∧
    (∀ co, cout = some co →
      s'.basis co = (s.basis co ^^
        (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat)))) := by
  induction A generalizing B cin s m with
  | nil => simp at hne
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hGc : G ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      have hGa : G ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hGb : G ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hca : cin ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hcb : cin ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hba : b ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      cases as with
      | nil =>
        cases bs with
        | cons _ _ => simp at hlen'
        | nil =>
          rw [cuccaroAddCtrlAux_single]
          obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (W4_Toom4_Square.cuccaroMaj cin b a)
            (ccxOpt G a cout) (cuccaroGUma G cin b a) m s
          rw [hrun]
          have h1 := cuccaroMaj_run cin b a hcb hca hba s m1
          set s1 := run (W4_Toom4_Square.cuccaroMaj cin b a) m1 s
          have hs1p : s1.phase = s.phase := by rw [h1]
          have hs1c : s1.basis cin = (s.basis cin ^^ s.basis a) := by
            rw [h1]; simp [writeBit_of_ne _ _ hca, writeBit_self]
          have hs1b : s1.basis b = (s.basis b ^^ s.basis a) := by
            rw [h1]; simp [writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hcb.symm, writeBit_self]
          have hs1a : s1.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
            rw [h1]; simp [writeBit_self]
          have hs1G : s1.basis G = s.basis G := by
            rw [h1]; simp [writeBit_of_ne _ _ hGa, writeBit_of_ne _ _ hGc, writeBit_of_ne _ _ hGb]
          set s2 := run (ccxOpt G a cout) m2 s1
          have hs2_props : s2.phase = s.phase ∧
              s2.basis cin = (s.basis cin ^^ s.basis a) ∧
              s2.basis b = (s.basis b ^^ s.basis a) ∧
              s2.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) ∧
              s2.basis G = s.basis G ∧
              (∀ w, w ∉ optL cout → s2.basis w = s1.basis w) ∧
              (∀ co, cout = some co →
                s2.basis co = (s.basis co ^^ (s.basis G && maj3 (s.basis cin) (s.basis b) (s.basis a)))) := by
            cases cout with
            | none =>
              exact ⟨hs1p, hs1c, hs1b, hs1a, hs1G, fun _ _ => rfl, fun _ h => by cases h⟩
            | some co =>
              have hco_c : cin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
              have hco_b : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
              have hco_a : a ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
              have hco_G : G ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
              have hs1co : s1.basis co = s.basis co := by
                rw [h1]; simp [writeBit_of_ne _ _ hco_a.symm, writeBit_of_ne _ _ hco_c.symm, writeBit_of_ne _ _ hco_b.symm]
              have h2 : s2 = ⟨s1.phase, writeBit s1.basis co (s1.basis co ^^ (s1.basis G && s1.basis a))⟩ := rfl
              refine ⟨by rw [h2, hs1p], by simp only [h2, writeBit_of_ne _ _ hco_c, hs1c],
                by simp only [h2, writeBit_of_ne _ _ hco_b, hs1b], by simp only [h2, writeBit_of_ne _ _ hco_a, hs1a],
                by simp only [h2, writeBit_of_ne _ _ hco_G, hs1G], ?_, ?_⟩
              · intro w hw
                have hne_co : w ≠ co := fun heq => hw (by simp [heq])
                simp only [h2, writeBit_of_ne _ _ hne_co]
              · intro co' hco'; cases hco'
                rw [h2]; simp [writeBit_self, hs1co, hs1G, hs1a]
          obtain ⟨hs2p, hs2c, hs2b, hs2a, hs2G, hs2fr, hs2co⟩ := hs2_props
          have h3 := cuccaroGUma_run G cin b a hGc hGb hGa hcb hca hba
            (s.basis cin) (s.basis b) (s.basis a) s2 m3 hs2c hs2b hs2a
          rw [h3]
          refine ⟨hs2p, ?_, ?_, ?_⟩
          · intro w hw
            dsimp only
            have hwb : w ≠ b := fun heq => hw (by simp [heq])
            have hwout : w ∉ optL cout := fun hm => hw (by simp [hm])
            by_cases hwc : w = cin
            · subst hwc; simp [writeBit_of_ne _ _ hwb, writeBit_self]
            · by_cases hwa : w = a
              · subst hwa; simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_self]
              · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa, hs2fr w hwout]
                simp only [h1, writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwb]
          · simp only [regValue_singleton_eq, List.length_singleton, Nat.pow_one, writeBit_self, hs2G]
            cases s.basis G <;> cases s.basis b <;> cases s.basis a <;> cases s.basis cin <;> rfl
          · intro co hco
            have hco_b : co ≠ b := ne_of_nodup_count hnd (fun w => by simp [hco, count_cons_eq]; (clear * -; omega))
            have hco_c : co ≠ cin := ne_of_nodup_count hnd (fun w => by simp [hco, count_cons_eq]; (clear * -; omega))
            have hco_a : co ≠ a := ne_of_nodup_count hnd (fun w => by simp [hco, count_cons_eq]; (clear * -; omega))
            simp only [writeBit_of_ne _ _ hco_b, writeBit_of_ne _ _ hco_c, writeBit_of_ne _ _ hco_a,
              hs2co co hco, regValue_singleton_eq, List.length_singleton, Nat.pow_one]
            cases s.basis G <;> cases s.basis b <;> cases s.basis a <;> cases s.basis cin <;> rfl
      | cons a' as' =>
        cases bs with
        | nil => simp at hlen'
        | cons b' bs' =>
          dsimp only [cuccaroAddCtrlAux]
          obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (W4_Toom4_Square.cuccaroMaj cin b a)
            (cuccaroAddCtrlAux G (a' :: as') (b' :: bs') a cout)
            (cuccaroGUma G cin b a) m s
          rw [hrun]
          have h1 := cuccaroMaj_run cin b a hcb hca hba s m1
          set s1 := run (W4_Toom4_Square.cuccaroMaj cin b a) m1 s
          have hnd_rec : (G :: a :: ((a' :: as') ++ (b' :: bs') ++ optL cout)).Nodup :=
            nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          have hcin_not : cin ∉ (b' :: bs') ++ optL cout :=
            not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          have hb_not : b ∉ (b' :: bs') ++ optL cout :=
            not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          have ha_not : a ∉ (b' :: bs') ++ optL cout :=
            not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          have hG_not : G ∉ (b' :: bs') ++ optL cout :=
            not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          obtain ⟨hs2p, hs2fr, hs2val, hs2co⟩ :=
            ih (b' :: bs') a hlen' (by simp) hnd_rec s1 m2
          set s2 := run (cuccaroAddCtrlAux G (a' :: as') (b' :: bs') a cout) m2 s1
          have hs1_eq : ∀ w, w ≠ a → w ≠ cin → w ≠ b → s1.basis w = s.basis w := by
            intro w hwa hwc hwb
            rw [h1]; simp [writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwb]
          have hs1_A : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis := by
            apply (regValue_eq_iff _ _ _).mpr; intro w hw
            have hwa : w ≠ a := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
            have hwc : w ≠ cin := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
            have hwb : w ≠ b := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
            exact hs1_eq w hwa hwc hwb
          have hs1_B : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
            apply (regValue_eq_iff _ _ _).mpr; intro w hw
            have hwa : w ≠ a := fun heq => ha_not (heq ▸ List.mem_append_left _ hw)
            have hwc : w ≠ cin := fun heq => hcin_not (heq ▸ List.mem_append_left _ hw)
            have hwb : w ≠ b := fun heq => hb_not (heq ▸ List.mem_append_left _ hw)
            exact hs1_eq w hwa hwc hwb
          have hs1a : s1.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
            rw [h1]; simp [writeBit_self]
          have hs1G : s1.basis G = s.basis G := hs1_eq G hGa hGc hGb
          have hs2c : s2.basis cin = (s.basis cin ^^ s.basis a) := by
            rw [hs2fr cin hcin_not, h1]; simp [writeBit_of_ne _ _ hca, writeBit_self]
          have hs2b : s2.basis b = (s.basis b ^^ s.basis a) := by
            rw [hs2fr b hb_not, h1]; simp [writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hcb.symm, writeBit_self]
          have hs2a : s2.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
            rw [hs2fr a ha_not, hs1a]
          have hs2G : s2.basis G = s.basis G := by rw [hs2fr G hG_not, hs1G]
          have h3 := cuccaroGUma_run G cin b a hGc hGb hGa hcb hca hba
            (s.basis cin) (s.basis b) (s.basis a) s2 m3 hs2c hs2b hs2a
          rw [h3]
          refine ⟨by rw [hs2p, h1], ?_, ?_, ?_⟩
          · intro w hw
            have hwb : w ≠ b := fun heq => hw (by simp [heq])
            have hwnot : w ∉ (b' :: bs') ++ optL cout := fun hm => hw (by
              rcases List.mem_append.mp hm with h | h
              · exact List.mem_append_left _ (List.mem_cons_of_mem b h)
              · exact List.mem_append_right _ h)
            by_cases hwc : w = cin
            · subst hwc; simp [writeBit_of_ne _ _ hwb, writeBit_self]
            · by_cases hwa : w = a
              · subst hwa; simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_self]
              · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa,
                  hs2fr w hwnot, hs1_eq w hwa hwc hwb]
          · dsimp only
            rw [regValue_cons_eq b (b' :: bs'), regValue_cons_eq b (b' :: bs'), regValue_cons_eq a (a' :: as'),
              List.length_cons, Nat.pow_succ']
            have hhi_eq : regValue (b' :: bs') (writeBit (writeBit (writeBit s2.basis a (s.basis a)) cin (s.basis cin))
                b (s.basis b ^^ (s2.basis G && (s.basis a ^^ s.basis cin)))) = regValue (b' :: bs') s2.basis := by
              apply (regValue_eq_iff _ _ _).mpr; intro w hw
              have hwb : w ≠ b := fun heq => hb_not (heq ▸ List.mem_append_left _ hw)
              have hwc : w ≠ cin := fun heq => hcin_not (heq ▸ List.mem_append_left _ hw)
              have hwa : w ≠ a := fun heq => ha_not (heq ▸ List.mem_append_left _ hw)
              simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa]
            rw [writeBit_self, hhi_eq, hs2val, hs1G, hs1_B, hs1_A, hs1a, hs2G]
            cases hG : s.basis G
            · simp
            · simp only [Bool.true_and, ↓reduceIte]
              exact (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
                (regValue (a' :: as') s.basis) (regValue (b' :: bs') s.basis)
                (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).1
          · intro co hco
            have hco_mem : co ∈ (b' :: bs') ++ optL cout := by simp [hco]
            have hco_b : co ≠ b := fun heq => hb_not (heq ▸ hco_mem)
            have hco_c : co ≠ cin := fun heq => hcin_not (heq ▸ hco_mem)
            have hco_a : co ≠ a := fun heq => ha_not (heq ▸ hco_mem)
            dsimp only
            rw [writeBit_of_ne _ _ hco_b, writeBit_of_ne _ _ hco_c, writeBit_of_ne _ _ hco_a,
              hs2co co hco, hs1_eq co hco_a hco_c hco_b, hs1G, hs1_B, hs1_A, hs1a,
              regValue_cons_eq b (b' :: bs'), regValue_cons_eq a (a' :: as'),
              show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ']]
            rw [(add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
              (regValue (a' :: as') s.basis) (regValue (b' :: bs') s.basis)
              (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).2]

theorem cuccaroAddCtrl_spec (G : Wire) (A B : List Wire) (cin : Wire) (cout : Option Wire)
    (hlen : A.length = B.length) (hne : 1 ≤ A.length)
    (hnd : (G :: cin :: (A ++ B ++ optL cout)).Nodup)
    (s : State) (m : List Bool) :
    let s' := run (cuccaroAddCtrl G A B cin cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (if s.basis G then (regValue B s.basis + regValue A s.basis + (s.basis cin).toNat) % 2 ^ B.length
       else regValue B s.basis) ∧
    (∀ co, cout = some co →
      s'.basis co = (s.basis co ^^
        (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat)))) :=
  cuccaroAddCtrlAux_spec G A B cin cout hlen hne hnd s m

theorem cuccaroLtCtrlAux_spec (G : Wire) (B A : List Wire) (cin target : Wire)
    (hlen : B.length = A.length) (hne : 1 ≤ B.length)
    (hnd : (G :: cin :: target :: (B ++ A)).Nodup)
    (s : State) (m : List Bool) :
    let s' := run (cuccaroLtCtrlAux G B A cin target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target =
      (s.basis target ^^
        (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat))) := by
  induction B generalizing A cin s m with
  | nil => simp at hne
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      have hlen' : bs.length = as.length := by simpa using hlen
      have hcb : cin ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hca : cin ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hba : b ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have htc : target ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have htb : target ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hta : target ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hGa : G ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hGc : G ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      have hGb : G ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hGt : G ≠ target := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      cases bs with
      | nil =>
        cases as with
        | cons _ _ => simp at hlen'
        | nil =>
          dsimp only [cuccaroLtCtrlAux]
          obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (W4_Toom4_Square.cuccaroMaj cin b a)
            [.CCX G a target] (cuccaroMajInv cin b a) m s
          rw [hrun]
          have h1 := cuccaroMaj_run cin b a hcb hca hba s m1
          set s1 := run (W4_Toom4_Square.cuccaroMaj cin b a) m1 s
          set s2 := run [.CCX G a target] m2 s1
          have hs2eq : s2 = ⟨s1.phase, writeBit s1.basis target (s1.basis target ^^ (s1.basis G && s1.basis a))⟩ := rfl
          have hs2c : s2.basis cin = (s.basis cin ^^ s.basis a) := by
            simp only [hs2eq, writeBit_of_ne _ _ htc.symm, h1, writeBit_of_ne _ _ hca, writeBit_self]
          have hs2b : s2.basis b = (s.basis b ^^ s.basis a) := by
            simp only [hs2eq, writeBit_of_ne _ _ htb.symm, h1, writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hcb.symm, writeBit_self]
          have hs2a : s2.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
            simp only [hs2eq, writeBit_of_ne _ _ hta.symm, h1, writeBit_self]
          have h3 := cuccaroMajInv_run cin b a hcb hca hba
            (s.basis cin) (s.basis b) (s.basis a) s2 m3 hs2c hs2b hs2a
          rw [h3]
          refine ⟨by rw [hs2eq, h1], ?_, ?_⟩
          · intro w hwt
            by_cases hwb : w = b
            · subst hwb; simp [writeBit_self]
            · by_cases hwc : w = cin
              · subst hwc; simp [writeBit_of_ne _ _ hwb, writeBit_self]
              · by_cases hwa : w = a
                · subst hwa; simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_self]
                · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa,
                    hs2eq, writeBit_of_ne _ _ hwt]
                  rw [h1]; simp [writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwb]
          · simp only [writeBit_of_ne _ _ htb, writeBit_of_ne _ _ htc, writeBit_of_ne _ _ hta,
              hs2eq, writeBit_self, regValue_singleton_eq, List.length_singleton, Nat.pow_one]
            rw [h1]
            simp only [writeBit_of_ne _ _ hta, writeBit_of_ne _ _ htc, writeBit_of_ne _ _ htb,
              writeBit_of_ne _ _ hGa, writeBit_of_ne _ _ hGc, writeBit_of_ne _ _ hGb, writeBit_self]
            cases s.basis G <;> cases s.basis b <;> cases s.basis a <;> cases s.basis cin <;> rfl
      | cons b' bs' =>
        cases as with
        | nil => simp at hlen'
        | cons a' as' =>
          dsimp only [cuccaroLtCtrlAux]
          obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (W4_Toom4_Square.cuccaroMaj cin b a)
            (cuccaroLtCtrlAux G (b' :: bs') (a' :: as') a target) (cuccaroMajInv cin b a) m s
          rw [hrun]
          have h1 := cuccaroMaj_run cin b a hcb hca hba s m1
          set s1 := run (W4_Toom4_Square.cuccaroMaj cin b a) m1 s
          have hnd_rec : (G :: a :: target :: ((b' :: bs') ++ (a' :: as'))).Nodup :=
            nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          obtain ⟨hs2p, hs2fr, hs2t⟩ := ih (a' :: as') a hlen' (by simp) hnd_rec s1 m2
          set s2 := run (cuccaroLtCtrlAux G (b' :: bs') (a' :: as') a target) m2 s1
          have hs1_eq : ∀ w, w ≠ a → w ≠ cin → w ≠ b → s1.basis w = s.basis w := by
            intro w hwa hwc hwb
            rw [h1]; simp [writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwb]
          have hs1_B : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
            apply (regValue_eq_iff _ _ _).mpr; intro w hw
            exact hs1_eq w
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
          have hs1_A : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis := by
            apply (regValue_eq_iff _ _ _).mpr; intro w hw
            exact hs1_eq w
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
          have hs2c : s2.basis cin = (s.basis cin ^^ s.basis a) := by
            rw [hs2fr cin htc.symm, h1]; simp [writeBit_of_ne _ _ hca, writeBit_self]
          have hs2b : s2.basis b = (s.basis b ^^ s.basis a) := by
            rw [hs2fr b htb.symm, h1]; simp [writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hcb.symm, writeBit_self]
          have hs2a : s2.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
            rw [hs2fr a hta.symm, h1]; simp [writeBit_self]
          have h3 := cuccaroMajInv_run cin b a hcb hca hba
            (s.basis cin) (s.basis b) (s.basis a) s2 m3 hs2c hs2b hs2a
          rw [h3]
          refine ⟨by rw [hs2p, h1], ?_, ?_⟩
          · intro w hwt
            by_cases hwb : w = b
            · subst hwb; simp [writeBit_self]
            · by_cases hwc : w = cin
              · subst hwc; simp [writeBit_of_ne _ _ hwb, writeBit_self]
              · by_cases hwa : w = a
                · subst hwa; simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_self]
                · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa,
                    hs2fr w hwt, hs1_eq w hwa hwc hwb]
          · dsimp only
            rw [writeBit_of_ne _ _ htb, writeBit_of_ne _ _ htc, writeBit_of_ne _ _ hta,
              hs2t, hs1_eq target hta htc htb, hs1_eq G hGa hGc hGb, hs1_B, hs1_A,
              regValue_cons_eq b (b' :: bs'), regValue_cons_eq a (a' :: as'),
              show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ']]
            have hs1a : s1.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by rw [h1]; simp [writeBit_self]
            rw [hs1a, (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
              (regValue (a' :: as') s.basis) (regValue (b' :: bs') s.basis)
              (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).2]

private theorem lt_iff_not_add_ge {B A M : Nat} (hB : B < M) (hA : A < M) :
    M ≤ M - 1 - B + A + 0 ↔ B < A := by
  (clear * - hB; omega)

theorem cuccaroLtCtrl_spec (G : Wire) (B A : List Wire) (cin target : Wire)
    (hlen : B.length = A.length) (hne : 1 ≤ B.length)
    (hnd : (G :: cin :: target :: (B ++ A)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin = false) :
    let s' := run (cuccaroLtCtrl G B A cin target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ (s.basis G && decide (regValue B s.basis < regValue A s.basis))) := by
  dsimp only [cuccaroLtCtrl]
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (notReg B) (cuccaroLtCtrlAux G B A cin target) (notReg B) m s
  rw [hrun]
  have hndB : B.Nodup := nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have h1 := notReg_spec B hndB s m1
  set s1 := run (notReg B) m1 s
  obtain ⟨hs2p, hs2fr, hs2t⟩ := cuccaroLtCtrlAux_spec G B A cin target hlen hne hnd s1 m2
  set s2 := run (cuccaroLtCtrlAux G B A cin target) m2 s1
  have h3 := notReg_spec B hndB s2 m3
  rw [h3]
  have hG_notB : G ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hc_notB : cin ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have ht_notB : target ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hs1G : s1.basis G = s.basis G := by rw [h1]; simp [hG_notB]
  have hs1c : s1.basis cin = false := by rw [h1]; simp [hc_notB, hcin]
  have hs1t : s1.basis target = s.basis target := by rw [h1]; simp [ht_notB]
  have hs1A : regValue A s1.basis = regValue A s.basis := by
    apply (regValue_eq_iff _ _ _).mpr; intro w hw
    have hw_notB : w ∉ B := not_mem_of_nodup_append_right
      (nodup_of_count_le hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))) hw
    rw [h1]; simp [hw_notB]
  have hs1B : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis :=
    regValue_not_all B s.basis s1.basis (fun w hw => by rw [h1]; simp [hw])
  refine ⟨by rw [hs2p, h1], ?_, ?_⟩
  · intro w hwt
    dsimp only
    rw [hs2fr w hwt, h1]
    by_cases hwB : w ∈ B <;> simp [hwB]
  · simp only [ht_notB, ↓reduceIte, hs2t, hs1t, hs1G, hs1c, hs1B, hs1A, Bool.toNat_false]
    have hAlt : regValue A s.basis < 2 ^ B.length := by rw [hlen]; exact regValue_lt A s.basis
    rw [decide_eq_decide.mpr (lt_iff_not_add_ge (regValue_lt B s.basis) hAlt)]

/-! ## Section 5B: `AND`-Chain (`andChainFlat`, `andChainKbank`, `andChainKbankUnblocks`, `andChainKbankRev`) -/

theorem andChainFlatAux_spec (prev : Wire) (rest ts : List Wire) (target : Wire)
    (hne : 1 ≤ rest.length) (hts : ts.length = rest.length - 1)
    (hnd : (prev :: target :: (rest ++ ts)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero ts s.basis) :
    let s' := run (andChainFlatAux prev rest ts target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ (s.basis prev && allBits rest s.basis)) := by
  induction rest generalizing prev ts s m with
  | nil => simp at hne
  | cons b bs ih =>
    cases bs with
    | nil =>
      dsimp only [andChainFlatAux]
      rw [run_CCX]
      have htb : target ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      refine ⟨rfl, fun w hw => writeBit_of_ne _ _ hw, ?_⟩
      simp [writeBit_self, allBits_cons, allBits_nil]
    | cons b' bs' =>
      cases ts with
      | nil => simp at hts
      | cons co ts' =>
        dsimp only [andChainFlatAux]
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX prev b co]
          (andChainFlatAux co (b' :: bs') ts' target)
          [.measureX co [] [.CZ prev b]] m s
        rw [hrun]
        have hpc : prev ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have htc : target ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        set s1 := run [.CCX prev b co] m1 s
        have hs1eq : s1 = ⟨s.phase, writeBit s.basis co (s.basis prev && s.basis b)⟩ := by
          simp [s1, run_CCX, hco0]
        have hnd_rec : (co :: target :: ((b' :: bs') ++ ts')).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hz' : AllZero ts' s1.basis := fun w hw => by
          have hw_ne : w ≠ co := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
          simp only [hs1eq, writeBit_of_ne _ _ hw_ne]; exact hz w (by simp [hw])
        obtain ⟨hs2p, hs2fr, hs2t⟩ := ih co ts' (by simp) (by simpa using hts) hnd_rec s1 m2 hz'
        set s2 := run (andChainFlatAux co (b' :: bs') ts' target) m2 s1
        have hs2co : s2.basis co = (s2.basis prev && s2.basis b) := by
          have hpt : prev ≠ target := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
          have hbt : b ≠ target := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
          rw [hs2fr co htc.symm, hs2fr prev hpt, hs2fr b hbt, hs1eq]
          simp [writeBit_self, writeBit_of_ne _ _ hpc, writeBit_of_ne _ _ hbc]
        rw [measureX_and_peel' prev b co hpc hbc s2 m3 hs2co]
        refine ⟨by rw [hs2p, hs1eq], ?_, ?_⟩
        · intro w hwt
          dsimp only
          by_cases hwc : w = co
          · subst hwc; simp [writeBit_self, hco0]
          · simp only [writeBit_of_ne _ _ hwc, hs2fr w hwt, hs1eq]
        · dsimp only
          rw [writeBit_of_ne _ _ htc, hs2t]
          have hrest_eq : allBits (b' :: bs') s1.basis = allBits (b' :: bs') s.basis :=
            allBits_congr _ _ _ (fun w hw => by
              have hwc : w ≠ co := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
              simp only [hs1eq, writeBit_of_ne _ _ hwc])
          rw [hrest_eq, hs1eq]
          simp [writeBit_self, writeBit_of_ne _ _ htc, allBits_cons, Bool.and_assoc]

theorem andChainFlat_spec (bits : List Wire) (target : Wire) (pool : Pool)
    (hcap : bits.length - 2 ≤ pool.length)
    (hnd : (target :: (bits ++ pool)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := andChainFlat bits target pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ allBits bits s.basis) ∧
    AllZero res.2 s'.basis := by
  cases bits with
  | nil =>
    dsimp only [andChainFlat]
    rw [run_X]
    refine ⟨rfl, List.Perm.refl _, rfl, fun w hw => writeBit_of_ne _ _ hw,
      by simp [writeBit_self], fun w hw => ?_⟩
    have hwt : w ≠ target := fun heq => (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw])
    dsimp only; rw [writeBit_of_ne _ _ hwt]; exact hpool w hw
  | cons b0 rest =>
    cases rest with
    | nil =>
      dsimp only [andChainFlat]
      rw [run_CX]
      have htb0 : target ≠ b0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      refine ⟨rfl, List.Perm.refl _, rfl, fun w hw => writeBit_of_ne _ _ hw,
        by simp [writeBit_self, allBits_cons, allBits_nil], fun w hw => ?_⟩
      have hwt : w ≠ target := fun heq => (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw])
      dsimp only; rw [writeBit_of_ne _ _ hwt]; exact hpool w hw
    | cons b1 bs =>
      dsimp only [andChainFlat]
      obtain ⟨hts_len, hp1_len, hperm1⟩ := alloc_perm ((b0 :: b1 :: bs).length - 2) pool hcap
      set ts := (alloc ((b0 :: b1 :: bs).length - 2) pool).1
      set p1 := (alloc ((b0 :: b1 :: bs).length - 2) pool).2
      obtain ⟨hrlen, hrperm⟩ := release_perm ts p1
      have hperm_fin : List.Perm (release ts p1) pool := hrperm.trans hperm1
      have hnd_aux : (b0 :: target :: ((b1 :: bs) ++ ts)).Nodup := by
        have hnd' : (target :: ((b0 :: b1 :: bs) ++ (ts ++ p1))).Nodup :=
          (hperm1.symm.append_left (b0 :: b1 :: bs) |>.cons target).nodup_iff.mp hnd
        exact nodup_of_count_le hnd' (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hz_ts : AllZero ts s.basis := fun w hw => hpool w (hperm1.subset (by simp [hw]))
      obtain ⟨hp, hfr, ht⟩ := andChainFlatAux_spec b0 (b1 :: bs) ts target (by simp)
        (by simp [hts_len]) hnd_aux s m hz_ts
      refine ⟨by (clear * - hcap hp1_len hrlen hts_len; omega), hperm_fin, hp, hfr, ?_, ?_⟩
      · simpa [allBits_cons] using ht
      · intro w hw
        have hw_pool : w ∈ pool := hperm_fin.subset hw
        have hwt : w ≠ target := fun heq => (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw_pool])
        rw [hfr w hwt]; exact hpool w hw_pool

/-- Capacity predicate matching the exact recursion of `andChainKbankAux`. -/
def andChainFits : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | fuel + 1, n, av =>
      n - 2 ≤ av ∨
      (let kMax := (av + 2) / 2
       kMax ≥ 1 ∧ n ≤ sumRangeCov av kMax + (av + 2 - 2 * kMax)) ∨
      (1 ≤ av ∧ 2 ≤ n ∧
       andChainFits fuel (n / 2) (av - 1) ∧
       andChainFits fuel (n - n / 2 + 1) (av - 1))

/-- Boolean decision procedure for `andChainFits` (fast `by decide` on concrete call sites). -/
def andChainFitsB : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, n, av =>
      decide (n - 2 ≤ av) ||
      (let kMax := (av + 2) / 2
       decide (kMax ≥ 1) && decide (n ≤ sumRangeCov av kMax + (av + 2 - 2 * kMax))) ||
      (decide (1 ≤ av) && decide (2 ≤ n) &&
       andChainFitsB fuel (n / 2) (av - 1) &&
       andChainFitsB fuel (n - n / 2 + 1) (av - 1))

theorem andChainFitsB_sound (fuel n av : Nat) (h : andChainFitsB fuel n av = true) :
    andChainFits fuel n av := by
  induction fuel generalizing n av with
  | zero => simp [andChainFitsB] at h
  | succ f ih =>
    simp only [andChainFitsB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold andChainFits
    rcases h with (h1 | h2) | ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h3a, h3b, ih _ _ h3c, ih _ _ h3d⟩)

theorem sumRangeCov_mono {av1 av2 k : Nat} (hle : av1 ≤ av2) :
    sumRangeCov av1 k ≤ sumRangeCov av2 k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeCov]
    (clear * - hle ih; omega)

theorem andChainFits_mono {f1 f2 n av1 av2 : Nat}
    (hf : f1 ≤ f2) (hav : av1 ≤ av2) (h : andChainFits f1 n av1) :
    andChainFits f2 n av2 := by
  induction f1 generalizing f2 n av1 av2 with
  | zero => cases h
  | succ f1 ih =>
    cases f2 with
    | zero => (clear * - hf; omega)
    | succ f2 =>
      unfold andChainFits at h ⊢
      rcases h with h1 | ⟨hk, hcov⟩ | ⟨hav1, hn2, hL, hR⟩
      · exact Or.inl (by (clear * - h1 hav; omega))
      · -- Stronger monotonicity: increasing `av` preserves `1Lvl` coverage (or falls into `flat`)
        -- Actually even simpler: compare `av1` vs `av2` step-by-step via induction on `av2 - av1`
        -- Let's prove `kMax` step directly:
        by_cases hflat : n - 2 ≤ av2
        · exact Or.inl hflat
        · right; left
          have hstep : ∀ a, sumRangeCov a ((a + 2) / 2) + (a + 2 - 2 * ((a + 2) / 2)) ≤
              sumRangeCov (a + 1) (((a + 1) + 2) / 2) + ((a + 1) + 2 - 2 * (((a + 1) + 2) / 2)) := by
            intro a
            by_cases heven : a % 2 = 0
            · have hk1 : (a + 2) / 2 = a / 2 + 1 := by (clear * -; omega)
              have hk2 : (a + 1 + 2) / 2 = a / 2 + 1 := by (clear * - heven; omega)
              rw [hk1, hk2]
              have hm := sumRangeCov_mono (av1 := a) (av2 := a + 1) (k := a / 2 + 1) (by (clear * -; omega))
              (clear * - hm; omega)
            · have hk1 : (a + 2) / 2 = a / 2 + 1 := by (clear * -; omega)
              have hk2 : (a + 1 + 2) / 2 = (a / 2 + 1) + 1 := by (clear * - heven; omega)
              rw [hk1, hk2]
              conv_rhs => rw [sumRangeCov]
              have hm := sumRangeCov_mono (av1 := a) (av2 := a + 1) (k := a / 2 + 1) (by (clear * -; omega))
              (clear * - hm; omega)
          have hiter : ∀ d a, sumRangeCov a ((a + 2) / 2) + (a + 2 - 2 * ((a + 2) / 2)) ≤
              sumRangeCov (a + d) (((a + d) + 2) / 2) + ((a + d) + 2 - 2 * (((a + d) + 2) / 2)) := by
            intro d a
            induction d with
            | zero => simp
            | succ d ihd =>
              calc _ ≤ _ := ihd
                _ ≤ _ := by simpa [Nat.add_assoc] using hstep (a + d)
          have hle_cov := hiter (av2 - av1) av1
          rw [Nat.add_sub_cancel' hav] at hle_cov
          exact ⟨by (clear * -; omega), le_trans hcov hle_cov⟩
      · exact Or.inr (Or.inr ⟨by (clear * - hav hav1; omega), hn2,
          ih (by (clear * - hf; omega)) (by (clear * - hav; omega)) hL, ih (by (clear * - hf; omega)) (by (clear * - hav; omega)) hR⟩)

private theorem sumRangeCov_succ_shift (av k : Nat) (hk : k ≤ av) :
    sumRangeCov av (k + 1) = (av + 1) + sumRangeCov (av - 1) k := by
  induction k with
  | zero => simp [sumRangeCov]
  | succ k ih =>
    rw [sumRangeCov, ih (by (clear * - hk; omega)), sumRangeCov]
    (clear * -; omega)

/-- Reverse-order unblocking invariant for `andChainUnblocksLoop`. -/
def AndBlocksRevValid (bits : List Wire) : List (List Wire × Wire) → Nat → BasisState → Prop
  | [], _, _ => True
  | (blk, outW) :: rest, av, b =>
      (∀ w ∈ blk, w ∈ bits) ∧ blk.Nodup ∧ blk.length - 2 ≤ av ∧
      b outW = allBits blk b ∧
      AndBlocksRevValid bits rest (av + 1) b

theorem AndBlocksRevValid.congr {bits : List Wire} {revBlocks : List (List Wire × Wire)}
    {av : Nat} {b1 b2 : BasisState}
    (h : AndBlocksRevValid bits revBlocks av b1)
    (hbits : ∀ w ∈ bits, b2 w = b1 w)
    (houts : ∀ w ∈ revBlocks.map Prod.snd, b2 w = b1 w) :
    AndBlocksRevValid bits revBlocks av b2 := by
  induction revBlocks generalizing av with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨blk, outW⟩
    obtain ⟨hsub, hnd, hcap, hout, hrest⟩ := h
    refine ⟨hsub, hnd, hcap, ?_, ih hrest (fun w hw => houts w (by simp [hw]))⟩
    rw [houts outW (by simp), hout]
    exact allBits_congr blk b1 b2 (fun w hw => (hbits w (hsub w hw)).symm)

theorem andChainUnblocksLoop_spec (bits : List Wire) (revBlocks : List (List Wire × Wire)) (pool : Pool)
    (hnd : (bits ++ revBlocks.map Prod.snd ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hpool : AllZero pool s.basis)
    (hval : AndBlocksRevValid bits revBlocks pool.length s.basis) :
    let res := andChainUnblocksLoop revBlocks pool
    let s' := run res.1 m s
    res.2.length = revBlocks.length + pool.length ∧
    List.Perm res.2 (revBlocks.map Prod.snd ++ pool) ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ revBlocks.map Prod.snd → s'.basis w = s.basis w) ∧
    AllZero res.2 s'.basis := by
  induction revBlocks generalizing pool s m with
  | nil =>
    exact ⟨by simp [andChainUnblocksLoop], List.Perm.refl _, rfl, fun _ _ => rfl, hpool⟩
  | cons p rest ih =>
    rcases p with ⟨blk, outW⟩
    obtain ⟨hsub, hblk_nd, hcap, hout, hrest⟩ := hval
    dsimp only [andChainUnblocksLoop]
    obtain ⟨m1, m2, hrun⟩ := run_append2 (andChainFlat blk outW pool).1
      (andChainUnblocksLoop rest (release1 outW (andChainFlat blk outW pool).2)).1 m s
    rw [hrun]
    have hnd_flat : (outW :: (blk ++ pool)).Nodup := by
      have hnd_out_pool : (outW :: pool).Nodup :=
        nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hnd_bits_op : (bits ++ outW :: pool).Nodup :=
        nodup_of_count_le hnd (fun w => by simp [count_cons_eq])
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact not_mem_of_nodup_append_left hnd_bits_op (hsub outW hm) (by simp)
        · exact (List.nodup_cons.mp hnd_out_pool).1 hm
      · refine List.nodup_append.mpr ⟨hblk_nd, (List.nodup_cons.mp hnd_out_pool).2, ?_⟩
        intro a ha b hb heq; subst heq
        exact not_mem_of_nodup_append_left hnd_bits_op (hsub a ha) (by simp [hb])
    obtain ⟨hp1_len, hp1_perm, hs1p, hs1fr, hs1out, hs1pool⟩ :=
      andChainFlat_spec blk outW pool hcap hnd_flat s m1 hpool
    set p1 := (andChainFlat blk outW pool).2
    set s1 := run (andChainFlat blk outW pool).1 m1 s
    have hs1out0 : s1.basis outW = false := by rw [hs1out, hout]; exact Bool.xor_self _
    have hnd_rest : (bits ++ rest.map Prod.snd ++ release1 outW p1).Nodup := by
      have hperm_all : List.Perm (bits ++ rest.map Prod.snd ++ (outW :: p1))
          (bits ++ (outW :: rest.map Prod.snd) ++ pool) := by
        have h1 : List.Perm (rest.map Prod.snd ++ (outW :: p1)) ((outW :: rest.map Prod.snd) ++ p1) :=
          List.perm_middle
        simpa only [List.append_assoc] using (h1.trans (hp1_perm.append_left _)).append_left bits
      exact hperm_all.nodup_iff.mpr (by simpa using hnd)
    have hz_p2 : AllZero (release1 outW p1) s1.basis := AllZero.cons hs1out0 hs1pool
    have hrest1 : AndBlocksRevValid bits rest (release1 outW p1).length s1.basis := by
      rw [show (release1 outW p1).length = pool.length + 1 by simp [release1, hp1_len]]
      refine hrest.congr (fun w hw => ?_) (fun w hw => ?_)
      · have hne : w ≠ outW := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]) hw
        exact hs1fr w hne
      · have hne : w ≠ outW := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
        exact hs1fr w hne
    obtain ⟨hfin_len, hfin_perm, hs2p, hs2fr, hs2pool⟩ :=
      ih (release1 outW p1) hnd_rest s1 m2 hz_p2 hrest1
    refine ⟨by simp [release1, hp1_len] at hfin_len ⊢; (clear * - hfin_len; omega), ?_, by rw [hs2p, hs1p], ?_, hs2pool⟩
    · have hmid : List.Perm (rest.map Prod.snd ++ (outW :: p1))
          ((outW :: rest.map Prod.snd) ++ pool) := by
        have h1 : List.Perm (rest.map Prod.snd ++ (outW :: p1)) ((outW :: rest.map Prod.snd) ++ p1) :=
          List.perm_middle
        exact h1.trans (hp1_perm.append_left _)
      exact hfin_perm.trans hmid
    · intro w hw
      have hne_out : w ≠ outW := fun heq => hw (by simp [heq])
      have hnot_rest : w ∉ rest.map Prod.snd := fun hm => hw (by simp [hm])
      rw [hs2fr w hnot_rest, hs1fr w hne_out]

theorem andChain1LvlLoop_spec (fuel : Nat) (bits : List Wire) (pos : Nat)
    (blocks : List (List Wire × Wire)) (newCur : List Wire) (pool : Pool)
    (hpos : pos ≤ bits.length)
    (hfuel : bits.length - pos ≤ fuel)
    (hk_ex : ∃ k : Nat, k ≤ pool.length ∧ newCur.length + 2 * k ≤ pool.length + 2 ∧
      bits.length - pos ≤ sumRangeCov pool.length k + (pool.length + 2 - newCur.length - 2 * k))
    (hnd : (bits ++ blocks.map Prod.snd ++ pool).Nodup)
    (hcur_nd : newCur.Nodup)
    (hcur_sub : ∀ w ∈ newCur, w ∈ bits.take pos ∨ w ∈ blocks.map Prod.snd)
    (s : State) (m : List Bool)
    (hpool : AllZero pool s.basis)
    (hval : AndBlocksRevValid bits blocks.reverse pool.length s.basis) :
    let res := andChain1LvlLoop fuel bits pos blocks newCur pool
    let blks' := res.2.1
    let cur' := res.2.2.1
    let pool' := res.2.2.2
    let s' := run res.1 m s
    List.Perm (blks'.map Prod.snd ++ pool') (blocks.map Prod.snd ++ pool) ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ pool → s'.basis w = s.basis w) ∧
    AllZero pool' s'.basis ∧
    AndBlocksRevValid bits blks'.reverse pool'.length s'.basis ∧
    cur'.Nodup ∧
    (∀ w ∈ cur', w ∈ bits ∨ w ∈ blks'.map Prod.snd) ∧
    cur'.length - 2 ≤ pool'.length ∧
    allBits cur' s'.basis = (allBits newCur s.basis && allBits (bits.drop pos) s.basis) := by
  induction fuel generalizing pos blocks newCur pool s m with
  | zero =>
    have hge : pos = bits.length := by (clear * - hfuel hpos; omega)
    subst hge
    obtain ⟨k, hk1, hk2, _⟩ := hk_ex
    dsimp only [andChain1LvlLoop]
    refine ⟨List.Perm.refl _, rfl, fun _ _ => rfl, hpool, hval, hcur_nd,
      fun w hw => by rcases hcur_sub w hw with h | h; exact Or.inl (List.mem_of_mem_take h); exact Or.inr h,
      by (clear * - hk2; omega), by simp⟩
  | succ f ih =>
    dsimp only [andChain1LvlLoop]
    by_cases hge : pos ≥ bits.length
    · simp only [hge, ↓reduceIte]
      obtain ⟨k, hk1, hk2, _⟩ := hk_ex
      have hdrop : bits.drop pos = [] := List.drop_eq_nil_of_le hge
      refine ⟨List.Perm.refl _, rfl, fun _ _ => rfl, hpool, hval, hcur_nd,
        fun w hw => by rcases hcur_sub w hw with h | h; exact Or.inl (List.mem_of_mem_take h); exact Or.inr h,
        by (clear * - hk2; omega), by simp [hdrop]⟩
    · simp only [hge, ↓reduceIte]
      by_cases hdone : newCur.length + (bits.length - pos) - 2 ≤ pool.length
      · simp only [hdone, ↓reduceIte]
        have hcur'_nd : (newCur ++ bits.drop pos).Nodup := by
          refine List.nodup_append.mpr ⟨hcur_nd, nodup_of_count_le hnd (fun w => by
            have hz3 := count_drop_le bits pos w; simp; (clear * - hz3; omega)), ?_⟩
          intro a ha b hb heq; subst heq
          rcases hcur_sub a ha with ha1 | ha2
          · have hbits_nd : bits.Nodup := nodup_of_count_le hnd (fun w => by simp)
            rw [← List.take_append_drop pos bits] at hbits_nd
            exact not_mem_of_nodup_append_left hbits_nd ha1 hb
          · exact mem_not_mem_of_nodup hnd (fun q => by simp) (List.mem_of_mem_drop hb) ha2
        refine ⟨List.Perm.refl _, rfl, fun _ _ => rfl, hpool, hval, hcur'_nd, ?_, by simp; (clear * - hdone; omega), by simp⟩
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · rcases hcur_sub w hw with h | h
          · exact Or.inl (List.mem_of_mem_take h)
          · exact Or.inr h
        · exact Or.inl (List.mem_of_mem_drop hw)
      · simp only [hdone, ↓reduceIte]
        obtain ⟨k, hk1, hk2, hk3⟩ := hk_ex
        have hk_pos : 1 ≤ k := by
          by_contra h0; push_neg at h0
          have : k = 0 := by (clear * - h0; omega)
          subst this; simp [sumRangeCov] at hk3; (clear * - hdone hge hk3; omega)
        have hpool_pos : 1 ≤ pool.length := by (clear * - hk1 hk_pos; omega)
        set bsz := min (bits.length - pos) (pool.length + 1)
        have hbsz_pos : 1 ≤ bsz := by (clear * - hge; omega)
        obtain ⟨hp1_len, hp1_perm⟩ := alloc1_perm pool hpool_pos
        set outW := (alloc1 pool).1
        set p1 := (alloc1 pool).2
        set blk := slice bits pos (pos + bsz)
        have hblk_len : blk.length = bsz := by
          dsimp only [blk]; rw [slice_length_of_le bits pos (pos + bsz) (by (clear * - hpos; omega))]; (clear * -; omega)
        have hblk_sub : ∀ w ∈ blk, w ∈ bits := fun w hw =>
          List.mem_of_mem_drop (List.mem_of_mem_take hw)
        have hblk_nd : blk.Nodup := nodup_of_count_le hnd (fun w => by
          dsimp only [blk]; have hz4 := count_slice_le bits pos (pos + bsz) w; simp only [List.count_append]; (clear * - hz4; omega))
        have hnd_p1 : (bits ++ blocks.map Prod.snd ++ (outW :: p1)).Nodup :=
          (hp1_perm.symm.append_left _).nodup_iff.mp hnd
        have hnd_flat : (outW :: (blk ++ p1)).Nodup := by
          have hnd_op : (outW :: p1).Nodup := nodup_of_count_le hnd_p1 (fun w => by simp [count_cons_eq]; (clear * -; omega))
          have hnd_bop : (bits ++ (outW :: p1)).Nodup := nodup_of_count_le hnd_p1 (fun w => by simp [count_cons_eq])
          refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hblk_nd, (List.nodup_cons.mp hnd_op).2, ?_⟩⟩
          · intro hm
            rcases List.mem_append.mp hm with hm | hm
            · exact not_mem_of_nodup_append_left hnd_bop (hblk_sub outW hm) (by simp)
            · exact (List.nodup_cons.mp hnd_op).1 hm
          · intro a ha b hb heq; subst heq
            exact not_mem_of_nodup_append_left hnd_bop (hblk_sub a ha) (by simp [hb])
        have hz_p1 : AllZero p1 s.basis := fun w hw => hpool w (hp1_perm.subset (by simp [hw]))
        have hout0 : s.basis outW = false := hpool outW (hp1_perm.subset (by simp))
        obtain ⟨m1, m2, hrun⟩ := run_append2 (andChainFlat blk outW p1).1
          (andChain1LvlLoop f bits (pos + bsz) (blocks ++ [(blk, outW)]) (newCur ++ [outW])
            (andChainFlat blk outW p1).2).1 m s
        rw [hrun]
        obtain ⟨hp2_len, hp2_perm, hs1p, hs1fr, hs1out, hs1pool⟩ :=
          andChainFlat_spec blk outW p1 (by (clear * - hblk_len hp1_len; omega)) hnd_flat s m1 hz_p1
        set p2 := (andChainFlat blk outW p1).2
        set s1 := run (andChainFlat blk outW p1).1 m1 s
        have hs1out_eq : s1.basis outW = allBits blk s.basis := by
          rw [hs1out, hout0, Bool.false_xor]
        have hperm_step : List.Perm ((blocks ++ [(blk, outW)]).map Prod.snd ++ p2)
            (blocks.map Prod.snd ++ pool) := by
          simp only [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
          exact ((hp2_perm.cons outW).trans hp1_perm).append_left _
        have hnd_next : (bits ++ (blocks ++ [(blk, outW)]).map Prod.snd ++ p2).Nodup := by
          have hpa : List.Perm (bits ++ (blocks ++ [(blk, outW)]).map Prod.snd ++ p2)
              (bits ++ blocks.map Prod.snd ++ pool) := by
            simpa [List.append_assoc] using hperm_step.append_left bits
          exact hpa.nodup_iff.mpr hnd
        have hk_next : ∃ k' : Nat, k' ≤ p2.length ∧ (newCur ++ [outW]).length + 2 * k' ≤ p2.length + 2 ∧
            bits.length - (pos + bsz) ≤ sumRangeCov p2.length k' + (p2.length + 2 - (newCur ++ [outW]).length - 2 * k') := by
          refine ⟨k - 1, by simp [hp2_len, hp1_len]; (clear * - hk1; omega), by simp [hp2_len, hp1_len]; (clear * - hk2 hk_pos; omega), ?_⟩
          by_cases hrem : bits.length - pos ≤ pool.length + 1
          · have : bits.length - (pos + bsz) = 0 := by (clear * - hrem; omega)
            (clear * - hrem; omega)
          · have hbsz_eq : bsz = pool.length + 1 := by (clear * - hrem; omega)
            have hsh := sumRangeCov_succ_shift pool.length (k - 1) (by (clear * - hk1; omega))
            rw [Nat.sub_add_cancel hk_pos] at hsh
            simp only [hp2_len, hp1_len, List.length_append, List.length_singleton]
            (clear * - hk3 hk_pos hsh; omega)
        have hcur_next_nd : (newCur ++ [outW]).Nodup := by
          refine List.nodup_append.mpr ⟨hcur_nd, List.nodup_singleton outW, ?_⟩
          intro a ha b hb heq
          simp only [List.mem_singleton] at hb; subst hb; subst heq
          rcases hcur_sub outW ha with h | h
          · exact ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) (List.mem_of_mem_take h) rfl
          · exact ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) h rfl
        have hcur_next_sub : ∀ w ∈ newCur ++ [outW],
            w ∈ bits.take (pos + bsz) ∨ w ∈ (blocks ++ [(blk, outW)]).map Prod.snd := by
          intro w hw
          rcases List.mem_append.mp hw with hw | hw
          · rcases hcur_sub w hw with h | h
            · left
              have htk : bits.take (pos + bsz) = bits.take pos ++ slice bits pos (pos + bsz) := by
                have := slice_split bits 0 pos (pos + bsz) (Nat.zero_le _) (by (clear * -; omega))
                simpa [slice] using this
              rw [htk]; exact List.mem_append_left _ h
            · right; simp [h]
          · simp only [List.mem_singleton] at hw; subst hw; right; simp
        have hval_next : AndBlocksRevValid bits (blocks ++ [(blk, outW)]).reverse p2.length s1.basis := by
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, AndBlocksRevValid]
          have hbits_s1 : ∀ w ∈ bits, s1.basis w = s.basis w := fun w hw =>
            hs1fr w (ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
          have houts_s1 : ∀ w ∈ blocks.reverse.map Prod.snd, s1.basis w = s.basis w := fun w hw => by
            have hw' : w ∈ blocks.map Prod.snd := by simpa using hw
            exact hs1fr w (ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw')
          refine ⟨hblk_sub, hblk_nd, by (clear * - hblk_len hp1_len hp2_len; omega), ?_, ?_⟩
          · rw [hs1out_eq]; exact allBits_congr blk s.basis s1.basis (fun w hw => (hbits_s1 w (hblk_sub w hw)).symm)
          · rw [show p2.length + 1 = pool.length by (clear * - hk1 hk_pos hp1_len hp2_len; omega)]
            exact hval.congr hbits_s1 houts_s1
        obtain ⟨hperm_fin, hs2p, hs2fr, hs2pool, hs2val, hs2cnd, hs2csub, hs2clen, hs2all⟩ :=
          ih (pos + bsz) (blocks ++ [(blk, outW)]) (newCur ++ [outW]) p2
            (by (clear * - hpos; omega)) (by (clear * - hfuel; omega)) hk_next hnd_next hcur_next_nd hcur_next_sub s1 m2 hs1pool hval_next
        refine ⟨hperm_fin.trans hperm_step, by rw [hs2p, hs1p], ?_, hs2pool, hs2val, hs2cnd, hs2csub, hs2clen, ?_⟩
        · intro w hw
          have hwp2 : w ∉ p2 := fun hm => hw (hp1_perm.subset (by simp [hp2_perm.subset hm]))
          have hwout : w ≠ outW := fun heq => hw (hp1_perm.subset (by simp [heq]))
          rw [hs2fr w hwp2, hs1fr w hwout]
        · rw [hs2all]
          have hcur_eq : allBits newCur s1.basis = allBits newCur s.basis :=
            allBits_congr newCur s1.basis s.basis (fun w hw => by
              have hne : w ≠ outW := fun heq => by
                rcases hcur_sub w hw with h | h
                · exact ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) (List.mem_of_mem_take h) heq
                · exact ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) h heq
              exact hs1fr w hne)
          have hdrop_eq : allBits (bits.drop (pos + bsz)) s1.basis = allBits (bits.drop (pos + bsz)) s.basis :=
            allBits_congr _ _ _ (fun w hw =>
              hs1fr w (ne_of_mem_not_mem hnd_p1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) (List.mem_of_mem_drop hw)))
          have hdrop_split : bits.drop pos = blk ++ bits.drop (pos + bsz) := by
            have := List.take_append_drop bsz (bits.drop pos)
            rw [List.drop_drop] at this
            simpa only [blk, slice, Nat.add_sub_cancel_left] using this.symm
          rw [hdrop_split]
          simp [hcur_eq, hdrop_eq, hs1out_eq, Bool.and_assoc]

/-- State validity invariant for `AndChainState` returned by `andChainKbank`. -/
def AndChainValid (bits : List Wire) (poolInit poolOut : Pool) (st : AndChainState) (b : BasisState) : Prop :=
  match st with
  | .flat bs =>
      bs = bits ∧ List.Perm poolOut poolInit ∧ AllZero poolOut b ∧ bs.length - 2 ≤ poolOut.length
  | .clean bs =>
      bs = bits ∧ List.Perm poolOut poolInit ∧ AllZero poolOut b
  | .oneLvl blocks newCur =>
      let outs := blocks.map Prod.snd
      List.Perm (outs ++ poolOut) poolInit ∧
      AllZero poolOut b ∧
      AndBlocksRevValid bits blocks.reverse poolOut.length b ∧
      newCur.Nodup ∧ (∀ w ∈ newCur, w ∈ bits ∨ w ∈ outs) ∧
      newCur.length - 2 ≤ poolOut.length ∧
      allBits newCur b = allBits bits b

theorem AndChainValid.congr {bits : List Wire} {poolInit poolOut : Pool} {st : AndChainState}
    {b1 b2 : BasisState} (h : AndChainValid bits poolInit poolOut st b1)
    (hbits : ∀ w ∈ bits, b2 w = b1 w)
    (hpool : ∀ w ∈ poolInit, b2 w = b1 w) :
    AndChainValid bits poolInit poolOut st b2 := by
  cases st with
  | flat bs =>
    obtain ⟨rfl, hperm, hz, hcap⟩ := h
    exact ⟨rfl, hperm, hz.congr (fun w hw => hpool w (hperm.subset hw)), hcap⟩
  | clean bs =>
    obtain ⟨rfl, hperm, hz⟩ := h
    exact ⟨rfl, hperm, hz.congr (fun w hw => hpool w (hperm.subset hw))⟩
  | oneLvl blocks newCur =>
    obtain ⟨hperm, hz, hrev, hcnd, hcsub, hclen, hall⟩ := h
    have houts : ∀ w ∈ blocks.reverse.map Prod.snd, b2 w = b1 w := fun w hw => by
      have hw' : w ∈ blocks.map Prod.snd := by simpa using hw
      exact hpool w (hperm.subset (by simp [hw']))
    refine ⟨hperm, hz.congr (fun w hw => hpool w (hperm.subset (by simp [hw]))),
      hrev.congr hbits houts, hcnd, hcsub, hclen, ?_⟩
    rw [allBits_congr newCur b2 b1 (fun w hw => by
      rcases hcsub w hw with h1 | h2
      · exact hbits w h1
      · exact hpool w (hperm.subset (by simp [h2]))),
      hall, allBits_congr bits b1 b2 (fun w hw => (hbits w hw).symm)]

theorem andChainKbankUnblocks_spec (bits : List Wire) (poolInit poolOut : Pool) (st : AndChainState)
    (hnd : (bits ++ poolInit).Nodup)
    (s : State) (m : List Bool)
    (hval : AndChainValid bits poolInit poolOut st s.basis) :
    let res := andChainKbankUnblocks st poolOut
    let s' := run res.1 m s
    List.Perm res.2 poolInit ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ poolInit → s'.basis w = s.basis w) ∧
    AllZero res.2 s'.basis := by
  cases st with
  | flat bs =>
    obtain ⟨rfl, hperm, hz, _⟩ := hval
    exact ⟨hperm, rfl, fun _ _ => rfl, hz⟩
  | clean bs =>
    obtain ⟨rfl, hperm, hz⟩ := hval
    exact ⟨hperm, rfl, fun _ _ => rfl, hz⟩
  | oneLvl blocks newCur =>
    obtain ⟨hperm, hz, hrev, _, _, _, _⟩ := hval
    dsimp only [andChainKbankUnblocks]
    have hperm_rev : List.Perm (blocks.reverse.map Prod.snd ++ poolOut) poolInit := by
      have hr : List.Perm (blocks.reverse.map Prod.snd) (blocks.map Prod.snd) :=
        (List.reverse_perm blocks).map Prod.snd
      exact (hr.append_right poolOut).trans hperm
    have hnd_u : (bits ++ blocks.reverse.map Prod.snd ++ poolOut).Nodup := by
      have hpa : List.Perm (bits ++ blocks.reverse.map Prod.snd ++ poolOut) (bits ++ poolInit) := by
        simpa [List.append_assoc] using hperm_rev.append_left bits
      exact hpa.nodup_iff.mpr hnd
    obtain ⟨_, hfin_perm, hp, hfr, hfin_z⟩ :=
      andChainUnblocksLoop_spec bits blocks.reverse poolOut hnd_u s m hz hrev
    refine ⟨hfin_perm.trans hperm_rev, hp, fun w hw => ?_, hfin_z⟩
    have hnot : w ∉ blocks.reverse.map Prod.snd := fun hm => hw (hperm_rev.subset (List.mem_append_left _ hm))
    exact hfr w hnot

theorem andChainKbankAux_spec (fuel : Nat) (bits : List Wire) (target : Wire) (pool : Pool)
    (hfits : andChainFits fuel bits.length pool.length)
    (hnd : (target :: (bits ++ pool)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := andChainKbankAux fuel bits target pool
    let s' := run res.1 m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ target :: pool → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ allBits bits s.basis) ∧
    AndChainValid bits pool res.2.2 res.2.1 s'.basis := by
  induction fuel generalizing bits target pool s m with
  | zero => cases hfits
  | succ f ih =>
    dsimp only [andChainKbankAux]
    by_cases hflat : bits.length - 2 ≤ pool.length
    · simp only [hflat, ↓reduceIte]
      obtain ⟨hplen, hperm, hp, hfr, ht, hz⟩ := andChainFlat_spec bits target pool hflat hnd s m hpool
      refine ⟨hp, fun w hw => hfr w (fun heq => hw (by simp [heq])), ht, rfl, hperm, hz, by (clear * - hflat hplen; omega)⟩
    · simp only [hflat, ↓reduceIte]
      set kMax := (pool.length + 2) / 2
      set maxCov := sumRangeCov pool.length kMax
      by_cases h1lvl : kMax ≥ 1 ∧ bits.length ≤ maxCov + (pool.length + 2 - 2 * kMax)
      · have h1b : (decide (kMax ≥ 1) && decide (bits.length ≤ maxCov + (pool.length + 2 - 2 * kMax))) = true := by
          simp [h1lvl]
        simp only [h1b, ↓reduceIte]
        have hpool_pos : 1 ≤ pool.length := by
          by_contra h0; push_neg at h0
          have : pool.length = 0 := by (clear * - h0; omega)
          rw [this] at hflat h1lvl
          have hk1 : kMax = 1 := by simp [kMax, this]
          have hm1 : maxCov = 1 := by simp [maxCov, hk1, this, sumRangeCov]
          (clear * - h1lvl hflat hm1; omega)
        have hk_le : kMax ≤ pool.length := by (clear * - hpool_pos; omega)
        obtain ⟨m1, m2, hrun⟩ := run_append2 (andChain1LvlLoop bits.length bits 0 [] [] pool).1
          (andChainFlat (andChain1LvlLoop bits.length bits 0 [] [] pool).2.2.1 target
            (andChain1LvlLoop bits.length bits 0 [] [] pool).2.2.2).1 m s
        rw [hrun]
        have hnd_bp : (bits ++ ([] : List (List Wire × Wire)).map Prod.snd ++ pool).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq])
        obtain ⟨hperm1, hs1p, hs1fr, hs1pool, hs1val, hs1cnd, hs1csub, hs1clen, hs1all⟩ :=
          andChain1LvlLoop_spec bits.length bits 0 [] [] pool (Nat.zero_le _) (by (clear * -; omega))
            ⟨kMax, hk_le, by simp; (clear * -; omega), by simpa using h1lvl.2⟩
            hnd_bp List.nodup_nil (fun _ h => by cases h) s m1 hpool trivial
        set blks := (andChain1LvlLoop bits.length bits 0 [] [] pool).2.1
        set newCur := (andChain1LvlLoop bits.length bits 0 [] [] pool).2.2.1
        set p1 := (andChain1LvlLoop bits.length bits 0 [] [] pool).2.2.2
        set s1 := run (andChain1LvlLoop bits.length bits 0 [] [] pool).1 m1 s
        simp only [List.map_nil, List.nil_append] at hperm1
        have hnd_tbp1 : (target :: (bits ++ blks.map Prod.snd ++ p1)).Nodup := by
          have hp_all : List.Perm (target :: (bits ++ blks.map Prod.snd ++ p1)) (target :: (bits ++ pool)) := by
            have := (hperm1.append_left bits).cons target
            simpa [List.append_assoc] using this
          exact hp_all.nodup_iff.mpr hnd
        have hnd_flat : (target :: (newCur ++ p1)).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hs1cnd,
            nodup_of_count_le hnd_tbp1 (fun w => by simp [count_cons_eq]; (clear * -; omega)), ?_⟩⟩
          · intro hm
            rcases List.mem_append.mp hm with hm | hm
            · rcases hs1csub target hm with h | h
              · exact (List.nodup_cons.mp hnd_tbp1).1 (by simp [h])
              · exact (List.nodup_cons.mp hnd_tbp1).1 (by simp [h])
            · exact (List.nodup_cons.mp hnd_tbp1).1 (by simp [hm])
          · intro a ha b hb heq; subst heq
            rcases hs1csub a ha with h | h
            · exact mem_not_mem_of_nodup hnd_tbp1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) h hb
            · exact mem_not_mem_of_nodup hnd_tbp1 (fun q => by simp [count_cons_eq]; (clear * -; omega)) h hb
        obtain ⟨hp2_len, hp2_perm, hs2p, hs2fr, hs2t, hs2pool⟩ :=
          andChainFlat_spec newCur target p1 hs1clen hnd_flat s1 m2 hs1pool
        set p2 := (andChainFlat newCur target p1).2
        set s2 := run (andChainFlat newCur target p1).1 m2 s1
        have ht_not_pool : target ∉ pool := fun hm => (List.nodup_cons.mp hnd).1 (by simp [hm])
        have hs1t : s1.basis target = s.basis target := hs1fr target ht_not_pool
        refine ⟨by rw [hs2p, hs1p], ?_, ?_, ?_⟩
        · intro w hw
          have hwt : w ≠ target := fun heq => hw (by simp [heq])
          have hwp : w ∉ pool := fun hm => hw (by simp [hm])
          rw [hs2fr w hwt, hs1fr w hwp]
        · rw [hs2t, hs1t, hs1all]; simp
        · refine ⟨(hp2_perm.append_left _).trans hperm1, hs2pool, ?_, hs1cnd, hs1csub, by (clear * - hp2_len hs1clen; omega), ?_⟩
          · rw [hp2_len]
            refine hs1val.congr (fun w hw => hs2fr w (fun heq => (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw])))
              (fun w hw => hs2fr w (fun heq => (List.nodup_cons.mp hnd_tbp1).1 (by
                have hw' : w ∈ blks.map Prod.snd := by simpa using hw
                subst heq; simp [hw'])))
          · have hnc_eq : allBits newCur s2.basis = allBits newCur s1.basis :=
              allBits_congr _ _ _ (fun w hw => hs2fr w (fun heq => (List.nodup_cons.mp hnd_flat).1 (by subst heq; simp [hw])))
            have hbi_eq : allBits bits s2.basis = allBits bits s.basis :=
              allBits_congr _ _ _ (fun w hw => by
                have hwt : w ≠ target := fun heq => (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw])
                have hwp : w ∉ pool := mem_not_mem_of_nodup hnd (fun q => by simp [count_cons_eq]) hw
                rw [hs2fr w hwt, hs1fr w hwp])
            rw [hnc_eq, hbi_eq, hs1all]; simp
      · have h1b : (decide (kMax ≥ 1) && decide (bits.length ≤ maxCov + (pool.length + 2 - 2 * kMax))) = false := by
          by_cases h1 : kMax ≥ 1
          · have h2 : ¬ (bits.length ≤ maxCov + (pool.length + 2 - 2 * kMax)) := fun h => h1lvl ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        simp only [h1b, Bool.false_eq_true, ↓reduceIte]
        have hrec : 1 ≤ pool.length ∧ 2 ≤ bits.length ∧
            andChainFits f (bits.length / 2) (pool.length - 1) ∧
            andChainFits f (bits.length - bits.length / 2 + 1) (pool.length - 1) := by
          unfold andChainFits at hfits
          rcases hfits with h | h | h
          · exact absurd h hflat
          · exact absurd h h1lvl
          · exact h
        obtain ⟨hpool_pos, hn2, hfitL, hfitR⟩ := hrec
        set mid := bits.length / 2
        obtain ⟨hp1_len, hp1_perm⟩ := alloc1_perm pool hpool_pos
        set mb := (alloc1 pool).1
        set p1 := (alloc1 pool).2
        have hnd_p1 : (target :: (bits ++ (mb :: p1))).Nodup :=
          ((hp1_perm.symm.append_left bits).cons target).nodup_iff.mp hnd
        have hz_p1 : AllZero p1 s.basis := fun w hw => hpool w (hp1_perm.subset (by simp [hw]))
        have hmb0 : s.basis mb = false := hpool mb (hp1_perm.subset (by simp))
        have hL_len : (bits.take mid).length = mid := by simp; (clear * -; omega)
        have hR_len : (mb :: bits.drop mid).length = bits.length - mid + 1 := by simp
        set rL := andChainKbankAux f (bits.take mid) mb p1
        set rLU := andChainKbankUnblocks rL.2.1 rL.2.2
        set rR := andChainKbankAux f (mb :: bits.drop mid) target rLU.2
        set rRU := andChainKbankUnblocks rR.2.1 rR.2.2
        set rL2 := andChainKbankAux f (bits.take mid) mb rRU.2
        set rL2U := andChainKbankUnblocks rL2.2.1 rL2.2.2
        obtain ⟨m1, m2, m3, m4, m5, m6, hrun⟩ : ∃ m1 m2 m3 m4 m5 m6,
            run (rL.1 ++ rLU.1 ++ rR.1 ++ rRU.1 ++ rL2.1 ++ rL2U.1) m s =
              run rL2U.1 m6 (run rL2.1 m5 (run rRU.1 m4 (run rR.1 m3 (run rLU.1 m2 (run rL.1 m1 s))))) := by
          obtain ⟨ma, m6, ha⟩ := run_append2 (rL.1 ++ rLU.1 ++ rR.1 ++ rRU.1 ++ rL2.1) rL2U.1 m s
          obtain ⟨m1, m2, m3, m4, m5, hb⟩ := run_append5 rL.1 rLU.1 rR.1 rRU.1 rL2.1 ma s
          exact ⟨m1, m2, m3, m4, m5, m6, by rw [ha, hb]⟩
        rw [hrun]
        -- Step 1: rL
        have hnd_L : (mb :: (bits.take mid ++ p1)).Nodup := nodup_of_count_le hnd_p1 (fun w => by
          have hz5 := count_take_le bits mid w; simp [count_cons_eq]; (clear * - hz5; omega))
        obtain ⟨hs1p, hs1fr, hs1mb, hs1val⟩ :=
          ih (bits.take mid) mb p1 (by rw [hL_len, hp1_len]; exact hfitL) hnd_L s m1 hz_p1
        set s1 := run rL.1 m1 s
        -- Step 2: rLU
        have hnd_LU : (bits.take mid ++ p1).Nodup := nodup_of_count_le hnd_L (fun w => by simp [count_cons_eq])
        obtain ⟨hperm2, hs2p, hs2fr, hs2pool⟩ :=
          andChainKbankUnblocks_spec (bits.take mid) p1 rL.2.2 rL.2.1 hnd_LU s1 m2 hs1val
        set s2 := run rLU.1 m2 s1
        have hmb_not_p1 : mb ∉ p1 := not_mem_of_nodup_count hnd_p1 (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have ht_not_mbp1 : target ∉ mb :: p1 := not_mem_of_nodup_count hnd_p1 (fun w => by simp [count_cons_eq])
        have hbits_not_mbp1 : ∀ w ∈ bits, w ∉ mb :: p1 := fun w hw hm =>
          mem_not_mem_of_nodup hnd_p1 (fun q => by simp [count_cons_eq]) hw hm
        have hs2mb : s2.basis mb = allBits (bits.take mid) s.basis := by
          rw [hs2fr mb hmb_not_p1, hs1mb, hmb0, Bool.false_xor]
        have hs2t : s2.basis target = s.basis target := by
          rw [hs2fr target (fun hm => ht_not_mbp1 (by simp [hm])), hs1fr target ht_not_mbp1]
        have hs2bits : ∀ w ∈ bits, s2.basis w = s.basis w := fun w hw => by
          rw [hs2fr w (fun hm => hbits_not_mbp1 w hw (by simp [hm])), hs1fr w (hbits_not_mbp1 w hw)]
        -- Step 3: rR
        have hnd_R : (target :: ((mb :: bits.drop mid) ++ rLU.2)).Nodup := by
          have hp2 : List.Perm (target :: ((mb :: bits.drop mid) ++ rLU.2))
              (target :: (bits.drop mid ++ (mb :: p1))) := by
            have h1 : List.Perm ((mb :: bits.drop mid) ++ p1) (bits.drop mid ++ (mb :: p1)) :=
              List.perm_middle.symm
            have h2 := hperm2.append_left (mb :: bits.drop mid)
            exact (h2.trans h1).cons target
          exact hp2.nodup_iff.mpr (nodup_of_count_le hnd_p1 (fun w => by
            have hz6 := count_drop_le bits mid w; simp [count_cons_eq]; (clear * - hz6; omega)))
        obtain ⟨hs3p, hs3fr, hs3t, hs3val⟩ :=
          ih (mb :: bits.drop mid) target rLU.2
            (by rw [hR_len, hperm2.length_eq, hp1_len]; exact hfitR) hnd_R s2 m3 hs2pool
        set s3 := run rR.1 m3 s2
        -- Step 4: rRU
        have hnd_RU : ((mb :: bits.drop mid) ++ rLU.2).Nodup :=
          nodup_of_count_le hnd_R (fun w => by simp [count_cons_eq])
        obtain ⟨hperm4, hs4p, hs4fr, hs4pool⟩ :=
          andChainKbankUnblocks_spec (mb :: bits.drop mid) rLU.2 rR.2.2 rR.2.1 hnd_RU s3 m4 hs3val
        set s4 := run rRU.1 m4 s3
        have hperm4_p1 : List.Perm rRU.2 p1 := hperm4.trans hperm2
        have hmb_not_rLU : mb ∉ rLU.2 := fun hm => hmb_not_p1 (hperm2.subset hm)
        have hmb_not_t_rLU : mb ∉ target :: rLU.2 := fun hm => by
          rcases List.mem_cons.mp hm with heq | hm
          · exact ht_not_mbp1 (by simp [heq])
          · exact hmb_not_rLU hm
        have hs4mb : s4.basis mb = allBits (bits.take mid) s.basis := by
          rw [hs4fr mb hmb_not_rLU, hs3fr mb hmb_not_t_rLU, hs2mb]
        have hs4t : s4.basis target = (s.basis target ^^ allBits bits s.basis) := by
          have ht_not_rLU : target ∉ rLU.2 := fun hm => ht_not_mbp1 (by simp [hperm2.subset hm])
          rw [hs4fr target ht_not_rLU, hs3t, hs2t]
          have hdrop_eq : allBits (bits.drop mid) s2.basis = allBits (bits.drop mid) s.basis :=
            allBits_congr _ _ _ (fun w hw => hs2bits w (List.mem_of_mem_drop hw))
          rw [allBits_cons, hs2mb, hdrop_eq, ← allBits_append, List.take_append_drop]
        have hs4bits : ∀ w ∈ bits, s4.basis w = s.basis w := fun w hw => by
          have hw_not_rLU : w ∉ rLU.2 := fun hm => hbits_not_mbp1 w hw (by simp [hperm2.subset hm])
          have hw_not_trLU : w ∉ target :: rLU.2 := fun hm => by
            rcases List.mem_cons.mp hm with heq | hm
            · exact (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw])
            · exact hw_not_rLU hm
          rw [hs4fr w hw_not_rLU, hs3fr w hw_not_trLU, hs2bits w hw]
        -- Step 5: rL2
        have hnd_L2 : (mb :: (bits.take mid ++ rRU.2)).Nodup :=
          ((hperm4_p1.append_left (bits.take mid)).cons mb).nodup_iff.mpr hnd_L
        obtain ⟨hs5p, hs5fr, hs5mb, hs5val⟩ :=
          ih (bits.take mid) mb rRU.2
            (by rw [hL_len, hperm4_p1.length_eq, hp1_len]; exact hfitL) hnd_L2 s4 m5 hs4pool
        set s5 := run rL2.1 m5 s4
        -- Step 6: rL2U
        have hnd_L2U : (bits.take mid ++ rRU.2).Nodup :=
          nodup_of_count_le hnd_L2 (fun w => by simp [count_cons_eq])
        obtain ⟨hperm6, hs6p, hs6fr, hs6pool⟩ :=
          andChainKbankUnblocks_spec (bits.take mid) rRU.2 rL2.2.2 rL2.2.1 hnd_L2U s5 m6 hs5val
        set s6 := run rL2U.1 m6 s5
        have hperm6_p1 : List.Perm rL2U.2 p1 := hperm6.trans hperm4_p1
        have hmb_not_rRU : mb ∉ rRU.2 := fun hm => hmb_not_p1 (hperm4_p1.subset hm)
        have ht_not_mbrRU : target ∉ mb :: rRU.2 := fun hm => by
          rcases List.mem_cons.mp hm with heq | hm
          · exact ht_not_mbp1 (by simp [heq])
          · exact ht_not_mbp1 (by simp [hperm4_p1.subset hm])
        have hs6mb0 : s6.basis mb = false := by
          rw [hs6fr mb hmb_not_rRU, hs5mb, hs4mb]
          have htk_eq : allBits (bits.take mid) s4.basis = allBits (bits.take mid) s.basis :=
            allBits_congr _ _ _ (fun w hw => hs4bits w (List.mem_of_mem_take hw))
          rw [htk_eq, Bool.xor_self]
        refine ⟨by rw [hs6p, hs5p, hs4p, hs3p, hs2p, hs1p], ?_, ?_,
          rfl, (hperm6_p1.cons mb).trans hp1_perm, AllZero.cons hs6mb0 hs6pool⟩
        · intro w hw
          have hwt : w ≠ target := fun heq => hw (by simp [heq])
          have hwp : w ∉ pool := fun hm => hw (by simp [hm])
          have hw_mb : w ≠ mb := fun heq => hwp (hp1_perm.subset (by simp [heq]))
          have hw_p1 : w ∉ p1 := fun hm => hwp (hp1_perm.subset (by simp [hm]))
          have hw_rLU : w ∉ rLU.2 := fun hm => hw_p1 (hperm2.subset hm)
          have hw_rRU : w ∉ rRU.2 := fun hm => hw_p1 (hperm4_p1.subset hm)
          rw [hs6fr w hw_rRU, hs5fr w (by simp [hw_mb, hw_rRU]),
            hs4fr w hw_rLU, hs3fr w (by simp [hwt, hw_rLU]),
            hs2fr w hw_p1, hs1fr w (by simp [hw_mb, hw_p1])]
        · rw [hs6fr target (fun hm => ht_not_mbrRU (by simp [hm])), hs5fr target ht_not_mbrRU, hs4t]

theorem andChainKbank_spec (bits : List Wire) (target : Wire) (pool : Pool)
    (hfits : andChainFits (bits.length + 1) bits.length pool.length)
    (hnd : (target :: (bits ++ pool)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := andChainKbank bits target pool
    let s' := run res.1 m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ target :: pool → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ allBits bits s.basis) ∧
    AndChainValid bits pool res.2.2 res.2.1 s'.basis :=
  andChainKbankAux_spec (bits.length + 1) bits target pool hfits hnd s m hpool

theorem andChainKbankRev_spec (bits : List Wire) (target : Wire) (poolInit poolOut : Pool) (st : AndChainState)
    (hfits : ∀ bs, st = .clean bs → andChainFits (bits.length + 1) bits.length poolInit.length)
    (hnd : (target :: (bits ++ poolInit)).Nodup)
    (s : State) (m : List Bool)
    (hval : AndChainValid bits poolInit poolOut st s.basis) :
    let res := andChainKbankRev st target poolOut
    let s' := run res.1 m s
    List.Perm res.2 poolInit ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ target :: poolInit → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ allBits bits s.basis) ∧
    AllZero res.2 s'.basis := by
  cases st with
  | flat bs =>
    obtain ⟨rfl, hperm, hz, hcap⟩ := hval
    dsimp only [andChainKbankRev]
    have hnd_f : (target :: (bs ++ poolOut)).Nodup :=
      ((hperm.symm.append_left bs).cons target).nodup_iff.mp hnd
    obtain ⟨_, hp_perm, hp, hfr, ht, hzf⟩ := andChainFlat_spec bs target poolOut hcap hnd_f s m hz
    exact ⟨hp_perm.trans hperm, hp, fun w hw => hfr w (fun heq => hw (by simp [heq])), ht, hzf⟩
  | oneLvl blocks newCur =>
    obtain ⟨hperm, hz, hrev, hcnd, hcsub, hclen, hall⟩ := hval
    dsimp only [andChainKbankRev]
    obtain ⟨m1, m2, hrun⟩ := run_append2 (andChainFlat newCur target poolOut).1
      (andChainUnblocksLoop blocks.reverse (andChainFlat newCur target poolOut).2).1 m s
    rw [hrun]
    have hnd_all : (target :: (bits ++ blocks.map Prod.snd ++ poolOut)).Nodup := by
      have hp_a : List.Perm (target :: (bits ++ blocks.map Prod.snd ++ poolOut))
          (target :: (bits ++ poolInit)) := by
        simpa [List.append_assoc] using (hperm.append_left bits).cons target
      exact hp_a.nodup_iff.mpr hnd
    have hnd_flat : (target :: (newCur ++ poolOut)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hcnd,
        nodup_of_count_le hnd_all (fun w => by simp [count_cons_eq]; (clear * -; omega)), ?_⟩⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases hcsub target hm with h | h
          · exact (List.nodup_cons.mp hnd_all).1 (by simp [h])
          · exact (List.nodup_cons.mp hnd_all).1 (by simp [h])
        · exact (List.nodup_cons.mp hnd_all).1 (by simp [hm])
      · intro a ha b hb heq; subst heq
        rcases hcsub a ha with h | h
        · exact mem_not_mem_of_nodup hnd_all (fun q => by simp [count_cons_eq]; (clear * -; omega)) h hb
        · exact mem_not_mem_of_nodup hnd_all (fun q => by simp [count_cons_eq]; (clear * -; omega)) h hb
    obtain ⟨hp1_len, hp1_perm, hs1p, hs1fr, hs1t, hs1pool⟩ :=
      andChainFlat_spec newCur target poolOut hclen hnd_flat s m1 hz
    set p1 := (andChainFlat newCur target poolOut).2
    set s1 := run (andChainFlat newCur target poolOut).1 m1 s
    have hperm_rev : List.Perm (blocks.reverse.map Prod.snd ++ p1) poolInit := by
      have hr : List.Perm (blocks.reverse.map Prod.snd) (blocks.map Prod.snd) :=
        (List.reverse_perm blocks).map Prod.snd
      exact (hr.append hp1_perm).trans hperm
    have hnd_u : (bits ++ blocks.reverse.map Prod.snd ++ p1).Nodup := by
      have hp_u : List.Perm (bits ++ blocks.reverse.map Prod.snd ++ p1) (bits ++ poolInit) := by
        simpa [List.append_assoc] using hperm_rev.append_left bits
      exact hp_u.nodup_iff.mpr (nodup_of_count_le hnd (fun w => by simp [count_cons_eq]))
    have hrev1 : AndBlocksRevValid bits blocks.reverse p1.length s1.basis := by
      rw [hp1_len]
      exact hrev.congr
        (fun w hw => hs1fr w (fun heq => (List.nodup_cons.mp hnd).1 (by subst heq; simp [hw])))
        (fun w hw => hs1fr w (fun heq => (List.nodup_cons.mp hnd_all).1 (by
          have hw' : w ∈ blocks.map Prod.snd := by simpa using hw
          subst heq; simp [hw'])))
    obtain ⟨_, hperm2, hs2p, hs2fr, hs2pool⟩ :=
      andChainUnblocksLoop_spec bits blocks.reverse p1 hnd_u s1 m2 hs1pool hrev1
    refine ⟨hperm2.trans hperm_rev, by rw [hs2p, hs1p], ?_, ?_, hs2pool⟩
    · intro w hw
      have hwt : w ≠ target := fun heq => hw (by simp [heq])
      have hnot : w ∉ blocks.reverse.map Prod.snd := fun hm => hw (by simp [hperm_rev.subset (List.mem_append_left _ hm)])
      rw [hs2fr w hnot, hs1fr w hwt]
    · have ht_not : target ∉ blocks.reverse.map Prod.snd := fun hm =>
        (List.nodup_cons.mp hnd).1 (by simp [hperm_rev.subset (List.mem_append_left _ hm)])
      rw [hs2fr target ht_not, hs1t, hall]
  | clean bs =>
    obtain ⟨rfl, hperm, hz⟩ := hval
    dsimp only [andChainKbankRev]
    have hnd_c : (target :: (bs ++ poolOut)).Nodup :=
      ((hperm.symm.append_left bs).cons target).nodup_iff.mp hnd
    have hfit_c : andChainFits (bs.length + 1) bs.length poolOut.length := by
      rw [hperm.length_eq]; exact hfits bs rfl
    obtain ⟨m1, m2, hrun⟩ := run_append2 (andChainKbank bs target poolOut).1
      (andChainKbankUnblocks (andChainKbank bs target poolOut).2.1
        (andChainKbank bs target poolOut).2.2).1 m s
    rw [hrun]
    obtain ⟨hs1p, hs1fr, hs1t, hs1val⟩ := andChainKbank_spec bs target poolOut hfit_c hnd_c s m1 hz
    set s1 := run (andChainKbank bs target poolOut).1 m1 s
    have hnd_u : (bs ++ poolOut).Nodup := nodup_of_count_le hnd_c (fun w => by simp [count_cons_eq])
    obtain ⟨hperm2, hs2p, hs2fr, hs2pool⟩ :=
      andChainKbankUnblocks_spec bs poolOut _ _ hnd_u s1 m2 hs1val
    have ht_not_po : target ∉ poolOut := fun hm => (List.nodup_cons.mp hnd_c).1 (by simp [hm])
    refine ⟨hperm2.trans hperm, by rw [hs2p, hs1p], ?_, ?_, hs2pool⟩
    · intro w hw
      have hwt : w ≠ target := fun heq => hw (by simp [heq])
      have hwpo : w ∉ poolOut := fun hm => hw (by simp [hperm.subset hm])
      rw [hs2fr w hwpo, hs1fr w (by simp [hwt, hwpo])]
    · rw [hs2fr target ht_not_po, hs1t]

/-! ## Section 5C: `dec1BankFwd`, `uncompDec1Bout`, `dec1Kbank` -/

private theorem dec1_bit_step_arith (b0 bin0 : Bool) (Rhi M : Nat) (hR : Rhi < M) :
    (b0 ^^ bin0).toNat + 2 * ((M + Rhi - (bin0 && !b0).toNat) % M) =
      (2 * M + (b0.toNat + 2 * Rhi) - bin0.toNat) % (2 * M) ∧
    (bin0 && !b0 && decide (Rhi = 0)) = (bin0 && decide (b0.toNat + 2 * Rhi = 0)) := by
  cases bin0
  · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hR, Nat.mod_eq_of_lt (show b0.toNat + 2 * Rhi < 2 * M by cases b0 <;> simp <;> (clear * - hR; omega))]
  · cases b0
    · simp only [Bool.false_xor, Bool.true_and, Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.zero_add]
      by_cases h0 : Rhi = 0
      · subst h0
        have h1 : (M + 0 - 1) % M = M - 1 := Nat.mod_eq_of_lt (by (clear * - hR; omega))
        have h2 : (2 * M + 0 - 1) % (2 * M) = 2 * M - 1 := Nat.mod_eq_of_lt (by (clear * - hR; omega))
        rw [h1, h2]; exact ⟨by (clear * - hR; omega), rfl⟩
      · have h1 : (M + Rhi - 1) % M = Rhi - 1 := by
          rw [show M + Rhi - 1 = (Rhi - 1) + M by (clear * - h0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hR; omega))]
        have h2 : (2 * M + 2 * Rhi - 1) % (2 * M) = 2 * Rhi - 1 := by
          rw [show 2 * M + 2 * Rhi - 1 = (2 * Rhi - 1) + 2 * M by (clear * - h0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hR; omega))]
        rw [h1, h2]
        exact ⟨by (clear * - h0; omega), by simp [h0, show ¬ (2 * Rhi = 0) by (clear * - h0; omega)]⟩
    · simp only [Bool.true_xor, Bool.not_true, Bool.and_false, Bool.false_and, Bool.toNat_false,
        Bool.toNat_true, Nat.sub_zero, Nat.zero_add]
      have h1 : (M + Rhi) % M = Rhi := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hR]
      have h2 : (2 * M + (1 + 2 * Rhi) - 1) % (2 * M) = 2 * Rhi := by
        rw [show 2 * M + (1 + 2 * Rhi) - 1 = 2 * Rhi + 2 * M by (clear * -; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hR; omega))]
      rw [h1, h2]
      exact ⟨rfl, by simp⟩

theorem dec1_borrow_iff_all1s (R M : Nat) (bin : Bool) (hR : R < M) (hM : 0 < M) :
    (bin && decide ((M + R - bin.toNat) % M = M - 1)) = (bin && decide (R = 0)) := by
  cases bin
  · rfl
  · simp only [Bool.true_and, Bool.toNat_true]
    by_cases h0 : R = 0
    · subst h0; simp [Nat.mod_eq_of_lt (show M - 1 < M by (clear * - hM; omega))]
    · have hmod : (M + R - 1) % M = R - 1 := by
        rw [show M + R - 1 = (R - 1) + M by (clear * - h0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hR; omega))]
      simp only [hmod, h0, decide_false, decide_eq_false_iff_not]
      (clear * - h0 hR; omega)

theorem dec1BankFwdAux_spec (reg cs : List Wire) (bin : Wire) (bout : Option Wire)
    (hcs : cs.length = reg.length - 1)
    (hnd : (bin :: (reg ++ cs ++ optL bout)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (dec1BankFwdAux reg cs bin bout) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ reg ++ optL bout → s'.basis w = s.basis w) ∧
    regValue reg s'.basis = (2 ^ reg.length + regValue reg s.basis - (s.basis bin).toNat) % 2 ^ reg.length ∧
    (∀ bo, bout = some bo →
      s'.basis bo = (s.basis bo ^^ (s.basis bin && decide (regValue reg s.basis = 0)))) := by
  induction reg generalizing cs bin s m with
  | nil =>
    cases bout with
    | none =>
      refine ⟨rfl, fun _ _ => rfl, ?_, fun _ h => by cases h⟩
      simp [dec1BankFwdAux, regValue, Nat.mod_one]
    | some bo =>
      dsimp only [dec1BankFwdAux]
      rw [run_CX]
      refine ⟨rfl, fun w hw => writeBit_of_ne _ _ (fun heq => hw (by simp [heq])),
        ?_, fun bo' h => by cases h; simp [writeBit_self, regValue]⟩
      simp [regValue, Nat.mod_one]
  | cons r rest ih =>
    cases rest with
    | nil =>
      dsimp only [dec1BankFwdAux]
      have hbr : bin ≠ r := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      cases bout with
      | none =>
        simp only [List.nil_append, run_CX]
        refine ⟨trivial, fun w hw => writeBit_of_ne _ _ (fun heq => hw (by simp [heq])), ?_, fun _ h => by cases h⟩
        simp only [regValue_singleton_eq, List.length_singleton, Nat.pow_one, writeBit_self]
        cases s.basis r <;> cases s.basis bin <;> rfl
      | some bo =>
        have hbo_b : bin ≠ bo := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hbo_r : r ≠ bo := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        simp only [List.cons_append, List.nil_append, run_X_cons, run_CCX_cons, run_CX_cons, run_nil]
        refine ⟨trivial, ?_, ?_, ?_⟩
        · intro w hw
          have hwr : w ≠ r := fun heq => hw (by simp [heq])
          have hwbo : w ≠ bo := fun heq => hw (by simp [heq])
          simp [writeBit_of_ne _ _ hwr, writeBit_of_ne _ _ hwbo]
        · simp only [regValue_singleton_eq, List.length_singleton, Nat.pow_one,
            writeBit_self, writeBit_of_ne _ _ hbr, writeBit_of_ne _ _ hbo_r, writeBit_of_ne _ _ hbo_b]
          cases s.basis r <;> cases s.basis bin <;> rfl
        · intro bo' h; cases h
          simp only [writeBit_of_ne _ _ hbo_r.symm, writeBit_self, writeBit_of_ne _ _ hbr,
            regValue_singleton_eq]
          cases s.basis r <;> cases s.basis bin <;> rfl
    | cons r' rs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        dsimp only [dec1BankFwdAux]
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.X r, .CCX bin r co, .X r, .CX bin r]
          (dec1BankFwdAux (r' :: rs) cs' co bout)
          [.measureX co [] [.CZ bin r]] m s
        rw [hrun]
        have hbr : bin ≠ r := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
        have hbc : bin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hrc : r ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        set s1 := run [.X r, .CCX bin r co, .X r, .CX bin r] m1 s
        have hs1eq : s1 = ⟨s.phase,
            writeBit (writeBit s.basis co (s.basis bin && !s.basis r)) r (s.basis r ^^ s.basis bin)⟩ := by
          simp only [s1, run_X_cons, run_CCX_cons, run_CX_cons, run_nil]
          congr 1; funext q
          by_cases hqr : q = r
          · subst hqr
            simp only [writeBit_self, writeBit_of_ne _ _ hbr, writeBit_of_ne _ _ hrc,
              writeBit_of_ne _ _ hbc, Bool.not_not]
          · by_cases hqc : q = co
            · subst hqc
              simp only [writeBit_of_ne _ _ hqr, writeBit_self, writeBit_of_ne _ _ hbr,
                writeBit_of_ne _ _ hrc.symm, hco0, Bool.false_xor]
            · simp [writeBit_of_ne _ _ hqr, writeBit_of_ne _ _ hqc]
        have hnd_rec : (co :: ((r' :: rs) ++ cs' ++ optL bout)).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hz' : AllZero cs' s1.basis := fun w hw => by
          have hwr : w ≠ r := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
          have hwc : w ≠ co := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
          simp only [hs1eq, writeBit_of_ne _ _ hwr, writeBit_of_ne _ _ hwc]; exact hz w (by simp [hw])
        obtain ⟨hs2p, hs2fr, hs2val, hs2bo⟩ :=
          ih cs' co (by simpa using hcs) hnd_rec s1 m2 hz'
        set s2 := run (dec1BankFwdAux (r' :: rs) cs' co bout) m2 s1
        have hb_not : bin ∉ (r' :: rs) ++ optL bout := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hr_not : r ∉ (r' :: rs) ++ optL bout := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hc_not : co ∉ (r' :: rs) ++ optL bout := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hs2co : s2.basis co = (s2.basis bin && s2.basis r) := by
          rw [hs2fr co hc_not, hs2fr bin hb_not, hs2fr r hr_not, hs1eq]
          simp only [writeBit_self, writeBit_of_ne _ _ hrc.symm, writeBit_of_ne _ _ hbr, writeBit_of_ne _ _ hbc]
          cases s.basis bin <;> cases s.basis r <;> rfl
        rw [measureX_and_peel' bin r co hbc hrc s2 m3 hs2co]
        have hs1_rest : regValue (r' :: rs) s1.basis = regValue (r' :: rs) s.basis := by
          apply (regValue_eq_iff _ _ _).mpr; intro w hw
          have hwr : w ≠ r := fun heq => hr_not (heq ▸ List.mem_append_left _ hw)
          have hwc : w ≠ co := fun heq => hc_not (heq ▸ List.mem_append_left _ hw)
          simp only [hs1eq, writeBit_of_ne _ _ hwr, writeBit_of_ne _ _ hwc]
        have hs1co : s1.basis co = (s.basis bin && !s.basis r) := by
          simp only [hs1eq, writeBit_of_ne _ _ hrc.symm, writeBit_self]
        refine ⟨by rw [hs2p, hs1eq], ?_, ?_, ?_⟩
        · intro w hw
          dsimp only
          have hwr : w ≠ r := fun heq => hw (by simp [heq])
          have hwnot : w ∉ (r' :: rs) ++ optL bout := fun hm => hw (by
            rcases List.mem_append.mp hm with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem r h)
            · exact List.mem_append_right _ h)
          by_cases hwc : w = co
          · subst hwc; simp [writeBit_self, hco0]
          · simp only [writeBit_of_ne _ _ hwc, hs2fr w hwnot, hs1eq, writeBit_of_ne _ _ hwr]
        · dsimp only
          rw [regValue_cons_eq r (r' :: rs), regValue_cons_eq r (r' :: rs), List.length_cons, Nat.pow_succ']
          have hr_eq : writeBit s2.basis co false r = (s.basis r ^^ s.basis bin) := by
            simp only [writeBit_of_ne _ _ hrc, hs2fr r hr_not, hs1eq, writeBit_self]
          have hrest_eq : regValue (r' :: rs) (writeBit s2.basis co false) = regValue (r' :: rs) s2.basis :=
            (regValue_eq_iff _ _ _).mpr (fun w hw => writeBit_of_ne _ _ (fun heq => hc_not (heq ▸ List.mem_append_left _ hw)))
          rw [hr_eq, hrest_eq, hs2val, hs1_rest, hs1co]
          exact (dec1_bit_step_arith (s.basis r) (s.basis bin) (regValue (r' :: rs) s.basis)
            (2 ^ (r' :: rs).length) (regValue_lt _ _)).1
        · intro bo hbo
          dsimp only
          have hbo_mem : bo ∈ (r' :: rs) ++ optL bout := by simp [hbo]
          have hbo_c : bo ≠ co := fun heq => hc_not (heq ▸ hbo_mem)
          have hbo_r : bo ≠ r := fun heq => hr_not (heq ▸ hbo_mem)
          rw [writeBit_of_ne _ _ hbo_c, hs2bo bo hbo, hs1co, hs1_rest, regValue_cons_eq r (r' :: rs)]
          have hs1bo : s1.basis bo = s.basis bo := by
            simp only [hs1eq, writeBit_of_ne _ _ hbo_r, writeBit_of_ne _ _ hbo_c]
          rw [hs1bo, (dec1_bit_step_arith (s.basis r) (s.basis bin) (regValue (r' :: rs) s.basis)
            (2 ^ (r' :: rs).length) (regValue_lt _ _)).2]

theorem dec1BankFwd_spec (reg : List Wire) (bin : Wire) (bout : Option Wire) (pool : Pool)
    (hcap : reg.length - 1 ≤ pool.length)
    (hnd : (bin :: (reg ++ pool ++ optL bout)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := dec1BankFwd reg bin bout pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ reg ++ optL bout → s'.basis w = s.basis w) ∧
    regValue reg s'.basis = (2 ^ reg.length + regValue reg s.basis - (s.basis bin).toNat) % 2 ^ reg.length ∧
    (∀ bo, bout = some bo →
      s'.basis bo = (s.basis bo ^^ (s.basis bin && decide (regValue reg s.basis = 0)))) ∧
    AllZero res.2 s'.basis := by
  dsimp only [dec1BankFwd]
  by_cases hle : reg.length ≤ 1
  · simp only [hle, ↓reduceIte]
    have hnd_a : (bin :: (reg ++ [] ++ optL bout)).Nodup :=
      nodup_of_count_le hnd (fun w => by simp [count_cons_eq])
    obtain ⟨hp, hfr, hv, hbo⟩ := dec1BankFwdAux_spec reg [] bin bout (by simp; (clear * - hle; omega)) hnd_a s m (AllZero.nil _)
    refine ⟨trivial, List.Perm.refl _, hp, hfr, hv, hbo, fun w hw => ?_⟩
    have hw_not : w ∉ reg ++ optL bout :=
      mem_not_mem_of_nodup hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
    rw [hfr w hw_not]; exact hpool w hw
  · simp only [hle, ↓reduceIte]
    obtain ⟨hcs_len, hp1_len, hperm1⟩ := alloc_perm (reg.length - 1) pool hcap
    set cs := (alloc (reg.length - 1) pool).1
    set p1 := (alloc (reg.length - 1) pool).2
    obtain ⟨hr_len, hr_perm⟩ := release_perm cs p1
    have hperm_fin : List.Perm (release cs p1) pool := hr_perm.trans hperm1
    have hnd_a : (bin :: (reg ++ cs ++ optL bout)).Nodup := by
      have hnd' : (bin :: (reg ++ (cs ++ p1) ++ optL bout)).Nodup := by
        have hp_all : List.Perm (bin :: (reg ++ (cs ++ p1) ++ optL bout))
            (bin :: (reg ++ pool ++ optL bout)) :=
          (((hperm1.append_left reg).append_right (optL bout)).cons bin)
        exact hp_all.nodup_iff.mpr hnd
      exact nodup_of_count_le hnd' (fun w => by simp [count_cons_eq])
    have hz_cs : AllZero cs s.basis := fun w hw => hpool w (hperm1.subset (by simp [hw]))
    obtain ⟨hp, hfr, hv, hbo⟩ := dec1BankFwdAux_spec reg cs bin bout hcs_len hnd_a s m hz_cs
    refine ⟨by (clear * - hcap hcs_len hp1_len hr_len; omega), hperm_fin, hp, hfr, hv, hbo, fun w hw => ?_⟩
    have hw_p : w ∈ pool := hperm_fin.subset hw
    have hw_not : w ∉ reg ++ optL bout :=
      mem_not_mem_of_nodup hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw_p
    rw [hfr w hw_not]; exact hpool w hw_p

theorem uncompDec1BoutAux_spec (reg cs : List Wire) (bin bout : Wire)
    (hcs : cs.length = reg.length - 1)
    (hnd : (bin :: bout :: (reg ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (uncompDec1BoutAux reg cs bin bout) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ bout → s'.basis w = s.basis w) ∧
    s'.basis bout = (s.basis bout ^^ (s.basis bin && allBits reg s.basis)) := by
  induction reg generalizing cs bin s m with
  | nil =>
    dsimp only [uncompDec1BoutAux]
    rw [run_CX]
    exact ⟨rfl, fun w hw => writeBit_of_ne _ _ hw, by simp [writeBit_self]⟩
  | cons r rest ih =>
    cases rest with
    | nil =>
      dsimp only [uncompDec1BoutAux]
      rw [run_CCX]
      exact ⟨rfl, fun w hw => writeBit_of_ne _ _ hw, by simp [writeBit_self]⟩
    | cons r' rs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        dsimp only [uncompDec1BoutAux]
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX bin r co]
          (uncompDec1BoutAux (r' :: rs) cs' co bout)
          [.measureX co [] [.CZ bin r]] m s
        rw [hrun]
        have hbc : bin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hrc : r ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco_bo : bout ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        set s1 := run [.CCX bin r co] m1 s
        have hs1eq : s1 = ⟨s.phase, writeBit s.basis co (s.basis bin && s.basis r)⟩ := by
          simp [s1, run_CCX, hco0]
        have hnd_rec : (co :: bout :: ((r' :: rs) ++ cs')).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hz' : AllZero cs' s1.basis := fun w hw => by
          have hwc : w ≠ co := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
          simp only [hs1eq, writeBit_of_ne _ _ hwc]; exact hz w (by simp [hw])
        obtain ⟨hs2p, hs2fr, hs2bo⟩ := ih cs' co (by simpa using hcs) hnd_rec s1 m2 hz'
        set s2 := run (uncompDec1BoutAux (r' :: rs) cs' co bout) m2 s1
        have hbb : bin ≠ bout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
        have hrb : r ≠ bout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hs2co : s2.basis co = (s2.basis bin && s2.basis r) := by
          rw [hs2fr co hco_bo.symm, hs2fr bin hbb, hs2fr r hrb, hs1eq]
          simp [writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hrc]
        rw [measureX_and_peel' bin r co hbc hrc s2 m3 hs2co]
        refine ⟨by rw [hs2p, hs1eq], ?_, ?_⟩
        · intro w hwb
          dsimp only
          by_cases hwc : w = co
          · subst hwc; simp [writeBit_self, hco0]
          · simp only [writeBit_of_ne _ _ hwc, hs2fr w hwb, hs1eq]
        · dsimp only
          rw [writeBit_of_ne _ _ hco_bo, hs2bo, hs1eq]
          have hrest_eq : allBits (r' :: rs) (writeBit s.basis co (s.basis bin && s.basis r)) =
              allBits (r' :: rs) s.basis :=
            allBits_congr _ _ _ (fun w hw => writeBit_of_ne _ _
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw))
          rw [hrest_eq]
          simp [writeBit_self, writeBit_of_ne _ _ hco_bo, allBits_cons, Bool.and_assoc]

theorem uncompDec1Bout_spec (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hcap : reg.length - 1 ≤ pool.length)
    (hnd : (bin :: bout :: (reg ++ pool)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := uncompDec1Bout reg bin bout pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ≠ bout → s'.basis w = s.basis w) ∧
    s'.basis bout = (s.basis bout ^^ (s.basis bin && allBits reg s.basis)) ∧
    AllZero res.2 s'.basis := by
  dsimp only [uncompDec1Bout]
  by_cases hle : reg.length ≤ 1
  · simp only [hle, ↓reduceIte]
    have hnd_a : (bin :: bout :: (reg ++ [])).Nodup :=
      nodup_of_count_le hnd (fun w => by simp [count_cons_eq])
    obtain ⟨hp, hfr, hbo⟩ := uncompDec1BoutAux_spec reg [] bin bout (by simp; (clear * - hle; omega)) hnd_a s m (AllZero.nil _)
    refine ⟨trivial, List.Perm.refl _, hp, hfr, hbo, fun w hw => ?_⟩
    have hne : w ≠ bout := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by subst heq; simp [hw])
    rw [hfr w hne]; exact hpool w hw
  · simp only [hle, ↓reduceIte]
    obtain ⟨hcs_len, hp1_len, hperm1⟩ := alloc_perm (reg.length - 1) pool hcap
    set cs := (alloc (reg.length - 1) pool).1
    set p1 := (alloc (reg.length - 1) pool).2
    obtain ⟨hr_len, hr_perm⟩ := release_perm cs p1
    have hperm_fin : List.Perm (release cs p1) pool := hr_perm.trans hperm1
    have hnd_a : (bin :: bout :: (reg ++ cs)).Nodup := by
      have hnd' : (bin :: bout :: (reg ++ (cs ++ p1))).Nodup :=
        (((hperm1.append_left reg).cons bout).cons bin).nodup_iff.mpr hnd
      exact nodup_of_count_le hnd' (fun w => by simp [count_cons_eq])
    have hz_cs : AllZero cs s.basis := fun w hw => hpool w (hperm1.subset (by simp [hw]))
    obtain ⟨hp, hfr, hbo⟩ := uncompDec1BoutAux_spec reg cs bin bout hcs_len hnd_a s m hz_cs
    refine ⟨by (clear * - hcap hcs_len hp1_len hr_len; omega), hperm_fin, hp, hfr, hbo, fun w hw => ?_⟩
    have hw_p : w ∈ pool := hperm_fin.subset hw
    have hne : w ≠ bout := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by subst heq; simp [hw_p])
    rw [hfr w hne]; exact hpool w hw_p

theorem eraseDecBorrowAux_spec (reg cs : List Wire) (bin bout : Wire)
    (hcs : cs.length = reg.length - 1)
    (hnd : (bin :: bout :: (reg ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis)
    (hborrow : s.basis bout = (s.basis bin && allBits reg s.basis)) :
    let s' := run (eraseDecBorrowAux reg cs bin bout) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ bout → s'.basis w = s.basis w) ∧
    s'.basis bout = false := by
  induction reg generalizing cs bin s m with
  | nil =>
    dsimp only [eraseDecBorrowAux]
    rw [run_CX]
    exact ⟨rfl, fun w hw => writeBit_of_ne _ _ hw, by simp [writeBit_self, hborrow]⟩
  | cons r rest ih =>
    cases rest with
    | nil =>
      dsimp only [eraseDecBorrowAux]
      have hb : bin ≠ bout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      have hr : r ≠ bout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; omega)
      rw [measureX_and_peel' bin r bout hb hr s m (by simpa using hborrow)]
      exact ⟨rfl, fun w hw => writeBit_of_ne _ _ hw, writeBit_self _ _ _⟩
    | cons r' rs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        dsimp only [eraseDecBorrowAux]
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX bin r co]
          (eraseDecBorrowAux (r' :: rs) cs' co bout)
          [.measureX co [] [.CZ bin r]] m s
        rw [hrun]
        have hbc : bin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hrc : r ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco_bo : bout ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        set s1 := run [.CCX bin r co] m1 s
        have hs1eq : s1 = ⟨s.phase, writeBit s.basis co (s.basis bin && s.basis r)⟩ := by
          simp [s1, run_CCX, hco0]
        have hnd_rec : (co :: bout :: ((r' :: rs) ++ cs')).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hz' : AllZero cs' s1.basis := fun w hw => by
          have hwc : w ≠ co := ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
          simp only [hs1eq, writeBit_of_ne _ _ hwc]; exact hz w (by simp [hw])
        have hrest_eq : allBits (r' :: rs) (writeBit s.basis co (s.basis bin && s.basis r)) =
              allBits (r' :: rs) s.basis :=
            allBits_congr _ _ _ (fun w hw => writeBit_of_ne _ _
              (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw))
        have hborrow' : s1.basis bout = (s1.basis co && allBits (r' :: rs) s1.basis) := by
          rw [hs1eq]
          simp only [writeBit_of_ne _ _ hco_bo, writeBit_self, hrest_eq, hborrow, allBits_cons, Bool.and_assoc]
        obtain ⟨hs2p, hs2fr, hs2bo⟩ := ih cs' co (by simpa using hcs) hnd_rec s1 m2 hz' hborrow'
        set s2 := run (eraseDecBorrowAux (r' :: rs) cs' co bout) m2 s1
        have hbb : bin ≠ bout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
        have hrb : r ≠ bout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hs2co : s2.basis co = (s2.basis bin && s2.basis r) := by
          rw [hs2fr co hco_bo.symm, hs2fr bin hbb, hs2fr r hrb, hs1eq]
          simp [writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hrc]
        rw [measureX_and_peel' bin r co hbc hrc s2 m3 hs2co]
        refine ⟨by rw [hs2p, hs1eq], ?_, ?_⟩
        · intro w hwb
          dsimp only
          by_cases hwc : w = co
          · subst hwc; simp [writeBit_self, hco0]
          · simp only [writeBit_of_ne _ _ hwc, hs2fr w hwb, hs1eq]
        · dsimp only
          rw [writeBit_of_ne _ _ hco_bo, hs2bo]

theorem eraseDecBorrow_spec (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hcap : reg.length - 1 ≤ pool.length)
    (hnd : (bin :: bout :: (reg ++ pool)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hborrow : s.basis bout = (s.basis bin && allBits reg s.basis)) :
    let res := eraseDecBorrow reg bin bout pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ≠ bout → s'.basis w = s.basis w) ∧
    s'.basis bout = false ∧
    AllZero res.2 s'.basis := by
  dsimp only [eraseDecBorrow]
  by_cases hle : reg.length ≤ 1
  · simp only [hle, ↓reduceIte]
    have hnd_a : (bin :: bout :: (reg ++ [])).Nodup :=
      nodup_of_count_le hnd (fun w => by simp [count_cons_eq])
    obtain ⟨hp, hfr, hbo⟩ := eraseDecBorrowAux_spec reg [] bin bout (by simp; (clear * - hle; omega)) hnd_a s m (AllZero.nil _) hborrow
    refine ⟨trivial, List.Perm.refl _, hp, hfr, hbo, fun w hw => ?_⟩
    have hne : w ≠ bout := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by subst heq; simp [hw])
    rw [hfr w hne]; exact hpool w hw
  · simp only [hle, ↓reduceIte]
    obtain ⟨hcs_len, hp1_len, hperm1⟩ := alloc_perm (reg.length - 1) pool hcap
    set cs := (alloc (reg.length - 1) pool).1
    set p1 := (alloc (reg.length - 1) pool).2
    obtain ⟨hr_len, hr_perm⟩ := release_perm cs p1
    have hperm_fin : List.Perm (release cs p1) pool := hr_perm.trans hperm1
    have hnd_a : (bin :: bout :: (reg ++ cs)).Nodup := by
      have hnd' : (bin :: bout :: (reg ++ (cs ++ p1))).Nodup :=
        (((hperm1.append_left reg).cons bout).cons bin).nodup_iff.mpr hnd
      exact nodup_of_count_le hnd' (fun w => by simp [count_cons_eq])
    have hz_cs : AllZero cs s.basis := fun w hw => hpool w (hperm1.subset (by simp [hw]))
    obtain ⟨hp, hfr, hbo⟩ := eraseDecBorrowAux_spec reg cs bin bout hcs_len hnd_a s m hz_cs hborrow
    refine ⟨by (clear * - hcap hcs_len hp1_len hr_len; omega), hperm_fin, hp, hfr, hbo, fun w hw => ?_⟩
    have hw_p : w ∈ pool := hperm_fin.subset hw
    have hne : w ≠ bout := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by subst heq; simp [hw_p])
    rw [hfr w hne]; exact hpool w hw_p

theorem uncompDec1BoutKbank_spec (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hfits : andChainFits (reg.length + 2) (reg.length + 1) pool.length)
    (hnd : (bin :: bout :: (reg ++ pool)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := uncompDec1BoutKbank reg bin bout pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ bout :: pool → s'.basis w = s.basis w) ∧
    s'.basis bout = (s.basis bout ^^ (s.basis bin && allBits reg s.basis)) ∧
    AllZero res.2 s'.basis := by
  dsimp only [uncompDec1BoutKbank]
  obtain ⟨m1, m2, hrun⟩ := run_append2 (andChainKbank (bin :: reg) bout pool).1
    (andChainKbankUnblocks (andChainKbank (bin :: reg) bout pool).2.1
      (andChainKbank (bin :: reg) bout pool).2.2).1 m s
  rw [hrun]
  have hnd_k : (bout :: ((bin :: reg) ++ pool)).Nodup :=
    nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  obtain ⟨hs1p, hs1fr, hs1bo, hs1val⟩ :=
    andChainKbank_spec (bin :: reg) bout pool (by simpa using hfits) hnd_k s m1 hpool
  set s1 := run (andChainKbank (bin :: reg) bout pool).1 m1 s
  have hnd_u : ((bin :: reg) ++ pool).Nodup := nodup_of_count_le hnd_k (fun w => by simp [count_cons_eq])
  obtain ⟨hperm2, hs2p, hs2fr, hs2pool⟩ :=
    andChainKbankUnblocks_spec (bin :: reg) pool _ _ hnd_u s1 m2 hs1val
  have hbo_not_pool : bout ∉ pool := fun hm => (List.nodup_cons.mp hnd_k).1 (by simp [hm])
  refine ⟨hperm2.length_eq, hperm2, by rw [hs2p, hs1p], ?_, ?_, hs2pool⟩
  · intro w hw
    have hne : w ≠ bout := fun heq => hw (by simp [heq])
    have hnotp : w ∉ pool := fun hm => hw (by simp [hm])
    rw [hs2fr w hnotp, hs1fr w (by simp [hne, hnotp])]
  · rw [hs2fr bout hbo_not_pool, hs1bo, allBits_cons]

/-- Reverse-order uncomputation invariant for `dec1Kbank1LvlRev`. -/
def Dec1BanksRevValid (reg : List Wire) (bin0 : Wire) : List Dec1Bank → Nat → BasisState → Prop
  | [], _, _ => True
  | bk :: rest, av, b =>
      bk.pos + bk.bsz ≤ reg.length ∧ bk.bsz - 1 ≤ av ∧
      (bk.bin = bin0 ∨ bk.bin ∈ rest.map Dec1Bank.kb) ∧
      b bk.kb = (b bk.bin && allBits (slice reg bk.pos (bk.pos + bk.bsz)) b) ∧
      Dec1BanksRevValid reg bin0 rest (av + 1) b

theorem Dec1BanksRevValid.congr {reg : List Wire} {bin0 : Wire} {revBanks : List Dec1Bank}
    {av : Nat} {b1 b2 : BasisState}
    (h : Dec1BanksRevValid reg bin0 revBanks av b1)
    (hreg : ∀ w ∈ reg, b2 w = b1 w)
    (hbin : b2 bin0 = b1 bin0)
    (hkbs : ∀ w ∈ revBanks.map Dec1Bank.kb, b2 w = b1 w) :
    Dec1BanksRevValid reg bin0 revBanks av b2 := by
  induction revBanks generalizing av with
  | nil => trivial
  | cons bk rest ih =>
    obtain ⟨hhi, hcap, hbinsrc, hkb, hrest⟩ := h
    have hbin_eq : b2 bk.bin = b1 bk.bin := by
      rcases hbinsrc with heq | hm
      · rw [heq]; exact hbin
      · exact hkbs bk.bin (by simp [hm])
    refine ⟨hhi, hcap, hbinsrc, ?_, ih hrest (fun w hw => hkbs w (by simp [hw]))⟩
    rw [hkbs bk.kb (by simp), hkb, hbin_eq]
    exact congrArg (b1 bk.bin && ·) (allBits_congr _ _ _ (fun w hw =>
      (hreg w (List.mem_of_mem_drop (List.mem_of_mem_take hw))).symm))

theorem dec1Kbank1LvlRev_spec (reg : List Wire) (bin0 : Wire) (revBanks : List Dec1Bank) (pool : Pool)
    (hnd : (bin0 :: (reg ++ revBanks.map Dec1Bank.kb ++ pool)).Nodup)
    (s : State) (m : List Bool)
    (hpool : AllZero pool s.basis)
    (hval : Dec1BanksRevValid reg bin0 revBanks pool.length s.basis) :
    let res := dec1Kbank1LvlRev reg revBanks pool
    let s' := run res.1 m s
    res.2.length = revBanks.length + pool.length ∧
    List.Perm res.2 (revBanks.map Dec1Bank.kb ++ pool) ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ revBanks.map Dec1Bank.kb → s'.basis w = s.basis w) ∧
    AllZero res.2 s'.basis := by
  induction revBanks generalizing pool s m with
  | nil =>
    exact ⟨by simp [dec1Kbank1LvlRev], List.Perm.refl _, rfl, fun _ _ => rfl, hpool⟩
  | cons bk rest ih =>
    obtain ⟨hhi, hcap, hbinsrc, hkb, hrest⟩ := hval
    dsimp only [dec1Kbank1LvlRev]
    set sl := slice reg bk.pos (bk.pos + bk.bsz)
    have hsl_len : sl.length = bk.bsz := by
      dsimp only [sl]; rw [slice_length_of_le reg bk.pos (bk.pos + bk.bsz) hhi]; (clear * -; omega)
    obtain ⟨m1, m2, hrun⟩ := run_append2 (eraseDecBorrow sl bk.bin bk.kb pool).1
      (dec1Kbank1LvlRev reg rest (release1 bk.kb (eraseDecBorrow sl bk.bin bk.kb pool).2)).1 m s
    rw [hrun]
    have hnd_u : (bk.bin :: bk.kb :: (sl ++ pool)).Nodup := by
      apply nodup_of_count_le hnd; intro w
      have hsl_c : sl.count w ≤ reg.count w := count_slice_le reg bk.pos (bk.pos + bk.bsz) w
      rcases hbinsrc with heq | hm
      · subst heq; simp only [List.count_append, List.map_cons, count_cons_eq]; (clear * - hsl_c; omega)
      · have hpos : 0 < (rest.map Dec1Bank.kb).count bk.bin := List.count_pos_iff.mpr hm
        by_cases hwb : w = bk.bin
        · subst hwb; simp only [List.count_append, List.map_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte]; (clear * - hpos hsl_c; omega)
        · have hne : (bk.bin == w) = false := beq_false_of_ne (Ne.symm hwb)
          simp only [List.count_append, List.map_cons, count_cons_eq, hne, Bool.false_eq_true, ↓reduceIte]; (clear * - hsl_c; omega)
    obtain ⟨hp1_len, hp1_perm, hs1p, hs1fr, hs1kb0, hs1pool⟩ :=
      eraseDecBorrow_spec sl bk.bin bk.kb pool (by (clear * - hcap hsl_len; omega)) hnd_u s m1 hpool hkb
    set p1 := (eraseDecBorrow sl bk.bin bk.kb pool).2
    set s1 := run (eraseDecBorrow sl bk.bin bk.kb pool).1 m1 s
    have hperm_step : List.Perm (rest.map Dec1Bank.kb ++ (bk.kb :: p1))
        ((bk.kb :: rest.map Dec1Bank.kb) ++ pool) := by
      have h1 : List.Perm (rest.map Dec1Bank.kb ++ (bk.kb :: p1))
          ((bk.kb :: rest.map Dec1Bank.kb) ++ p1) := List.perm_middle
      exact h1.trans (hp1_perm.append_left _)
    have hnd_rest : (bin0 :: (reg ++ rest.map Dec1Bank.kb ++ release1 bk.kb p1)).Nodup := by
      have hp_all : List.Perm (bin0 :: (reg ++ rest.map Dec1Bank.kb ++ (bk.kb :: p1)))
          (bin0 :: (reg ++ (bk.kb :: rest.map Dec1Bank.kb) ++ pool)) := by
        simpa [List.append_assoc] using (hperm_step.append_left reg).cons bin0
      exact hp_all.nodup_iff.mpr hnd
    have hrest1 : Dec1BanksRevValid reg bin0 rest (release1 bk.kb p1).length s1.basis := by
      rw [show (release1 bk.kb p1).length = pool.length + 1 by simp [release1, hp1_len]]
      refine hrest.congr (fun w hw => ?_) ?_ (fun w hw => ?_)
      · exact hs1fr w (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
      · exact hs1fr bin0 (ne_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)))
      · exact hs1fr w (ne_of_mem_not_mem hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
    obtain ⟨hfin_len, hfin_perm, hs2p, hs2fr, hs2pool⟩ :=
      ih (release1 bk.kb p1) hnd_rest s1 m2 (AllZero.cons hs1kb0 hs1pool) hrest1
    refine ⟨by simp [release1, hp1_len] at hfin_len ⊢; (clear * - hfin_len; omega), hfin_perm.trans hperm_step,
      by rw [hs2p, hs1p], ?_, hs2pool⟩
    · intro w hw
      have hne : w ≠ bk.kb := fun heq => hw (by simp [heq])
      have hnot : w ∉ rest.map Dec1Bank.kb := fun hm => hw (by simp [hm])
      rw [hs2fr w hnot, hs1fr w hne]

private theorem dec1_split_arith (lo hi M1 M2 : Nat) (bin : Bool) (hlo : lo < M1) (hhi : hi < M2)
    (hM1 : 0 < M1) (hM2 : 0 < M2) :
    let b1 : Bool := bin && decide (lo = 0)
    let lo' := (M1 + lo - bin.toNat) % M1
    let hi' := (M2 + hi - b1.toNat) % M2
    lo' + M1 * hi' = (M1 * M2 + (lo + M1 * hi) - bin.toNat) % (M1 * M2) ∧
    (b1 && decide (hi = 0)) = (bin && decide (lo + M1 * hi = 0)) := by
  dsimp only
  cases bin
  · simp only [Bool.false_and, Bool.toNat_false, Nat.sub_zero, Nat.add_mod_left,
      Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi]
    have hlt : lo + M1 * hi < M1 * M2 := by
      have : M1 * (hi + 1) ≤ M1 * M2 := Nat.mul_le_mul_left M1 (Nat.succ_le_of_lt hhi)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, trivial⟩
  · simp only [Bool.true_and, Bool.toNat_true]
    by_cases h0 : lo = 0
    · subst h0
      simp only [decide_true, Bool.toNat_true, Nat.add_zero, Nat.zero_add]
      have hlo' : (M1 - 1) % M1 = M1 - 1 := Nat.mod_eq_of_lt (by (clear * - hM1; omega))
      rw [hlo']
      by_cases hh0 : hi = 0
      · subst hh0
        have hhi' : (M2 - 1) % M2 = M2 - 1 := Nat.mod_eq_of_lt (by (clear * - hM2; omega))
        have htot : (M1 * M2 - 1) % (M1 * M2) = M1 * M2 - 1 :=
          Nat.mod_eq_of_lt (Nat.sub_lt (Nat.mul_pos hM1 hM2) Nat.zero_lt_one)
        rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, hhi', htot]
        have hmul : M1 - 1 + M1 * (M2 - 1) = M1 * M2 - 1 := by
          zify [show 1 ≤ M1 by (clear * - hM1; omega), show 1 ≤ M2 by (clear * - hM2; omega),
            show 1 ≤ M1 * M2 from Nat.mul_pos hM1 hM2]; ring
        exact ⟨hmul, by simp⟩
      · have hhi' : (M2 + hi - 1) % M2 = hi - 1 := by
          rw [show M2 + hi - 1 = (hi - 1) + M2 by (clear * - hh0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hhi; omega))]
        have hlt : M1 * hi - 1 < M1 * M2 := by
          have hz7 : M1 * hi < M1 * M2 := Nat.mul_lt_mul_of_pos_left hhi hM1; (clear * - hz7; omega)
        have hpos : 1 ≤ M1 * hi := Nat.mul_pos hM1 (by (clear * - hh0; omega))
        have htot : (M1 * M2 + M1 * hi - 1) % (M1 * M2) = M1 * hi - 1 := by
          rw [show M1 * M2 + M1 * hi - 1 = (M1 * hi - 1) + M1 * M2 by (clear * - hpos; omega),
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hhi', htot]
        have hmul : M1 - 1 + M1 * (hi - 1) = M1 * hi - 1 := by
          zify [show 1 ≤ M1 by (clear * - hM1; omega), show 1 ≤ hi by (clear * - hh0; omega), hpos]; ring
        exact ⟨hmul, by simp [hh0, show M1 * hi ≠ 0 from Nat.ne_of_gt hpos]⟩
    · simp only [h0, decide_false, Bool.toNat_false, Nat.sub_zero, Bool.false_and]
      have hlo' : (M1 + lo - 1) % M1 = lo - 1 := by
        rw [show M1 + lo - 1 = (lo - 1) + M1 by (clear * - h0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hlo; omega))]
      have hhi' : (M2 + hi) % M2 = hi := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hhi]
      have hlt : lo + M1 * hi - 1 < M1 * M2 := by
        have : M1 * (hi + 1) ≤ M1 * M2 := Nat.mul_le_mul_left M1 (Nat.succ_le_of_lt hhi)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have htot : (M1 * M2 + (lo + M1 * hi) - 1) % (M1 * M2) = lo + M1 * hi - 1 := by
        rw [show M1 * M2 + (lo + M1 * hi) - 1 = (lo + M1 * hi - 1) + M1 * M2 by (clear * - h0; omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hlo', hhi', htot]
      exact ⟨by (clear * - h0; omega), by symm; exact decide_eq_false (by (clear * - h0; omega))⟩

theorem dec1Kbank1LvlFwd_spec (fuel : Nat) (reg : List Wire) (pos : Nat)
    (curB : Wire) (bout : Option Wire) (pool : Pool)
    (hpos : pos < reg.length)
    (hfuel : reg.length - pos ≤ fuel)
    (hcap : reg.length - pos ≤ kbcCap pool.length)
    (hnd : (curB :: (reg ++ pool ++ optL bout)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := dec1Kbank1LvlFwd fuel reg pos curB bout pool
    let banks := res.2.1
    let pool' := res.2.2
    let s' := run res.1 m s
    List.Perm (banks.map Dec1Bank.kb ++ pool') pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ slice reg pos reg.length ++ banks.map Dec1Bank.kb ++ optL bout → s'.basis w = s.basis w) ∧
    regValue (slice reg pos reg.length) s'.basis =
      (2 ^ (reg.length - pos) + regValue (slice reg pos reg.length) s.basis - (s.basis curB).toNat) %
        2 ^ (reg.length - pos) ∧
    (∀ bo, bout = some bo →
      s'.basis bo = (s.basis bo ^^ (s.basis curB && decide (regValue (slice reg pos reg.length) s.basis = 0)))) ∧
    AllZero pool' s'.basis ∧
    Dec1BanksRevValid reg curB banks.reverse pool'.length s'.basis := by
  induction fuel generalizing pos curB pool s m with
  | zero => (clear * - hfuel hpos; omega)
  | succ f ih =>
    dsimp only [dec1Kbank1LvlFwd]
    have hnotge : ¬ (pos ≥ reg.length) := by (clear * - hpos; omega)
    simp only [hnotge, ↓reduceIte]
    set sl := slice reg pos reg.length
    have hsl_len : sl.length = reg.length - pos := slice_length_of_le reg pos reg.length (le_refl _)
    by_cases hbase : reg.length - pos - 1 ≤ pool.length
    · simp only [hbase, ↓reduceIte]
      have hnd_b : (curB :: (sl ++ pool ++ optL bout)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have hz8 := count_slice_le reg pos reg.length w; simp [count_cons_eq]; (clear * - hz8; omega))
      obtain ⟨_, hperm, hp, hfr, hval, hbo, hzp⟩ :=
        dec1BankFwd_spec sl curB bout pool (by (clear * - hbase hsl_len; omega)) hnd_b s m hpool
      refine ⟨hperm, hp, fun w hw => hfr w (by simpa using hw), by simpa [hsl_len] using hval, hbo, hzp, trivial⟩
    · simp only [hbase, ↓reduceIte]
      have hpool_pos : 1 ≤ pool.length := by
        by_contra h0; push_neg at h0
        have : pool.length = 0 := by (clear * - h0; omega)
        rw [this, kbcCap_zero] at hcap; (clear * - hbase hcap; omega)
      set bsz := min pool.length (reg.length - pos - pool.length)
      have hbsz_le : bsz ≤ pool.length := Nat.min_le_left _ _
      have hbsz_le2 : bsz ≤ reg.length - pos - pool.length := Nat.min_le_right _ _
      have hbsz_pos : 1 ≤ bsz := by dsimp only [bsz]; (clear * - hpool_pos hbase; omega)
      have hrem_gt : pos + bsz < reg.length := by (clear * - hbase hbsz_le2 hpool_pos; omega)
      obtain ⟨hp1_len, hp1_perm⟩ := alloc1_perm pool hpool_pos
      set kb := (alloc1 pool).1
      set p1 := (alloc1 pool).2
      set sl1 := slice reg pos (pos + bsz)
      set sl2 := slice reg (pos + bsz) reg.length
      have hsl1_len : sl1.length = bsz := by
        dsimp only [sl1]; rw [slice_length_of_le reg pos (pos + bsz) (by (clear * - hrem_gt; omega))]; (clear * -; omega)
      have hsl2_len : sl2.length = reg.length - (pos + bsz) := slice_length_of_le reg (pos + bsz) reg.length (le_refl _)
      have hsl_split : sl = sl1 ++ sl2 := slice_split reg pos (pos + bsz) reg.length (by (clear * -; omega)) (by (clear * - hrem_gt; omega))
      have hnd_p1 : (curB :: (reg ++ (kb :: p1) ++ optL bout)).Nodup :=
        (((hp1_perm.append_left reg).append_right (optL bout)).cons curB).nodup_iff.mpr hnd
      have hnd_d1 : (curB :: (sl1 ++ p1 ++ optL (some kb))).Nodup :=
        nodup_of_count_le hnd_p1 (fun w => by
          dsimp only [sl1]; have hz9 := count_slice_le reg pos (pos + bsz) w; simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; (clear * - hz9; omega))
      have hz_p1 : AllZero p1 s.basis := fun w hw => hpool w (hp1_perm.subset (by simp [hw]))
      have hkb0 : s.basis kb = false := hpool kb (hp1_perm.subset (by simp))
      obtain ⟨m1, m2, hrun⟩ := run_append2 (dec1BankFwd sl1 curB (some kb) p1).1
        (dec1Kbank1LvlFwd f reg (pos + bsz) kb bout (dec1BankFwd sl1 curB (some kb) p1).2).1 m s
      rw [hrun]
      obtain ⟨hp2_len, hp2_perm, hs1p, hs1fr, hs1val, hs1kb, hs1pool⟩ :=
        dec1BankFwd_spec sl1 curB (some kb) p1 (by (clear * - hp1_len hsl1_len hbsz_le; omega)) hnd_d1 s m1 hz_p1
      set p2 := (dec1BankFwd sl1 curB (some kb) p1).2
      set s1 := run (dec1BankFwd sl1 curB (some kb) p1).1 m1 s
      have hs1kb_eq : s1.basis kb = (s.basis curB && decide (regValue sl1 s.basis = 0)) := by
        rw [hs1kb kb rfl, hkb0, Bool.false_xor]
      have hcap_next : reg.length - (pos + bsz) ≤ kbcCap p2.length := by
        rw [hp2_len, hp1_len]
        by_cases hmin : pool.length ≤ reg.length - pos - pool.length
        · have hbsz_eq : bsz = pool.length := Nat.min_eq_left hmin
          have hstep := kbcCap_step pool.length hpool_pos
          (clear * - hcap hstep hbsz_eq; omega)
        · have hbsz_eq : bsz = reg.length - pos - pool.length := Nat.min_eq_right (by (clear * - hmin; omega))
          have hge : ∀ k : Nat, k + 1 ≤ kbcCap k := fun k => by
            cases k with
            | zero => decide
            | succ j =>
              unfold kbcCap
              have h2 : 2 * (j + 1) ≤ (j + 1) * (j + 1 + 1) := by
                rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
              (clear * - h2; omega)
          have hk := hge (pool.length - 1)
          (clear * - hpool_pos hbase hbsz_eq hk; omega)
      have hnd_next : (kb :: (reg ++ p2 ++ optL bout)).Nodup := by
        have hperm_kb : List.Perm (kb :: (reg ++ p2 ++ optL bout)) (reg ++ (kb :: p1) ++ optL bout) := by
          have h1 : List.Perm (kb :: (reg ++ (p2 ++ optL bout))) (reg ++ (kb :: (p2 ++ optL bout))) :=
            List.perm_middle.symm
          have h1' : List.Perm (kb :: (reg ++ p2 ++ optL bout)) (reg ++ (kb :: p2) ++ optL bout) := by
            simpa only [List.append_assoc, List.cons_append] using h1
          exact h1'.trans (((hp2_perm.cons kb).append_left reg).append_right (optL bout))
        exact hperm_kb.nodup_iff.mpr (nodup_of_count_le hnd_p1 (fun w => by simp [count_cons_eq]))
      obtain ⟨hperm_r, hs2p, hs2fr, hs2val, hs2bo, hs2pool, hs2rev⟩ :=
        ih (pos + bsz) kb p2 hrem_gt (by (clear * - hfuel hbsz_pos; omega)) hcap_next hnd_next s1 m2 hs1pool
      set restB := (dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).2.1
      set p3 := (dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).2.2
      set s2 := run (dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).1 m2 s1
      have hperm_fin : List.Perm ((kb :: restB.map Dec1Bank.kb) ++ p3) pool := by
        have h1 : List.Perm (kb :: (restB.map Dec1Bank.kb ++ p3)) (kb :: p2) := hperm_r.cons kb
        exact h1.trans ((hp2_perm.cons kb).trans hp1_perm)
      have hsl1_disj_s2 : ∀ w ∈ sl1, w ∉ sl2 ++ restB.map Dec1Bank.kb ++ optL bout := by
        intro w hw hm
        have hcnt : sl1.count w + sl2.count w = (slice reg pos reg.length).count w :=
          count_slice_split reg pos (pos + bsz) reg.length (by (clear * -; omega)) (by (clear * - hrem_gt; omega)) w
        have hle : (slice reg pos reg.length).count w ≤ reg.count w := count_slice_le reg pos reg.length w
        have hpos1 : 0 < sl1.count w := List.count_pos_iff.mpr hw
        have hnd_all : (reg ++ (kb :: (restB.map Dec1Bank.kb ++ p3)) ++ optL bout).Nodup := by
          have hp_a : List.Perm (reg ++ (kb :: (restB.map Dec1Bank.kb ++ p3)) ++ optL bout)
              (reg ++ pool ++ optL bout) :=
            ((hperm_fin.append_left reg).append_right (optL bout))
          exact hp_a.nodup_iff.mpr (nodup_of_count_le hnd (fun q => by simp [count_cons_eq]))
        have hc := List.nodup_iff_count.mp hnd_all w
        have hpos_m : 0 < (sl2 ++ restB.map Dec1Bank.kb ++ optL bout).count w := List.count_pos_iff.mpr hm
        simp only [List.count_append, count_cons_eq] at hc hpos_m
        (clear * - hc hcnt hle hpos1 hpos_m; omega)
      have hsl2_disj_s1 : ∀ w ∈ sl2, w ∉ sl1 ++ optL (some kb) := by
        intro w hw hm
        have hcnt : sl1.count w + sl2.count w = (slice reg pos reg.length).count w :=
          count_slice_split reg pos (pos + bsz) reg.length (by (clear * -; omega)) (by (clear * - hrem_gt; omega)) w
        have hle : (slice reg pos reg.length).count w ≤ reg.count w := count_slice_le reg pos reg.length w
        have hpos2 : 0 < sl2.count w := List.count_pos_iff.mpr hw
        have hc := List.nodup_iff_count.mp hnd_p1 w
        have hpos_m : 0 < (sl1 ++ [kb]).count w := List.count_pos_iff.mpr (by simpa using hm)
        simp only [List.count_append, count_cons_eq, List.count_nil] at hc hpos_m
        (clear * - hc hcnt hle hpos2 hpos_m; omega)
      have hs1_sl2 : regValue sl2 s1.basis = regValue sl2 s.basis :=
        (regValue_eq_iff _ _ _).mpr (fun w hw => hs1fr w (hsl2_disj_s1 w hw))
      have hs2_sl1 : regValue sl1 s2.basis = regValue sl1 s1.basis :=
        (regValue_eq_iff _ _ _).mpr (fun w hw => hs2fr w (hsl1_disj_s2 w hw))
      have hcurB_not_s2 : curB ∉ sl2 ++ restB.map Dec1Bank.kb ++ optL bout := by
        intro hm
        have hnd_all : (curB :: (reg ++ (kb :: (restB.map Dec1Bank.kb ++ p3)) ++ optL bout)).Nodup :=
          ((((hperm_fin.append_left reg).append_right (optL bout)).cons curB)).nodup_iff.mpr hnd
        have hc := List.nodup_iff_count.mp hnd_all curB
        have hle : sl2.count curB ≤ reg.count curB := count_slice_le reg (pos + bsz) reg.length curB
        have hpos_m : 0 < (sl2 ++ restB.map Dec1Bank.kb ++ optL bout).count curB := List.count_pos_iff.mpr hm
        simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hc hpos_m
        (clear * - hc hle hpos_m; omega)
      have hkb_not_s2 : kb ∉ sl2 ++ restB.map Dec1Bank.kb ++ optL bout := by
        intro hm
        have hnd_all : (reg ++ (kb :: (restB.map Dec1Bank.kb ++ p3)) ++ optL bout).Nodup :=
          ((hperm_fin.append_left reg).append_right (optL bout)).nodup_iff.mpr
            (nodup_of_count_le hnd (fun q => by simp [count_cons_eq]))
        have hc := List.nodup_iff_count.mp hnd_all kb
        have hle : sl2.count kb ≤ reg.count kb := count_slice_le reg (pos + bsz) reg.length kb
        have hpos_m : 0 < (sl2 ++ restB.map Dec1Bank.kb ++ optL bout).count kb := List.count_pos_iff.mpr hm
        simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hc hpos_m
        (clear * - hc hle hpos_m; omega)
      have hcurB_not_s1 : curB ∉ sl1 ++ optL (some kb) :=
        not_mem_of_nodup_count hnd_d1 (fun w => by simp [count_cons_eq])
      have hpow_split : 2 ^ (reg.length - pos) = 2 ^ bsz * 2 ^ (reg.length - (pos + bsz)) := by
        rw [← Nat.pow_add]; congr 1; (clear * - hrem_gt; omega)
      have harith := dec1_split_arith (regValue sl1 s.basis) (regValue sl2 s.basis)
        (2 ^ bsz) (2 ^ (reg.length - (pos + bsz))) (s.basis curB)
        (by simpa [hsl1_len] using regValue_lt sl1 s.basis)
        (by simpa [hsl2_len] using regValue_lt sl2 s.basis)
        (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      refine ⟨hperm_fin, by rw [hs2p, hs1p], ?_, ?_, ?_, hs2pool, ?_⟩
      · intro w hw
        have hw_s2 : w ∉ sl2 ++ restB.map Dec1Bank.kb ++ optL bout := fun hm => hw (by
          rw [hsl_split]; simp only [List.mem_append, List.map_cons, List.mem_cons] at hm ⊢
          tauto)
        have hw_s1 : w ∉ sl1 ++ optL (some kb) := fun hm => hw (by
          rw [hsl_split]; simp only [List.mem_append, List.map_cons, List.mem_cons, optL_some, List.mem_singleton] at hm ⊢
          tauto)
        rw [hs2fr w hw_s2, hs1fr w hw_s1]
      · rw [hsl_split, regValue_append_eq, regValue_append_eq, hsl1_len, hs2_sl1, hs1val, hsl1_len,
          hs2val, hs1_sl2, hs1kb_eq, hpow_split]
        exact harith.1
      · intro bo hbo
        have hbo_not_s1 : bo ∉ sl1 ++ optL (some kb) := by
          intro hm
          have hc := List.nodup_iff_count.mp hnd_p1 bo
          have hle : sl1.count bo ≤ reg.count bo := count_slice_le reg pos (pos + bsz) bo
          have hpos_m : 0 < (sl1 ++ [kb]).count bo := List.count_pos_iff.mpr (by simpa using hm)
          simp only [List.count_append, count_cons_eq, hbo, optL_some, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc hpos_m
          (clear * - hc hle hpos_m; omega)
        rw [hs2bo bo hbo, hs1fr bo hbo_not_s1, hs1kb_eq, hs1_sl2, hsl_split, regValue_append_eq, hsl1_len]
        exact congrArg (s.basis bo ^^ ·) harith.2
      · -- Dec1BanksRevValid on (⟨pos, bsz, curB, kb⟩ :: restB).reverse = restB.reverse ++ [⟨pos, bsz, curB, kb⟩]
        have hrev_app : ∀ (L : List Dec1Bank) (bk0 : Dec1Bank) (av : Nat) (b : BasisState),
            Dec1BanksRevValid reg kb L av b →
            bk0.pos + bk0.bsz ≤ reg.length → bk0.bsz - 1 ≤ av + L.length →
            bk0.bin = curB →
            b bk0.kb = (b curB && allBits (slice reg bk0.pos (bk0.pos + bk0.bsz)) b) →
            bk0.kb = kb →
            Dec1BanksRevValid reg curB (L ++ [bk0]) av b := by
          intro L bk0 av b hL h1 h2 h3 h4 h5
          induction L generalizing av with
          | nil =>
            exact ⟨h1, by simpa using h2, Or.inl h3, by rw [h3]; exact h4, trivial⟩
          | cons e es ihe =>
            obtain ⟨eh1, eh2, esrc, ekb, erest⟩ := hL
            refine ⟨eh1, eh2, ?_, ekb, ihe (av + 1) erest (by simp at h2 ⊢; (clear * - h2; omega))⟩
            rcases esrc with heq | hm
            · right; simp [heq, h5]
            · right; simp [hm]
        have hrev_len : restB.reverse.length = restB.length := List.length_reverse
        have hlen_p3 : p3.length + restB.length = pool.length - 1 := by
          have := hperm_r.length_eq
          simp only [List.length_append, List.length_map] at this
          omega
        rw [List.reverse_cons]
        refine hrev_app restB.reverse ⟨pos, bsz, curB, kb⟩ p3.length s2.basis hs2rev
          (by dsimp only; (clear * - hrem_gt; omega)) (by dsimp only; rw [hrev_len]; (clear * - hlen_p3 hbsz_le; omega)) rfl ?_ rfl
        have hs2kb : s2.basis kb = (s.basis curB && decide (regValue sl1 s.basis = 0)) := by
          rw [hs2fr kb hkb_not_s2, hs1kb_eq]
        have hs2curB : s2.basis curB = s.basis curB := by
          rw [hs2fr curB hcurB_not_s2, hs1fr curB hcurB_not_s1]
        rw [hs2kb, hs2curB, allBits_eq_decide_regValue_max, hs2_sl1, hs1val, hsl1_len]
        exact (dec1_borrow_iff_all1s (regValue sl1 s.basis) (2 ^ bsz) (s.basis curB)
          (by simpa [hsl1_len] using regValue_lt sl1 s.basis) (Nat.two_pow_pos _)).symm

/-- Capacity predicate matching the exact recursion of `dec1KbankAux`. -/
def dec1Fits : Nat → Nat → Nat → Prop
  | 0, _, _ => False
  | fuel + 1, n, av =>
      n - 1 ≤ av ∨
      n ≤ av * (av + 1) / 2 - 1 ∨
      (let av2 := av - 1
       let kMax2 := (av2 + 2) / 2
       let maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
       let maxDec2 := av2 * (av2 + 1) / 2 - 1
       let mid := if n ≤ maxAnd2 + maxDec2 then max 1 (n - maxDec2) else min (max 2 maxAnd2) (n / 2)
       1 ≤ av ∧ mid ≤ n ∧
       dec1Fits fuel mid av2 ∧
       dec1Fits fuel (n - mid) av2 ∧
       andChainFits (mid + 2) (mid + 1) av2)

/-- Boolean decision procedure for `dec1Fits`. -/
def dec1FitsB : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, n, av =>
      decide (n - 1 ≤ av) ||
      decide (n ≤ av * (av + 1) / 2 - 1) ||
      (let av2 := av - 1
       let kMax2 := (av2 + 2) / 2
       let maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
       let maxDec2 := av2 * (av2 + 1) / 2 - 1
       let mid := if n ≤ maxAnd2 + maxDec2 then max 1 (n - maxDec2) else min (max 2 maxAnd2) (n / 2)
       decide (1 ≤ av) && decide (mid ≤ n) &&
       dec1FitsB fuel mid av2 &&
       dec1FitsB fuel (n - mid) av2 &&
       andChainFitsB (mid + 2) (mid + 1) av2)

theorem dec1FitsB_sound (fuel n av : Nat) (h : dec1FitsB fuel n av = true) :
    dec1Fits fuel n av := by
  induction fuel generalizing n av with
  | zero => simp [dec1FitsB] at h
  | succ f ih =>
    simp only [dec1FitsB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold dec1Fits
    rcases h with (h1 | h2) | ⟨⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩, h3e⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h3a, h3b, ih _ _ h3c, ih _ _ h3d, andChainFitsB_sound _ _ _ h3e⟩)

theorem dec1KbankAux_spec (fuel : Nat) (reg : List Wire) (binW : Wire) (boutW : Option Wire) (pool : Pool)
    (hfits : dec1Fits fuel reg.length pool.length)
    (hnd : (binW :: (reg ++ pool ++ optL boutW)).Nodup)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := dec1KbankAux fuel reg binW boutW pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ reg ++ pool ++ optL boutW → s'.basis w = s.basis w) ∧
    regValue reg s'.basis = (2 ^ reg.length + regValue reg s.basis - (s.basis binW).toNat) % 2 ^ reg.length ∧
    (∀ bo, boutW = some bo →
      s'.basis bo = (s.basis bo ^^ (s.basis binW && decide (regValue reg s.basis = 0)))) ∧
    AllZero res.2 s'.basis := by
  induction fuel generalizing reg binW boutW pool s m with
  | zero => cases hfits
  | succ f ih =>
    dsimp only [dec1KbankAux]
    by_cases hflat : reg.length - 1 ≤ pool.length
    · simp only [hflat, ↓reduceIte]
      obtain ⟨hplen, hperm, hp, hfr, hv, hbo, hzp⟩ := dec1BankFwd_spec reg binW boutW pool hflat hnd s m hpool
      exact ⟨hplen, hperm, hp, fun w hw => hfr w (fun hm => hw (by simp only [List.mem_append] at hm ⊢; tauto)),
        hv, hbo, hzp⟩
    · simp only [hflat, ↓reduceIte]
      by_cases h2lvl : reg.length > pool.length * (pool.length + 1) / 2 - 1
      · simp only [h2lvl, ↓reduceIte]
        have hrec : let av2 := pool.length - 1
            let kMax2 := (av2 + 2) / 2
            let maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
            let maxDec2 := av2 * (av2 + 1) / 2 - 1
            let mid := if reg.length ≤ maxAnd2 + maxDec2 then max 1 (reg.length - maxDec2)
                       else min (max 2 maxAnd2) (reg.length / 2)
            1 ≤ pool.length ∧ mid ≤ reg.length ∧
            dec1Fits f mid av2 ∧ dec1Fits f (reg.length - mid) av2 ∧
            andChainFits (mid + 2) (mid + 1) av2 := by
          unfold dec1Fits at hfits
          rcases hfits with h | h | h
          · exact absurd h hflat
          · (clear * - h h2lvl; omega)
          · exact h
        set av2 := pool.length - 1
        set kMax2 := (av2 + 2) / 2
        set maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
        set maxDec2 := av2 * (av2 + 1) / 2 - 1
        set mid := if reg.length ≤ maxAnd2 + maxDec2 then max 1 (reg.length - maxDec2)
                   else min (max 2 maxAnd2) (reg.length / 2)
        obtain ⟨hpool_pos, hmid_le, hfitA, hfitB, hfitU⟩ := hrec
        obtain ⟨hp1_len, hp1_perm⟩ := alloc1_perm pool hpool_pos
        set mb := (alloc1 pool).1
        set p1 := (alloc1 pool).2
        set regL := reg.take mid
        set regR := reg.drop mid
        have hL_len : regL.length = mid := by
          dsimp only [regL]; rw [List.length_take]; exact Nat.min_eq_left hmid_le
        have hR_len : regR.length = reg.length - mid := by simp [regR]
        have hreg_split : reg = regL ++ regR := (List.take_append_drop mid reg).symm
        have hnd_p1 : (binW :: (reg ++ (mb :: p1) ++ optL boutW)).Nodup :=
          (((hp1_perm.append_left reg).append_right (optL boutW)).cons binW).nodup_iff.mpr hnd
        have hz_p1 : AllZero p1 s.basis := fun w hw => hpool w (hp1_perm.subset (by simp [hw]))
        have hmb0 : s.basis mb = false := hpool mb (hp1_perm.subset (by simp))
        set rA := dec1KbankAux f regL binW (some mb) p1
        set rB := dec1KbankAux f regR mb boutW rA.2
        set rU := uncompDec1BoutKbank regL binW mb rB.2
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 rA.1 rB.1 rU.1 m s
        rw [hrun]
        -- Step 1: rA
        have hnd_A : (binW :: (regL ++ p1 ++ optL (some mb))).Nodup :=
          nodup_of_count_le hnd_p1 (fun w => by
            dsimp only [regL]; have hz10 := count_take_le reg mid w; simp only [List.count_append, count_cons_eq, optL_some, List.count_nil]; (clear * - hz10; omega))
        obtain ⟨hp2_len, hp2_perm, hs1p, hs1fr, hs1val, hs1mb, hs1pool⟩ :=
          ih regL binW (some mb) p1 (by rw [hL_len, hp1_len]; exact hfitA) hnd_A s m1 hz_p1
        set s1 := run rA.1 m1 s
        have hs1mb_eq : s1.basis mb = (s.basis binW && decide (regValue regL s.basis = 0)) := by
          rw [hs1mb mb rfl, hmb0, Bool.false_xor]
        -- Step 2: rB
        have hnd_B : (mb :: (regR ++ rA.2 ++ optL boutW)).Nodup := by
          have hp_B : List.Perm (mb :: (regR ++ rA.2 ++ optL boutW))
              (regR ++ (mb :: p1) ++ optL boutW) := by
            have h1 : List.Perm (mb :: (regR ++ (rA.2 ++ optL boutW))) (regR ++ (mb :: (rA.2 ++ optL boutW))) :=
              List.perm_middle.symm
            have h1' : List.Perm (mb :: (regR ++ rA.2 ++ optL boutW)) (regR ++ (mb :: rA.2) ++ optL boutW) := by
              simpa only [List.append_assoc, List.cons_append] using h1
            exact h1'.trans (((hp2_perm.cons mb).append_left regR).append_right (optL boutW))
          exact hp_B.nodup_iff.mpr (nodup_of_count_le hnd_p1 (fun w => by
            dsimp only [regR]; have hz11 := count_drop_le reg mid w; simp only [List.count_append, count_cons_eq]; (clear * - hz11; omega)))
        obtain ⟨hp3_len, hp3_perm, hs2p, hs2fr, hs2val, hs2bo, hs2pool⟩ :=
          ih regR mb boutW rA.2 (by rw [hR_len, hp2_len, hp1_len]; exact hfitB) hnd_B s1 m2 hs1pool
        set s2 := run rB.1 m2 s1
        have hp3_p1 : List.Perm rB.2 p1 := hp3_perm.trans hp2_perm
        -- Step 3: rU
        have hnd_U : (binW :: mb :: (regL ++ rB.2)).Nodup := by
          have hp_U : List.Perm (binW :: mb :: (regL ++ rB.2)) (binW :: (regL ++ (mb :: p1))) := by
            have h1 : List.Perm (mb :: (regL ++ rB.2)) (regL ++ (mb :: rB.2)) :=
              List.perm_middle.symm
            exact (h1.trans ((hp3_p1.cons mb).append_left regL)).cons binW
          exact hp_U.nodup_iff.mpr (nodup_of_count_le hnd_p1 (fun w => by
            dsimp only [regL]; have hz12 := count_take_le reg mid w; simp only [List.count_append, count_cons_eq]; (clear * - hz12; omega)))
        obtain ⟨hp4_len, hp4_perm, hs3p, hs3fr, hs3mb, hs3pool⟩ :=
          uncompDec1BoutKbank_spec regL binW mb rB.2
            (by rw [hL_len, hp3_len, hp2_len, hp1_len]; exact hfitU) hnd_U s2 m3 hs2pool
        set s3 := run rU.1 m3 s2
        have hperm_fin : List.Perm (release1 mb rU.2) pool :=
          ((hp4_perm.trans hp3_p1).cons mb).trans hp1_perm
        -- Wire disjointness facts
        have hregR_not_A : ∀ w ∈ regR, w ∉ regL ++ p1 ++ optL (some mb) := fun w hw hm => by
          have hcnt : regL.count w + regR.count w = reg.count w := count_take_add_drop reg mid w
          have hpos : 0 < regR.count w := List.count_pos_iff.mpr hw
          have hc := List.nodup_iff_count.mp hnd_p1 w
          have hpos_m : 0 < (regL ++ p1 ++ [mb]).count w := List.count_pos_iff.mpr (by simpa using hm)
          simp only [List.count_append, count_cons_eq, List.count_nil] at hc hpos_m; (clear * - hc hcnt hpos hpos_m; omega)
        have hregL_not_B : ∀ w ∈ regL, w ∉ regR ++ rA.2 ++ optL boutW := fun w hw hm => by
          have hcnt : regL.count w + regR.count w = reg.count w := count_take_add_drop reg mid w
          have hpos : 0 < regL.count w := List.count_pos_iff.mpr hw
          have hnd_a2 : (binW :: (reg ++ (mb :: rA.2) ++ optL boutW)).Nodup :=
            ((((hp2_perm.cons mb).append_left reg).append_right (optL boutW)).cons binW).nodup_iff.mpr hnd_p1
          have hc := List.nodup_iff_count.mp hnd_a2 w
          have hpos_m : 0 < (regR ++ rA.2 ++ optL boutW).count w := List.count_pos_iff.mpr hm
          simp only [List.count_append, count_cons_eq] at hc hpos_m; (clear * - hc hcnt hpos hpos_m; omega)
        have hreg_not_U : ∀ w ∈ reg, w ∉ mb :: rB.2 := fun w hw hm => by
          have hwp : w ∈ pool := hp1_perm.subset (by
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp
            · simp [hp3_p1.subset hm'])
          exact mem_not_mem_of_nodup hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw hwp
        have hbin_not_A : binW ∉ regL ++ p1 ++ optL (some mb) :=
          not_mem_of_nodup_count hnd_A (fun w => by simp [count_cons_eq])
        have hbin_not_B : binW ∉ regR ++ rA.2 ++ optL boutW := by
          have hnd_a2 : (binW :: (reg ++ (mb :: rA.2) ++ optL boutW)).Nodup :=
            ((((hp2_perm.cons mb).append_left reg).append_right (optL boutW)).cons binW).nodup_iff.mpr hnd_p1
          exact not_mem_of_nodup_count hnd_a2 (fun w => by
            dsimp only [regR]; have hz13 := count_drop_le reg mid w; simp only [List.count_append, count_cons_eq]; (clear * - hz13; omega))
        have hmb_not_B : mb ∉ regR ++ rA.2 ++ optL boutW :=
          not_mem_of_nodup_count hnd_B (fun w => by simp [count_cons_eq])
        have hs1_R : regValue regR s1.basis = regValue regR s.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs1fr w (hregR_not_A w hw))
        have hs2_L : regValue regL s2.basis = regValue regL s1.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs2fr w (hregL_not_B w hw))
        have hs3_L : regValue regL s3.basis = regValue regL s2.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs3fr w (hreg_not_U w (List.mem_of_mem_take hw)))
        have hs3_R : regValue regR s3.basis = regValue regR s2.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs3fr w (hreg_not_U w (List.mem_of_mem_drop hw)))
        have hs3mb0 : s3.basis mb = false := by
          rw [hs3mb, hs2fr mb hmb_not_B, hs1mb_eq, hs2fr binW hbin_not_B, hs1fr binW hbin_not_A,
            allBits_eq_decide_regValue_max, hs2_L, hs1val, hL_len]
          rw [dec1_borrow_iff_all1s (regValue regL s.basis) (2 ^ mid) (s.basis binW)
            (by simpa [hL_len] using regValue_lt regL s.basis) (Nat.two_pow_pos _), Bool.xor_self]
        have hpow_split : 2 ^ reg.length = 2 ^ mid * 2 ^ (reg.length - mid) := by
          rw [← Nat.pow_add]; congr 1; exact (Nat.add_sub_of_le hmid_le).symm
        have harith := dec1_split_arith (regValue regL s.basis) (regValue regR s.basis)
          (2 ^ mid) (2 ^ (reg.length - mid)) (s.basis binW)
          (by simpa [hL_len] using regValue_lt regL s.basis)
          (by simpa [hR_len] using regValue_lt regR s.basis)
          (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        refine ⟨hperm_fin.length_eq, hperm_fin, by rw [hs3p, hs2p, hs1p], ?_, ?_, ?_,
          AllZero.cons hs3mb0 hs3pool⟩
        · intro w hw
          have hw_p1 : w ∉ p1 := fun hm => hw (by simp [hp1_perm.subset (List.mem_cons_of_mem mb hm)])
          have hw_mb : w ≠ mb := fun heq => hw (by subst heq; simp [hp1_perm.subset (List.mem_cons_self ..)])
          have hw_rA : w ∉ rA.2 := fun hm => hw_p1 (hp2_perm.subset hm)
          have hw_rB : w ∉ rB.2 := fun hm => hw_p1 (hp3_p1.subset hm)
          have hw_L : w ∉ regL := fun hm => hw (by simp [List.mem_of_mem_take hm])
          have hw_R : w ∉ regR := fun hm => hw (by simp [List.mem_of_mem_drop hm])
          have hw_bo : w ∉ optL boutW := fun hm => hw (by simp [hm])
          rw [hs3fr w (by simp [hw_mb, hw_rB]), hs2fr w (by simp [hw_R, hw_rA, hw_bo]),
            hs1fr w (by simp [hw_L, hw_p1, hw_mb])]
        · rw [hreg_split, regValue_append_eq, regValue_append_eq, hL_len, hs3_L, hs2_L, hs1val, hL_len,
            hs3_R, hs2val, hR_len, hs1_R, hs1mb_eq, ← hreg_split, hpow_split]
          exact harith.1
        · intro bo hbo
          have hbo_not_U : bo ∉ mb :: rB.2 := by
            intro hm
            have hbo_p : bo ∈ pool := hp1_perm.subset (by
              rcases List.mem_cons.mp hm with rfl | hm'
              · simp
              · simp [hp3_p1.subset hm'])
            have hc := List.nodup_iff_count.mp hnd bo
            have h1 : 0 < pool.count bo := List.count_pos_iff.mpr hbo_p
            simp [count_cons_eq, hbo] at hc; (clear * - h1 hc; omega)
          have hbo_not_A : bo ∉ regL ++ p1 ++ optL (some mb) := by
            intro hm
            have hc := List.nodup_iff_count.mp hnd_p1 bo
            have hle : regL.count bo ≤ reg.count bo := count_take_le reg mid bo
            have hpos_m : 0 < (regL ++ p1 ++ [mb]).count bo := List.count_pos_iff.mpr (by simpa using hm)
            simp only [List.count_append, count_cons_eq, hbo, optL_some, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc hpos_m
            (clear * - hc hle hpos_m; omega)
          rw [hs3fr bo hbo_not_U, hs2bo bo hbo, hs1fr bo hbo_not_A, hs1mb_eq, hs1_R,
            hreg_split, regValue_append_eq, hL_len]
          exact congrArg (s.basis bo ^^ ·) harith.2
      · simp only [h2lvl, ↓reduceIte]
        have hpos_lt : 0 < reg.length := by (clear * - hflat; omega)
        have hcap1 : reg.length - 0 ≤ kbcCap pool.length := by
          unfold kbcCap; (clear * - h2lvl; omega)
        set rF := dec1Kbank1LvlFwd reg.length reg 0 binW boutW pool
        set rR := dec1Kbank1LvlRev reg rF.2.1.reverse rF.2.2
        obtain ⟨m1, m2, hrun⟩ := run_append2 rF.1 rR.1 m s
        rw [hrun]
        obtain ⟨hperm1, hs1p, hs1fr, hs1val, hs1bo, hs1pool, hs1rev⟩ :=
          dec1Kbank1LvlFwd_spec reg.length reg 0 binW boutW pool hpos_lt (by (clear * -; omega)) hcap1 hnd s m1 hpool
        set s1 := run rF.1 m1 s
        have hperm1_rev : List.Perm (rF.2.1.reverse.map Dec1Bank.kb ++ rF.2.2) pool := by
          have hr : List.Perm (rF.2.1.reverse.map Dec1Bank.kb) (rF.2.1.map Dec1Bank.kb) :=
            (List.reverse_perm _).map Dec1Bank.kb
          exact (hr.append_right _).trans hperm1
        have hnd_rev : (binW :: (reg ++ rF.2.1.reverse.map Dec1Bank.kb ++ rF.2.2)).Nodup := by
          have hp_r : List.Perm (binW :: (reg ++ rF.2.1.reverse.map Dec1Bank.kb ++ rF.2.2))
              (binW :: (reg ++ pool)) := by
            simpa [List.append_assoc] using (hperm1_rev.append_left reg).cons binW
          exact hp_r.nodup_iff.mpr (nodup_of_count_le hnd (fun w => by simp [count_cons_eq]))
        obtain ⟨hplen2, hperm2, hs2p, hs2fr, hs2pool⟩ :=
          dec1Kbank1LvlRev_spec reg binW rF.2.1.reverse rF.2.2 hnd_rev s1 m2 hs1pool hs1rev
        set s2 := run rR.1 m2 s1
        have hperm_fin : List.Perm rR.2 pool := hperm2.trans hperm1_rev
        have hreg_not_kb : ∀ w ∈ reg, w ∉ rF.2.1.reverse.map Dec1Bank.kb := fun w hw hm =>
          mem_not_mem_of_nodup hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
            hw (hperm1_rev.subset (List.mem_append_left _ hm))
        refine ⟨hperm_fin.length_eq, hperm_fin, by rw [hs2p, hs1p], ?_, ?_, ?_, hs2pool⟩
        · intro w hw
          have hw_kb : w ∉ rF.2.1.reverse.map Dec1Bank.kb := fun hm =>
            hw (List.mem_append_left _ (List.mem_append_right _ (hperm1_rev.subset (List.mem_append_left _ hm))))
          have hw_kb' : w ∉ rF.2.1.map Dec1Bank.kb := fun hm =>
            hw (List.mem_append_left _ (List.mem_append_right _ (hperm1.subset (List.mem_append_left _ hm))))
          have hw_s1 : w ∉ slice reg 0 reg.length ++ rF.2.1.map Dec1Bank.kb ++ optL boutW := by
            rw [slice_zero_length]; intro hm
            rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_append.mp hm with hm | hm
              · exact hw (List.mem_append_left _ (List.mem_append_left _ hm))
              · exact hw_kb' hm
            · exact hw (List.mem_append_right _ hm)
          rw [hs2fr w hw_kb, hs1fr w hw_s1]
        · have hs2_reg : regValue reg s2.basis = regValue reg s1.basis :=
            (regValue_eq_iff _ _ _).mpr (fun w hw => hs2fr w (hreg_not_kb w hw))
          rw [hs2_reg]; simpa [slice_zero_length] using hs1val
        · intro bo hbo
          have hbo_not_kb : bo ∉ rF.2.1.reverse.map Dec1Bank.kb := fun hm => by
            have hbo_p : bo ∈ pool := hperm1_rev.subset (List.mem_append_left _ hm)
            have hc := List.nodup_iff_count.mp hnd bo
            have h1 : 0 < pool.count bo := List.count_pos_iff.mpr hbo_p
            simp [count_cons_eq, hbo] at hc; (clear * - h1 hc; omega)
          rw [hs2fr bo hbo_not_kb]; simpa [slice_zero_length] using hs1bo bo hbo

theorem dec1Kbank_spec (reg : List Wire) (binW : Wire) (boutW : Option Wire) (pool : Pool)
    (hfits : dec1Fits (reg.length + 1) reg.length pool.length)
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
  dec1KbankAux_spec (reg.length + 1) reg binW boutW pool hfits hnd s m hpool

end ECDSAAdd.Entrant.W4_Toom4_Sem56
end

section
-- Section: W4_Toom4_Sem56b
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Sem56b`: Section 5D constant adders and the Section 6 `977` carry toggles

Specifications (all measurement tapes, exact phase preservation, clean carries) for
- `addFlagConstK` / `subFlagConstK` / `carryOutFlagConstK` (flag-masked constant add / sub / carry-out),
- `carry977Loop` / `toggleCarry977` (unmasked constant carry-out toggle).
Same namespace as Part 1 (`W4_Toom4_Sem56`).
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem56

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

/-! ## Generic helpers -/

theorem run_measX_cons (t : Wire) (cs : List Correction) (p : Program) (m : List Bool) (s : State)
    (hco : s.basis t = corrEval cs (writeBit s.basis t false)) :
    run (.measureX t [] cs :: p) m s = run p m.tail ⟨s.phase, writeBit s.basis t false⟩ := by
  have h : measureAndCorrect t [] cs (m.headD false) s = ⟨s.phase, writeBit s.basis t false⟩ :=
    measureX_peel t cs s m hco
  show run p m.tail (measureAndCorrect t [] cs (m.headD false) s) = _
  rw [h]

private theorem addc_step (a0 b0 c0 : Bool) (Ahi Bhi M : Nat) (hM : 0 < M) :
    (b0 ^^ (a0 ^^ c0)).toNat + 2 * ((Bhi + Ahi + (maj3 c0 b0 a0).toNat) % M) =
      (b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat) % (2 * M) ∧
    decide (M ≤ Bhi + Ahi + (maj3 c0 b0 a0).toNat) =
      decide (2 * M ≤ b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat) := by
  have h1 : (b0 ^^ (a0 ^^ c0)).toNat + 2 * (maj3 c0 b0 a0).toNat = b0.toNat + a0.toNat + c0.toNat := by
    cases a0 <;> cases b0 <;> cases c0 <;> rfl
  have hlt2 : (b0 ^^ (a0 ^^ c0)).toNat < 2 := by cases (b0 ^^ (a0 ^^ c0)) <;> decide
  set s0 := (b0 ^^ (a0 ^^ c0)).toNat
  set c1 := (maj3 c0 b0 a0).toNat
  have htot : b0.toNat + 2 * Bhi + (a0.toNat + 2 * Ahi) + c0.toNat = s0 + 2 * (Bhi + Ahi + c1) := by
    (clear * - h1; omega)
  rw [htot]
  have hmod : (s0 + 2 * (Bhi + Ahi + c1)) % (2 * M) = s0 + 2 * ((Bhi + Ahi + c1) % M) := by
    have hdiv := Nat.mod_add_div (Bhi + Ahi + c1) M
    have hltM : (Bhi + Ahi + c1) % M < M := Nat.mod_lt _ hM
    have hrew : s0 + 2 * (Bhi + Ahi + c1) =
        (s0 + 2 * ((Bhi + Ahi + c1) % M)) + (2 * M) * ((Bhi + Ahi + c1) / M) := by
      have hz1 : 2 * (Bhi + Ahi + c1) = 2 * ((Bhi + Ahi + c1) % M) + (2 * M) * ((Bhi + Ahi + c1) / M) := by
        calc 2 * (Bhi + Ahi + c1)
            = 2 * ((Bhi + Ahi + c1) % M + M * ((Bhi + Ahi + c1) / M)) := by rw [hdiv]
          _ = 2 * ((Bhi + Ahi + c1) % M) + (2 * M) * ((Bhi + Ahi + c1) / M) := by ring
      (clear * - hz1; omega)
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by (clear * - hlt2 hltM; omega))]
  refine ⟨hmod.symm, ?_⟩
  by_cases hge : M ≤ Bhi + Ahi + c1
  · simp [hge, show 2 * M ≤ s0 + 2 * (Bhi + Ahi + c1) by (clear * - hge; omega)]
  · simp [hge, show ¬ (2 * M ≤ s0 + 2 * (Bhi + Ahi + c1)) by (clear * - hge hlt2; omega)]

private theorem mod_two_pow_succ_split (k n : Nat) :
    k % 2 ^ (n + 1) = k % 2 + 2 * (k / 2 % 2 ^ n) := by
  rw [Nat.pow_succ', Nat.mod_mul]

private theorem flagConst_split (f : Bool) (k n : Nat) :
    (if f then k % 2 ^ (n + 1) else 0) =
      (f && (k % 2 == 1)).toNat + 2 * (if f then k / 2 % 2 ^ n else 0) := by
  cases f
  · simp
  · simp only [if_true, Bool.true_and, ↓reduceIte]
    rw [mod_two_pow_succ_split]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private theorem const_split (k n : Nat) :
    k % 2 ^ (n + 1) = (k % 2 == 1).toNat + 2 * (k / 2 % 2 ^ n) := by
  rw [mod_two_pow_succ_split]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private theorem one_bit_sum (b0 a0 c0 : Bool) :
    (b0 ^^ (a0 ^^ c0)).toNat = (b0.toNat + a0.toNat + c0.toNat) % 2 ∧
    maj3 c0 b0 a0 = decide (2 ≤ b0.toNat + a0.toNat + c0.toNat) := by
  cases a0 <;> cases b0 <;> cases c0 <;> decide

private theorem flagConst_one (f : Bool) (k : Nat) :
    (if f then k % 2 ^ 1 else 0) = (f && (k % 2 == 1)).toNat := by
  cases f
  · simp
  · simp only [if_true, Bool.true_and, ↓reduceIte, Nat.pow_one]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

/-! ## Section 5D-1: `addFlagConstK` -/

/-- Forward carry gadget of one `addFlagConstKAux` step (verbatim from the definition). -/
def afFwd (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire) : Program :=
  if bit then
    match cin with
    | none    => [.CCX flag b co]
    | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag]
  else
    match cin with
    | none    => []
    | some ci => [.CCX ci b co]

/-- Backward (measurement-based) carry clear of one `addFlagConstKAux` step. -/
def afBwd (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire) : Program :=
  if bit then
    match cin with
    | none    => [.measureX co [] [.CZ flag b], .CX flag b]
    | some ci => [.CX ci co, .measureX co [] [.CZ flag b, .CZ ci b], .CX flag b]
  else
    match cin with
    | none    => []
    | some ci => [.measureX co [] [.CZ ci b], .CX ci b]

/-- Unmasked single-bit pieces of the `cout = none` single-bit body. -/
def bitCX (flag b : Wire) (bit : Bool) : Program := if bit then [.CX flag b] else []
def cinCX (b : Wire) (cin : Option Wire) : Program :=
  match cin with
  | some ci => [.CX ci b]
  | none => []

/-- The single-bit body of `addFlagConstKAux`. -/
def afOne (flag : Wire) (bit : Bool) (b : Wire) (cin cout : Option Wire) : Program :=
  match cout with
  | none => bitCX flag b bit ++ cinCX b cin
  | some co =>
      if bit then
        match cin with
        | none    => [.CCX flag b co, .CX flag b]
        | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX flag b]
      else
        match cin with
        | none    => []
        | some ci => [.CCX ci b co, .CX ci b]

theorem addFlagConstKAux_one (flag : Wire) (k : Nat) (b : Wire) (cs : List Wire)
    (cin cout : Option Wire) :
    addFlagConstKAux flag k [b] cs cin cout = afOne flag (k % 2 == 1) b cin cout := by
  cases cout <;> cases cin <;> rfl

theorem addFlagConstKAux_cons2 (flag : Wire) (k : Nat) (b b' : Wire) (bs : List Wire)
    (co : Wire) (cs' : List Wire) (cin cout : Option Wire) :
    addFlagConstKAux flag k (b :: b' :: bs) (co :: cs') cin cout =
      afFwd flag (k % 2 == 1) cin b co ++
        addFlagConstKAux flag (k / 2) (b' :: bs) cs' (some co) cout ++
        afBwd flag (k % 2 == 1) cin b co := by
  rfl

theorem afFwd_props (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire)
    (hfb : flag ≠ b) (hfc : flag ≠ co) (hbc : b ≠ co)
    (hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ co)
    (s : State) (m : List Bool) :
    (run (afFwd flag bit cin b co) m s).phase = s.phase ∧
    (∀ w, w ≠ b → w ≠ co → (run (afFwd flag bit cin b co) m s).basis w = s.basis w) ∧
    (run (afFwd flag bit cin b co) m s).basis b = (s.basis b ^^ (bit && optBit cin s.basis)) ∧
    (run (afFwd flag bit cin b co) m s).basis co =
      (s.basis co ^^ maj3 (optBit cin s.basis) (s.basis b) (s.basis flag && bit)) := by
  cases bit
  · cases cin with
    | none =>
      have hprog : afFwd flag false none b co = [] := rfl
      rw [hprog]
      refine ⟨rfl, fun w _ _ => rfl, ?_, ?_⟩ <;> simp only [run_nil, optBit_none] <;>
        cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      have hprog : afFwd flag false (some ci) b co = [.CCX ci b co] := rfl
      rw [hprog]
      refine ⟨rfl, fun w hwb hwc => ?_, ?_, ?_⟩ <;>
        simp only [run_CCX_cons, run_nil, optBit_some] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne]) <;>
        cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> cases s.basis ci <;> rfl
  · cases cin with
    | none =>
      have hprog : afFwd flag true none b co = [.CCX flag b co] := rfl
      rw [hprog]
      refine ⟨rfl, fun w hwb hwc => ?_, ?_, ?_⟩ <;>
        simp only [run_CCX_cons, run_nil, optBit_none] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne]) <;>
        cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      have hprog : afFwd flag true (some ci) b co =
          [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag] := rfl
      rw [hprog]
      refine ⟨rfl, fun w hwb hwc => ?_, ?_, ?_⟩
      · by_cases hwf : w = flag
        · rw [hwf]
          simp only [run_CX_cons, run_CCX_cons, run_nil]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis flag <;> cases s.basis ci <;> rfl
        · simp only [run_CX_cons, run_CCX_cons, run_nil]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        cases s.basis b <;> cases s.basis ci <;> rfl
      · simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> cases s.basis ci <;> rfl

theorem afBwd_props (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire)
    (hfb : flag ≠ b) (hfc : flag ≠ co) (hbc : b ≠ co)
    (hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ co)
    (b0 : Bool) (s : State) (m : List Bool)
    (hb : s.basis b = (b0 ^^ (bit && optBit cin s.basis)))
    (hco : s.basis co = maj3 (optBit cin s.basis) b0 (s.basis flag && bit)) :
    (run (afBwd flag bit cin b co) m s).phase = s.phase ∧
    (∀ w, w ≠ b → w ≠ co → (run (afBwd flag bit cin b co) m s).basis w = s.basis w) ∧
    (run (afBwd flag bit cin b co) m s).basis b =
      (b0 ^^ ((s.basis flag && bit) ^^ optBit cin s.basis)) ∧
    (run (afBwd flag bit cin b co) m s).basis co = false := by
  cases bit
  · cases cin with
    | none =>
      have hprog : afBwd flag false none b co = [] := rfl
      rw [hprog]
      simp only [optBit_none] at hb hco
      refine ⟨rfl, fun w _ _ => rfl, ?_, ?_⟩ <;> simp only [run_nil, optBit_none]
      · rw [hb]; cases b0 <;> cases s.basis flag <;> rfl
      · rw [hco]; cases b0 <;> cases s.basis flag <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      simp only [optBit_some] at hb hco
      have hprog : afBwd flag false (some ci) b co = [.measureX co [] [.CZ ci b], .CX ci b] := rfl
      have hm : s.basis co = corrEval [.CZ ci b] (writeBit s.basis co false) := by
        simp only [corrEval]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        rw [hco, hb]
        cases s.basis ci <;> cases b0 <;> cases s.basis flag <;> rfl
      rw [hprog, run_measX_cons _ _ _ _ _ hm]
      refine ⟨rfl, fun w hwb hwc => ?_, ?_, ?_⟩ <;> simp only [run_CX_cons, run_nil, optBit_some] <;>
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · rw [hb]; cases s.basis ci <;> cases b0 <;> cases s.basis flag <;> rfl
  · cases cin with
    | none =>
      simp only [optBit_none] at hb hco
      have hprog : afBwd flag true none b co = [.measureX co [] [.CZ flag b], .CX flag b] := rfl
      have hm : s.basis co = corrEval [.CZ flag b] (writeBit s.basis co false) := by
        simp only [corrEval]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        rw [hco, hb]
        cases s.basis flag <;> cases b0 <;> rfl
      rw [hprog, run_measX_cons _ _ _ _ _ hm]
      refine ⟨rfl, fun w hwb hwc => ?_, ?_, ?_⟩ <;> simp only [run_CX_cons, run_nil, optBit_none] <;>
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · rw [hb]; cases s.basis flag <;> cases b0 <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      simp only [optBit_some] at hb hco
      have hprog : afBwd flag true (some ci) b co =
          [.CX ci co, .measureX co [] [.CZ flag b, .CZ ci b], .CX flag b] := rfl
      have hm : (writeBit s.basis co (s.basis co ^^ s.basis ci)) co =
          corrEval [.CZ flag b, .CZ ci b]
            (writeBit (writeBit s.basis co (s.basis co ^^ s.basis ci)) co false) := by
        simp only [corrEval]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        rw [hco, hb]
        cases s.basis ci <;> cases b0 <;> cases s.basis flag <;> rfl
      rw [hprog, run_CX_cons, run_measX_cons _ _ _ _ _ hm]
      refine ⟨rfl, fun w hwb hwc => ?_, ?_, ?_⟩ <;> simp only [run_CX_cons, run_nil, optBit_some] <;>
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · rw [hb]; cases s.basis ci <;> cases b0 <;> cases s.basis flag <;> rfl

theorem afOne_props (flag : Wire) (bit : Bool) (b : Wire) (cin cout : Option Wire)
    (hfb : flag ≠ b)
    (hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b)
    (hco : ∀ co, cout = some co → co ≠ flag ∧ co ≠ b ∧ ∀ ci, cin = some ci → ci ≠ co)
    (s : State) (m : List Bool) :
    (run (afOne flag bit b cin cout) m s).phase = s.phase ∧
    (∀ w, w ≠ b → w ∉ optL cout → (run (afOne flag bit b cin cout) m s).basis w = s.basis w) ∧
    (run (afOne flag bit b cin cout) m s).basis b =
      (s.basis b ^^ ((s.basis flag && bit) ^^ optBit cin s.basis)) ∧
    (∀ co, cout = some co → (run (afOne flag bit b cin cout) m s).basis co =
      (s.basis co ^^ maj3 (optBit cin s.basis) (s.basis b) (s.basis flag && bit))) := by
  cases cout with
  | none =>
    have hprog : afOne flag bit b cin none = bitCX flag b bit ++ cinCX b cin := rfl
    obtain ⟨m1, m2, hrun⟩ := run_append2 (bitCX flag b bit) (cinCX b cin) m s
    rw [hprog, hrun]
    have h1 : run (bitCX flag b bit) m1 s =
        ⟨s.phase, writeBit s.basis b (s.basis b ^^ (s.basis flag && bit))⟩ := by
      cases bit
      · simp only [bitCX, Bool.false_eq_true, ↓reduceIte, run_nil, Bool.and_false, Bool.xor_false,
          writeBit_id]
      · simp only [bitCX, ↓reduceIte, run_CX_cons, run_nil, Bool.and_true]
    rw [h1]
    cases cin with
    | none =>
      have hp2 : cinCX b none = [] := rfl
      rw [hp2]
      refine ⟨rfl, fun w hwb _ => ?_, ?_, fun co h => by cases h⟩ <;> simp only [run_nil, optBit_none] <;>
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · cases s.basis b <;> cases s.basis flag <;> cases bit <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb⟩ := hci ci rfl
      have hp2 : cinCX b (some ci) = [.CX ci b] := rfl
      rw [hp2]
      refine ⟨rfl, fun w hwb _ => ?_, ?_, fun co h => by cases h⟩ <;>
        simp only [run_CX_cons, run_nil, optBit_some] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · cases s.basis b <;> cases s.basis flag <;> cases s.basis ci <;> cases bit <;> rfl
  | some co =>
    obtain ⟨hcof, hcob, hcoci⟩ := hco co rfl
    cases bit
    · cases cin with
      | none =>
        have hprog : afOne flag false b none (some co) = [] := rfl
        rw [hprog]
        refine ⟨rfl, fun w _ _ => rfl, ?_, fun c h => ?_⟩
        · simp only [run_nil, optBit_none]; cases s.basis b <;> cases s.basis flag <;> rfl
        · rw [← Option.some.inj h]; simp only [run_nil, optBit_none]
          cases s.basis b <;> cases s.basis flag <;> cases s.basis co <;> rfl
      | some ci =>
        obtain ⟨hcf, hcb⟩ := hci ci rfl
        have hcc := hcoci ci rfl
        have hprog : afOne flag false b (some ci) (some co) = [.CCX ci b co, .CX ci b] := rfl
        rw [hprog]
        refine ⟨rfl, fun w hwb hwc => ?_, ?_, fun c h => ?_⟩
        · have hwc' : w ≠ co := fun h => hwc (by simp [h])
          simp only [run_CX_cons, run_CCX_cons, run_nil]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        · simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis b <;> cases s.basis flag <;> cases s.basis ci <;> rfl
        · rw [← Option.some.inj h]
          simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis b <;> cases s.basis flag <;> cases s.basis ci <;> cases s.basis co <;> rfl
    · cases cin with
      | none =>
        have hprog : afOne flag true b none (some co) = [.CCX flag b co, .CX flag b] := rfl
        rw [hprog]
        refine ⟨rfl, fun w hwb hwc => ?_, ?_, fun c h => ?_⟩
        · have hwc' : w ≠ co := fun h => hwc (by simp [h])
          simp only [run_CX_cons, run_CCX_cons, run_nil]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        · simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_none]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis b <;> cases s.basis flag <;> rfl
        · rw [← Option.some.inj h]
          simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_none]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis b <;> cases s.basis flag <;> cases s.basis co <;> rfl
      | some ci =>
        obtain ⟨hcf, hcb⟩ := hci ci rfl
        have hcc := hcoci ci rfl
        have hprog : afOne flag true b (some ci) (some co) =
            [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX flag b] := rfl
        rw [hprog]
        refine ⟨rfl, fun w hwb hwc => ?_, ?_, fun c h => ?_⟩
        · have hwc' : w ≠ co := fun h => hwc (by simp [h])
          by_cases hwf : w = flag
          · rw [hwf]
            simp only [run_CX_cons, run_CCX_cons, run_nil]
            (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
            cases s.basis flag <;> cases s.basis ci <;> rfl
          · simp only [run_CX_cons, run_CCX_cons, run_nil]
            (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        · simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis b <;> cases s.basis flag <;> cases s.basis ci <;> rfl
        · rw [← Option.some.inj h]
          simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis b <;> cases s.basis flag <;> cases s.basis ci <;> cases s.basis co <;> rfl

theorem addFlagConstKAux_spec (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin cout : Option Wire)
    (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (hnd : (flag :: (B ++ cs ++ optL cin ++ optL cout)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (addFlagConstKAux flag constVal B cs cin cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0) +
        optVal cin s.basis) % 2 ^ B.length ∧
    (∀ co, cout = some co →
      s'.basis co = (s.basis co ^^ decide (2 ^ B.length ≤
        regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0) +
          optVal cin s.basis))) := by
  induction B generalizing constVal cs cin s m with
  | nil => simp at hne
  | cons b B' ih =>
    cases B' with
    | nil =>
      dsimp only
      rw [addFlagConstKAux_one]
      have hfb : flag ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      have hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b := by
        intro ci hc; subst hc
        exact ⟨ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
          ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))⟩
      have hco : ∀ co, cout = some co → co ≠ flag ∧ co ≠ b ∧ ∀ ci, cin = some ci → ci ≠ co := by
        intro co hc; subst hc
        refine ⟨ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
          ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)), fun ci hci' => ?_⟩
        subst hci'
        exact ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      obtain ⟨hp, hfr, hbv, hcov⟩ := afOne_props flag (constVal % 2 == 1) b cin cout hfb hci hco s m
      obtain ⟨hsum, hcar⟩ := one_bit_sum (s.basis b) (s.basis flag && (constVal % 2 == 1))
        (optBit cin s.basis)
      refine ⟨hp, fun w hw => hfr w (fun h => hw (by simp [h])) (fun h => hw (by simp [h])), ?_, ?_⟩
      · rw [regValue_singleton_eq, regValue_singleton_eq, hbv, hsum, List.length_singleton,
          flagConst_one, optVal, Nat.pow_one]
      · intro co hc
        rw [hcov co hc, hcar, regValue_singleton_eq, List.length_singleton, flagConst_one, optVal,
          Nat.pow_one]
    | cons b' bs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        dsimp only
        rw [addFlagConstKAux_cons2]
        have hfb : flag ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
        have hfc : flag ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ co := by
          intro ci hc; subst hc
          exact ⟨ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
            ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
            ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))⟩
        have hnd_rec : (flag :: ((b' :: bs) ++ cs' ++ optL (some co) ++ optL cout)).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco_not : co ∉ (b' :: bs) ++ optL cout :=
          not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hb_not : b ∉ (b' :: bs) ++ optL cout :=
          not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hf_not : flag ∉ (b' :: bs) ++ optL cout :=
          not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hci_not : ∀ ci, cin = some ci → ci ∉ (b' :: bs) ++ optL cout := by
          intro ci hc; subst hc
          exact not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        have hz' : AllZero cs' s.basis := fun w hw => hz w (by simp [hw])
        set bit := (constVal % 2 == 1) with hbit
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (afFwd flag bit cin b co)
          (addFlagConstKAux flag (constVal / 2) (b' :: bs) cs' (some co) cout)
          (afBwd flag bit cin b co) m s
        rw [hrun]
        obtain ⟨hs1p, hs1fr, hs1b, hs1co⟩ := afFwd_props flag bit cin b co hfb hfc hbc hci s m1
        set s1 := run (afFwd flag bit cin b co) m1 s
        have hcs'_not : ∀ w ∈ cs', w ≠ b ∧ w ≠ co := by
          intro w hw
          have hb_cs : b ∉ cs' := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
          have hco_cs : co ∉ cs' := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
          exact ⟨fun h => hb_cs (h ▸ hw), fun h => hco_cs (h ▸ hw)⟩
        have hz1 : AllZero cs' s1.basis := fun w hw => by
          obtain ⟨hwb, hwc⟩ := hcs'_not w hw
          rw [hs1fr w hwb hwc]; exact hz' w hw
        obtain ⟨hs2p, hs2fr, hs2v, hs2co⟩ :=
          ih (constVal / 2) cs' (some co) (by simp) (by simp at hcs ⊢; (clear * - hcs; omega)) hnd_rec s1 m2 hz1
        set s2 := run (addFlagConstKAux flag (constVal / 2) (b' :: bs) cs' (some co) cout) m2 s1
        have hs1f : s1.basis flag = s.basis flag := hs1fr flag hfb hfc
        have hs1cin : optBit cin s1.basis = optBit cin s.basis := by
          cases cin with
          | none => rfl
          | some ci =>
            obtain ⟨h1, h2, h3⟩ := hci ci rfl
            exact hs1fr ci h2 h3
        have hs2f : s2.basis flag = s.basis flag := by rw [hs2fr flag hf_not, hs1f]
        have hs2cin : optBit cin s2.basis = optBit cin s.basis := by
          cases cin with
          | none => rfl
          | some ci =>
            rw [optBit_some, hs2fr ci (hci_not ci rfl)]; exact hs1cin
        have hs2b : s2.basis b = (s.basis b ^^ (bit && optBit cin s2.basis)) := by
          rw [hs2fr b hb_not, hs1b, hs2cin]
        have hs2c : s2.basis co =
            maj3 (optBit cin s2.basis) (s.basis b) (s2.basis flag && bit) := by
          rw [hs2fr co hco_not, hs1co, hco0, Bool.false_xor, hs2cin, hs2f]
        obtain ⟨hs3p, hs3fr, hs3b, hs3co⟩ :=
          afBwd_props flag bit cin b co hfb hfc hbc hci (s.basis b) s2 m3 hs2b hs2c
        have hBhi : regValue (b' :: bs) s1.basis = regValue (b' :: bs) s.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs1fr w
            (fun h => hb_not (h ▸ List.mem_append_left _ hw))
            (fun h => hco_not (h ▸ List.mem_append_left _ hw)))
        have hBhi3 : regValue (b' :: bs) (run (afBwd flag bit cin b co) m3 s2).basis =
            regValue (b' :: bs) s2.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs3fr w
            (fun h => hb_not (h ▸ List.mem_append_left _ hw))
            (fun h => hco_not (h ▸ List.mem_append_left _ hw)))
        have hlenB : (b :: b' :: bs).length = (b' :: bs).length + 1 := rfl
        obtain ⟨hstep1, hstep2⟩ := addc_step (s.basis flag && bit) (s.basis b) (optBit cin s.basis)
          (if s.basis flag then constVal / 2 % 2 ^ (b' :: bs).length else 0)
          (regValue (b' :: bs) s.basis) (2 ^ (b' :: bs).length) (Nat.two_pow_pos _)
        have hsplit : (if s.basis flag then constVal % 2 ^ ((b' :: bs).length + 1) else 0) =
            (s.basis flag && bit).toNat + 2 * (if s.basis flag then constVal / 2 % 2 ^ (b' :: bs).length else 0) :=
          flagConst_split (s.basis flag) constVal (b' :: bs).length
        refine ⟨by rw [hs3p, hs2p, hs1p], ?_, ?_, ?_⟩
        · intro w hw
          have hwb : w ≠ b := fun h => hw (by simp [h])
          have hwnot : w ∉ (b' :: bs) ++ optL cout := fun hm => hw (by
            rcases List.mem_append.mp hm with h | h
            · exact List.mem_append_left _ (List.mem_cons_of_mem b h)
            · exact List.mem_append_right _ h)
          by_cases hwc : w = co
          · rw [hwc, hs3co, hco0]
          · rw [hs3fr w hwb hwc, hs2fr w hwnot, hs1fr w hwb hwc]
        · rw [regValue_cons_eq b (b' :: bs), regValue_cons_eq b (b' :: bs), hs3b, hBhi3, hs2v,
            hBhi, hs1f, hs2f, hs2cin, optVal_some, hs1co, hco0, Bool.false_xor, hlenB, hsplit,
            Nat.pow_succ', optVal]
          rw [hstep1]
        · intro c hc
          have hcb : c ≠ b := fun h => hb_not (h ▸ List.mem_append_right _ (by simp [hc]))
          have hcc : c ≠ co := fun h => hco_not (h ▸ List.mem_append_right _ (by simp [hc]))
          rw [hs3fr c hcb hcc, hs2co c hc, hs1fr c hcb hcc, hBhi, hs1f, optVal_some, hs1co, hco0,
            Bool.false_xor, regValue_cons_eq b (b' :: bs), hlenB, hsplit, Nat.pow_succ', optVal, hstep2]

theorem addFlagConstK_spec (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Option Wire)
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
        regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0)))) := by
  have hnd' : (flag :: (B ++ cs ++ optL none ++ optL cout)).Nodup := by
    simpa only [optL_none, List.append_nil] using hnd
  have h := addFlagConstKAux_spec flag constVal B cs none cout hne hcs hnd' s m hz
  simpa only [addFlagConstK, optVal_none, Nat.add_zero] using h

private theorem sub_via_not (X K M : Nat) (hX : X < M) (hK : K < M) :
    M - 1 - (M - 1 - X + K) % M = (M + X - K) % M ∧ (M ≤ M - 1 - X + K ↔ X < K) := by
  constructor
  · by_cases h : K ≤ X
    · have e1 : (M - 1 - X + K) % M = M - 1 - X + K := Nat.mod_eq_of_lt (by (clear * - h hX; omega))
      have e2 : (M + X - K) % M = X - K := by
        rw [show M + X - K = (X - K) + M by (clear * - h; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hX; omega))]
      rw [e1, e2]; (clear * - hX; omega)
    · have e1 : (M - 1 - X + K) % M = K - X - 1 := by
        rw [show M - 1 - X + K = (K - X - 1) + M by (clear * - h hX; omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt (by (clear * - hK; omega))]
      have e2 : (M + X - K) % M = M + X - K := Nat.mod_eq_of_lt (by (clear * - h hX; omega))
      rw [e1, e2]; (clear * - h; omega)
  · (clear * - hX; omega)

theorem flagConst_lt (f : Bool) (k n : Nat) : (if f then k % 2 ^ n else 0) < 2 ^ n := by
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos _
  · simp only [↓reduceIte]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem subFlagConstK_spec (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Option Wire)
    (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (hnd : (flag :: (B ++ cs ++ optL cout)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (subFlagConstK flag constVal B cs cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ optL cout → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (2 ^ B.length + regValue B s.basis - (if s.basis flag then constVal % 2 ^ B.length else 0)) %
        2 ^ B.length ∧
    (∀ co, cout = some co →
      s'.basis co = (s.basis co ^^
        decide (regValue B s.basis < (if s.basis flag then constVal % 2 ^ B.length else 0)))) := by
  dsimp only [subFlagConstK]
  obtain ⟨m1, m2, m3, hrun⟩ :=
    run_append3 (notReg B) (addFlagConstK flag constVal B cs cout) (notReg B) m s
  rw [hrun]
  have hndB : B.Nodup := nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hndCB : (cs ++ B).Nodup := nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hf_notB : flag ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq])
  set s1 := run (notReg B) m1 s with hs1def
  have h1 : ∀ w, s1.basis w = if w ∈ B then !s.basis w else s.basis w := fun w => by
    rw [hs1def, notReg_spec B hndB s m1]
  have h1p : s1.phase = s.phase := by rw [hs1def, notReg_spec B hndB s m1]
  clear_value s1
  have hs1f : s1.basis flag = s.basis flag := by rw [h1 flag, if_neg hf_notB]
  have hz1 : AllZero cs s1.basis := fun w hw => by
    have hwB : w ∉ B := not_mem_of_nodup_append_left hndCB hw
    rw [h1 w, if_neg hwB]; exact hz w hw
  have hs1B : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis :=
    regValue_not_all B s.basis s1.basis (fun w hw => by rw [h1 w, if_pos hw])
  obtain ⟨hs2p, hs2fr, hs2v, hs2co⟩ :=
    addFlagConstK_spec flag constVal B cs cout hne hcs hnd s1 m2 hz1
  set s2 := run (addFlagConstK flag constVal B cs cout) m2 s1
  rw [notReg_spec B hndB s2 m3]
  have hs3B : regValue B (fun w => if w ∈ B then !s2.basis w else s2.basis w) =
      2 ^ B.length - 1 - regValue B s2.basis :=
    regValue_not_all B s2.basis _ (fun w hw => by simp only [hw, if_true])
  have hX := regValue_lt B s.basis
  have hK := flagConst_lt (s.basis flag) constVal B.length
  obtain ⟨harith1, harith2⟩ := sub_via_not (regValue B s.basis)
    (if s.basis flag then constVal % 2 ^ B.length else 0) (2 ^ B.length) hX hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s2.phase = s.phase
    rw [hs2p, h1p]
  · intro w hw
    have hwB : w ∉ B := fun h => hw (List.mem_append_left _ h)
    show (if w ∈ B then !s2.basis w else s2.basis w) = s.basis w
    rw [if_neg hwB, hs2fr w hw, h1 w, if_neg hwB]
  · show regValue B (fun w => if w ∈ B then !s2.basis w else s2.basis w) = _
    rw [hs3B, hs2v, hs1B, hs1f, harith1]
  · intro co hco
    have hcoB : co ∉ B := by
      subst hco
      exact not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
    show (if co ∈ B then !s2.basis co else s2.basis co) = _
    rw [if_neg hcoB, hs2co co hco, hs1B, hs1f, h1 co, if_neg hcoB]
    congr 1
    exact decide_eq_decide.mpr harith2

/-! ## Section 5D-2: `carryOutFlagConstK` -/

/-- Forward carry gadget of one `carryOutFlagConstKAux` step (and the whole single-bit body). -/
def cfFwd (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire) : Program :=
  if bit then
    match cin with
    | none    => [.CCX flag b co]
    | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b]
  else
    match cin with
    | none    => []
    | some ci => [.CCX ci b co]

/-- Backward carry clear of one `carryOutFlagConstKAux` step. -/
def cfBwd (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire) : Program :=
  if bit then
    match cin with
    | none    => [.measureX co [] [.CZ flag b]]
    | some ci => [.measureX co [] [.CZ flag b, .CZ flag ci, .CZ b ci]]
  else
    match cin with
    | none    => []
    | some ci => [.measureX co [] [.CZ ci b]]

theorem carryOutFlagConstKAux_one (flag : Wire) (k : Nat) (b : Wire) (cs : List Wire)
    (cin : Option Wire) (cout : Wire) :
    carryOutFlagConstKAux flag k [b] cs cin cout = cfFwd flag (k % 2 == 1) cin b cout := by
  cases cin <;> rfl

theorem carryOutFlagConstKAux_cons2 (flag : Wire) (k : Nat) (b b' : Wire) (bs : List Wire)
    (co : Wire) (cs' : List Wire) (cin : Option Wire) (cout : Wire) :
    carryOutFlagConstKAux flag k (b :: b' :: bs) (co :: cs') cin cout =
      cfFwd flag (k % 2 == 1) cin b co ++
        carryOutFlagConstKAux flag (k / 2) (b' :: bs) cs' (some co) cout ++
        cfBwd flag (k % 2 == 1) cin b co := by
  rfl

theorem cfFwd_props (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire)
    (hfb : flag ≠ b) (hfc : flag ≠ co) (hbc : b ≠ co)
    (hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ co)
    (s : State) (m : List Bool) :
    (run (cfFwd flag bit cin b co) m s).phase = s.phase ∧
    (∀ w, w ≠ co → (run (cfFwd flag bit cin b co) m s).basis w = s.basis w) ∧
    (run (cfFwd flag bit cin b co) m s).basis co =
      (s.basis co ^^ maj3 (optBit cin s.basis) (s.basis b) (s.basis flag && bit)) := by
  cases bit
  · cases cin with
    | none =>
      have hprog : cfFwd flag false none b co = [] := rfl
      rw [hprog]
      refine ⟨rfl, fun w _ => rfl, ?_⟩
      simp only [run_nil, optBit_none]
      cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      have hprog : cfFwd flag false (some ci) b co = [.CCX ci b co] := rfl
      rw [hprog]
      refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_CCX_cons, run_nil, optBit_some] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> cases s.basis ci <;> rfl
  · cases cin with
    | none =>
      have hprog : cfFwd flag true none b co = [.CCX flag b co] := rfl
      rw [hprog]
      refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_CCX_cons, run_nil, optBit_none] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      have hprog : cfFwd flag true (some ci) b co =
          [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b] := rfl
      rw [hprog]
      refine ⟨rfl, fun w hwc => ?_, ?_⟩
      · by_cases hwf : w = flag
        · rw [hwf]
          simp only [run_CX_cons, run_CCX_cons, run_nil]
          (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
          cases s.basis flag <;> cases s.basis ci <;> rfl
        · by_cases hwb : w = b
          · rw [hwb]
            simp only [run_CX_cons, run_CCX_cons, run_nil]
            (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
            cases s.basis b <;> cases s.basis ci <;> rfl
          · simp only [run_CX_cons, run_CCX_cons, run_nil]
            (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      · simp only [run_CX_cons, run_CCX_cons, run_nil, optBit_some]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        cases s.basis b <;> cases s.basis co <;> cases s.basis flag <;> cases s.basis ci <;> rfl

theorem cfBwd_props (flag : Wire) (bit : Bool) (cin : Option Wire) (b co : Wire)
    (hfb : flag ≠ b) (hfc : flag ≠ co) (hbc : b ≠ co)
    (hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = maj3 (optBit cin s.basis) (s.basis b) (s.basis flag && bit)) :
    (run (cfBwd flag bit cin b co) m s).phase = s.phase ∧
    (∀ w, w ≠ co → (run (cfBwd flag bit cin b co) m s).basis w = s.basis w) ∧
    (run (cfBwd flag bit cin b co) m s).basis co = false := by
  cases bit
  · cases cin with
    | none =>
      have hprog : cfBwd flag false none b co = [] := rfl
      rw [hprog]
      refine ⟨rfl, fun w _ => rfl, ?_⟩
      simp only [run_nil]; rw [hco]
      simp only [optBit_none]
      cases s.basis b <;> cases s.basis flag <;> rfl
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      simp only [optBit_some] at hco
      have hprog : cfBwd flag false (some ci) b co = [.measureX co [] [.CZ ci b]] := rfl
      have hm : s.basis co = corrEval [.CZ ci b] (writeBit s.basis co false) := by
        simp only [corrEval]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        rw [hco]
        cases s.basis ci <;> cases s.basis b <;> cases s.basis flag <;> rfl
      rw [hprog, run_measX_cons _ _ _ _ _ hm]
      refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · cases cin with
    | none =>
      simp only [optBit_none] at hco
      have hprog : cfBwd flag true none b co = [.measureX co [] [.CZ flag b]] := rfl
      have hm : s.basis co = corrEval [.CZ flag b] (writeBit s.basis co false) := by
        simp only [corrEval]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        rw [hco]
        cases s.basis flag <;> cases s.basis b <;> rfl
      rw [hprog, run_measX_cons _ _ _ _ _ hm]
      refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
    | some ci =>
      obtain ⟨hcf, hcb, hcc⟩ := hci ci rfl
      simp only [optBit_some] at hco
      have hprog : cfBwd flag true (some ci) b co =
          [.measureX co [] [.CZ flag b, .CZ flag ci, .CZ b ci]] := rfl
      have hm : s.basis co = corrEval [.CZ flag b, .CZ flag ci, .CZ b ci] (writeBit s.basis co false) := by
        simp only [corrEval]
        (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
        rw [hco]
        cases s.basis ci <;> cases s.basis b <;> cases s.basis flag <;> rfl
      rw [hprog, run_measX_cons _ _ _ _ _ hm]
      refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])

theorem carryOutFlagConstKAux_spec (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (cout : Wire)
    (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (hnd : (flag :: cout :: (B ++ cs ++ optL cin)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (carryOutFlagConstKAux flag constVal B cs cin cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ cout → s'.basis w = s.basis w) ∧
    s'.basis cout = (s.basis cout ^^ decide (2 ^ B.length ≤
      regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0) +
        optVal cin s.basis)) := by
  induction B generalizing constVal cs cin s m with
  | nil => simp at hne
  | cons b B' ih =>
    cases B' with
    | nil =>
      dsimp only
      rw [carryOutFlagConstKAux_one]
      have hfb : flag ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hfc : flag ≠ cout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      have hbc : b ≠ cout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ cout := by
        intro ci hc; subst hc
        exact ⟨ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
          ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
          ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))⟩
      obtain ⟨hp, hfr, hcv⟩ := cfFwd_props flag (constVal % 2 == 1) cin b cout hfb hfc hbc hci s m
      obtain ⟨_, hcar⟩ := one_bit_sum (s.basis b) (s.basis flag && (constVal % 2 == 1))
        (optBit cin s.basis)
      refine ⟨hp, hfr, ?_⟩
      rw [hcv, hcar, regValue_singleton_eq, List.length_singleton, flagConst_one, optVal, Nat.pow_one]
    | cons b' bs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        dsimp only
        rw [carryOutFlagConstKAux_cons2]
        have hfb : flag ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hfc : flag ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco_out : co ≠ cout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hb_out : b ≠ cout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hf_out : flag ≠ cout := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
        have hci : ∀ ci, cin = some ci → ci ≠ flag ∧ ci ≠ b ∧ ci ≠ co := by
          intro ci hc; subst hc
          exact ⟨ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
            ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega)),
            ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))⟩
        have hci_out : ∀ ci, cin = some ci → ci ≠ cout := by
          intro ci hc; subst hc
          exact ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hnd_rec : (flag :: cout :: ((b' :: bs) ++ cs' ++ optL (some co))).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        have hb_cs : b ∉ cs' := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
        have hco_cs : co ∉ cs' := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
        set bit := (constVal % 2 == 1) with hbit
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (cfFwd flag bit cin b co)
          (carryOutFlagConstKAux flag (constVal / 2) (b' :: bs) cs' (some co) cout)
          (cfBwd flag bit cin b co) m s
        rw [hrun]
        obtain ⟨hs1p, hs1fr, hs1co⟩ := cfFwd_props flag bit cin b co hfb hfc hbc hci s m1
        set s1 := run (cfFwd flag bit cin b co) m1 s
        have hz1 : AllZero cs' s1.basis := fun w hw => by
          rw [hs1fr w (fun h => hco_cs (h ▸ hw))]; exact hz w (by simp [hw])
        obtain ⟨hs2p, hs2fr, hs2c⟩ :=
          ih (constVal / 2) cs' (some co) (by simp) (by simp at hcs ⊢; (clear * - hcs; omega)) hnd_rec s1 m2 hz1
        set s2 := run (carryOutFlagConstKAux flag (constVal / 2) (b' :: bs) cs' (some co) cout) m2 s1
        have hs2f : s2.basis flag = s.basis flag := by rw [hs2fr flag hf_out, hs1fr flag hfc]
        have hs2b : s2.basis b = s.basis b := by rw [hs2fr b hb_out, hs1fr b hbc]
        have hs2cin : optBit cin s2.basis = optBit cin s.basis := by
          cases cin with
          | none => rfl
          | some ci =>
            rw [optBit_some, optBit_some, hs2fr ci (hci_out ci rfl), hs1fr ci (hci ci rfl).2.2]
        have hs2co : s2.basis co =
            maj3 (optBit cin s2.basis) (s2.basis b) (s2.basis flag && bit) := by
          rw [hs2fr co hco_out, hs1co, hco0, Bool.false_xor, hs2cin, hs2b, hs2f]
        obtain ⟨hs3p, hs3fr, hs3co⟩ := cfBwd_props flag bit cin b co hfb hfc hbc hci s2 m3 hs2co
        have hBhi : regValue (b' :: bs) s1.basis = regValue (b' :: bs) s.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs1fr w (fun h => by
            have : co ∈ b' :: bs := h ▸ hw
            exact (not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) :
              co ∉ b' :: bs) this))
        have hlenB : (b :: b' :: bs).length = (b' :: bs).length + 1 := rfl
        obtain ⟨_, hstep2⟩ := addc_step (s.basis flag && bit) (s.basis b) (optBit cin s.basis)
          (if s.basis flag then constVal / 2 % 2 ^ (b' :: bs).length else 0)
          (regValue (b' :: bs) s.basis) (2 ^ (b' :: bs).length) (Nat.two_pow_pos _)
        have hsplit : (if s.basis flag then constVal % 2 ^ ((b' :: bs).length + 1) else 0) =
            (s.basis flag && bit).toNat +
              2 * (if s.basis flag then constVal / 2 % 2 ^ (b' :: bs).length else 0) :=
          flagConst_split (s.basis flag) constVal (b' :: bs).length
        refine ⟨by rw [hs3p, hs2p, hs1p], fun w hw => ?_, ?_⟩
        · by_cases hwc : w = co
          · rw [hwc, hs3co, hco0]
          · rw [hs3fr w hwc, hs2fr w hw, hs1fr w hwc]
        · rw [hs3fr cout hco_out.symm, hs2c, hs1fr cout hco_out.symm, hBhi, hs1fr flag hfc,
            optVal_some, hs1co, hco0, Bool.false_xor, regValue_cons_eq b (b' :: bs), hlenB, hsplit,
            Nat.pow_succ', optVal, hstep2]

theorem carryOutFlagConstK_spec (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Wire)
    (hne : 1 ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (hnd : (flag :: (B ++ cs ++ [cout])).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (carryOutFlagConstK flag constVal B cs cout) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ cout → s'.basis w = s.basis w) ∧
    s'.basis cout = (s.basis cout ^^ decide (2 ^ B.length ≤
      regValue B s.basis + (if s.basis flag then constVal % 2 ^ B.length else 0))) := by
  have hnd' : (flag :: cout :: (B ++ cs ++ optL none)).Nodup :=
    nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have h := carryOutFlagConstKAux_spec flag constVal B cs none cout hne hcs hnd' s m hz
  simpa only [carryOutFlagConstK, optVal_none, Nat.add_zero] using h

/-! ## Section 6A: `carry977Peak` -/

theorem carry977Peak_one (k : Nat) (r : Wire) (cs : List Wire) (cin c10 : Wire) (body : Program) :
    carry977Peak k [r] cs cin c10 body =
      c9Fwd (k % 2 == 0) r cin c10 ++ body ++ c9Bwd (k % 2 == 0) r cin c10 := rfl

theorem carry977Peak_cons2 (k : Nat) (r r' : Wire) (rs : List Wire) (co : Wire) (cs' : List Wire)
    (cin c10 : Wire) (body : Program) :
    carry977Peak k (r :: r' :: rs) (co :: cs') cin c10 body =
      c9Fwd (k % 2 == 0) r cin co ++ carry977Peak (k / 2) (r' :: rs) cs' co c10 body ++
        c9Bwd (k % 2 == 0) r cin co := rfl

theorem c9Fwd_props (z : Bool) (r cin co : Wire) (hrc : r ≠ cin) (hrco : r ≠ co) (hcco : cin ≠ co)
    (s : State) (m : List Bool) :
    (run (c9Fwd z r cin co) m s).phase = s.phase ∧
    (∀ w, w ≠ co → (run (c9Fwd z r cin co) m s).basis w = s.basis w) ∧
    (run (c9Fwd z r cin co) m s).basis co = (s.basis co ^^ maj3 (s.basis cin) (s.basis r) (!z)) := by
  cases z
  · have hprog : c9Fwd false r cin co = [.CX r co, .CX cin co, .CCX r cin co] := rfl
    rw [hprog]
    refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_CX_cons, run_CCX_cons, run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
    cases s.basis r <;> cases s.basis cin <;> cases s.basis co <;> rfl
  · have hprog : c9Fwd true r cin co = [.CCX r cin co] := rfl
    rw [hprog]
    refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_CCX_cons, run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
    cases s.basis r <;> cases s.basis cin <;> cases s.basis co <;> rfl

theorem c9Bwd_props (z : Bool) (r cin co : Wire) (hrc : r ≠ cin) (hrco : r ≠ co) (hcco : cin ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = maj3 (s.basis cin) (s.basis r) (!z)) :
    (run (c9Bwd z r cin co) m s).phase = s.phase ∧
    (∀ w, w ≠ co → (run (c9Bwd z r cin co) m s).basis w = s.basis w) ∧
    (run (c9Bwd z r cin co) m s).basis co = false := by
  cases z
  · have hprog : c9Bwd false r cin co = [.measureX co [] [.Z r, .Z cin, .CZ r cin]] := rfl
    have hm : s.basis co = corrEval [.Z r, .Z cin, .CZ r cin] (writeBit s.basis co false) := by
      simp only [corrEval]
      (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      rw [hco]
      cases s.basis r <;> cases s.basis cin <;> rfl
    rw [hprog, run_measX_cons _ _ _ _ _ hm]
    refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · have hprog : c9Bwd true r cin co = [.measureX co [] [.CZ r cin]] := rfl
    have hm : s.basis co = corrEval [.CZ r cin] (writeBit s.basis co false) := by
      simp only [corrEval]
      (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      rw [hco]
      cases s.basis r <;> cases s.basis cin <;> rfl
    rw [hprog, run_measX_cons _ _ _ _ _ hm]
    refine ⟨rfl, fun w hwc => ?_, ?_⟩ <;> simp only [run_nil] <;> (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])

private theorem not_mod2_eq0 (k : Nat) : (!(k % 2 == 0)) = (k % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private theorem mod2_toNat (k : Nat) : k % 2 = (k % 2 == 1).toNat := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem carry977Peak_spec (constVal : Nat) (regTail csTail : List Wire) (cin c10 target : Wire)
    (body : Program) (Pbody : BasisState → Bool → Bool) (Inv : BasisState → Prop)
    (hne : 1 ≤ regTail.length) (hcs : regTail.length - 1 ≤ csTail.length)
    (hnd : (cin :: c10 :: target :: (regTail ++ csTail)).Nodup)
    (hInv_indep : ∀ b1 b2, (∀ w, w ∉ c10 :: csTail → b1 w = b2 w) → Inv b1 → Inv b2)
    (hbody : ∀ (st : State) (mb : List Bool), Inv st.basis →
      let st' := run body mb st
      st'.phase = st.phase ∧
      (∀ w, w ≠ target → st'.basis w = st.basis w) ∧
      st'.basis target = (st.basis target ^^ Pbody st.basis (st.basis c10)))
    (hP_indep : ∀ (b1 b2 : BasisState) (c : Bool),
      (∀ w, w ∉ c10 :: csTail → b1 w = b2 w) → Pbody b1 c = Pbody b2 c)
    (s : State) (m : List Bool) (hc10 : s.basis c10 = false) (hz : AllZero csTail s.basis)
    (hInv0 : Inv s.basis) :
    let s' := run (carry977Peak constVal regTail csTail cin c10 body) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ Pbody s.basis
      (decide (2 ^ regTail.length ≤ regValue regTail s.basis + constVal % 2 ^ regTail.length + (s.basis cin).toNat))) := by
  induction regTail generalizing constVal csTail cin s m with
  | nil => simp at hne
  | cons r R' ih =>
    cases R' with
    | nil =>
      dsimp only
      rw [carry977Peak_one]
      have hrc : r ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hr10 : r ≠ c10 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have hc10n : cin ≠ c10 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq])
      have ht10 : target ≠ c10 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have htr : target ≠ r := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      have htc : target ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
      set z := (constVal % 2 == 0)
      obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (c9Fwd z r cin c10) body (c9Bwd z r cin c10) m s
      rw [hrun]
      obtain ⟨hs1p, hs1fr, hs1c⟩ := c9Fwd_props z r cin c10 hrc hr10 hc10n s m1
      set s1 := run (c9Fwd z r cin c10) m1 s
      have hInv1 : Inv s1.basis := hInv_indep s.basis s1.basis
        (fun w hw => (hs1fr w (fun h => hw (by simp [h]))).symm) hInv0
      obtain ⟨hs2p, hs2fr, hs2t⟩ := hbody s1 m2 hInv1
      set s2 := run body m2 s1
      have hs2c : s2.basis c10 = maj3 (s2.basis cin) (s2.basis r) (!z) := by
        rw [hs2fr c10 ht10.symm, hs2fr cin htc.symm, hs2fr r htr.symm, hs1c, hc10, Bool.false_xor,
          hs1fr cin hc10n, hs1fr r hr10]
      obtain ⟨hs3p, hs3fr, hs3c⟩ := c9Bwd_props z r cin c10 hrc hr10 hc10n s2 m3 hs2c
      refine ⟨by rw [hs3p, hs2p, hs1p], ?_, ?_⟩
      · intro w hwt
        by_cases hw10 : w = c10
        · rw [hw10, hs3c, hc10]
        · rw [hs3fr w hw10, hs2fr w hwt, hs1fr w hw10]
      · rw [hs3fr target ht10, hs2t, hs1fr target ht10, hs1c, hc10, Bool.false_xor]
        have hP : Pbody s1.basis (maj3 (s.basis cin) (s.basis r) (!z)) =
            Pbody s.basis (maj3 (s.basis cin) (s.basis r) (!z)) :=
          hP_indep s1.basis s.basis _ fun w hw => hs1fr w (fun h => hw (by simp [h]))
        rw [hP]
        obtain ⟨_, hcar⟩ := one_bit_sum (s.basis r) (constVal % 2 == 1) (s.basis cin)
        rw [show (!z) = (constVal % 2 == 1) from not_mod2_eq0 constVal, hcar,
          regValue_singleton_eq, List.length_singleton, Nat.pow_one, ← mod2_toNat constVal]
    | cons r' rs =>
      cases csTail with
      | nil => simp at hcs
      | cons co cs' =>
        dsimp only
        rw [carry977Peak_cons2]
        have hrc : r ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hrco : r ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hcco : cin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco10 : co ≠ c10 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hcot : co ≠ target := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have htr : target ≠ r := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have htc : target ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hco_cs : co ∉ cs' := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
        have hco_rs : co ∉ r' :: rs := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
        have hco0 : s.basis co = false := hz co (by simp)
        set z := (constVal % 2 == 0)
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (c9Fwd z r cin co)
          (carry977Peak (constVal / 2) (r' :: rs) cs' co c10 body) (c9Bwd z r cin co) m s
        rw [hrun]
        obtain ⟨hs1p, hs1fr, hs1co⟩ := c9Fwd_props z r cin co hrc hrco hcco s m1
        set s1 := run (c9Fwd z r cin co) m1 s
        have hnd_rec : (co :: c10 :: target :: ((r' :: rs) ++ cs')).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; (clear * -; omega))
        have hz1 : AllZero cs' s1.basis := fun w hw => by
          rw [hs1fr w (fun h => hco_cs (h ▸ hw))]; exact hz w (by simp [hw])
        have hInv1 : Inv s1.basis := hInv_indep s.basis s1.basis
          (fun w hw => (hs1fr w (fun h => hw (by simp [h]))).symm) hInv0
        have hInv_rec : ∀ b1 b2, (∀ w, w ∉ c10 :: cs' → b1 w = b2 w) → Inv b1 → Inv b2 :=
          fun b1 b2 h => hInv_indep b1 b2 fun w hw => h w (fun hm => hw (by simp only [List.mem_cons] at hm ⊢; tauto))
        have hP_rec : ∀ (b1 b2 : BasisState) (c : Bool),
            (∀ w, w ∉ c10 :: cs' → b1 w = b2 w) → Pbody b1 c = Pbody b2 c :=
          fun b1 b2 c h => hP_indep b1 b2 c fun w hw => h w (fun hm => hw (by
            simp only [List.mem_cons] at hm ⊢; tauto))
        obtain ⟨hs2p, hs2fr, hs2t⟩ := ih (constVal / 2) cs' co (by simp) (by simp at hcs ⊢; (clear * - hcs; omega))
          hnd_rec hInv_rec hP_rec s1 m2 (by rw [hs1fr c10 hco10.symm, hc10]) hz1 hInv1
        set s2 := run (carry977Peak (constVal / 2) (r' :: rs) cs' co c10 body) m2 s1
        have hs2co : s2.basis co = maj3 (s2.basis cin) (s2.basis r) (!z) := by
          rw [hs2fr co hcot, hs2fr cin htc.symm, hs2fr r htr.symm, hs1co, hco0, Bool.false_xor,
            hs1fr cin hcco, hs1fr r hrco]
        obtain ⟨hs3p, hs3fr, hs3co⟩ := c9Bwd_props z r cin co hrc hrco hcco s2 m3 hs2co
        have hBhi : regValue (r' :: rs) s1.basis = regValue (r' :: rs) s.basis :=
          (regValue_eq_iff _ _ _).mpr (fun w hw => hs1fr w (fun h => hco_rs (h ▸ hw)))
        have hlenB : (r :: r' :: rs).length = (r' :: rs).length + 1 := rfl
        obtain ⟨_, hstep2⟩ := addc_step (constVal % 2 == 1) (s.basis r) (s.basis cin)
          (constVal / 2 % 2 ^ (r' :: rs).length) (regValue (r' :: rs) s.basis)
          (2 ^ (r' :: rs).length) (Nat.two_pow_pos _)
        refine ⟨by rw [hs3p, hs2p, hs1p], ?_, ?_⟩
        · intro w hwt
          by_cases hwco : w = co
          · rw [hwco, hs3co, hco0]
          · rw [hs3fr w hwco, hs2fr w hwt, hs1fr w hwco]
        · rw [hs3fr target hcot.symm, hs2t, hs1fr target hcot.symm, hBhi, hs1co, hco0, Bool.false_xor, not_mod2_eq0]
          have hP : ∀ c, Pbody s1.basis c = Pbody s.basis c := fun c =>
            hP_indep s1.basis s.basis c fun w hw => hs1fr w (fun h => hw (by simp [h]))
          rw [hP, regValue_cons_eq r (r' :: rs), hlenB, const_split, Nat.pow_succ', hstep2]

end ECDSAAdd.Entrant.W4_Toom4_Sem56
end

section
-- Section: W4_Toom4_Sem56c
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Sem56c`: Section 5E (`banks22*`, `subFlagC256`, `qprogTqCtrl`)

`subFlagC256` is proved for every pool with `21 ≤ pool.length` (both `banks22FwdLoop` shapes),
`qprogTqCtrl_spec` for every pool with `23 ≤ pool.length` (the Sem7b header).
Same namespace as Part 1 (`W4_Toom4_Sem56`).
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem56

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

private theorem mnm_nodup {l l1 l2 : List Wire} (h : l.Nodup)
    (hle : ∀ q, l1.count q + l2.count q ≤ l.count q) {w : Wire} (hw : w ∈ l1) : w ∉ l2 := by
  intro hw2
  have hc := List.nodup_iff_count.mp h w
  have h1 : 0 < l1.count w := List.count_pos_iff.mpr hw
  have h2 : 0 < l2.count w := List.count_pos_iff.mpr hw2
  have hz1 := hle w; (clear * - h1 h2 hc hz1; omega)

private theorem ne_mnm {l l1 : List Wire} {a : Wire} (h : l.Nodup)
    (hle : ∀ q, l1.count q + ([a] : List Wire).count q ≤ l.count q) {w : Wire} (hw : w ∈ l1) : w ≠ a := by
  intro heq; subst heq
  exact mnm_nodup h hle hw (by simp)

/-! ## Pure pool-length facts -/

theorem dec1BankFwd_len (reg : List Wire) (bin : Wire) (bout : Option Wire) (pool : Pool) :
    (dec1BankFwd reg bin bout pool).2.length = pool.length := by
  dsimp only [dec1BankFwd]
  by_cases hle : reg.length ≤ 1
  · rw [if_pos hle]
  · rw [if_neg hle]
    simp only [alloc, release, List.length_append, List.length_reverse, List.length_take,
      List.length_drop]
    (clear * -; omega)

/-! ## Section 5E-1: the two shapes of `banks22FwdLoop 21 B 11` -/

theorem banks22FwdLoop_shapeA (B : List Wire) (bw10 bw32 : Wire) (pool : Pool)
    (h : 20 ≤ pool.length) :
    banks22FwdLoop 21 B 11 bw10 bw32 pool =
      ((dec1BankFwd (slice B 11 32) bw10 (some bw32) pool).1, [⟨11, 21, bw10, bw32, false⟩],
        (dec1BankFwd (slice B 11 32) bw10 (some bw32) pool).2) := by
  rw [banks22FwdLoop, if_neg (show ¬ (11 ≥ 32) by (clear * -; omega))]
  dsimp only
  rw [if_pos (show 32 - 11 - 1 ≤ pool.length by (clear * - h; omega))]

theorem banks22FwdLoop_shapeB (B : List Wire) (bw10 bw32 : Wire) (pool : Pool)
    (h18 : 18 ≤ pool.length) (h20 : pool.length < 20) :
    banks22FwdLoop 21 B 11 bw10 bw32 pool =
      ((dec1BankFwd (slice B 11 (11 + pool.length)) bw10 (some (alloc1 pool).1) (alloc1 pool).2).1 ++
        (dec1BankFwd (slice B (11 + pool.length) 32) (alloc1 pool).1 (some bw32)
          (dec1BankFwd (slice B 11 (11 + pool.length)) bw10 (some (alloc1 pool).1)
            (alloc1 pool).2).2).1,
       [⟨11, pool.length, bw10, (alloc1 pool).1, true⟩,
        ⟨11 + pool.length, 21 - pool.length, (alloc1 pool).1, bw32, false⟩],
       (dec1BankFwd (slice B (11 + pool.length) 32) (alloc1 pool).1 (some bw32)
          (dec1BankFwd (slice B 11 (11 + pool.length)) bw10 (some (alloc1 pool).1)
            (alloc1 pool).2).2).2) := by
  have hq : (alloc1 pool).2.length = pool.length - 1 := (alloc1_perm pool (by (clear * - h18; omega))).1
  rw [banks22FwdLoop, if_neg (show ¬ (11 ≥ 32) by (clear * -; omega))]
  dsimp only
  rw [if_neg (show ¬ (32 - 11 - 1 ≤ pool.length) by (clear * - h20; omega)), banks22FwdLoop,
    if_neg (show ¬ (11 + pool.length ≥ 32) by (clear * - h20; omega))]
  dsimp only
  have h4 : 32 - (11 + pool.length) - 1 ≤
      (dec1BankFwd (slice B 11 (11 + pool.length)) bw10 (some (alloc1 pool).1) (alloc1 pool).2).2.length := by
    rw [dec1BankFwd_len, hq]; (clear * - h18; omega)
  rw [if_pos h4, show 32 - (11 + pool.length) = 21 - pool.length by (clear * -; omega)]

/-! ## Section 5E-2: `banks22RevLoop` -/

/-- Validity of the reversed bank list of `banks22FwdLoop`, as consumed by `banks22RevLoop`
    (`av` = pool length when the head bank is uncomputed; only mid banks return their `kb`). -/
def Banks22RevValid (B : List Wire) (bin0 : Wire) : List Bank22 → Nat → BasisState → Prop
  | [], _, _ => True
  | bk :: rest, av, b =>
      bk.pos + bk.bsz ≤ B.length ∧ bk.bsz - 1 ≤ av ∧
      (bk.bin = bin0 ∨ bk.bin ∈ rest.map Bank22.kb) ∧
      b bk.kb = (b bk.bin && allBits (slice B bk.pos (bk.pos + bk.bsz)) b) ∧
      Banks22RevValid B bin0 rest (if bk.isMid then av + 1 else av) b

theorem Banks22RevValid.congr {B : List Wire} {bin0 : Wire} {revBanks : List Bank22}
    {av : Nat} {b1 b2 : BasisState}
    (h : Banks22RevValid B bin0 revBanks av b1)
    (hreg : ∀ w ∈ B, b2 w = b1 w)
    (hbin : b2 bin0 = b1 bin0)
    (hkbs : ∀ w ∈ revBanks.map Bank22.kb, b2 w = b1 w) :
    Banks22RevValid B bin0 revBanks av b2 := by
  induction revBanks generalizing av with
  | nil => trivial
  | cons bk rest ih =>
    obtain ⟨hhi, hcap, hbinsrc, hkb, hrest⟩ := h
    have hbin_eq : b2 bk.bin = b1 bk.bin := by
      rcases hbinsrc with heq | hm
      · rw [heq]; exact hbin
      · exact hkbs bk.bin (by simp [hm])
    refine ⟨hhi, hcap, hbinsrc, ?_, ih hrest (fun w hw => hkbs w (by simp [hw]))⟩
    rw [hkbs bk.kb (by simp), hkb, hbin_eq]
    exact congrArg (b1 bk.bin && ·) (allBits_congr _ _ _ (fun w hw =>
      (hreg w (List.mem_of_mem_drop (List.mem_of_mem_take hw))).symm))

theorem banks22RevLoop_spec (B : List Wire) (bin0 : Wire) (revBanks : List Bank22) (pool : Pool)
    (hnd : (bin0 :: (B ++ revBanks.map Bank22.kb ++ pool)).Nodup)
    (s : State) (m : List Bool)
    (hpool : AllZero pool s.basis)
    (hval : Banks22RevValid B bin0 revBanks pool.length s.basis) :
    let res := banks22RevLoop B revBanks pool
    let s' := run res.1 m s
    List.Perm res.2 ((revBanks.filter Bank22.isMid).map Bank22.kb ++ pool) ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ revBanks.map Bank22.kb → s'.basis w = s.basis w) ∧
    (∀ w ∈ revBanks.map Bank22.kb, s'.basis w = false) ∧
    AllZero res.2 s'.basis := by
  induction revBanks generalizing pool s m with
  | nil =>
    exact ⟨by simp [banks22RevLoop], rfl, fun _ _ => rfl, fun w hw => by simp at hw, hpool⟩
  | cons bk rest ih =>
    obtain ⟨hhi, hcap, hbinsrc, hkb, hrest⟩ := hval
    dsimp only [banks22RevLoop]
    set sl := slice B bk.pos (bk.pos + bk.bsz)
    have hsl_len : sl.length = bk.bsz := by
      dsimp only [sl]; rw [slice_length_of_le B bk.pos (bk.pos + bk.bsz) hhi]; (clear * -; omega)
    have hnd_u : (bk.bin :: bk.kb :: (sl ++ pool)).Nodup := by
      apply nodup_of_count_le hnd; intro w
      have hsl_c : sl.count w ≤ B.count w := count_slice_le B bk.pos (bk.pos + bk.bsz) w
      rcases hbinsrc with heq | hm
      · subst heq; simp only [List.count_append, List.map_cons, count_cons_eq]; (clear * - hsl_c; omega)
      · have hpos : 0 < (rest.map Bank22.kb).count bk.bin := List.count_pos_iff.mpr hm
        by_cases hwb : w = bk.bin
        · subst hwb
          simp only [List.count_append, List.map_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte]
          (clear * - hpos hsl_c; omega)
        · have hne : (bk.bin == w) = false := beq_false_of_ne (Ne.symm hwb)
          simp only [List.count_append, List.map_cons, count_cons_eq, hne, Bool.false_eq_true,
            ↓reduceIte]
          (clear * - hsl_c; omega)
    have hkb_rest : bk.kb ∉ rest.map Bank22.kb := by
      intro hm
      have hc := List.nodup_iff_count.mp hnd bk.kb
      have hpos : 0 < (rest.map Bank22.kb).count bk.kb := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.map_cons, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hc
      (clear * - hc hpos; omega)
    have hbin0_kb : bin0 ≠ bk.kb := ne_of_nodup_count hnd (fun q => by simp [count_cons_eq]; (clear * -; omega))
    obtain ⟨hp1_len, hp1_perm, hs1p, hs1fr, hs1kb, hs1pool⟩ :=
      uncompDec1Bout_spec sl bk.bin bk.kb pool (by (clear * - hcap hsl_len; omega)) hnd_u s (m.take
        (measurementCount (uncompDec1Bout sl bk.bin bk.kb pool).1)) hpool
    set p1 := (uncompDec1Bout sl bk.bin bk.kb pool).2
    have hs1kb0 : ∀ m1, (run (uncompDec1Bout sl bk.bin bk.kb pool).1 m1 s).basis bk.kb = false := by
      intro m1
      obtain ⟨_, _, _, _, hk, _⟩ := uncompDec1Bout_spec sl bk.bin bk.kb pool (by (clear * - hcap hsl_len; omega)) hnd_u s m1 hpool
      rw [hk, hkb]; exact Bool.xor_self _
    have hcong : ∀ (b1 : BasisState), (∀ w, w ≠ bk.kb → b1 w = s.basis w) →
        ∀ av, Banks22RevValid B bin0 rest av s.basis → Banks22RevValid B bin0 rest av b1 := by
      intro b1 hb1 av hv
      refine hv.congr (fun w hw => ?_) (hb1 bin0 hbin0_kb) (fun w hw => hb1 w (fun h => hkb_rest (h ▸ hw)))
      exact hb1 w (ne_mnm hnd (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw)
    by_cases hmid : bk.isMid = true
    · rw [if_pos hmid]
      rw [if_pos hmid] at hrest
      obtain ⟨m1, m2, hrun⟩ := run_append2 (uncompDec1Bout sl bk.bin bk.kb pool).1
        (banks22RevLoop B rest (release1 bk.kb p1)).1 m s
      rw [hrun]
      obtain ⟨_, _, hs1p', hs1fr', _, hs1pool'⟩ :=
        uncompDec1Bout_spec sl bk.bin bk.kb pool (by (clear * - hcap hsl_len; omega)) hnd_u s m1 hpool
      set s1 := run (uncompDec1Bout sl bk.bin bk.kb pool).1 m1 s
      have hperm_step : List.Perm ((rest.filter Bank22.isMid).map Bank22.kb ++ (bk.kb :: p1))
          ((bk.kb :: (rest.filter Bank22.isMid).map Bank22.kb) ++ pool) := by
        have h1 : List.Perm ((rest.filter Bank22.isMid).map Bank22.kb ++ (bk.kb :: p1))
            ((bk.kb :: (rest.filter Bank22.isMid).map Bank22.kb) ++ p1) := List.perm_middle
        exact h1.trans (hp1_perm.append_left _)
      have hnd_rest : (bin0 :: (B ++ rest.map Bank22.kb ++ release1 bk.kb p1)).Nodup := by
        have hp_all : List.Perm (bin0 :: (B ++ rest.map Bank22.kb ++ (bk.kb :: p1)))
            (bin0 :: (B ++ (bk.kb :: rest.map Bank22.kb) ++ pool)) := by
          have h1 : List.Perm (rest.map Bank22.kb ++ (bk.kb :: p1))
              ((bk.kb :: rest.map Bank22.kb) ++ pool) :=
            List.perm_middle.trans ((hp1_perm.append_left _).cons bk.kb)
          simpa [List.append_assoc] using (h1.append_left B).cons bin0
        exact hp_all.nodup_iff.mpr (by simpa using hnd)
      have hrest1 : Banks22RevValid B bin0 rest (release1 bk.kb p1).length s1.basis := by
        rw [show (release1 bk.kb p1).length = pool.length + 1 by simp [release1, hp1_len]]
        exact hcong s1.basis hs1fr' _ hrest
      obtain ⟨hfin_perm, hs2p, hs2fr, hs2clr, hs2pool⟩ :=
        ih (release1 bk.kb p1) hnd_rest s1 m2 (AllZero.cons (hs1kb0 m1) hs1pool') hrest1
      refine ⟨?_, by rw [hs2p, hs1p'], ?_, ?_, hs2pool⟩
      · rw [List.filter_cons_of_pos hmid, List.map_cons]
        exact hfin_perm.trans hperm_step
      · intro w hw
        have hne : w ≠ bk.kb := fun heq => hw (by simp [heq])
        have hnot : w ∉ rest.map Bank22.kb := fun hm => hw (by simp [hm])
        rw [hs2fr w hnot, hs1fr' w hne]
      · intro w hw
        rcases (by simpa using hw : w = bk.kb ∨ w ∈ rest.map Bank22.kb) with h | h
        · rw [h, hs2fr bk.kb hkb_rest]; exact hs1kb0 m1
        · exact hs2clr w h
    · rw [if_neg hmid]
      rw [if_neg hmid] at hrest
      obtain ⟨m1, m2, hrun⟩ := run_append2 (uncompDec1Bout sl bk.bin bk.kb pool).1
        (banks22RevLoop B rest p1).1 m s
      rw [hrun]
      obtain ⟨_, _, hs1p', hs1fr', _, hs1pool'⟩ :=
        uncompDec1Bout_spec sl bk.bin bk.kb pool (by (clear * - hcap hsl_len; omega)) hnd_u s m1 hpool
      set s1 := run (uncompDec1Bout sl bk.bin bk.kb pool).1 m1 s
      have hnd_rest : (bin0 :: (B ++ rest.map Bank22.kb ++ p1)).Nodup := by
        have hnd' : (bin0 :: (B ++ rest.map Bank22.kb ++ pool)).Nodup :=
          nodup_of_count_le hnd (fun q => by simp [count_cons_eq])
        have hp_all : List.Perm (bin0 :: (B ++ rest.map Bank22.kb ++ p1))
            (bin0 :: (B ++ rest.map Bank22.kb ++ pool)) :=
          (hp1_perm.append_left _).cons bin0
        exact hp_all.nodup_iff.mpr hnd'
      have hrest1 : Banks22RevValid B bin0 rest p1.length s1.basis := by
        rw [hp1_len]
        exact hcong s1.basis hs1fr' _ hrest
      obtain ⟨hfin_perm, hs2p, hs2fr, hs2clr, hs2pool⟩ :=
        ih p1 hnd_rest s1 m2 hs1pool' hrest1
      refine ⟨?_, by rw [hs2p, hs1p'], ?_, ?_, hs2pool⟩
      · rw [List.filter_cons_of_neg hmid]
        exact hfin_perm.trans (hp1_perm.append_left _)
      · intro w hw
        have hne : w ≠ bk.kb := fun heq => hw (by simp [heq])
        have hnot : w ∉ rest.map Bank22.kb := fun hm => hw (by simp [hm])
        rw [hs2fr w hnot, hs1fr' w hne]
      · intro w hw
        rcases (by simpa using hw : w = bk.kb ∨ w ∈ rest.map Bank22.kb) with h | h
        · rw [h, hs2fr bk.kb hkb_rest]; exact hs1kb0 m1
        · exact hs2clr w h

/-! ## Section 5E-3: `banks22FwdLoop` (both shapes) -/

private theorem d1split (lo hi M1 M2 : Nat) (bin : Bool) (hlo : lo < M1) (hhi : hi < M2)
    (hM1 : 0 < M1) (hM2 : 0 < M2) :
    let b1 : Bool := bin && decide (lo = 0)
    let lo' := (M1 + lo - bin.toNat) % M1
    let hi' := (M2 + hi - b1.toNat) % M2
    lo' + M1 * hi' = (M1 * M2 + (lo + M1 * hi) - bin.toNat) % (M1 * M2) ∧
    (b1 && decide (hi = 0)) = (bin && decide (lo + M1 * hi = 0)) := by
  dsimp only
  cases bin
  · simp only [Bool.false_and, Bool.toNat_false, Nat.sub_zero, Nat.add_mod_left,
      Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi]
    have hlt : lo + M1 * hi < M1 * M2 := by
      have : M1 * (hi + 1) ≤ M1 * M2 := Nat.mul_le_mul_left M1 (Nat.succ_le_of_lt hhi)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, trivial⟩
  · simp only [Bool.true_and, Bool.toNat_true]
    by_cases h0 : lo = 0
    · subst h0
      simp only [decide_true, Bool.toNat_true, Nat.add_zero, Nat.zero_add]
      have hlo' : (M1 - 1) % M1 = M1 - 1 := Nat.mod_eq_of_lt (by (clear * - hM1; omega))
      rw [hlo']
      by_cases hh0 : hi = 0
      · subst hh0
        have hhi' : (M2 - 1) % M2 = M2 - 1 := Nat.mod_eq_of_lt (by (clear * - hM2; omega))
        have htot : (M1 * M2 - 1) % (M1 * M2) = M1 * M2 - 1 :=
          Nat.mod_eq_of_lt (Nat.sub_lt (Nat.mul_pos hM1 hM2) Nat.zero_lt_one)
        rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, hhi', htot]
        have hmul : M1 - 1 + M1 * (M2 - 1) = M1 * M2 - 1 := by
          zify [show 1 ≤ M1 by (clear * - hM1; omega), show 1 ≤ M2 by (clear * - hM2; omega),
            show 1 ≤ M1 * M2 from Nat.mul_pos hM1 hM2]; ring
        exact ⟨hmul, by simp⟩
      · have hhi' : (M2 + hi - 1) % M2 = hi - 1 := by
          rw [show M2 + hi - 1 = (hi - 1) + M2 by (clear * - hh0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hhi; omega))]
        have hlt : M1 * hi - 1 < M1 * M2 := by
          have hz2 : M1 * hi < M1 * M2 := Nat.mul_lt_mul_of_pos_left hhi hM1; (clear * - hz2; omega)
        have hpos : 1 ≤ M1 * hi := Nat.mul_pos hM1 (by (clear * - hh0; omega))
        have htot : (M1 * M2 + M1 * hi - 1) % (M1 * M2) = M1 * hi - 1 := by
          rw [show M1 * M2 + M1 * hi - 1 = (M1 * hi - 1) + M1 * M2 by (clear * - hpos; omega),
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hhi', htot]
        have hmul : M1 - 1 + M1 * (hi - 1) = M1 * hi - 1 := by
          zify [show 1 ≤ M1 by (clear * - hM1; omega), show 1 ≤ hi by (clear * - hh0; omega), hpos]; ring
        exact ⟨hmul, by simp [hh0, show M1 * hi ≠ 0 from Nat.ne_of_gt hpos]⟩
    · simp only [h0, decide_false, Bool.toNat_false, Nat.sub_zero, Bool.false_and]
      have hlo' : (M1 + lo - 1) % M1 = lo - 1 := by
        rw [show M1 + lo - 1 = (lo - 1) + M1 by (clear * - h0; omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by (clear * - hlo; omega))]
      have hhi' : (M2 + hi) % M2 = hi := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hhi]
      have hlt : lo + M1 * hi - 1 < M1 * M2 := by
        have : M1 * (hi + 1) ≤ M1 * M2 := Nat.mul_le_mul_left M1 (Nat.succ_le_of_lt hhi)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have htot : (M1 * M2 + (lo + M1 * hi) - 1) % (M1 * M2) = lo + M1 * hi - 1 := by
        rw [show M1 * M2 + (lo + M1 * hi) - 1 = (lo + M1 * hi - 1) + M1 * M2 by (clear * - h0; omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hlo', hhi', htot]
      exact ⟨by (clear * - h0; omega), by symm; exact decide_eq_false (by (clear * - h0; omega))⟩

theorem banks22Fwd_spec (B : List Wire) (bw10 bw32 : Wire) (pool : Pool)
    (hB : 32 ≤ B.length) (h18 : 18 ≤ pool.length)
    (hnd : (bw10 :: bw32 :: (B ++ pool)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero pool s.basis) (h32 : s.basis bw32 = false) :
    let r := banks22FwdLoop 21 B 11 bw10 bw32 pool
    let s' := run r.1 m s
    List.Perm ((r.2.1.filter Bank22.isMid).map Bank22.kb ++ r.2.2) pool ∧
    (∀ w ∈ r.2.1.map Bank22.kb, w = bw32 ∨ w ∈ pool) ∧
    (20 ≤ r.2.2.length ∨ (r.2.2.length + 1 = pool.length ∧ pool.length < 20)) ∧
    (∀ bk, r.2.1 = [bk] → 20 ≤ r.2.2.length) ∧
    s'.phase = s.phase ∧
    (∀ w, w ∉ slice B 11 32 ++ r.2.1.map Bank22.kb → s'.basis w = s.basis w) ∧
    regValue (slice B 11 32) s'.basis =
      (2 ^ 21 + regValue (slice B 11 32) s.basis - (s.basis bw10).toNat) % 2 ^ 21 ∧
    s'.basis bw32 = (s.basis bw10 && decide (regValue (slice B 11 32) s.basis = 0)) ∧
    AllZero r.2.2 s'.basis ∧
    Banks22RevValid B bw10 r.2.1.reverse r.2.2.length s'.basis ∧
    List.Perm (r.2.1.map Bank22.kb) (bw32 :: (r.2.1.filter Bank22.isMid).map Bank22.kb) ∧
    (∀ bk ∈ r.2.1, ∀ w ∈ slice B bk.pos (bk.pos + bk.bsz), w ∈ slice B 11 32) := by
  have hsl_len : (slice B 11 32).length = 21 := by rw [slice_length_of_le B 11 32 hB]
  by_cases hA : 20 ≤ pool.length
  · rw [banks22FwdLoop_shapeA B bw10 bw32 pool hA]
    dsimp only
    have hnd_b : (bw10 :: (slice B 11 32 ++ pool ++ optL (some bw32))).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have hz3 := count_slice_le B 11 32 w; simp [count_cons_eq]; (clear * - hz3; omega))
    have hbw10_out : bw10 ∉ slice B 11 32 ++ optL (some bw32) :=
      not_mem_of_nodup_count hnd_b (fun q => by simp [count_cons_eq])
    obtain ⟨hlen, hperm, hp, hfr, hval, hbo, hzp⟩ :=
      dec1BankFwd_spec (slice B 11 32) bw10 (some bw32) pool (by (clear * - hA hsl_len; omega)) hnd_b s m hz
    set sl := slice B 11 32
    set D := dec1BankFwd sl bw10 (some bw32) pool
    have hR : regValue sl s.basis < 2 ^ 21 := by simpa [hsl_len] using regValue_lt sl s.basis
    have hbw32v : (run D.1 m s).basis bw32 = (s.basis bw10 && decide (regValue sl s.basis = 0)) := by
      rw [hbo bw32 rfl, h32, Bool.false_xor]
    refine ⟨?_, ?_, Or.inl (by rw [hlen]; exact hA), fun bk _ => by rw [hlen]; exact hA, hp, ?_, ?_,
      hbw32v, hzp, ?_, by simp, ?_⟩
    · simpa using hperm
    · intro w hw; left; simpa using hw
    · intro w hw; exact hfr w (by simpa using hw)
    · rw [hval, hsl_len]
    · show Banks22RevValid B bw10 [⟨11, 21, bw10, bw32, false⟩] D.2.length (run D.1 m s).basis
      refine ⟨by show 11 + 21 ≤ B.length; (clear * - hB; omega), by show 21 - 1 ≤ D.2.length; (clear * - hA hlen; omega), Or.inl rfl,
        ?_, trivial⟩
      show (run D.1 m s).basis bw32 = ((run D.1 m s).basis bw10 && allBits sl (run D.1 m s).basis)
      rw [hbw32v, hfr bw10 hbw10_out, allBits_eq_decide_regValue_max, hval, hsl_len]
      exact (dec1_borrow_iff_all1s (regValue sl s.basis) (2 ^ 21) (s.basis bw10) hR
        (Nat.two_pow_pos _)).symm
    · intro bk hbk w hw
      have hbk' : bk = ⟨11, 21, bw10, bw32, false⟩ := by simpa using hbk
      subst hbk'
      exact hw
  · have h20 : pool.length < 20 := by (clear * - hA; omega)
    rw [banks22FwdLoop_shapeB B bw10 bw32 pool h18 h20]
    dsimp only
    obtain ⟨hq_len, hq_perm⟩ := alloc1_perm pool (by (clear * - h18; omega))
    set a := pool.length with ha
    set kb := (alloc1 pool).1
    set q1 := (alloc1 pool).2
    set sl1 := slice B 11 (11 + a)
    set sl2 := slice B (11 + a) 32
    have hsl1_len : sl1.length = a := by
      dsimp only [sl1]; rw [slice_length_of_le B 11 (11 + a) (by (clear * - hA hB; omega))]; (clear * -; omega)
    have hsl2_len : sl2.length = 21 - a := by
      dsimp only [sl2]; rw [slice_length_of_le B (11 + a) 32 hB]; (clear * -; omega)
    have hsplit : slice B 11 32 = sl1 ++ sl2 := slice_split B 11 (11 + a) 32 (by (clear * -; omega)) (by (clear * - hA; omega))
    have hc12 : ∀ q, sl1.count q + sl2.count q ≤ B.count q := fun q => by
      have h1 : sl1.count q + sl2.count q = (slice B 11 32).count q :=
        count_slice_split B 11 (11 + a) 32 (by (clear * -; omega)) (by (clear * - hA; omega)) q
      have h2 := count_slice_le B 11 32 q
      (clear * - h1 h2; omega)
    have hndK : (bw10 :: bw32 :: (B ++ (kb :: q1))).Nodup :=
      (((hq_perm.append_left B).cons bw32).cons bw10).nodup_iff.mpr hnd
    have hnd_d1 : (bw10 :: (sl1 ++ q1 ++ optL (some kb))).Nodup :=
      nodup_of_count_le hndK (fun w => by have hz4 := hc12 w; simp [count_cons_eq]; (clear * - hz4; omega))
    have hz_q1 : AllZero q1 s.basis := fun w hw => hz w (hq_perm.subset (by simp [hw]))
    have hkb0 : s.basis kb = false := hz kb (hq_perm.subset (by simp))
    obtain ⟨m1, m2, hrun⟩ := run_append2 (dec1BankFwd sl1 bw10 (some kb) q1).1
      (dec1BankFwd sl2 kb (some bw32) (dec1BankFwd sl1 bw10 (some kb) q1).2).1 m s
    rw [hrun]
    obtain ⟨hp2_len, hp2_perm, hs1p, hs1fr, hs1val, hs1kb, hs1pool⟩ :=
      dec1BankFwd_spec sl1 bw10 (some kb) q1 (by (clear * - hq_len hsl1_len; omega)) hnd_d1 s m1 hz_q1
    set p2 := (dec1BankFwd sl1 bw10 (some kb) q1).2
    set s1 := run (dec1BankFwd sl1 bw10 (some kb) q1).1 m1 s
    have hnd_d2 : (kb :: (sl2 ++ p2 ++ optL (some bw32))).Nodup := by
      have h0 : (kb :: (sl2 ++ q1 ++ optL (some bw32))).Nodup :=
        nodup_of_count_le hndK (fun w => by have hz5 := hc12 w; simp [count_cons_eq]; (clear * - hz5; omega))
      exact (((hp2_perm.append_left sl2).append_right _).cons kb).nodup_iff.mpr h0
    obtain ⟨hp3_len, hp3_perm, hs2p, hs2fr, hs2val, hs2bo, hs2pool⟩ :=
      dec1BankFwd_spec sl2 kb (some bw32) p2 (by (clear * - h18 hp2_len hq_len hsl2_len; omega)) hnd_d2 s1 m2 hs1pool
    set p3 := (dec1BankFwd sl2 kb (some bw32) p2).2
    set s2 := run (dec1BankFwd sl2 kb (some bw32) p2).1 m2 s1
    have hsl2_d1 : ∀ w ∈ sl2, w ∉ sl1 ++ optL (some kb) := fun w hw =>
      mnm_nodup hndK (fun q => by have hz6 := hc12 q; simp [count_cons_eq]; (clear * - hz6; omega)) hw
    have hsl1_d2 : ∀ w ∈ sl1, w ∉ sl2 ++ optL (some bw32) := fun w hw =>
      mnm_nodup hndK (fun q => by have hz7 := hc12 q; simp [count_cons_eq]; (clear * - hz7; omega)) hw
    have hbw10_d1 : bw10 ∉ sl1 ++ optL (some kb) :=
      not_mem_of_nodup_count hnd_d1 (fun q => by simp [count_cons_eq])
    have hbw10_d2 : bw10 ∉ sl2 ++ optL (some bw32) :=
      not_mem_of_nodup_count hndK (fun q => by have hz8 := hc12 q; simp [count_cons_eq]; (clear * - hz8; omega))
    have hkb_d2 : kb ∉ sl2 ++ optL (some bw32) :=
      not_mem_of_nodup_count hnd_d2 (fun q => by simp [count_cons_eq])
    have hbw32_d1 : bw32 ∉ sl1 ++ optL (some kb) :=
      not_mem_of_nodup_count hndK (fun q => by have hz9 := hc12 q; simp [count_cons_eq]; (clear * - hz9; omega))
    have hs1kb_eq : s1.basis kb = (s.basis bw10 && decide (regValue sl1 s.basis = 0)) := by
      rw [hs1kb kb rfl, hkb0, Bool.false_xor]
    have hs1_sl2 : regValue sl2 s1.basis = regValue sl2 s.basis :=
      (regValue_eq_iff _ _ _).mpr (fun w hw => hs1fr w (hsl2_d1 w hw))
    have hs2_sl1 : regValue sl1 s2.basis = regValue sl1 s1.basis :=
      (regValue_eq_iff _ _ _).mpr (fun w hw => hs2fr w (hsl1_d2 w hw))
    have hs1_32 : s1.basis bw32 = false := by rw [hs1fr bw32 hbw32_d1, h32]
    have hs2_kb : s2.basis kb = s1.basis kb := hs2fr kb hkb_d2
    have hs2_10 : s2.basis bw10 = s.basis bw10 := by rw [hs2fr bw10 hbw10_d2, hs1fr bw10 hbw10_d1]
    have hR1 : regValue sl1 s.basis < 2 ^ a := by simpa [hsl1_len] using regValue_lt sl1 s.basis
    have hR2 : regValue sl2 s.basis < 2 ^ (21 - a) := by simpa [hsl2_len] using regValue_lt sl2 s.basis
    have hpow : 2 ^ a * 2 ^ (21 - a) = 2 ^ 21 := by rw [← Nat.pow_add]; congr 1; (clear * - hA; omega)
    have harith := d1split (regValue sl1 s.basis) (regValue sl2 s.basis) (2 ^ a) (2 ^ (21 - a))
      (s.basis bw10) hR1 hR2 (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hbw32v : s2.basis bw32 = (s1.basis kb && decide (regValue sl2 s1.basis = 0)) := by
      rw [hs2bo bw32 rfl, hs1_32, Bool.false_xor]
    have hfin : s2.basis bw32 = (s2.basis kb && allBits sl2 s2.basis) := by
      rw [hbw32v, hs2_kb, allBits_eq_decide_regValue_max, hs2val, hsl2_len]
      exact (dec1_borrow_iff_all1s (regValue sl2 s1.basis) (2 ^ (21 - a)) (s1.basis kb)
        (by rw [hs1_sl2]; exact hR2) (Nat.two_pow_pos _)).symm
    have hmidv : s2.basis kb = (s2.basis bw10 && allBits sl1 s2.basis) := by
      rw [hs2_kb, hs1kb_eq, hs2_10, allBits_eq_decide_regValue_max, hs2_sl1, hs1val, hsl1_len]
      exact (dec1_borrow_iff_all1s (regValue sl1 s.basis) (2 ^ a) (s.basis bw10) hR1
        (Nat.two_pow_pos _)).symm
    refine ⟨?_, ?_, Or.inr ⟨by (clear * - h18 hp2_len hp3_len hq_len; omega), h20⟩, fun bk hbk => by simp at hbk, by rw [hs2p, hs1p], ?_, ?_,
      ?_, hs2pool, ?_, List.Perm.swap bw32 kb [], ?_⟩
    · show List.Perm (kb :: p3) pool
      exact ((hp3_perm.trans hp2_perm).cons kb).trans hq_perm
    · intro w hw
      have hw' : w = kb ∨ w = bw32 := by simpa using hw
      rcases hw' with h | h
      · right; rw [h]; exact hq_perm.subset (by simp)
      · left; exact h
    · intro w hw
      have hw' : w ∉ sl1 ++ sl2 ++ [kb, bw32] := by rw [← hsplit]; simpa using hw
      rw [hs2fr w (fun h => hw' (by simp only [List.mem_append, optL_some] at h ⊢; simp at h ⊢; tauto)),
        hs1fr w (fun h => hw' (by simp only [List.mem_append, optL_some] at h ⊢; simp at h ⊢; tauto))]
    · rw [hsplit, regValue_append_eq, regValue_append_eq, hsl1_len, hs2_sl1, hs1val, hsl1_len,
        hs2val, hs1_sl2, hs1kb_eq, hsl2_len, ← hpow]
      exact harith.1
    · rw [hbw32v, hs1kb_eq, hs1_sl2, hsplit, regValue_append_eq, hsl1_len]
      exact harith.2
    · show Banks22RevValid B bw10 [⟨11 + a, 21 - a, kb, bw32, false⟩, ⟨11, a, bw10, kb, true⟩]
        p3.length s2.basis
      have e32 : 11 + a + (21 - a) = 32 := by (clear * - hA; omega)
      refine ⟨by show 11 + a + (21 - a) ≤ B.length; (clear * - hA hB; omega), by show 21 - a - 1 ≤ p3.length; (clear * - h18 hp2_len hp3_len hq_len; omega),
        Or.inr (by simp), ?_, by show 11 + a ≤ B.length; (clear * - hA hB; omega), by show a - 1 ≤ p3.length; (clear * - hp2_len hp3_len hq_len; omega),
        Or.inl rfl, ?_, trivial⟩
      · show s2.basis bw32 = (s2.basis kb && allBits (slice B (11 + a) (11 + a + (21 - a))) s2.basis)
        rw [e32]; exact hfin
      · show s2.basis kb = (s2.basis bw10 && allBits (slice B 11 (11 + a)) s2.basis)
        exact hmidv
    · intro bk hbk w hw
      have hbk' : bk = ⟨11, a, bw10, kb, true⟩ ∨ bk = ⟨11 + a, 21 - a, kb, bw32, false⟩ := by
        simpa using hbk
      rw [hsplit]
      rcases hbk' with h | h
      · subst h
        exact List.mem_append_left _ hw
      · subst h
        have e32 : 11 + a + (21 - a) = 32 := by (clear * - hA; omega)
        have hw' : w ∈ slice B (11 + a) (11 + a + (21 - a)) := hw
        rw [e32] at hw'
        exact List.mem_append_right _ hw'

theorem Banks22RevValid.congr' {B : List Wire} {bin0 : Wire} {revBanks : List Bank22}
    {av : Nat} {b1 b2 : BasisState}
    (h : Banks22RevValid B bin0 revBanks av b1)
    (hreg : ∀ bk ∈ revBanks, ∀ w ∈ slice B bk.pos (bk.pos + bk.bsz), b2 w = b1 w)
    (hbin : b2 bin0 = b1 bin0)
    (hkbs : ∀ w ∈ revBanks.map Bank22.kb, b2 w = b1 w) :
    Banks22RevValid B bin0 revBanks av b2 := by
  induction revBanks generalizing av with
  | nil => trivial
  | cons bk rest ih =>
    obtain ⟨hhi, hcap, hbinsrc, hkb, hrest⟩ := h
    have hbin_eq : b2 bk.bin = b1 bk.bin := by
      rcases hbinsrc with heq | hm
      · rw [heq]; exact hbin
      · exact hkbs bk.bin (by simp [hm])
    refine ⟨hhi, hcap, hbinsrc, ?_, ih hrest (fun bk' hbk' w hw => hreg bk' (by simp [hbk']) w hw)
      (fun w hw => hkbs w (by simp [hw]))⟩
    rw [hkbs bk.kb (by simp), hkb, hbin_eq]
    exact congrArg (b1 bk.bin && ·) (allBits_congr _ _ _ (fun w hw =>
      (hreg bk (by simp) w hw).symm))

/-! ## Section 5E-4: `subFlagC256` -/

/-- The seven-gate bit-32 step of `subFlagC256` (`pStep3`). -/
theorem c256C_props (flag b32 bw32 bw33 : Wire) (h1 : flag ≠ b32) (h2 : flag ≠ bw32) (h3 : flag ≠ bw33)
    (h4 : b32 ≠ bw32) (h5 : b32 ≠ bw33) (h6 : bw32 ≠ bw33) (s : State) (m : List Bool)
    (h33 : s.basis bw33 = false) :
    (run [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
      m s).phase = s.phase ∧
    (∀ w, w ≠ b32 → w ≠ bw33 → (run [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32,
      .CX bw32 bw33, .CX flag b32, .CX bw32 flag] m s).basis w = s.basis w) ∧
    (run [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
      m s).basis b32 = (s.basis b32 ^^ (s.basis flag ^^ s.basis bw32)) ∧
    (run [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
      m s).basis bw33 = (((s.basis flag ^^ s.basis bw32) && !s.basis b32) ^^ s.basis bw32) := by
  refine ⟨rfl, fun w hw1 hw2 => ?_, ?_, ?_⟩
  · by_cases hwf : w = flag
    · rw [hwf]
      simp only [run_CX_cons, run_X_cons, run_CCX_cons, run_nil]
      (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
      cases s.basis flag <;> cases s.basis bw32 <;> rfl
    · simp only [run_CX_cons, run_X_cons, run_CCX_cons, run_nil]
      (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · simp only [run_CX_cons, run_X_cons, run_CCX_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
    cases s.basis flag <;> cases s.basis bw32 <;> cases s.basis b32 <;> rfl
  · simp only [run_CX_cons, run_X_cons, run_CCX_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
    rw [h33]
    cases s.basis flag <;> cases s.basis bw32 <;> cases s.basis b32 <;> rfl

/-- Clear the live borrow using the updated data bit and both surviving controls. -/
theorem c256E_props (flag b32 bw32 bw33 : Wire)
    (hf : flag ≠ bw33) (hb : b32 ≠ bw33) (hc : bw32 ≠ bw33) (s : State) (m : List Bool)
    (ht : s.basis bw33 = (((s.basis flag ^^ s.basis bw32) && s.basis b32) ^^ s.basis bw32)) :
    let out := run [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]] m s
    out.phase = s.phase ∧ (∀ w, w ≠ bw33 → out.basis w = s.basis w) ∧ out.basis bw33 = false := by
  dsimp only
  rw [measureX_peel bw33 _ s m (by
    simp only [corrEval, writeBit_of_ne _ _ hf, writeBit_of_ne _ _ hb, writeBit_of_ne _ _ hc, ht]
    cases s.basis flag <;> cases s.basis bw32 <;> cases s.basis b32 <;> rfl)]
  exact ⟨rfl, fun w hw => writeBit_of_ne _ _ hw, writeBit_self _ _ _⟩

theorem carry_back11 (L k : Nat) (hL : L < 2 ^ 11) (hk : k < 2 ^ 11) :
    decide (2 ^ 11 ≤ (2 ^ 11 + L - k) % 2 ^ 11 + k) = decide (L < k) := by
  apply decide_eq_decide.mpr
  have e : (2 : Nat) ^ 11 = 2048 := by norm_num
  rw [e] at hL hk ⊢
  (clear * - hL; omega)

theorem sub256_arith (L M H : Nat) (b f : Bool) (hL : L < 2 ^ 11) (hM : M < 2 ^ 21) (hH : H < 2 ^ 223) :
    (2 ^ 11 + L - (if f then 977 % 2 ^ 11 else 0)) % 2 ^ 11 +
      2 ^ 11 * ((2 ^ 21 + M - (decide (L < (if f then 977 % 2 ^ 11 else 0))).toNat) % 2 ^ 21) +
      2 ^ 32 * (b ^^ (f ^^ (decide (L < (if f then 977 % 2 ^ 11 else 0)) && decide (M = 0)))).toNat +
      2 ^ 33 * ((2 ^ 223 + H - ((((f ^^ (decide (L < (if f then 977 % 2 ^ 11 else 0)) &&
        decide (M = 0))) && !b) ^^ (decide (L < (if f then 977 % 2 ^ 11 else 0)) &&
        decide (M = 0)))).toNat) % 2 ^ 223) =
    (2 ^ 256 + (L + 2 ^ 11 * M + 2 ^ 32 * b.toNat + 2 ^ 33 * H) - (if f then secpC else 0)) %
      2 ^ 256 := by
  have h977 : 977 % 2 ^ 11 = 977 := by norm_num
  rw [h977]
  simp only [secpC, Nat.reducePow] at hL hM hH ⊢
  cases f <;> cases b <;> by_cases hL' : L < 977 <;> by_cases hM' : M = 0 <;>
    simp only [hL', hM', Bool.false_eq_true, Bool.true_and, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.not_not, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false,
      if_true, if_false, Nat.not_lt_zero, ↓reduceIte] <;> omega

theorem dec1Fits223 (av : Nat) (h : 17 ≤ av) : dec1Fits 224 223 av := by
  by_cases h21 : 21 ≤ av
  · rw [dec1Fits]
    right; left
    have h1 : 21 * 22 ≤ av * (av + 1) := Nat.mul_le_mul h21 (by (clear * - h21; omega))
    obtain ⟨t, ht⟩ : ∃ z, av * (av + 1) = z := ⟨_, rfl⟩
    rw [ht] at h1 ⊢
    (clear * - h1; omega)
  · have h20 : av ≤ 20 := by (clear * - h21; omega)
    interval_cases av <;> exact dec1FitsB_sound _ _ _ (by decide)

theorem run_append7 (p1 p2 p3 p4 p5 p6 p7 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7) m s =
      run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))) := by
  obtain ⟨m15, m6, m7, h1⟩ := run_append3 (p1 ++ p2 ++ p3 ++ p4 ++ p5) p6 p7 m s
  obtain ⟨m1, m2, m3, m4, m5, h2⟩ := run_append5 p1 p2 p3 p4 p5 m15 s
  exact ⟨m1, m2, m3, m4, m5, m6, m7, by rw [h1, h2]⟩

set_option maxHeartbeats 3000000 in
theorem subFlagC256_spec (flag : Wire) (B : List Wire) (pool : Pool)
    (hB : B.length = 256) (h21 : 21 ≤ pool.length)
    (hnd : (flag :: (B ++ pool)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero pool s.basis) :
    let res := subFlagC256 flag B pool
    let s' := run res.1 m s
    res.2.length = pool.length ∧ List.Perm res.2 pool ∧ s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ pool → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (2 ^ 256 + regValue B s.basis - (if s.basis flag then secpC else 0)) % 2 ^ 256 ∧
    AllZero res.2 s'.basis := by
  dsimp only [subFlagC256]
  obtain ⟨hp1_len, hperm1⟩ := alloc3_perm pool (by (clear * - h21; omega))
  set bw10 := (alloc3 pool).1 with hbw10
  set bw32 := (alloc3 pool).2.1 with hbw32
  set bw33 := (alloc3 pool).2.2.1 with hbw33
  set p1 := (alloc3 pool).2.2.2 with hp1
  obtain ⟨hcs_len, hp2_len, hperm2⟩ := alloc_perm 10 p1 (by (clear * - h21 hp1_len; omega))
  set cs10 := (alloc 10 p1).1 with hcs9
  set p2 := (alloc 10 p1).2 with hp2
  obtain ⟨hp3_len, hp3_perm⟩ := release_perm cs10 p2
  set p3 := release cs10 p2 with hp3
  have hp3_p1 : List.Perm p3 p1 := hp3_perm.trans hperm2
  have hp3_len' : p3.length = pool.length - 3 := by
    rw [hp3_p1.length_eq, hp1_len]
  set L := slice B 0 11 with hL
  set M := slice B 11 32 with hM
  set b32 := (B.drop 32).headD 0 with hb32
  set H := slice B 33 256 with hH
  have hLlen : L.length = 11 := by rw [hL, slice_length_of_le B 0 11 (by (clear * - hB; omega))]
  have hMlen : M.length = 21 := by rw [hM, slice_length_of_le B 11 32 (by (clear * - hB; omega))]
  have hHlen : H.length = 223 := by rw [hH, slice_length_of_le B 33 256 (by (clear * - hB; omega))]
  have h3233 : slice B 32 33 = [b32] := by
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos (show 0 < (B.drop 32).length by simp; (clear * - hB; omega))
    show (B.drop 32).take (33 - 32) = [(B.drop 32).headD 0]
    rw [hx]; rfl
  have hBeq : B = L ++ M ++ (b32 :: H) := by
    have h0 : B = slice B 0 256 := by rw [← hB, slice_zero_length]
    rw [h0, slice_split B 0 11 256 (by (clear * -; omega)) (by (clear * -; omega)), slice_split B 11 32 256 (by (clear * -; omega)) (by (clear * -; omega)),
      slice_split B 32 33 256 (by (clear * -; omega)) (by (clear * -; omega)), h3233, List.append_assoc]
    rfl
  have hdec : ∀ b : BasisState, regValue B b =
      regValue L b + 2 ^ 11 * regValue M b + 2 ^ 32 * (b b32).toNat + 2 ^ 33 * regValue H b := by
    intro b
    rw [hBeq, regValue_append_eq, regValue_append_eq, regValue_cons_eq, List.length_append, hLlen, hMlen]
    ring
  have hperm_pool : List.Perm (bw10 :: bw32 :: bw33 :: p3) pool :=
    (((hp3_p1.cons bw33).cons bw32).cons bw10).trans hperm1
  have hΩ1 : (flag :: (B ++ (bw10 :: bw32 :: bw33 :: p3))).Nodup :=
    ((hperm_pool.append_left B).cons flag).nodup_iff.mpr hnd
  have hΩ : (flag :: (L ++ M ++ (b32 :: H) ++ (bw10 :: bw32 :: bw33 :: p3))).Nodup := by
    rw [← hBeq]; exact hΩ1
  have hzP : AllZero (bw10 :: bw32 :: bw33 :: p3) s.basis := fun w hw => hz w (hperm_pool.subset hw)
  have hp3z : AllZero p3 s.basis := fun w hw => hzP w (by simp [hw])
  have hc_cs10 : ∀ w, cs10.count w ≤ p3.count w := fun w => by
    rw [hp3_perm.count_eq, List.count_append]; (clear * -; omega)
  -- membership in B
  have hLB : ∀ w ∈ L, w ∈ B := fun w hw => by rw [hBeq]; simp [hw]
  have hMB : ∀ w ∈ M, w ∈ B := fun w hw => by rw [hBeq]; simp [hw]
  have hHB : ∀ w ∈ H, w ∈ B := fun w hw => by rw [hBeq]; simp [hw]
  have hb32B : b32 ∈ B := by rw [hBeq]; simp
  -- the program
  set r := banks22FwdLoop 21 B 11 bw10 bw32 p3 with hr
  set D := dec1Kbank H bw33 none r.2.2 with hD
  set Fr := banks22RevLoop B r.2.1.reverse D.2 with hFr
  set cs10d := (alloc 10 Fr.2).1 with hcs9d
  set p9 := (alloc 10 Fr.2).2 with hp9
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, hrun⟩ := run_append7
    (subFlagConstK flag 977 L cs10 (some bw10)) r.1
    [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
    D.1 [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]] Fr.1
    (carryOutFlagConstK flag 977 L cs10d bw10) m s
  rw [hrun]
  -- distinctness facts from hΩ
  have hfb32 : flag ≠ b32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hf10 : flag ≠ bw10 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hf32 : flag ≠ bw32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hf33 : flag ≠ bw33 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32_10 : b32 ≠ bw10 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32_32 : b32 ≠ bw32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32_33 : b32 ≠ bw33 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h10_32 : bw10 ≠ bw32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h10_33 : bw10 ≠ bw33 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h32_33 : bw32 ≠ bw33 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hfL : flag ∉ L := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq])
  have hfM : flag ∉ M := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hfH : flag ∉ H := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hfp3 : flag ∉ p3 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32L : b32 ∉ L := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32M : b32 ∉ M := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32H : b32 ∉ H := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hb32p3 : b32 ∉ p3 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h10L : bw10 ∉ L := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h10M : bw10 ∉ M := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h10H : bw10 ∉ H := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h10p3 : bw10 ∉ p3 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h32L : bw32 ∉ L := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h32M : bw32 ∉ M := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h32H : bw32 ∉ H := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h32p3 : bw32 ∉ p3 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h33L : bw33 ∉ L := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h33M : bw33 ∉ M := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h33H : bw33 ∉ H := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have h33p3 : bw33 ∉ p3 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega))
  have hp3L : ∀ w ∈ p3, w ∉ L := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hp3M : ∀ w ∈ p3, w ∉ M := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hp3H : ∀ w ∈ p3, w ∉ H := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hLM : ∀ w ∈ L, w ∉ M := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hLH : ∀ w ∈ L, w ∉ H := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hMH : ∀ w ∈ M, w ∉ H := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hne_of_not : ∀ {x y : Wire} {l : List Wire}, x ∈ l → y ∉ l → x ≠ y := fun hx hy h => hy (h ▸ hx)
  -- Step A
  have hndA : (flag :: (L ++ cs10 ++ optL (some bw10))).Nodup :=
    nodup_of_count_le hΩ (fun w => by have hz10 := hc_cs10 w; simp [count_cons_eq]; (clear * - hz10; omega))
  have hzA : AllZero cs10 s.basis := fun w hw => hp3z w (hp3_perm.symm.subset (List.mem_append_left _ hw))
  obtain ⟨hAp, hAfr, hAv, hAco⟩ :=
    subFlagConstK_spec flag 977 L cs10 (some bw10) (by (clear * - hLlen; omega)) (by (clear * - hLlen hcs_len; omega)) hndA s m1 hzA
  set s1 := run (subFlagConstK flag 977 L cs10 (some bw10)) m1 s with hs1
  have hA_fr : ∀ w, w ∉ L → w ≠ bw10 → s1.basis w = s.basis w := fun w h1 h2 =>
    hAfr w (by simp [h1, h2])
  rw [hLlen] at hAv hAco
  have hs1_10 : s1.basis bw10 = decide (regValue L s.basis <
      (if s.basis flag then 977 % 2 ^ 11 else 0)) := by
    rw [hAco bw10 rfl, hzP bw10 (by simp), Bool.false_xor]
  -- Step B (banks22 forward)
  have hndB : (bw10 :: bw32 :: (B ++ p3)).Nodup :=
    nodup_of_count_le hΩ1 (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hz3 : AllZero p3 s1.basis := fun w hw => by
    rw [hA_fr w (hp3L w hw) (hne_of_not hw h10p3)]; exact hp3z w hw
  have hs1_32 : s1.basis bw32 = false := by
    rw [hA_fr bw32 h32L h10_32.symm]; exact hzP bw32 (by simp)
  obtain ⟨hBperm, hBkbs, hBlen, hBcf, hBp, hBfr, hBv, hB32, hBz, hBrev, hBkbP, hBsl⟩ :=
    banks22Fwd_spec B bw10 bw32 p3 (by (clear * - hB; omega)) (by (clear * - h21 hcs_len hp1_len hp2_len hp3_len; omega)) hndB s1 m2 hz3 hs1_32
  set s2 := run r.1 m2 s1 with hs2
  set mids := (r.2.1.filter Bank22.isMid).map Bank22.kb with hmids
  have hΩ2 : (flag :: (L ++ M ++ (b32 :: H) ++ (bw10 :: bw32 :: bw33 :: (mids ++ r.2.2)))).Nodup :=
    (((((hBperm.cons bw33).cons bw32).cons bw10).append_left _).cons flag).nodup_iff.mpr hΩ
  have hmid_p3 : ∀ w ∈ mids, w ∈ p3 := fun w hw => hBperm.subset (List.mem_append_left _ hw)
  have hr22_p3 : ∀ w ∈ r.2.2, w ∈ p3 := fun w hw => hBperm.subset (List.mem_append_right _ hw)
  have hmid_r22 : ∀ w ∈ mids, w ∉ r.2.2 := fun w hw =>
    mnm_nodup hΩ2 (fun q => by simp [count_cons_eq]; (clear * -; omega)) hw
  have hkb_iff : ∀ w, w ∈ r.2.1.map Bank22.kb → w = bw32 ∨ w ∈ mids := fun w hw => by
    have := hBkbP.subset hw; simpa using this
  have hB_fr : ∀ w, w ∉ M → w ≠ bw32 → w ∉ mids → s2.basis w = s1.basis w := fun w h1 h2 h3 =>
    hBfr w (by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact h1 hm
      · rcases hkb_iff w hm with h | h
        · exact h2 h
        · exact h3 h)
  have hs2_f : s2.basis flag = s.basis flag := by
    rw [hB_fr flag hfM hf32 (fun h => hfp3 (hmid_p3 _ h)), hA_fr flag hfL hf10]
  have hs2_b32 : s2.basis b32 = s.basis b32 := by
    rw [hB_fr b32 hb32M hb32_32 (fun h => hb32p3 (hmid_p3 _ h)), hA_fr b32 hb32L hb32_10]
  have hs2_33 : s2.basis bw33 = false := by
    rw [hB_fr bw33 h33M h32_33.symm (fun h => h33p3 (hmid_p3 _ h)), hA_fr bw33 h33L h10_33.symm]
    exact hzP bw33 (by simp)
  have hM1 : regValue M s1.basis = regValue M s.basis :=
    (regValue_eq_iff _ _ _).mpr (fun w hw => hA_fr w (fun hL' => hLM w hL' hw) (hne_of_not hw h10M))
  have hs2_32 : s2.basis bw32 = (decide (regValue L s.basis < (if s.basis flag then 977 % 2 ^ 11 else 0))
      && decide (regValue M s.basis = 0)) := by
    rw [hB32, hs1_10, hM1]
  -- Step C
  obtain ⟨hCp, hCfr, hCb32, hCbw33⟩ :=
    c256C_props flag b32 bw32 bw33 hfb32 hf32 hf33 hb32_32 hb32_33 h32_33 s2 m3 hs2_33
  set s3 := run [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32,
    .CX bw32 flag] m3 s2 with hs3
  -- Step D
  have hndD : (bw33 :: (H ++ r.2.2 ++ optL none)).Nodup :=
    nodup_of_count_le hΩ2 (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hzD : AllZero r.2.2 s3.basis := fun w hw => by
    have hwp := hr22_p3 w hw
    rw [hCfr w (fun h => hb32p3 (h ▸ hwp)) (fun h => h33p3 (h ▸ hwp))]
    exact hBz w hw
  have hBlen' : 20 ≤ r.2.2.length ∨ (r.2.2.length + 1 = p3.length ∧ p3.length < 20) := hBlen
  have hr22_len : 17 ≤ r.2.2.length := by (clear * - h21 hBlen' hcs_len hp1_len hp2_len hp3_len; omega)
  obtain ⟨hDlen, hDperm, hDp, hDfr, hDv, -, hDz⟩ :=
    dec1Kbank_spec H bw33 none r.2.2 (by rw [hHlen]; exact dec1Fits223 _ hr22_len) hndD s3 m4 hzD
  set s4 := run D.1 m4 s3 with hs4
  have hD_fr : ∀ w, w ∉ H → w ∉ r.2.2 → s4.basis w = s3.basis w := fun w h1 h2 =>
    hDfr w (by simp [h1, h2])
  rw [hHlen] at hDv
  -- Step E
  have hBorrow : s4.basis bw33 = (((s4.basis flag ^^ s4.basis bw32) && s4.basis b32) ^^ s4.basis bw32) := by
    rw [hD_fr bw33 h33H (fun h => h33p3 (hr22_p3 _ h)), hCbw33,
      hD_fr flag hfH (fun h => hfp3 (hr22_p3 _ h)), hD_fr bw32 h32H (fun h => h32p3 (hr22_p3 _ h)),
      hD_fr b32 hb32H (fun h => hb32p3 (hr22_p3 _ h)), hCb32,
      hCfr flag hfb32 hf33, hCfr bw32 hb32_32.symm h32_33]
    cases s2.basis flag <;> cases s2.basis bw32 <;> cases s2.basis b32 <;> rfl
  obtain ⟨hEp, hEfr, hEbw33⟩ := c256E_props flag b32 bw32 bw33 hf33 hb32_33 h32_33 s4 m5 hBorrow
  set s5 := run [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]] m5 s4 with hs5
  -- Step F
  have hmrev : List.Perm ((r.2.1.reverse.filter Bank22.isMid).map Bank22.kb) mids := by
    rw [List.filter_reverse, List.map_reverse]; exact List.reverse_perm _
  have hkrev : List.Perm (r.2.1.reverse.map Bank22.kb) (bw32 :: mids) := by
    rw [List.map_reverse]; exact (List.reverse_perm _).trans hBkbP
  have hΩ2B : (flag :: (B ++ (bw10 :: bw32 :: bw33 :: (mids ++ r.2.2)))).Nodup :=
    (((((hBperm.cons bw33).cons bw32).cons bw10).append_left B).cons flag).nodup_iff.mpr hΩ1
  have hndF : (bw10 :: (B ++ r.2.1.reverse.map Bank22.kb ++ D.2)).Nodup := by
    have h0 : (bw10 :: (B ++ (bw32 :: mids) ++ r.2.2)).Nodup :=
      nodup_of_count_le hΩ2B (fun w => by simp [count_cons_eq]; (clear * -; omega))
    exact (((hkrev.append_left B).append hDperm).cons bw10).nodup_iff.mpr h0
  have hD2_p3 : ∀ w ∈ D.2, w ∈ p3 := fun w hw => hr22_p3 w (hDperm.subset hw)
  have hzF : AllZero D.2 s5.basis := fun w hw => by
    rw [hEfr w (fun h => h33p3 (h ▸ hD2_p3 w hw))]; exact hDz w hw
  have hM_s5 : ∀ w ∈ M, s5.basis w = s2.basis w := fun w hw => by
    rw [hEfr w (hne_of_not hw h33M), hD_fr w (hMH w hw) (fun h => hp3M w (hr22_p3 w h) hw),
      hCfr w (hne_of_not hw hb32M) (hne_of_not hw h33M)]
  have hkb_s5 : ∀ w, w = bw32 ∨ w ∈ mids → s5.basis w = s2.basis w := fun w hw => by
    have hwp : w ∉ H ∧ w ≠ b32 ∧ w ≠ bw33 ∧ w ∉ r.2.2 := by
      rcases hw with h | h
      · subst h; exact ⟨h32H, hb32_32.symm, h32_33, fun h' => h32p3 (hr22_p3 _ h')⟩
      · have hp := hmid_p3 w h
        exact ⟨hp3H w hp, hne_of_not hp hb32p3, hne_of_not hp h33p3, hmid_r22 w h⟩
    obtain ⟨h1, h2, h3, h4⟩ := hwp
    rw [hEfr w h3, hD_fr w h1 h4, hCfr w h2 h3]
  have hs5_10 : s5.basis bw10 = s2.basis bw10 := by
    rw [hEfr bw10 h10_33, hD_fr bw10 h10H (fun h => h10p3 (hr22_p3 _ h)), hCfr bw10 hb32_10.symm h10_33]
  have hvalF : Banks22RevValid B bw10 r.2.1.reverse D.2.length s5.basis := by
    rw [hDlen]
    refine hBrev.congr' (fun bk hbk w hw => hM_s5 w (hBsl bk (List.mem_reverse.mp hbk) w hw)) hs5_10
      (fun w hw => hkb_s5 w (by have := hkrev.subset hw; simpa using this))
  obtain ⟨hFperm, hFp, hFfr, hFclr, hFz⟩ :=
    banks22RevLoop_spec B bw10 r.2.1.reverse D.2 hndF s5 m6 hzF hvalF
  set s6 := run Fr.1 m6 s5 with hs6
  have hF_fr : ∀ w, w ≠ bw32 → w ∉ mids → s6.basis w = s5.basis w := fun w h1 h2 =>
    hFfr w (fun h => by
      have := hkrev.subset h
      simp only [List.mem_cons] at this
      rcases this with h' | h'
      · exact h1 h'
      · exact h2 h')
  -- Step G
  have hFr_p3 : List.Perm Fr.2 p3 := (hFperm.trans (hmrev.append hDperm)).trans hBperm
  obtain ⟨hcsd_len, hp9_len, hperm9⟩ := alloc_perm 10 Fr.2 (by rw [hFr_p3.length_eq]; (clear * - hcs_len hp3_len; omega))
  have hΩ4 : (flag :: (L ++ M ++ (b32 :: H) ++ (bw10 :: bw32 :: bw33 :: (cs10d ++ p9)))).Nodup :=
    (((((hperm9.trans hFr_p3).cons bw33).cons bw32).cons bw10).append_left _ |>.cons flag).nodup_iff.mpr hΩ
  have hndG : (flag :: (L ++ cs10d ++ [bw10])).Nodup :=
    nodup_of_count_le hΩ4 (fun w => by simp [count_cons_eq]; (clear * -; omega))
  have hzG : AllZero cs10d s6.basis := fun w hw => hFz w (hperm9.subset (List.mem_append_left _ hw))
  have hcsd' : cs10d.length = 10 := hcsd_len
  obtain ⟨hGp, hGfr, hGco⟩ :=
    carryOutFlagConstK_spec flag 977 L cs10d bw10 (by (clear * - hLlen; omega)) (by (clear * - hLlen hcsd'; omega)) hndG s6 m7 hzG
  set s7 := run (carryOutFlagConstK flag 977 L cs10d bw10) m7 s6 with hs7
  rw [hLlen] at hGco
  -- common frame from s2 to s7 for wires outside M, H, the bank wires and bw10/bw33/b32
  have hFr2_p3 : ∀ w ∈ Fr.2, w ∈ p3 := fun w hw => hFr_p3.subset hw
  -- final pool
  have hrel1 : List.Perm (release cs10d p9) p3 := (release_perm cs10d p9).2.trans (hperm9.trans hFr_p3)
  have hfinP : List.Perm (release [bw33, bw32, bw10] (release cs10d p9)) pool := by
    have h2 : List.Perm (release [bw33, bw32, bw10] (release cs10d p9)) (bw10 :: bw32 :: bw33 :: p3) :=
      ((hrel1.cons bw33).cons bw32).cons bw10
    exact h2.trans hperm_pool
  -- values at the end
  have hL7 : regValue L s7.basis = regValue L s1.basis := by
    refine (regValue_eq_iff _ _ _).mpr (fun w hw => ?_)
    have hwp : w ∉ p3 := fun h => hp3L w h hw
    rw [hGfr w (hne_of_not hw h10L), hF_fr w (hne_of_not hw h32L) (fun h => hwp (hmid_p3 w h)),
      hEfr w (hne_of_not hw h33L), hD_fr w (hLH w hw) (fun h => hwp (hr22_p3 w h)),
      hCfr w (hne_of_not hw hb32L) (hne_of_not hw h33L),
      hB_fr w (hLM w hw) (hne_of_not hw h32L) (fun h => hwp (hmid_p3 w h))]
  have hM7 : regValue M s7.basis = regValue M s2.basis := by
    refine (regValue_eq_iff _ _ _).mpr (fun w hw => ?_)
    have hwp : w ∉ p3 := fun h => hp3M w h hw
    rw [hGfr w (hne_of_not hw h10M), hF_fr w (hne_of_not hw h32M) (fun h => hwp (hmid_p3 w h)),
      hM_s5 w hw]
  have hb7 : s7.basis b32 = s3.basis b32 := by
    rw [hGfr b32 hb32_10, hF_fr b32 hb32_32 (fun h => hb32p3 (hmid_p3 _ h)), hEfr b32 hb32_33,
      hD_fr b32 hb32H (fun h => hb32p3 (hr22_p3 _ h))]
  have hH7 : regValue H s7.basis = regValue H s4.basis := by
    refine (regValue_eq_iff _ _ _).mpr (fun w hw => ?_)
    have hwp : w ∉ p3 := fun h => hp3H w h hw
    rw [hGfr w (hne_of_not hw h10H), hF_fr w (hne_of_not hw h32H) (fun h => hwp (hmid_p3 w h)),
      hEfr w (hne_of_not hw h33H)]
  have hH3 : regValue H s3.basis = regValue H s.basis := by
    refine (regValue_eq_iff _ _ _).mpr (fun w hw => ?_)
    have hwp : w ∉ p3 := fun h => hp3H w h hw
    rw [hCfr w (hne_of_not hw hb32H) (hne_of_not hw h33H),
      hB_fr w (fun h => hMH w h hw) (hne_of_not hw h32H) (fun h => hwp (hmid_p3 w h)),
      hA_fr w (fun h => hLH w h hw) (hne_of_not hw h10H)]
  have hLs := regValue_lt L s.basis
  have hMs := regValue_lt M s.basis
  have hHs := regValue_lt H s.basis
  rw [hLlen] at hLs
  rw [hMlen] at hMs
  rw [hHlen] at hHs
  have hk : (if s.basis flag then 977 % 2 ^ 11 else 0) < 2 ^ 11 := by
    split <;> norm_num
  refine ⟨hfinP.length_eq, hfinP, ?_, ?_, ?_, ?_⟩
  · rw [hGp, hFp, hEp, hDp, hCp, hBp, hAp]
  · intro w hw
    have hwB : w ∉ B := fun h => hw (List.mem_append_left _ h)
    have hwP : w ∉ pool := fun h => hw (List.mem_append_right _ h)
    have hwP' : w ∉ bw10 :: bw32 :: bw33 :: p3 := fun h => hwP (hperm_pool.subset h)
    simp only [List.mem_cons, not_or] at hwP'
    obtain ⟨hw10, hw32, hw33, hwp3⟩ := hwP'
    rw [hGfr w hw10, hF_fr w hw32 (fun h => hwp3 (hmid_p3 w h)), hEfr w hw33,
      hD_fr w (fun h => hwB (hHB w h)) (fun h => hwp3 (hr22_p3 w h)),
      hCfr w (fun h => hwB (h ▸ hb32B)) hw33,
      hB_fr w (fun h => hwB (hMB w h)) hw32 (fun h => hwp3 (hmid_p3 w h)),
      hA_fr w (fun h => hwB (hLB w h)) hw10]
  · rw [hdec s7.basis, hdec s.basis, hL7, hAv, hM7, hBv, hM1, hs1_10, hb7, hCb32, hs2_f, hs2_b32, hs2_32,
      hH7, hDv, hH3, hCbw33, hs2_f, hs2_b32, hs2_32]
    exact sub256_arith _ _ _ _ _ hLs hMs hHs
  · intro w hw
    have hw' : w = bw10 ∨ w = bw32 ∨ w = bw33 ∨ w ∈ cs10d ∨ w ∈ p9 := by
      have hrel : release [bw33, bw32, bw10] (release cs10d p9) =
          bw10 :: bw32 :: bw33 :: (cs10d.reverse ++ p9) := rfl
      rw [hrel] at hw
      simpa only [List.mem_cons, List.mem_append, List.mem_reverse] using hw
    rcases hw' with h | h | h | h | h
    · rw [h, hGco]
      have hs6_10 : s6.basis bw10 = s1.basis bw10 := by
        rw [hF_fr bw10 h10_32 (fun h => h10p3 (hmid_p3 _ h)), hs5_10,
          hB_fr bw10 h10M h10_32 (fun h => h10p3 (hmid_p3 _ h))]
      have hs6_f : s6.basis flag = s.basis flag := by
        rw [hF_fr flag hf32 (fun h => hfp3 (hmid_p3 _ h)), hEfr flag hf33,
          hD_fr flag hfH (fun h => hfp3 (hr22_p3 _ h)), hCfr flag hfb32 hf33, hs2_f]
      have hL6 : regValue L s6.basis = regValue L s1.basis := by
        rw [← hL7]
        refine (regValue_eq_iff _ _ _).mpr (fun w hw => ?_)
        rw [hGfr w (hne_of_not hw h10L)]
      rw [hs6_10, hs6_f, hL6, hAv, hs1_10,
        carry_back11 (regValue L s.basis) _ hLs hk, Bool.xor_self]
    · rw [h, hGfr bw32 h10_32.symm]
      exact hFclr bw32 (hkrev.symm.subset (by simp))
    · rw [h, hGfr bw33 h10_33.symm]
      have hnk : bw33 ∉ r.2.1.reverse.map Bank22.kb := fun hm => by
        have := hkrev.subset hm
        simp only [List.mem_cons] at this
        rcases this with h' | h'
        · exact h32_33 h'.symm
        · exact h33p3 (hmid_p3 _ h')
      rw [hFfr bw33 hnk, hEbw33]
    · have hwF : w ∈ Fr.2 := hperm9.subset (List.mem_append_left _ h)
      rw [hGfr w (fun h' => h10p3 (h' ▸ hFr2_p3 w hwF))]
      exact hFz w hwF
    · have hwF : w ∈ Fr.2 := hperm9.subset (List.mem_append_right _ h)
      rw [hGfr w (fun h' => h10p3 (h' ▸ hFr2_p3 w hwF))]
      exact hFz w hwF

theorem run_append6 (p1 p2 p3 p4 p5 p6 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) m s =
      run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))) := by
  obtain ⟨m15, m6, h1⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4 ++ p5) p6 m s
  obtain ⟨m1, m2, m3, m4, m5, h2⟩ := run_append5 p1 p2 p3 p4 p5 m15 s
  exact ⟨m1, m2, m3, m4, m5, m6, by rw [h1, h2]⟩

/-- `pB` of `qprogTqCtrl`. -/
theorem qB_props (high flag : Wire) (h : high ≠ flag) (s : State) (m : List Bool) :
    (run [.CX high flag, .X flag] m s).phase = s.phase ∧
    (∀ w, w ≠ flag → (run [.CX high flag, .X flag] m s).basis w = s.basis w) ∧
    (run [.CX high flag, .X flag] m s).basis flag = !(s.basis flag ^^ s.basis high) := by
  refine ⟨rfl, fun w hw => ?_, ?_⟩
  · simp only [run_CX_cons, run_X_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · simp only [run_CX_cons, run_X_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])

/-- `pD` of `qprogTqCtrl`. -/
theorem qD_props (flag high : Wire) (h : flag ≠ high) (s : State) (m : List Bool) :
    (run [.CX flag high, .X high, .X flag] m s).phase = s.phase ∧
    (∀ w, w ≠ high → w ≠ flag → (run [.CX flag high, .X high, .X flag] m s).basis w = s.basis w) ∧
    (run [.CX flag high, .X high, .X flag] m s).basis high = !(s.basis high ^^ s.basis flag) ∧
    (run [.CX flag high, .X high, .X flag] m s).basis flag = !s.basis flag := by
  refine ⟨rfl, fun w hw1 hw2 => ?_, ?_, ?_⟩
  · simp only [run_CX_cons, run_X_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · simp only [run_CX_cons, run_X_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · simp only [run_CX_cons, run_X_cons, run_nil]
    (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])

section Mod4Sem
set_option maxHeartbeats 3000000
private theorem mnm_nodup_ne {l : List Wire} {x y : Wire} {A : List Wire}
    (hnd : l.Nodup) (hle : ∀ w, ([y] ++ A).count w ≤ l.count w) (hx : x ∈ A) : x ≠ y := by
  intro heq; subst heq
  have h1 := List.nodup_iff_count_le_one.mp hnd x
  have h2 := hle x
  have h3 : 1 ≤ A.count x := List.count_pos_iff.mpr hx
  simp at h2; omega

private theorem state_eq' {s1 s2 : State} (hp : s1.phase = s2.phase) (hb : ∀ w, s1.basis w = s2.basis w) :
    s1 = s2 := by cases s1; cases s2; congr 1; funext w; exact hb w

private theorem corrEval_ctrlMaj (a b cin G : Wire) (bas : BasisState) :
    corrEval [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin] bas =
      ((bas a && bas b) ^^ (bas a && bas cin) ^^ (bas b && bas cin) ^^ (bas G && bas a) ^^ (bas G && bas cin)) := by
  simp [corrEval, Bool.xor_assoc]

private theorem measureX_ctrlMaj_peel (a b cin G co : Wire)
    (ha : a ≠ co) (hb : b ≠ co) (hc : cin ≠ co) (hG : G ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co =
      ((s.basis a && s.basis b) ^^ (s.basis a && s.basis cin) ^^ (s.basis b && s.basis cin) ^^
       (s.basis G && s.basis a) ^^ (s.basis G && s.basis cin))) :
    run [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] m s =
      ⟨s.phase, writeBit s.basis co false⟩ := by
  have hce : s.basis co = corrEval [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin] (writeBit s.basis co false) := by
    rw [corrEval_ctrlMaj, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, writeBit_of_ne _ _ hc, writeBit_of_ne _ _ hG, hco]
  simp only [run, measureAndCorrect]
  cases m.headD false
  · exact state_eq' (by simp [correct]) (fun w => by simp [correct, writeBit])
  · simp only [↓reduceIte, Bool.true_and]
    rw [correct_eq_corrEval]; dsimp only
    rw [← hce, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem measureX_maj_peel' (a b cin co : Wire)
    (ha : a ≠ co) (hb : b ≠ co) (hc : cin ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = maj3 (s.basis a) (s.basis b) (s.basis cin)) :
    run [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] m s =
      ⟨s.phase, writeBit s.basis co false⟩ := by
  have hce : s.basis co = corrEval [.CZ a b, .CZ a cin, .CZ b cin] (writeBit s.basis co false) := by
    simp only [corrEval, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, writeBit_of_ne _ _ hc, hco, maj3]
    cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
  simp only [run, measureAndCorrect]
  cases m.headD false
  · exact state_eq' (by simp [correct]) (fun w => by simp [correct, writeBit])
  · simp only [↓reduceIte, Bool.true_and]
    rw [correct_eq_corrEval]; dsimp only
    rw [← hce, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem maj3_ctrl_id (g a b c : Bool) :
    let b' := b ^^ (g && (a ^^ c))
    maj3 a b c = ((a && b') ^^ (a && c) ^^ (b' && c) ^^ (g && a) ^^ (g && c)) := by
  cases g <;> cases a <;> cases b <;> cases c <;> rfl

private theorem maj3_comm' (a b c : Bool) : maj3 a b c = maj3 c b a := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem fwdMaj_run' (a b cin co : Wire)
    (hca : cin ≠ a) (hcb : cin ≠ b) (hco : cin ≠ co)
    (hab : a ≠ b) (hao : a ≠ co) (hbo : b ≠ co)
    (s : State) (m : List Bool) (hco0 : s.basis co = false) :
    run [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] m s =
      ⟨s.phase, writeBit s.basis co (maj3 (s.basis a) (s.basis b) (s.basis cin))⟩ := by
  apply state_eq'
  · simp [run]
  · intro w
    dsimp only [run]
    by_cases hwo : w = co
    · subst hwo
      simp only [writeBit_self, writeBit_of_ne _ _ hco, writeBit_of_ne _ _ hco.symm,
        writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hao.symm, writeBit_of_ne _ _ hbo, writeBit_of_ne _ _ hbo.symm,
        writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm, writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
        writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm, hco0, maj3]
      cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
    · by_cases hwa : w = a
      · subst hwa
        simp only [writeBit_self, writeBit_of_ne _ _ hwo, writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
          writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm, writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
          writeBit_of_ne _ _ hbo, writeBit_of_ne _ _ hbo.symm, writeBit_of_ne _ _ hco, writeBit_of_ne _ _ hco.symm]
        cases s.basis cin <;> cases s.basis w <;> rfl
      · by_cases hwb : w = b
        · subst hwb
          simp only [writeBit_self, writeBit_of_ne _ _ hwo, writeBit_of_ne _ _ hwa,
            writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm, writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
            writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm, writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hao.symm,
            writeBit_of_ne _ _ hco, writeBit_of_ne _ _ hco.symm]
          cases s.basis cin <;> cases s.basis w <;> rfl
        · simp only [writeBit_of_ne _ _ hwo, writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwb]

private theorem updCtrl_run' (G a b cin : Wire)
    (hGc : G ≠ cin) (hGb : G ≠ b) (hca : cin ≠ a) (hcb : cin ≠ b) (hab : a ≠ b)
    (s : State) (m : List Bool) :
    run [.CX a cin, .CCX G cin b, .CX a cin] m s =
      ⟨s.phase, writeBit s.basis b (s.basis b ^^ (s.basis G && (s.basis a ^^ s.basis cin)))⟩ := by
  apply state_eq'
  · simp [run]
  · intro w
    dsimp only [run]
    by_cases hwb : w = b
    · subst hwb
      simp only [writeBit_self, writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
        writeBit_of_ne _ _ hGb, writeBit_of_ne _ _ hGb.symm, writeBit_of_ne _ _ hGc, writeBit_of_ne _ _ hGc.symm,
        writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm, writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm]
      cases s.basis G <;> cases s.basis a <;> cases s.basis w <;> cases s.basis cin <;> rfl
    · by_cases hwc : w = cin
      · subst hwc
        simp only [writeBit_self, writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hca, writeBit_of_ne _ _ hca.symm,
          writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hab.symm, writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hcb.symm,
          writeBit_of_ne _ _ hGb, writeBit_of_ne _ _ hGb.symm, writeBit_of_ne _ _ hGc, writeBit_of_ne _ _ hGc.symm]
        cases s.basis a <;> cases s.basis w <;> rfl
      · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc]

theorem gidneyAddCtrlTop_spec (G : Wire) (A B cs : List Wire) (cin high : Wire)
    (hlen : A.length = B.length) (hne : 1 ≤ B.length) (hcs : B.length ≤ cs.length)
    (hnd : (G :: cin :: high :: (A ++ B ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (gidneyAddCtrlTop G A B cs cin high) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ [high] → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (if s.basis G then (regValue B s.basis + regValue A s.basis + (s.basis cin).toNat) % 2 ^ B.length
       else regValue B s.basis) ∧
    s'.basis high =
      (s.basis high ^^
        (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat))) := by
  induction B generalizing A cs cin s m with
  | nil => simp at hne
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hlen' : as.length = bs.length := by simpa using hlen
        have hGc : G ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGh : G ≠ high := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGa : G ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGb : G ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGo : G ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hch : cin ≠ high := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hca : cin ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hcb : cin ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hco : cin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hha : high ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hhb : high ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hho : high ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hab : a ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hao : a ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hbo : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hco0 : s.basis co = false := hz co (by simp)
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at hlen'
          | nil =>
            dsimp only [gidneyAddCtrlTop]
            have hsplit : ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
                .CCX G co high, .CX a cin, .CCX G cin b, .CX a cin,
                .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] : Program) =
                [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                [.CCX G co high] ++ [.CX a cin, .CCX G cin b, .CX a cin] ++
                [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] := rfl
            rw [hsplit]
            obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4
              [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b]
              [.CCX G co high] [.CX a cin, .CCX G cin b, .CX a cin]
              [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] m s
            rw [hrun]
            have h1 := fwdMaj_run' a b cin co hca hcb hco hab hao hbo s m1 hco0
            set s1 := run [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] m1 s
            have h2 : run [.CCX G co high] m2 s1 =
                ⟨s.phase, writeBit s1.basis high (s.basis high ^^ (s.basis G && maj3 (s.basis a) (s.basis b) (s.basis cin)))⟩ := by
              apply state_eq'
              · simp [run, h1]
              · intro w; simp only [run, h1, writeBit_of_ne _ _ hho, writeBit_of_ne _ _ hGo, writeBit_self]
            set s2 := run [.CCX G co high] m2 s1
            have h3 := updCtrl_run' G a b cin hGc hGb hca hcb hab s2 m3
            set s3 := run [.CX a cin, .CCX G cin b, .CX a cin] m3 s2
            have hs3_co : s3.basis co =
                ((s3.basis a && s3.basis b) ^^ (s3.basis a && s3.basis cin) ^^ (s3.basis b && s3.basis cin) ^^
                 (s3.basis G && s3.basis a) ^^ (s3.basis G && s3.basis cin)) := by
              simp only [h3, h2, h1, writeBit_self,
                writeBit_of_ne _ _ hbo.symm, writeBit_of_ne _ _ hho.symm,
                writeBit_of_ne _ _ hab, writeBit_of_ne _ _ hha.symm, writeBit_of_ne _ _ hao,
                writeBit_of_ne _ _ hhb.symm, writeBit_of_ne _ _ hbo,
                writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hch, writeBit_of_ne _ _ hco,
                writeBit_of_ne _ _ hGb, writeBit_of_ne _ _ hGh, writeBit_of_ne _ _ hGo]
              exact maj3_ctrl_id (s.basis G) (s.basis a) (s.basis b) (s.basis cin)
            have h4 := measureX_ctrlMaj_peel a b cin G co hao hbo hco hGo s3 m4 hs3_co
            rw [h4]
            refine ⟨by simp [h3, h2], ?_, ?_, ?_⟩
            · intro w hw
              have hwb : w ≠ b := fun h => hw (by simp [h])
              have hwh : w ≠ high := fun h => hw (by simp [h])
              by_cases hwo : w = co
              · subst hwo; simp only [writeBit_self, hco0]
              · simp only [writeBit_of_ne _ _ hwo, h3, h2, h1, writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwh]
            · simp only [regValue_singleton_eq, List.length_singleton, Nat.pow_one,
                writeBit_of_ne _ _ hbo, h3, writeBit_self, h2, writeBit_of_ne _ _ hhb.symm,
                writeBit_of_ne _ _ hGh, writeBit_of_ne _ _ hha.symm, writeBit_of_ne _ _ hch,
                h1, writeBit_of_ne _ _ hGo, writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hco]
              cases s.basis G <;> cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
            · simp only [writeBit_of_ne _ _ hho, h3, writeBit_of_ne _ _ hhb, h2, writeBit_self,
                regValue_singleton_eq, List.length_singleton, Nat.pow_one, maj3]
              cases s.basis G <;> cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
        | cons b' bs' =>
          cases as with
          | nil => simp at hlen'
          | cons a' as' =>
            dsimp only [gidneyAddCtrlTop]
            have hsplit : ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                gidneyAddCtrlTop G (a' :: as') (b' :: bs') cs' co high ++
                [.CX a cin, .CCX G cin b, .CX a cin,
                 .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] : Program) =
                [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                gidneyAddCtrlTop G (a' :: as') (b' :: bs') cs' co high ++
                [.CX a cin, .CCX G cin b, .CX a cin] ++
                [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] := by
              simp [List.append_assoc]
            rw [hsplit]
            obtain ⟨m1, m2, m3, m4, hrun⟩ := run_append4
              [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b]
              (gidneyAddCtrlTop G (a' :: as') (b' :: bs') cs' co high)
              [.CX a cin, .CCX G cin b, .CX a cin]
              [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] m s
            rw [hrun]
            have h1 := fwdMaj_run' a b cin co hca hcb hco hab hao hbo s m1 hco0
            set s1 := run [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] m1 s
            have hnd_rec : (G :: co :: high :: ((a' :: as') ++ (b' :: bs') ++ cs')).Nodup :=
              nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
            have hz_rec : AllZero cs' s1.basis := by
              intro w hw
              have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
              simp only [h1, writeBit_of_ne _ _ hwo]; exact hz w (by simp [hw])
            have hrec := ih (a' :: as') cs' co hlen' (by simp) (by simpa using hcs) hnd_rec s1 m2 hz_rec
            set s2 := run (gidneyAddCtrlTop G (a' :: as') (b' :: bs') cs' co high) m2 s1
            have h3 := updCtrl_run' G a b cin hGc hGb hca hcb hab s2 m3
            set s3 := run [.CX a cin, .CCX G cin b, .CX a cin] m3 s2
            have hco_n : co ∉ (b' :: bs') ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
            have ha_n : a ∉ (b' :: bs') ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
            have hb_n : b ∉ (b' :: bs') ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
            have hc_n : cin ∉ (b' :: bs') ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
            have hG_n : G ∉ (b' :: bs') ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
            have hs2_co : s2.basis co = maj3 (s.basis a) (s.basis b) (s.basis cin) := by
              rw [hrec.2.1 co hco_n, h1]; simp only [writeBit_self]
            have hs2_a : s2.basis a = s.basis a := by rw [hrec.2.1 a ha_n, h1]; simp only [writeBit_of_ne _ _ hao]
            have hs2_b : s2.basis b = s.basis b := by rw [hrec.2.1 b hb_n, h1]; simp only [writeBit_of_ne _ _ hbo]
            have hs2_c : s2.basis cin = s.basis cin := by rw [hrec.2.1 cin hc_n, h1]; simp only [writeBit_of_ne _ _ hco]
            have hs2_G : s2.basis G = s.basis G := by rw [hrec.2.1 G hG_n, h1]; simp only [writeBit_of_ne _ _ hGo]
            have hs3_co : s3.basis co =
                ((s3.basis a && s3.basis b) ^^ (s3.basis a && s3.basis cin) ^^ (s3.basis b && s3.basis cin) ^^
                 (s3.basis G && s3.basis a) ^^ (s3.basis G && s3.basis cin)) := by
              simp only [h3, writeBit_self, writeBit_of_ne _ _ hbo.symm, writeBit_of_ne _ _ hab,
                writeBit_of_ne _ _ hcb, writeBit_of_ne _ _ hGb, hs2_co, hs2_a, hs2_b, hs2_c, hs2_G]
              exact maj3_ctrl_id (s.basis G) (s.basis a) (s.basis b) (s.basis cin)
            have h4 := measureX_ctrlMaj_peel a b cin G co hao hbo hco hGo s3 m4 hs3_co
            rw [h4]
            have hs1_B : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
              apply (regValue_eq_iff _ _ _).mpr; intro w hw
              have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
              simp only [h1, writeBit_of_ne _ _ hwo]
            have hs1_A : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis := by
              apply (regValue_eq_iff _ _ _).mpr; intro w hw
              have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
              simp only [h1, writeBit_of_ne _ _ hwo]
            have hs1_G : s1.basis G = s.basis G := by simp only [h1, writeBit_of_ne _ _ hGo]
            have hs1_h : s1.basis high = s.basis high := by simp only [h1, writeBit_of_ne _ _ hho]
            have hs1_o : s1.basis co = maj3 (s.basis a) (s.basis b) (s.basis cin) := by simp only [h1, writeBit_self]
            refine ⟨by simp [h3, hrec.1, h1], ?_, ?_, ?_⟩
            · intro w hw
              have hwb : w ≠ b := fun h => hw (by simp [h])
              have hwn : w ∉ (b' :: bs') ++ [high] := fun h => hw (by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                rcases h with (rfl | h) | rfl
                · left; right; left; rfl
                · left; right; right; exact h
                · right; rfl)
              by_cases hwo : w = co
              · subst hwo; simp only [writeBit_self, hco0]
              · simp only [writeBit_of_ne _ _ hwo, h3, writeBit_of_ne _ _ hwb, hrec.2.1 w hwn, h1]
            · dsimp only
              rw [regValue_cons_eq b (b' :: bs')]
              have hhi : regValue (b' :: bs') (writeBit s3.basis co false) = regValue (b' :: bs') s2.basis := by
                apply (regValue_eq_iff _ _ _).mpr; intro w hw
                have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
                have hwb : w ≠ b := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
                simp only [writeBit_of_ne _ _ hwo, h3, writeBit_of_ne _ _ hwb]
              rw [hhi, hrec.2.2.1, hs1_G, hs1_B, hs1_A, hs1_o, writeBit_of_ne _ _ hbo]
              have hs3_b : s3.basis b = (s.basis b ^^ (s.basis G && (s.basis a ^^ s.basis cin))) := by
                simp only [h3, writeBit_self, hs2_b, hs2_G, hs2_a, hs2_c]
              rw [hs3_b, show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ'],
                regValue_cons_eq b (b' :: bs'), regValue_cons_eq a (a' :: as'), maj3_comm']
              cases s.basis G
              · simp [regValue_cons_eq]
              · simp only [Bool.true_and, ↓reduceIte]
                exact (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
                  (regValue (a' :: as') s.basis) (regValue (b' :: bs') s.basis)
                  (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).1
            · dsimp only
              rw [writeBit_of_ne _ _ hho, show s3.basis high = s2.basis high by simp [h3, writeBit_of_ne _ _ hhb],
                hrec.2.2.2, hs1_h, hs1_G, hs1_B, hs1_A, hs1_o, maj3_comm',
                (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
                  (regValue (a' :: as') s.basis) (regValue (b' :: bs') s.basis)
                  (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).2,
                show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ'],
                regValue_cons_eq b (b' :: bs'), regValue_cons_eq a (a' :: as')]

theorem gidneyLtCtrlTop_spec (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hlen : B.length = A.length) (hne : 1 ≤ B.length) (hcs : B.length ≤ cs.length)
    (hnd : (G :: cin :: target :: (B ++ A ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (gidneyLtCtrlTop G B A cs cin target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target =
      (s.basis target ^^ (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat))) := by
  induction B generalizing A cs cin s m with
  | nil => simp at hne
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hlen' : bs.length = as.length := by simpa using hlen
        have hca : cin ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hcb : cin ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hco : cin ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hab : a ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hao : a ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hbo : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hto : target ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hta : target ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have htb : target ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have htc : target ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGo : G ≠ co := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hco0 : s.basis co = false := hz co (by simp)
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at hlen'
          | nil =>
            dsimp only [gidneyLtCtrlTop]
            have hsplit : ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
                .CCX G co target, .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] : Program) =
                [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                [.CCX G co target] ++ [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] := rfl
            rw [hsplit]
            obtain ⟨m1, m2, m3, hrun⟩ := run_append3
              [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b]
              [.CCX G co target]
              [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] m s
            rw [hrun]
            have h1 := fwdMaj_run' a b cin co hca hcb hco hab hao hbo s m1 hco0
            set s1 := run [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] m1 s
            have hs2 : run [.CCX G co target] m2 s1 =
                ⟨s.phase, writeBit s1.basis target (s.basis target ^^ (s.basis G && maj3 (s.basis a) (s.basis b) (s.basis cin)))⟩ := by
              apply state_eq'
              · simp [run, h1]
              · intro w; simp only [run, h1, writeBit_of_ne _ _ hto, writeBit_of_ne _ _ hGo, writeBit_self]
            set s2 := run [.CCX G co target] m2 s1
            have hs2_co : s2.basis co = maj3 (s2.basis a) (s2.basis b) (s2.basis cin) := by
              simp only [hs2, h1, writeBit_of_ne _ _ hto.symm, writeBit_self,
                writeBit_of_ne _ _ hta.symm, writeBit_of_ne _ _ hao, writeBit_of_ne _ _ htb.symm, writeBit_of_ne _ _ hbo,
                writeBit_of_ne _ _ htc.symm, writeBit_of_ne _ _ hco]
            have h3 := measureX_maj_peel' a b cin co hao hbo hco s2 m3 hs2_co
            rw [h3]
            refine ⟨by simp [hs2], ?_, ?_⟩
            · intro w hwt
              by_cases hwo : w = co
              · subst hwo; simp only [writeBit_self, hco0]
              · simp only [writeBit_of_ne _ _ hwo, hs2, h1, writeBit_of_ne _ _ hwt]
            · simp only [writeBit_of_ne _ _ hto, hs2, writeBit_self, regValue_singleton_eq, List.length_singleton, Nat.pow_one, maj3]
              cases s.basis G <;> cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
        | cons b' bs' =>
          cases as with
          | nil => simp at hlen'
          | cons a' as' =>
            dsimp only [gidneyLtCtrlTop]
            obtain ⟨m1, m2, m3, hrun⟩ := run_append3
              [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b]
              (gidneyLtCtrlTop G (b' :: bs') (a' :: as') cs' co target)
              [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] m s
            rw [hrun]
            have h1 := fwdMaj_run' a b cin co hca hcb hco hab hao hbo s m1 hco0
            set s1 := run [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] m1 s
            have hnd_rec : (G :: co :: target :: ((b' :: bs') ++ (a' :: as') ++ cs')).Nodup :=
              nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
            have hz_rec : AllZero cs' s1.basis := by
              intro w hw
              have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
              simp only [h1, writeBit_of_ne _ _ hwo]; exact hz w (by simp [hw])
            have hrec := ih (a' :: as') cs' co hlen' (by simp) (by simpa using hcs) hnd_rec s1 m2 hz_rec
            set s2 := run (gidneyLtCtrlTop G (b' :: bs') (a' :: as') cs' co target) m2 s1
            have hs2_co : s2.basis co = maj3 (s2.basis a) (s2.basis b) (s2.basis cin) := by
              simp only [hrec.2.1 co hto.symm, hrec.2.1 a hta.symm, hrec.2.1 b htb.symm, hrec.2.1 cin htc.symm,
                h1, writeBit_self, writeBit_of_ne _ _ hao, writeBit_of_ne _ _ hbo, writeBit_of_ne _ _ hco]
            have h3 := measureX_maj_peel' a b cin co hao hbo hco s2 m3 hs2_co
            rw [h3]
            have hs1_B : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
              apply (regValue_eq_iff _ _ _).mpr; intro w hw
              have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
              simp only [h1, writeBit_of_ne _ _ hwo]
            have hs1_A : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis := by
              apply (regValue_eq_iff _ _ _).mpr; intro w hw
              have hwo : w ≠ co := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
              simp only [h1, writeBit_of_ne _ _ hwo]
            refine ⟨by simp [hrec.1, h1], ?_, ?_⟩
            · intro w hwt
              by_cases hwo : w = co
              · subst hwo; simp only [writeBit_self, hco0]
              · simp only [writeBit_of_ne _ _ hwo, hrec.2.1 w hwt, h1]
            · dsimp only
              rw [writeBit_of_ne _ _ hto, hrec.2.2, hs1_B, hs1_A]
              have hs1_t : s1.basis target = s.basis target := by simp only [h1, writeBit_of_ne _ _ hto]
              have hs1_G : s1.basis G = s.basis G := by simp only [h1, writeBit_of_ne _ _ hGo]
              have hs1_o : s1.basis co = maj3 (s.basis a) (s.basis b) (s.basis cin) := by simp only [h1, writeBit_self]
              rw [hs1_t, hs1_G, hs1_o, maj3_comm',
                (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
                  (regValue (a' :: as') s.basis) (regValue (b' :: bs') s.basis)
                  (2 ^ (b' :: bs').length) (Nat.two_pow_pos _)).2,
                show 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length by rw [List.length_cons, Nat.pow_succ'],
                regValue_cons_eq b (b' :: bs'), regValue_cons_eq a (a' :: as')]

theorem cuccaroAddCtrlHybrid_spec (G : Wire) (A B cs : List Wire) (cin high : Wire)
    (hlen : A.length = B.length) (hne : 1 ≤ B.length) (hcs : 1 ≤ cs.length)
    (hnd : (G :: cin :: high :: (A ++ B ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (cuccaroAddCtrlHybrid G A B cs cin high) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ [high] → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (if s.basis G then (regValue B s.basis + regValue A s.basis + (s.basis cin).toNat) % 2 ^ B.length
       else regValue B s.basis) ∧
    s'.basis high =
      (s.basis high ^^
        (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat))) := by
  induction A generalizing B cin s m with
  | nil => simp at hlen; omega
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      unfold cuccaroAddCtrlHybrid
      by_cases hle : (a :: as).length ≤ cs.length
      · simp only [hle, ↓reduceIte]
        exact gidneyAddCtrlTop_spec G (a :: as) (b :: bs) cs cin high hlen hne (by omega) hnd s m hz
      · simp only [hle, ↓reduceIte]
        have hlen' : as.length = bs.length := by simpa using hlen
        have hne' : 1 ≤ bs.length := by simp at hle; omega
        have hcb : cin ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hca : cin ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hba : b ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGb : G ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGc : G ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGa : G ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hhb : high ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hhc : high ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hha : high ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (W4_Toom4_Square.cuccaroMaj cin b a)
          (cuccaroAddCtrlHybrid G as bs cs a high) (cuccaroGUma G cin b a) m s
        rw [hrun]
        have h1 := cuccaroMaj_run cin b a hcb hca hba s m1
        set s1 := run (W4_Toom4_Square.cuccaroMaj cin b a) m1 s
        have hs1_eq : ∀ w, w ≠ a → w ≠ cin → w ≠ b → s1.basis w = s.basis w := fun w hwa hwc hwb => by
          rw [h1]; simp [writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwb]
        have hnd_rec : (G :: a :: high :: (as ++ bs ++ cs)).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
        have hz_rec : AllZero cs s1.basis := fun w hw => by
          rw [hs1_eq w
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)]
          exact hz w hw
        obtain ⟨hs2p, hs2fr, hs2val, hs2hi⟩ := ih bs a hlen' hne' hnd_rec s1 m2 hz_rec
        set s2 := run (cuccaroAddCtrlHybrid G as bs cs a high) m2 s1
        have hG_n : G ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hc_n : cin ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hb_n : b ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have ha_n : a ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hs1G : s1.basis G = s.basis G := hs1_eq G hGa hGc hGb
        have hs2G : s2.basis G = s.basis G := (hs2fr G hG_n).trans hs1G
        have hs2c : s2.basis cin = (s.basis cin ^^ s.basis a) := by
          rw [hs2fr cin hc_n, h1]; simp [writeBit_of_ne _ _ hca, writeBit_self]
        have hs2b : s2.basis b = (s.basis b ^^ s.basis a) := by
          rw [hs2fr b hb_n, h1]; simp [writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hcb.symm, writeBit_self]
        have hs2a : s2.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
          rw [hs2fr a ha_n, h1]; simp [writeBit_self]
        have h3 := cuccaroGUma_run G cin b a hGc hGb hGa hcb hca hba
          (s.basis cin) (s.basis b) (s.basis a) s2 m3 hs2c hs2b hs2a
        rw [h3]
        have hs1_B : regValue bs s1.basis = regValue bs s.basis := by
          apply (regValue_eq_iff _ _ _).mpr; intro w hw
          exact hs1_eq w
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
        have hs1_A : regValue as s1.basis = regValue as s.basis := by
          apply (regValue_eq_iff _ _ _).mpr; intro w hw
          exact hs1_eq w
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
        have hs1a : s1.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by rw [h1]; simp [writeBit_self]
        refine ⟨by rw [hs2p, h1], ?_, ?_, ?_⟩
        · intro w hw
          have hwb : w ≠ b := fun h => hw (by simp [h])
          have hwn : w ∉ bs ++ [high] := fun h => hw (by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | rfl
            · left; right; exact h
            · right; rfl)
          by_cases hwc : w = cin
          · subst hwc; simp [writeBit_of_ne _ _ hwb, writeBit_self]
          · by_cases hwa : w = a
            · subst hwa; simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_self]
            · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa,
                hs2fr w hwn, hs1_eq w hwa hwc hwb]
        · rw [regValue_cons_eq b bs]
          have hhi_eq : regValue bs (writeBit (writeBit (writeBit s2.basis a (s.basis a)) cin (s.basis cin)) b
              (s.basis b ^^ (s2.basis G && (s.basis a ^^ s.basis cin)))) = regValue bs s2.basis := by
            apply (regValue_eq_iff _ _ _).mpr; intro w hw
            have hwb : w ≠ b := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
            have hwc : w ≠ cin := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
            have hwa : w ≠ a := mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw
            simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa]
          dsimp only
          rw [writeBit_self, hhi_eq, hs2val, hs1G, hs1_B, hs1_A, hs1a, hs2G,
            show 2 ^ (b :: bs).length = 2 * 2 ^ bs.length by rw [List.length_cons, Nat.pow_succ'],
            regValue_cons_eq b bs, regValue_cons_eq a as]
          cases s.basis G
          · simp [regValue_cons_eq]
          · simp only [Bool.true_and, ↓reduceIte]
            exact (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
              (regValue as s.basis) (regValue bs s.basis) (2 ^ bs.length) (Nat.two_pow_pos _)).1
        · dsimp only
          rw [writeBit_of_ne _ _ hhb, writeBit_of_ne _ _ hhc, writeBit_of_ne _ _ hha,
            hs2hi, hs1_eq high hha hhc hhb, hs1G, hs1_B, hs1_A, hs1a,
            (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
              (regValue as s.basis) (regValue bs s.basis) (2 ^ bs.length) (Nat.two_pow_pos _)).2,
            show 2 ^ (b :: bs).length = 2 * 2 ^ bs.length by rw [List.length_cons, Nat.pow_succ'],
            regValue_cons_eq b bs, regValue_cons_eq a as]

theorem cuccaroLtCtrlHybridAux_spec (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hlen : B.length = A.length) (hne : 1 ≤ B.length) (hcs : 1 ≤ cs.length)
    (hnd : (G :: cin :: target :: (B ++ A ++ cs)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero cs s.basis) :
    let s' := run (cuccaroLtCtrlHybridAux G B A cs cin target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target =
      (s.basis target ^^
        (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis + (s.basis cin).toNat))) := by
  induction B generalizing A cin s m with
  | nil => simp at hne
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      unfold cuccaroLtCtrlHybridAux
      by_cases hle : (b :: bs).length ≤ cs.length
      · simp only [hle, ↓reduceIte]
        exact gidneyLtCtrlTop_spec G (b :: bs) (a :: as) cs cin target hlen hne hle hnd s m hz
      · simp only [hle, ↓reduceIte]
        have hlen' : bs.length = as.length := by simpa using hlen
        have hne' : 1 ≤ bs.length := by simp at hle; omega
        have hcb : cin ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hca : cin ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hba : b ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have htc : target ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have htb : target ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hta : target ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGa : G ≠ a := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGc : G ≠ cin := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        have hGb : G ≠ b := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (W4_Toom4_Square.cuccaroMaj cin b a)
          (cuccaroLtCtrlHybridAux G bs as cs a target) (cuccaroMajInv cin b a) m s
        rw [hrun]
        have h1 := cuccaroMaj_run cin b a hcb hca hba s m1
        set s1 := run (W4_Toom4_Square.cuccaroMaj cin b a) m1 s
        have hs1_eq : ∀ w, w ≠ a → w ≠ cin → w ≠ b → s1.basis w = s.basis w := fun w hwa hwc hwb => by
          rw [h1]; simp [writeBit_of_ne _ _ hwa, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwb]
        have hnd_rec : (G :: a :: target :: (bs ++ as ++ cs)).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
        have hz_rec : AllZero cs s1.basis := fun w hw => by
          rw [hs1_eq w
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)]
          exact hz w hw
        obtain ⟨hs2p, hs2fr, hs2t⟩ := ih as a hlen' hne' hnd_rec s1 m2 hz_rec
        set s2 := run (cuccaroLtCtrlHybridAux G bs as cs a target) m2 s1
        have hs2c : s2.basis cin = (s.basis cin ^^ s.basis a) := by
          rw [hs2fr cin htc.symm, h1]; simp [writeBit_of_ne _ _ hca, writeBit_self]
        have hs2b : s2.basis b = (s.basis b ^^ s.basis a) := by
          rw [hs2fr b htb.symm, h1]; simp [writeBit_of_ne _ _ hba, writeBit_of_ne _ _ hcb.symm, writeBit_self]
        have hs2a : s2.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by
          rw [hs2fr a hta.symm, h1]; simp [writeBit_self]
        have h3 := cuccaroMajInv_run cin b a hcb hca hba
          (s.basis cin) (s.basis b) (s.basis a) s2 m3 hs2c hs2b hs2a
        rw [h3]
        have hs1_B : regValue bs s1.basis = regValue bs s.basis := by
          apply (regValue_eq_iff _ _ _).mpr; intro w hw
          exact hs1_eq w
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
        have hs1_A : regValue as s1.basis = regValue as s.basis := by
          apply (regValue_eq_iff _ _ _).mpr; intro w hw
          exact hs1_eq w
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
            (mnm_nodup_ne hnd (fun q => by simp [count_cons_eq]; try omega) hw)
        refine ⟨by rw [hs2p, h1], ?_, ?_⟩
        · intro w hwt
          by_cases hwb : w = b
          · subst hwb; simp [writeBit_self]
          · by_cases hwc : w = cin
            · subst hwc; simp [writeBit_of_ne _ _ hwb, writeBit_self]
            · by_cases hwa : w = a
              · subst hwa; simp [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_self]
              · simp only [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hwc, writeBit_of_ne _ _ hwa,
                  hs2fr w hwt, hs1_eq w hwa hwc hwb]
        · dsimp only
          rw [writeBit_of_ne _ _ htb, writeBit_of_ne _ _ htc, writeBit_of_ne _ _ hta,
            hs2t, hs1_eq target hta htc htb, hs1_eq G hGa hGc hGb, hs1_B, hs1_A]
          have hs1a : s1.basis a = maj3 (s.basis cin) (s.basis b) (s.basis a) := by rw [h1]; simp [writeBit_self]
          rw [hs1a, (add_bit_step_arith (s.basis a) (s.basis b) (s.basis cin)
              (regValue as s.basis) (regValue bs s.basis) (2 ^ bs.length) (Nat.two_pow_pos _)).2,
            show 2 ^ (b :: bs).length = 2 * 2 ^ bs.length by rw [List.length_cons, Nat.pow_succ'],
            regValue_cons_eq b bs, regValue_cons_eq a as]

theorem cuccaroLtCtrlHybrid_spec (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hlen : B.length = A.length) (hne : 1 ≤ B.length) (hcs : 1 ≤ cs.length)
    (hnd : (G :: cin :: target :: (B ++ A ++ cs)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin = false) (hz : AllZero cs s.basis) :
    let s' := run (cuccaroLtCtrlHybrid G B A cs cin target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ (s.basis G && decide (regValue B s.basis < regValue A s.basis))) := by
  dsimp only [cuccaroLtCtrlHybrid]
  obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (notReg B) (cuccaroLtCtrlHybridAux G B A cs cin target) (notReg B) m s
  rw [hrun]
  have hndB : B.Nodup := nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
  have h1 := notReg_spec B hndB s m1
  set s1 := run (notReg B) m1 s
  have hz1 : AllZero cs s1.basis := fun w hw => by
    have hw_notB : w ∉ B := mnm_nodup hnd (fun q => by simp [count_cons_eq]; try omega) hw
    rw [h1]; simp [hw_notB, hz w hw]
  obtain ⟨hs2p, hs2fr, hs2t⟩ := cuccaroLtCtrlHybridAux_spec G B A cs cin target hlen hne hcs hnd s1 m2 hz1
  set s2 := run (cuccaroLtCtrlHybridAux G B A cs cin target) m2 s1
  have h3 := notReg_spec B hndB s2 m3
  rw [h3]
  have hG_notB : G ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have hc_notB : cin ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have ht_notB : target ∉ B := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
  have hs1G : s1.basis G = s.basis G := by rw [h1]; simp [hG_notB]
  have hs1c : s1.basis cin = false := by rw [h1]; simp [hc_notB, hcin]
  have hs1t : s1.basis target = s.basis target := by rw [h1]; simp [ht_notB]
  have hs1A : regValue A s1.basis = regValue A s.basis := by
    apply (regValue_eq_iff _ _ _).mpr; intro w hw
    have hw_notB : w ∉ B := mnm_nodup hnd (fun q => by simp [count_cons_eq]; try omega) hw
    rw [h1]; simp [hw_notB]
  have hs1B : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis :=
    regValue_not_all B s.basis s1.basis (fun w hw => by rw [h1]; simp [hw])
  refine ⟨by rw [hs2p, h1], ?_, ?_⟩
  · intro w hwt
    dsimp only
    rw [hs2fr w hwt, h1]
    by_cases hwB : w ∈ B <;> simp [hwB]
  · simp only [ht_notB, ↓reduceIte, hs2t, hs1t, hs1G, hs1c, hs1B, hs1A, Bool.toNat_false]
    have hAlt : regValue A s.basis < 2 ^ B.length := by rw [hlen]; exact regValue_lt A s.basis
    have hBlt : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
    congr 2; exact decide_eq_decide.mpr (by omega)

theorem cuccaroAddCtrlHybrid0_spec (G : Wire) (A B cs : List Wire) (c0 high : Wire)
    (hlen : A.length = B.length) (h2 : 2 ≤ B.length) (hcs : 1 ≤ cs.length)
    (hnd : (G :: c0 :: high :: (A ++ B ++ cs)).Nodup)
    (s : State) (m : List Bool) (hc0 : s.basis c0 = false) (hz : AllZero cs s.basis) :
    let s' := run (cuccaroAddCtrlHybrid0 G A B cs c0 high) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ B ++ [high] → s'.basis w = s.basis w) ∧
    regValue B s'.basis =
      (if s.basis G then (regValue B s.basis + regValue A s.basis) % 2 ^ B.length
       else regValue B s.basis) ∧
    s'.basis high = (s.basis high ^^
      (s.basis G && decide (2 ^ B.length ≤ regValue B s.basis + regValue A s.basis))) := by
  cases A with
  | nil => simp at hlen; omega
  | cons a0 as =>
    cases B with
    | nil => simp at h2
    | cons b0 bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hne' : 1 ≤ bs.length := by simp at h2; omega
      have ha0c0 : a0 ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hb0c0 : b0 ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hGc0 : G ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hhc0 : high ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hGb0 : G ≠ b0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have ha0b0 : a0 ≠ b0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hhb0 : high ≠ b0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hGa0 : G ≠ a0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hha0 : high ≠ a0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have ha0_not : a0 ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hb0_not : b0 ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_not : c0 ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hG_not : G ∉ bs ++ [high] := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_as : c0 ∉ as := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_cs : c0 ∉ cs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      dsimp only [cuccaroAddCtrlHybrid0]
      obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.CCX a0 b0 c0]
        (cuccaroAddCtrlHybrid G as bs cs c0 high) [.measureX c0 [] [.CZ a0 b0], .CCX G a0 b0] m s
      rw [hrun]
      have hs1_eq : run [.CCX a0 b0 c0] m1 s = ⟨s.phase, writeBit s.basis c0 (s.basis a0 && s.basis b0)⟩ := by
        simp only [run_CCX_cons, run_nil, hc0, Bool.false_xor]
      set s1 := run [.CCX a0 b0 c0] m1 s
      have hnd_rec : (G :: c0 :: high :: (as ++ bs ++ cs)).Nodup :=
        nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
      have hz1 : AllZero cs s1.basis := fun w hw => by
        rw [hs1_eq]; simp [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_cs hw), hz w hw]
      obtain ⟨hs2p, hs2fr, hs2val, hs2hi⟩ :=
        cuccaroAddCtrlHybrid_spec G as bs cs c0 high hlen' hne' hcs hnd_rec s1 m2 hz1
      set s2 := run (cuccaroAddCtrlHybrid G as bs cs c0 high) m2 s1
      have hs2_c0 : s2.basis c0 = (s2.basis a0 && s2.basis b0) := by
        rw [hs2fr c0 hc0_not, hs2fr a0 ha0_not, hs2fr b0 hb0_not, hs1_eq]
        simp [writeBit_self, writeBit_of_ne _ _ ha0c0, writeBit_of_ne _ _ hb0c0]
      have h3_split : ([.measureX c0 [] [.CZ a0 b0], .CCX G a0 b0] : Program) =
          ([.measureX c0 [] [.CZ a0 b0]] : Program) ++ [.CCX G a0 b0] := rfl
      rw [h3_split]
      obtain ⟨m3a, m3b, hrun3⟩ := run_append2 [.measureX c0 [] [.CZ a0 b0]] [.CCX G a0 b0] m3 s2
      rw [hrun3, measureX_and_peel a0 b0 c0 ha0c0 hb0c0 s2 m3a hs2_c0]
      simp only [run_CCX_cons, run_nil]
      have hs1_G : s1.basis G = s.basis G := by rw [hs1_eq]; simp [writeBit_of_ne _ _ hGc0]
      have hs1_hi : s1.basis high = s.basis high := by rw [hs1_eq]; simp [writeBit_of_ne _ _ hhc0]
      have hs1_c0 : s1.basis c0 = (s.basis a0 && s.basis b0) := by rw [hs1_eq]; simp [writeBit_self]
      have hs1_as : regValue as s1.basis = regValue as s.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by rw [hs1_eq]; simp [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_as hw)]
      have hs1_bs : regValue bs s1.basis = regValue bs s.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by rw [hs1_eq]; simp [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_not (List.mem_append_left _ hw))]
      have hstep := add_bit_step_arith (s.basis a0) (s.basis b0) false
        (regValue as s.basis) (regValue bs s.basis) (2 ^ bs.length) (Nat.two_pow_pos _)
      have hmaj0 : maj3 false (s.basis b0) (s.basis a0) = (s.basis a0 && s.basis b0) := by
        cases s.basis a0 <;> cases s.basis b0 <;> rfl
      refine ⟨by rw [hs2p, hs1_eq], ?_, ?_, ?_⟩
      · intro w hw
        have hwb0 : w ≠ b0 := fun h => hw (by simp [h])
        have hw_rec : w ∉ bs ++ [high] := fun hm => hw (by
          simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢; tauto)
        by_cases hwc0 : w = c0
        · rw [hwc0, writeBit_of_ne _ _ (Ne.symm hb0c0), writeBit_self, hc0]
        · rw [writeBit_of_ne _ _ hwb0, writeBit_of_ne _ _ hwc0, hs2fr w hw_rec, hs1_eq]
          simp [writeBit_of_ne _ _ hwc0]
      · dsimp only
        rw [regValue_cons_eq b0 bs, regValue_cons_eq b0 bs, regValue_cons_eq a0 as,
          List.length_cons, Nat.pow_succ']
        have hbs_eq : regValue bs (writeBit (writeBit s2.basis c0 false) b0
            (writeBit s2.basis c0 false b0 ^^ (writeBit s2.basis c0 false G && writeBit s2.basis c0 false a0))) =
            regValue bs s2.basis :=
          (regValue_eq_iff _ _ _).mpr fun w hw => by
            rw [writeBit_of_ne _ _ (show w ≠ b0 by rintro rfl; exact hb0_not (List.mem_append_left _ hw)),
              writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_not (List.mem_append_left _ hw))]
        rw [hbs_eq, writeBit_self, writeBit_of_ne _ _ hb0c0, writeBit_of_ne _ _ hGc0, writeBit_of_ne _ _ ha0c0,
          hs2fr b0 hb0_not, hs2fr G hG_not, hs2fr a0 ha0_not, hs2val, hs1_G, hs1_bs, hs1_as, hs1_c0, hs1_eq]
        dsimp only
        simp only [writeBit_of_ne _ _ hb0c0, writeBit_of_ne _ _ hGc0, writeBit_of_ne _ _ ha0c0]
        cases s.basis G
        · simp
        · simp only [Bool.true_and, ↓reduceIte]
          simpa only [hmaj0, Bool.xor_false, Bool.toNat_false, Nat.add_zero] using hstep.1
      · dsimp only
        rw [writeBit_of_ne _ _ hhb0, writeBit_of_ne _ _ hhc0, hs2hi, hs1_hi, hs1_G, hs1_bs, hs1_as, hs1_c0,
          regValue_cons_eq b0 bs, regValue_cons_eq a0 as,
          show 2 ^ (b0 :: bs).length = 2 * 2 ^ bs.length by rw [List.length_cons, Nat.pow_succ']]
        simpa only [hmaj0, Bool.toNat_false, Nat.add_zero] using congrArg (fun x => s.basis high ^^ (s.basis G && x)) hstep.2

theorem cuccaroLtCtrlHybrid0_spec (G : Wire) (B A cs : List Wire) (c0 target : Wire)
    (hlen : B.length = A.length) (h2 : 2 ≤ B.length) (hcs : 1 ≤ cs.length)
    (hnd : (G :: c0 :: target :: (B ++ A ++ cs)).Nodup)
    (s : State) (m : List Bool) (hc0 : s.basis c0 = false) (hz : AllZero cs s.basis) :
    let s' := run (cuccaroLtCtrlHybrid0 G B A cs c0 target) m s
    s'.phase = s.phase ∧
    (∀ w, w ≠ target → s'.basis w = s.basis w) ∧
    s'.basis target = (s.basis target ^^ (s.basis G && decide (regValue B s.basis < regValue A s.basis))) := by
  cases B with
  | nil => simp at h2
  | cons b0 bs =>
    cases A with
    | nil => simp at hlen
    | cons a0 as =>
      have hlen' : bs.length = as.length := by simpa using hlen
      have hne' : 1 ≤ bs.length := by simp at h2; omega
      have hndB : (b0 :: bs).Nodup := nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
      have ha0c0 : a0 ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hb0c0 : b0 ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hGc0 : G ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have htc0 : target ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hta0 : target ≠ a0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have htb0 : target ≠ b0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hG_notB : G ∉ b0 :: bs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_notB : c0 ∉ b0 :: bs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have ht_notB : target ∉ b0 :: bs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have ha0_notB : a0 ∉ b0 :: bs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_as : c0 ∉ as := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_bs : c0 ∉ bs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have hc0_cs : c0 ∉ cs := not_mem_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      dsimp only [cuccaroLtCtrlHybrid0]
      obtain ⟨m1, m2, m3, m4, m5, hrun⟩ := run_append5 (notReg (b0 :: bs)) [.CCX a0 b0 c0]
        (cuccaroLtCtrlHybridAux G bs as cs c0 target) [.measureX c0 [] [.CZ a0 b0]] (notReg (b0 :: bs)) m s
      rw [hrun]
      have h1 := notReg_spec (b0 :: bs) hndB s m1
      set s1 := run (notReg (b0 :: bs)) m1 s
      have hs1_c0 : s1.basis c0 = false := by rw [h1]; simp [hc0_notB, hc0]
      have h2_eq : run [.CCX a0 b0 c0] m2 s1 = ⟨s1.phase, writeBit s1.basis c0 (s1.basis a0 && s1.basis b0)⟩ := by
        simp only [run_CCX_cons, run_nil, hs1_c0, Bool.false_xor]
      set s2 := run [.CCX a0 b0 c0] m2 s1
      have hnd_rec : (G :: c0 :: target :: (bs ++ as ++ cs)).Nodup :=
        nodup_of_count_le hnd (fun w => by simp [count_cons_eq]; try omega)
      have hz2 : AllZero cs s2.basis := fun w hw => by
        have hw_notB : w ∉ b0 :: bs := mnm_nodup hnd (fun q => by simp [count_cons_eq]; try omega) hw
        simp only [List.mem_cons, not_or] at hw_notB
        rw [h2_eq]; simp [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_cs hw), h1, hw_notB, hz w hw]
      obtain ⟨hs3p, hs3fr, hs3t⟩ :=
        cuccaroLtCtrlHybridAux_spec G bs as cs c0 target hlen' hne' hcs hnd_rec s2 m3 hz2
      set s3 := run (cuccaroLtCtrlHybridAux G bs as cs c0 target) m3 s2
      have hs3_c0 : s3.basis c0 = (s3.basis a0 && s3.basis b0) := by
        rw [hs3fr c0 htc0.symm, hs3fr a0 hta0.symm, hs3fr b0 htb0.symm, h2_eq]
        simp [writeBit_self, writeBit_of_ne _ _ ha0c0, writeBit_of_ne _ _ hb0c0]
      have h4_eq := measureX_and_peel a0 b0 c0 ha0c0 hb0c0 s3 m4 hs3_c0
      set s4 := run [.measureX c0 [] [.CZ a0 b0]] m4 s3
      have h5 := notReg_spec (b0 :: bs) hndB s4 m5
      rw [h5]
      have hs1_G : s1.basis G = s.basis G := by rw [h1]; simp [hG_notB]
      have hs1_t : s1.basis target = s.basis target := by rw [h1]; simp [ht_notB]
      have hs1_a0 : s1.basis a0 = s.basis a0 := by rw [h1]; simp [ha0_notB]
      have hs1_b0 : s1.basis b0 = !s.basis b0 := by rw [h1]; simp
      have hs2_as : regValue as s2.basis = regValue as s.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by
          have hw_notB : w ∉ b0 :: bs := mnm_nodup hnd (fun q => by simp [count_cons_eq]; try omega) hw
          simp only [List.mem_cons, not_or] at hw_notB
          rw [h2_eq]; simp [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_as hw), h1, hw_notB]
      have hs2_bs : regValue bs s2.basis = regValue bs s1.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by
          rw [h2_eq]; simp [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_bs hw)]
      have hs1_B : regValue (b0 :: bs) s1.basis = 2 ^ (b0 :: bs).length - 1 - regValue (b0 :: bs) s.basis :=
        regValue_not_all (b0 :: bs) s.basis s1.basis (fun w hw => by rw [h1]; simp [hw])
      refine ⟨by rw [h4_eq, hs3p, h2_eq, h1], ?_, ?_⟩
      · intro w hwt
        dsimp only
        by_cases hwc0 : w = c0
        · rw [hwc0, if_neg hc0_notB, h4_eq]; simp [writeBit_self, hc0]
        · rw [h4_eq]; simp only [writeBit_of_ne _ _ hwc0]
          rw [hs3fr w hwt, h2_eq]; simp only [writeBit_of_ne _ _ hwc0, h1]
          by_cases hwB : w ∈ b0 :: bs <;> simp [hwB]
      · dsimp only
        rw [if_neg ht_notB, h4_eq]; simp only [writeBit_of_ne _ _ htc0]
        rw [hs3t, h2_eq]; simp only [writeBit_of_ne _ _ htc0, writeBit_of_ne _ _ hGc0, writeBit_self,
          hs1_t, hs1_G, hs1_a0, hs1_b0]
        have hstep := add_bit_step_arith (s.basis a0) (!s.basis b0) false
          (regValue as s.basis) (regValue bs s1.basis) (2 ^ bs.length) (Nat.two_pow_pos _)
        have hmaj0 : maj3 false (!s.basis b0) (s.basis a0) = (s.basis a0 && !s.basis b0) := by
          cases s.basis a0 <;> cases s.basis b0 <;> rfl
        have hstep2 := hstep.2
        simp only [hmaj0, Bool.toNat_false, Nat.add_zero] at hstep2
        have hbsW : ∀ v, regValue bs (writeBit s1.basis c0 v) = regValue bs s1.basis := fun v =>
          (regValue_eq_iff _ _ _).mpr fun w hw =>
            writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_bs hw)
        have hasW : ∀ v, regValue as (writeBit s1.basis c0 v) = regValue as s.basis := fun v =>
          (regValue_eq_iff _ _ _).mpr fun w hw => by
            have hw_notB : w ∉ b0 :: bs := mnm_nodup hnd (fun q => by simp [count_cons_eq]; try omega) hw
            simp only [List.mem_cons, not_or] at hw_notB
            rw [writeBit_of_ne _ _ (show w ≠ c0 by rintro rfl; exact hc0_as hw), h1]
            simp [hw_notB]
        rw [hbsW, hasW, hstep2]
        have hB1 : (!s.basis b0).toNat + 2 * regValue bs s1.basis = regValue (b0 :: bs) s1.basis := by
          rw [regValue_cons_eq, hs1_b0]
        have hA1 : (s.basis a0).toNat + 2 * regValue as s.basis = regValue (a0 :: as) s.basis := by
          rw [regValue_cons_eq]
        rw [hB1, hA1, hs1_B, show 2 * 2 ^ bs.length = 2 ^ (b0 :: bs).length by rw [List.length_cons, Nat.pow_succ']]
        have hAlt : regValue (a0 :: as) s.basis < 2 ^ (b0 :: bs).length := by
          rw [show (b0 :: bs).length = (a0 :: as).length from hlen]; exact regValue_lt _ _
        have hBlt : regValue (b0 :: bs) s.basis < 2 ^ (b0 :: bs).length := regValue_lt _ _
        congr 2; exact decide_eq_decide.mpr (by omega)

theorem qprogTqCtrl_spec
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
    ∀ q, q ∉ out ++ pool → s'.basis q = s.basis q := by
  dsimp only [qprogTqCtrl]
  obtain ⟨hp1_len, _, hperm1⟩ := alloc2_perm pool (by omega)
  set high := (alloc2 pool).1 with hhigh
  set cin := (alloc2 pool).2.1 with hcin
  set p1 := (alloc2 pool).2.2 with hp1
  obtain ⟨hp2_len, hp2_perm⟩ := release1_perm cin p1
  set p2 := release1 cin p1 with hp2
  set C := subFlagC256 high out p2 with hC
  set cin2 := (alloc1 C.2).1 with hcin2
  set p4 := (alloc1 C.2).2 with hp4
  obtain ⟨m1, m2, m3, m4, m5, m6, hrun⟩ := run_append6 (notReg out)
    (cuccaroAddCtrlHybrid0 G Wlo out p1 cin high) [.X high] C.1
    [.X high] (cuccaroLtCtrlHybrid0 G out Wlo p4 cin2 high) m s
  rw [hrun]
  have hΩ : (G :: (Wlo ++ out ++ (high :: cin :: p1))).Nodup :=
    ((hperm1.append_left (Wlo ++ out)).cons G).nodup_iff.mpr hnd
  have hzP : AllZero (high :: cin :: p1) s.basis := fun w hw => hpool w (hperm1.subset hw)
  have hne_of_not : ∀ {x y : Wire} {l : List Wire}, x ∈ l → y ∉ l → x ≠ y := fun hx hy h => hy (h ▸ hx)
  have hGO : G ∉ out := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hGh : G ≠ high := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hGc : G ≠ cin := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hGp1 : G ∉ p1 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hhO : high ∉ out := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hcO : cin ∉ out := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hhW : high ∉ Wlo := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hhc : high ≠ cin := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hhp1 : high ∉ p1 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hWO : ∀ w ∈ Wlo, w ∉ out := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; try omega) hw
  have hp1O : ∀ w ∈ p1, w ∉ out := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; try omega) hw
  have hp1W : ∀ w ∈ p1, w ∉ Wlo := fun w hw => mnm_nodup hΩ (fun q => by simp [count_cons_eq]; try omega) hw
  have hndO : out.Nodup := nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hp2m : ∀ w, w ∈ p2 → w = cin ∨ w ∈ p1 := fun w hw => by have := hp2_perm.subset hw; simpa using this
  set X := regValue out s.basis
  set W := regValue Wlo s.basis
  set g := s.basis G
  have ha := qprogTqCtrl_arith X W g hOlt hWlt
  dsimp only at ha
  obtain ⟨-, ha2, ha3⟩ := ha
  -- Step 1: notReg
  set s1 := run (notReg out) m1 s
  have h1 : ∀ w, s1.basis w = if w ∈ out then !s.basis w else s.basis w := fun w => by
    dsimp only [s1]; rw [notReg_spec out hndO s m1]
  have h1p : s1.phase = s.phase := by dsimp only [s1]; rw [notReg_spec out hndO s m1]
  clear_value s1
  have hO1 : regValue out s1.basis = 2 ^ 256 - 1 - X := by
    rw [regValue_not_all out s.basis s1.basis (fun w hw => by rw [h1 w, if_pos hw]), hO]
  have hW1 : regValue Wlo s1.basis = W :=
    (regValue_eq_iff _ _ _).mpr (fun w hw => by rw [h1 w, if_neg (hWO w hw)])
  have hG1 : s1.basis G = g := by rw [h1 G, if_neg hGO]
  have hc1 : s1.basis cin = false := by rw [h1 cin, if_neg hcO]; exact hzP cin (by simp)
  have hh1 : s1.basis high = false := by rw [h1 high, if_neg hhO]; exact hzP high (by simp)
  have hp1_1 : AllZero p1 s1.basis := fun w hw => by rw [h1 w, if_neg (hp1O w hw)]; exact hzP w (by simp [hw])
  -- Step 2: hybrid0 controlled add
  have hnd2 : (G :: cin :: high :: (Wlo ++ out ++ p1)).Nodup :=
    nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
  obtain ⟨h2p, h2fr, h2v, h2co⟩ :=
    cuccaroAddCtrlHybrid0_spec G Wlo out p1 cin high (by omega) (by omega) (by omega) hnd2 s1 m2 hc1 hp1_1
  set s2 := run (cuccaroAddCtrlHybrid0 G Wlo out p1 cin high) m2 s1
  have h2fr' : ∀ w, w ∉ out → w ≠ high → s2.basis w = s1.basis w := fun w h1' h2' =>
    h2fr w (by simp [h1', h2'])
  rw [hO, hO1, hW1, hG1] at h2v
  have hO2 : regValue out s2.basis = (2 ^ 256 - 1 - X + (if g then W else 0)) % 2 ^ 256 := by
    rw [h2v]
    cases g
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp only [if_true]
  have hh2 : s2.basis high = (g && decide (2 ^ 256 ≤ 2 ^ 256 - 1 - X + W)) := by
    rw [h2co, hh1, hG1, hO, hO1, hW1, Bool.false_xor]
  have hG2 : s2.basis G = g := by rw [h2fr' G hGO hGh, hG1]
  have hW2 : regValue Wlo s2.basis = W := by
    rw [← hW1]
    exact (regValue_eq_iff _ _ _).mpr (fun w hw => h2fr' w (hWO w hw) (hne_of_not hw hhW))
  -- Step 3: [.X high]
  set s3 := run [.X high] m3 s2
  have h3p : s3.phase = s2.phase := rfl
  have h3fr : ∀ w, w ≠ high → s3.basis w = s2.basis w := fun w hw => by simp [s3, run, writeBit_of_ne _ _ hw]
  have h3h : s3.basis high = !(g && decide (2 ^ 256 ≤ 2 ^ 256 - 1 - X + W)) := by
    simp [s3, run, writeBit_self, hh2]
  have hO3 : regValue out s3.basis = regValue out s2.basis :=
    (regValue_eq_iff _ _ _).mpr (fun w hw => h3fr w (hne_of_not hw hhO))
  -- Step 4: subFlagC256 high out p2
  have hnd4 : (high :: (out ++ p2)).Nodup := by
    have h0 : (high :: (out ++ (cin :: p1))).Nodup :=
      nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
    exact ((hp2_perm.append_left out).cons high).nodup_iff.mpr h0
  have hz4 : AllZero p2 s3.basis := fun w hw => by
    rcases hp2m w hw with h | h
    · rw [h, h3fr cin hhc.symm, h2fr' cin hcO hhc.symm, hc1]
    · rw [h3fr w (fun h' => hhp1 (h' ▸ h)), h2fr' w (hp1O w h) (fun h' => hhp1 (h' ▸ h)),
        h1 w, if_neg (hp1O w h)]
      exact hzP w (by simp [h])
  obtain ⟨h4len, h4perm, h4p, h4fr, h4v, h4z⟩ :=
    subFlagC256_spec high out p2 hO (by omega) hnd4 s3 m4 hz4
  set s4 := run C.1 m4 s3
  have h4len' : C.2.length = p2.length := h4len
  have h4perm' : List.Perm C.2 p2 := h4perm
  have h4z' : AllZero C.2 s4.basis := h4z
  rw [hO3, hO2, h3h] at h4v
  have h4fr' : ∀ w, w ∉ out → w ∉ p2 → s4.basis w = s3.basis w := fun w h1' h2' =>
    h4fr w (by simp [h1', h2'])
  have hhp2 : high ∉ p2 := fun h => by
    rcases hp2m high h with h' | h'
    · exact hhc h'
    · exact hhp1 h'
  have hGp2 : G ∉ p2 := fun h => by
    rcases hp2m G h with h' | h'
    · exact hGc h'
    · exact hGp1 h'
  -- Step 5: [.X high]
  set s5 := run [.X high] m5 s4
  have h5p : s5.phase = s4.phase := rfl
  have h5fr : ∀ w, w ≠ high → s5.basis w = s4.basis w := fun w hw => by simp [s5, run, writeBit_of_ne _ _ hw]
  have hh5 : s5.basis high = (g && decide (2 ^ 256 ≤ 2 ^ 256 - 1 - X + W)) := by
    simp only [s5, run, writeBit_self, h4fr' high hhO hhp2, h3h, Bool.not_not]
  -- Step 6: hybrid0 compare
  have hp4_len : 1 ≤ C.2.length := by rw [h4len']; omega
  obtain ⟨hp4_len_eq, hperm4⟩ := alloc1_perm C.2 hp4_len
  have hperm4' : List.Perm (cin2 :: p4) C.2 := hperm4
  have hp4P : List.Perm (cin2 :: p4) (cin :: p1) := (hperm4'.trans h4perm').trans hp2_perm
  have hΩ2 : (G :: (Wlo ++ out ++ (high :: (cin2 :: p4)))).Nodup :=
    (((hp4P.cons high).append_left (Wlo ++ out)).cons G).nodup_iff.mpr hΩ
  have hnd6 : (G :: cin2 :: high :: (out ++ Wlo ++ p4)).Nodup :=
    nodup_of_count_le hΩ2 (fun q => by simp [count_cons_eq]; try omega)
  have hC2_p2 : ∀ w ∈ C.2, w ∈ p2 := fun w hw => h4perm'.subset hw
  have hc2C : cin2 ∈ C.2 := hperm4'.subset (by simp)
  have hp4C : ∀ w ∈ p4, w ∈ C.2 := fun w hw => hperm4'.subset (by simp [hw])
  have hC2_5 : ∀ w ∈ C.2, s5.basis w = false := fun w hw => by
    have hwp := hC2_p2 w hw
    rw [h5fr w (fun h => hhp2 (h ▸ hwp))]
    exact h4z' w hw
  have hp4_5 : AllZero p4 s5.basis := fun w hw => hC2_5 w (hp4C w hw)
  have hp4_pos : 1 ≤ p4.length := by
    have : p4.length = C.2.length - 1 := hp4_len_eq
    omega
  obtain ⟨h6p, h6fr, h6f⟩ :=
    cuccaroLtCtrlHybrid0_spec G out Wlo p4 cin2 high (by omega) (by omega) hp4_pos hnd6 s5 m6 (hC2_5 cin2 hc2C) hp4_5
  set s6 := run (cuccaroLtCtrlHybrid0 G out Wlo p4 cin2 high) m6 s5
  have hG5 : s5.basis G = g := by
    rw [h5fr G hGh, h4fr' G hGO hGp2, h3fr G hGh, hG2]
  have hO5 : regValue out s5.basis = regValue out s4.basis :=
    (regValue_eq_iff _ _ _).mpr (fun w hw => h5fr w (hne_of_not hw hhO))
  have hW5 : regValue Wlo s5.basis = W := by
    rw [← hW2]
    refine (regValue_eq_iff _ _ _).mpr (fun w hw => ?_)
    rw [h5fr w (hne_of_not hw hhW),
      h4fr' w (hWO w hw) (fun h => by
        rcases hp2m w h with h' | h'
        · exact (hne_of_not hw (show cin ∉ Wlo from
            not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega))) h'
        · exact hp1W w h' hw),
      h3fr w (hne_of_not hw hhW)]
  have hO6 : regValue out s6.basis = regValue out s4.basis := by
    rw [← hO5]
    exact (regValue_eq_iff _ _ _).mpr (fun w hw => h6fr w (hne_of_not hw hhO))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hrel : release [cin2, high] p4 = high :: (cin2 :: p4) := rfl
    rw [hrel]
    exact ((hperm4'.trans (h4perm'.trans hp2_perm)).cons high).trans hperm1
  · rw [h6p, h5p, h4p, h3p, h2p, h1p]
  · rw [hO6, h4v]; exact ha2
  · intro w hw
    have hrel : release [cin2, high] p4 = high :: (cin2 :: p4) := rfl
    rw [hrel] at hw
    simp only [List.mem_cons] at hw
    rcases hw with h | h | h
    · rw [h, h6f, hh5, hG5, hO5, h4v, hW5, ha3, Bool.xor_self]
    · rw [h, h6fr cin2 (ne_of_nodup_count hΩ2 (fun q => by simp [count_cons_eq]; try omega))]
      exact hC2_5 cin2 hc2C
    · have hwC := hp4C w h
      have hwp := hC2_p2 w hwC
      rw [h6fr w (fun h' => hhp2 (h' ▸ hwp))]
      exact hC2_5 w hwC
  · intro q hq
    have hqO : q ∉ out := fun h => hq (List.mem_append_left _ h)
    have hqP : q ∉ high :: cin :: p1 := fun h => hq (List.mem_append_right _ (hperm1.subset h))
    simp only [List.mem_cons, not_or] at hqP
    obtain ⟨hqh, hqc, hqp1⟩ := hqP
    have hqp2 : q ∉ p2 := fun h => by
      rcases hp2m q h with h' | h'
      · exact hqc h'
      · exact hqp1 h'
    rw [h6fr q hqh, h5fr q hqh, h4fr' q hqO hqp2, h3fr q hqh, h2fr' q hqO hqh, h1 q, if_neg hqO]
end Mod4Sem
end ECDSAAdd.Entrant.W4_Toom4_Sem56
end

section
-- Section: W4_Toom4_Sem56d
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Sem56d`: Section 6 (`toggleLoGeBody`, `normalizeWloModP`, `normalizeWloModPRev`)

Same namespace as Part 1 (`W4_Toom4_Sem56`). Imports `W4_Toom4_Sem56b` only (independent of `Sem56c`).
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem56

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

private theorem dmnm {l l1 l2 : List Wire} (h : l.Nodup)
    (hle : ∀ q, l1.count q + l2.count q ≤ l.count q) {w : Wire} (hw : w ∈ l1) : w ∉ l2 := by
  intro hw2
  have hc := List.nodup_iff_count.mp h w
  have h1 : 0 < l1.count w := List.count_pos_iff.mpr hw
  have h2 : 0 < l2.count w := List.count_pos_iff.mpr hw2
  have hz1 := hle w; (clear * - h1 h2 hc hz1; omega)

private theorem drun6 (p1 p2 p3 p4 p5 p6 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) m s =
      run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))) := by
  obtain ⟨m15, m6, h1⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4 ++ p5) p6 m s
  obtain ⟨m1, m2, m3, m4, m5, h2⟩ := run_append5 p1 p2 p3 p4 p5 m15 s
  exact ⟨m1, m2, m3, m4, m5, m6, by rw [h1, h2]⟩

private theorem drun7 (p1 p2 p3 p4 p5 p6 p7 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7) m s =
      run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))) := by
  obtain ⟨m15, m6, m7, h1⟩ := run_append3 (p1 ++ p2 ++ p3 ++ p4 ++ p5) p6 p7 m s
  obtain ⟨m1, m2, m3, m4, m5, h2⟩ := run_append5 p1 p2 p3 p4 p5 m15 s
  exact ⟨m1, m2, m3, m4, m5, m6, m7, by rw [h1, h2]⟩

/-! ## Pure pool-length facts for the and-chains -/

theorem sumRangeCov_shift (a j : Nat) : sumRangeCov a (j + 1) = (a + 1) + sumRangeCov (a - 1) j := by
  induction j with
  | zero => simp [sumRangeCov]
  | succ j ih =>
    rw [sumRangeCov, ih, sumRangeCov]; (clear * -; omega)

theorem sumRangeCov_le_add (a k d : Nat) : sumRangeCov a k ≤ sumRangeCov a (k + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    show sumRangeCov a k ≤ sumRangeCov a (k + d + 1)
    rw [sumRangeCov]; (clear * - ih; omega)

theorem sumRangeCov_8 (a : Nat) (h : 31 ≤ a) : 224 ≤ sumRangeCov a 8 := by
  simp only [sumRangeCov]; (clear * - h; omega)

theorem alloc1_len (pool : Pool) : (alloc1 pool).2.length = pool.length - 1 := by
  cases pool <;> simp [alloc1]

theorem andChainFlat_len (bits : List Wire) (target : Wire) (pool : Pool) :
    (andChainFlat bits target pool).2.length = pool.length := by
  match bits with
  | [] => rfl
  | [b0] => rfl
  | b0 :: b1 :: rest =>
    dsimp only [andChainFlat]
    simp only [release, alloc, List.length_append, List.length_reverse, List.length_take,
      List.length_drop]
    (clear * -; omega)

/-- Each step of the one-level loop covers `min rem (curAv + 1)` bits, so `j` steps suffice once
    the remaining bits fit in `sumRangeCov curAv j`. -/
theorem andChain1LvlLoop_blocks_le (j : Nat) : ∀ (fuel : Nat) (bits : List Wire) (pos : Nat)
    (blocks : List (List Wire × Wire)) (newCur : List Wire) (pool : Pool),
    bits.length - pos ≤ sumRangeCov pool.length j →
    (andChain1LvlLoop fuel bits pos blocks newCur pool).2.1.length ≤ blocks.length + j := by
  induction j with
  | zero =>
    intro fuel bits pos blocks newCur pool h
    cases fuel with
    | zero => simp [andChain1LvlLoop]
    | succ f =>
      rw [andChain1LvlLoop, if_pos (by simp only [sumRangeCov] at h; (clear * - h; omega))]
      simp
  | succ j ih =>
    intro fuel bits pos blocks newCur pool h
    cases fuel with
    | zero => simp [andChain1LvlLoop]
    | succ f =>
      rw [andChain1LvlLoop]
      by_cases h1 : pos ≥ bits.length
      · rw [if_pos h1]; simp
      · rw [if_neg h1]
        dsimp only
        by_cases h2 : newCur.length + (bits.length - pos) - 2 ≤ pool.length
        · rw [if_pos h2]; simp
        · rw [if_neg h2]
          dsimp only
          refine le_trans (ih f bits _ _ _ _ ?_) ?_
          · rw [andChainFlat_len, alloc1_len]
            rw [sumRangeCov_shift] at h
            (clear * - h; omega)
          · simp only [List.length_append, List.length_singleton]; (clear * -; omega)

/-- The 224-bit high chain on a pool of at least 31 wires uses at most 8 block outputs. -/
theorem hiChain_blocks_le8 (bits : List Wire) (target : Wire) (pool : Pool)
    (hlen : bits.length = 224) (hav : 31 ≤ pool.length)
    (blocks : List (List Wire × Wire)) (newCur : List Wire)
    (h : (andChainKbank bits target pool).2.1 = .oneLvl blocks newCur) : blocks.length ≤ 8 := by
  rw [andChainKbank, andChainKbankAux] at h
  dsimp only at h
  split at h
  · simp at h
  · split at h
    · injection h with hb hc
      rw [← hb]
      have := andChain1LvlLoop_blocks_le 8 bits.length bits 0 [] [] pool
        (by rw [hlen]; have hz2 := sumRangeCov_8 _ hav; (clear * - hz2; omega))
      simpa using this
    · simp at h

theorem hiFits (av : Nat) (h : 31 ≤ av) : andChainFits 225 224 av := by
  show andChainFits (224 + 1) 224 av
  rw [andChainFits]
  right; left
  dsimp only
  refine ⟨by (clear * -; omega), ?_⟩
  have h8 := sumRangeCov_le_add av 8 ((av + 2) / 2 - 8)
  rw [show 8 + ((av + 2) / 2 - 8) = (av + 2) / 2 by (clear * - h; omega)] at h8
  have hz3 := sumRangeCov_8 av h
  (clear * - h8 hz3; omega)

theorem loFits (av : Nat) (h : 22 ≤ av) : andChainFits 25 24 av := by
  show andChainFits (24 + 1) 24 av
  rw [andChainFits]
  left; (clear * - h; omega)

/-! ## Relocating an `AndChainValid` certificate -/

/-- Block-output wires held by an and-chain state. -/
def acOuts : AndChainState → List Wire
  | .oneLvl blocks _ => blocks.map Prod.snd
  | _ => []

theorem AndChainValid.relocate {bits : List Wire} {pI pO pO' : Pool} {st : AndChainState}
    {b1 b2 : BasisState} (h : AndChainValid bits pI pO st b1) (hperm : List.Perm pO' pO)
    (hz : AllZero pO' b2) (hbits : ∀ w ∈ bits, b2 w = b1 w) (houts : ∀ w ∈ acOuts st, b2 w = b1 w) :
    AndChainValid bits (acOuts st ++ pO') pO' st b2 ∧ List.Perm (acOuts st ++ pO') pI := by
  cases st with
  | flat bs =>
    obtain ⟨rfl, hperm0, hz0, hcap⟩ := h
    exact ⟨⟨rfl, List.Perm.refl _, hz, by rw [hperm.length_eq]; exact hcap⟩, hperm.trans hperm0⟩
  | clean bs =>
    obtain ⟨rfl, hperm0, hz0⟩ := h
    exact ⟨⟨rfl, List.Perm.refl _, hz⟩, hperm.trans hperm0⟩
  | oneLvl blocks newCur =>
    obtain ⟨hperm0, hz0, hrev, hcnd, hcsub, hclen, hall⟩ := h
    have houts' : ∀ w ∈ blocks.reverse.map Prod.snd, b2 w = b1 w := fun w hw =>
      houts w (by simpa [acOuts] using hw)
    refine ⟨⟨List.Perm.refl _, hz, ?_, hcnd, hcsub, by rw [hperm.length_eq]; exact hclen, ?_⟩,
      (hperm.append_left _).trans hperm0⟩
    · rw [hperm.length_eq]; exact hrev.congr hbits houts'
    · rw [allBits_congr newCur b2 b1 (fun w hw => by
        rcases hcsub w hw with h1 | h2
        · exact hbits w h1
        · exact houts w (by simpa [acOuts] using h2)),
        hall, allBits_congr bits b1 b2 (fun w hw => (hbits w hw).symm)]

theorem AndChainValid.outs_sub {bits : List Wire} {pI pO : Pool} {st : AndChainState} {b : BasisState}
    (h : AndChainValid bits pI pO st b) : List.Perm (acOuts st ++ pO) pI := by
  cases st with
  | flat bs => exact h.2.1
  | clean bs => exact h.2.1
  | oneLvl blocks newCur => exact h.1

/-! ## Single `X` gate and the `Wlo` split -/

theorem runX1 (w : Wire) (s : State) (m : List Bool) :
    (run [.X w] m s).phase = s.phase ∧ (∀ v, v ≠ w → (run [.X w] m s).basis v = s.basis v) ∧
    (run [.X w] m s).basis w = !s.basis w := by
  refine ⟨rfl, fun v hv => ?_, ?_⟩
  · simp only [run_X_cons, run_nil]; (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · simp only [run_X_cons, run_nil]; (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])

theorem wlo_split (Wlo : List Wire) (hW : Wlo.length = 256) :
    Wlo = slice Wlo 0 10 ++ slice Wlo 10 32 ++ ((Wlo.drop 32).headD 0 :: slice Wlo 33 256) ∧
    (slice Wlo 0 10).length = 10 ∧ (slice Wlo 10 32).length = 22 ∧ (slice Wlo 33 256).length = 223 ∧
    slice Wlo 0 33 = slice Wlo 0 10 ++ slice Wlo 10 32 ++ [(Wlo.drop 32).headD 0] ∧
    slice Wlo 10 33 = slice Wlo 10 32 ++ [(Wlo.drop 32).headD 0] := by
  have h3233 : slice Wlo 32 33 = [(Wlo.drop 32).headD 0] := by
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos (show 0 < (Wlo.drop 32).length by simp; (clear * - hW; omega))
    show (Wlo.drop 32).take (33 - 32) = [(Wlo.drop 32).headD 0]
    rw [hx]; rfl
  refine ⟨?_, slice_length_of_le Wlo 0 10 (by (clear * - hW; omega)), slice_length_of_le Wlo 10 32 (by (clear * - hW; omega)),
    slice_length_of_le Wlo 33 256 (by (clear * - hW; omega)), ?_, ?_⟩
  · have h0 : Wlo = slice Wlo 0 256 := by rw [← hW, slice_zero_length]
    conv_lhs => rw [h0, slice_split Wlo 0 10 256 (by (clear * -; omega)) (by (clear * -; omega)),
      slice_split Wlo 10 32 256 (by (clear * -; omega)) (by (clear * -; omega)), slice_split Wlo 32 33 256 (by (clear * -; omega)) (by (clear * -; omega)), h3233]
    simp only [List.append_assoc, List.singleton_append]
  · rw [slice_split Wlo 0 10 33 (by (clear * -; omega)) (by (clear * -; omega)), slice_split Wlo 10 32 33 (by (clear * -; omega)) (by (clear * -; omega)),
      h3233, List.append_assoc]
  · rw [slice_split Wlo 10 32 33 (by (clear * -; omega)) (by (clear * -; omega)), h3233]

/-! ## `toggleLoGeBody` -/

theorem toggleLoGeBody_spec (Wlo : List Wire) (loGe : Wire) (pool : Pool)
    (hW : Wlo.length = 256) (hpool : 31 ≤ pool.length)
    (hnd : (loGe :: (Wlo ++ pool)).Nodup)
    (s : State) (m : List Bool) (hz : AllZero pool s.basis) :
    let res := toggleLoGeBody Wlo loGe pool
    let s' := run res.1 m s
    List.Perm res.2 pool ∧ s'.phase = s.phase ∧
    (∀ w, w ≠ loGe → s'.basis w = s.basis w) ∧
    s'.basis loGe = (s.basis loGe ^^ (!s.basis ((Wlo.drop 32).headD 0) &&
      (decide (2 ^ 10 ≤ regValue (slice Wlo 0 10) s.basis + 977) &&
        allBits (slice Wlo 10 32) s.basis))) ∧
    AllZero res.2 s'.basis := by
  obtain ⟨hsplit, hLlen, hMlen, hHlen, -, -⟩ := wlo_split Wlo hW
  dsimp only [toggleLoGeBody]
  set w32 := (Wlo.drop 32).headD 0 with hw32
  set L := slice Wlo 0 10 with hL
  set M := slice Wlo 10 32 with hM
  set H := slice Wlo 33 256 with hH
  cases hLeq : L with
  | nil => rw [hLeq] at hLlen; simp at hLlen
  | cons r0 rs =>
    simp only [List.headD_cons, List.tail_cons]
    have hrs_len : rs.length = 9 := by rw [hLeq] at hLlen; simp at hLlen; omega
    obtain ⟨hp1_len, hperm1⟩ := alloc1_perm pool (by omega)
    set c10 := (alloc1 pool).1 with hc10
    set p1 := (alloc1 pool).2 with hp1
    obtain ⟨hcs8_len, hp2_len, hperm2⟩ := alloc_perm 8 p1 (by omega)
    set cs8 := (alloc 8 p1).1 with hcs8
    set p2 := (alloc 8 p1).2 with hp2
    have hΩ : (loGe :: ((r0 :: rs) ++ M ++ (w32 :: H) ++ (c10 :: (cs8 ++ p2)))).Nodup := by
      rw [← hLeq, ← hsplit]
      exact (((hperm2.cons c10).trans hperm1).append_left Wlo |>.cons loGe).nodup_iff.mpr hnd
    have hnd_peak : (r0 :: c10 :: loGe :: (rs ++ cs8)).Nodup :=
      nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
    have hnd_and : (loGe :: ((w32 :: c10 :: M) ++ p2)).Nodup :=
      nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
    have hgw : loGe ≠ w32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
    have hwc : w32 ≠ c10 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
    have hwM : w32 ∉ M := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
    have hw_p2 : w32 ∉ p2 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
    have hM_not_cc : ∀ w ∈ M, w ∉ c10 :: cs8 := fun w hw =>
      dmnm hΩ (fun q => by simp [count_cons_eq]; try omega) hw
    have hw32_not_cc : w32 ∉ c10 :: cs8 := dmnm (l1 := [w32]) hΩ (fun q => by simp [count_cons_eq]; try omega) (by simp)
    have hp2_not_cc : ∀ w ∈ p2, w ∉ c10 :: cs8 := fun w hw =>
      dmnm hΩ (fun q => by simp [count_cons_eq]; try omega) hw
    have hc10_0 : s.basis c10 = false := hz c10 (hperm1.subset (by simp))
    have hcs8_0 : AllZero cs8 s.basis := fun w hw => hz w (hperm1.subset (by simp [hperm2.subset (List.mem_append_left _ hw)]))
    have hp2_0 : AllZero p2 s.basis := fun w hw => hz w (hperm1.subset (by simp [hperm2.subset (List.mem_append_right _ hw)]))
    set A := andChainFlat (w32 :: c10 :: M) loGe p2 with hA
    have hcapA : (w32 :: c10 :: M).length - 2 ≤ p2.length := by simp [hMlen]; omega
    have hbody : ∀ (st : State) (mb : List Bool), AllZero p2 st.basis →
        let st' := run ([.X w32] ++ A.1 ++ [.X w32]) mb st
        st'.phase = st.phase ∧
        (∀ w, w ≠ loGe → st'.basis w = st.basis w) ∧
        st'.basis loGe = (st.basis loGe ^^ (!st.basis w32 && (st.basis c10 && allBits M st.basis))) := by
      intro st mb hzp2
      obtain ⟨m1, m2, m3, hrun⟩ := run_append3 [.X w32] A.1 [.X w32] mb st
      rw [hrun]
      obtain ⟨h1p, h1fr, h1w⟩ := runX1 w32 st m1
      set s1 := run [.X w32] m1 st
      have hzp2_1 : AllZero p2 s1.basis := fun w hw => by
        rw [h1fr w (fun h => hw_p2 (h ▸ hw))]; exact hzp2 w hw
      obtain ⟨_, _, h2p, h2fr, h2g, _⟩ := andChainFlat_spec (w32 :: c10 :: M) loGe p2 hcapA hnd_and s1 m2 hzp2_1
      set s2 := run A.1 m2 s1
      obtain ⟨h3p, h3fr, h3w⟩ := runX1 w32 s2 m3
      refine ⟨by rw [h3p, h2p, h1p], ?_, ?_⟩
      · intro w hwg
        by_cases hww : w = w32
        · rw [hww, h3w, h2fr w32 hgw.symm, h1w, Bool.not_not]
        · rw [h3fr w hww, h2fr w hwg, h1fr w hww]
      · rw [h3fr loGe hgw, h2g, allBits_cons, allBits_cons, h1w, h1fr c10 hwc.symm, h1fr loGe hgw,
          allBits_congr M s1.basis st.basis (fun w hw => h1fr w (fun h => hwM (h ▸ hw)))]
    obtain ⟨hpkp, hpkfr, hpkg⟩ := carry977Peak_spec (977 / 2) rs cs8 r0 c10 loGe
      ([.X w32] ++ A.1 ++ [.X w32])
      (fun b c => !b w32 && (c && allBits M b))
      (fun b => AllZero p2 b)
      (by omega) (by omega) hnd_peak
      (fun b1 b2 heq h1 w hw => by rw [← heq w (hp2_not_cc w hw)]; exact h1 w hw)
      hbody
      (fun b1 b2 c heq => by
        dsimp only
        rw [heq w32 hw32_not_cc, allBits_congr M b1 b2 (fun w hw => heq w (hM_not_cc w hw))])
      s m hc10_0 hcs8_0 hp2_0
    have hAperm : List.Perm A.2 p2 := by
      have ⟨_, hpermA, _, _, _, _⟩ := andChainFlat_spec (w32 :: c10 :: M) loGe p2 hcapA hnd_and s [] hp2_0
      exact hpermA
    have hrel_perm : List.Perm (release1 c10 (release cs8 A.2)) pool := by
      have h1 : List.Perm (release cs8 A.2) (cs8 ++ p2) :=
        (release_perm cs8 A.2).2.trans (hAperm.append_left cs8)
      exact ((h1.trans hperm2).cons c10).trans hperm1
    refine ⟨hrel_perm, hpkp, hpkfr, ?_, ?_⟩
    · rw [hpkg, hrs_len, regValue_cons_eq]
      have har : decide (2 ^ 9 ≤ regValue rs s.basis + 977 / 2 % 2 ^ 9 + (s.basis r0).toNat) =
          decide (2 ^ 10 ≤ (s.basis r0).toNat + 2 * regValue rs s.basis + 977) := by
        have h977 : 977 / 2 % 2 ^ 9 = 488 := by norm_num
        have h512 : (2 : Nat) ^ 9 = 512 := by norm_num
        have h1024 : (2 : Nat) ^ 10 = 1024 := by norm_num
        rw [h977, h512, h1024, decide_eq_decide]
        cases s.basis r0 <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
      rw [har]
    · intro w hw
      have hwp : w ∈ pool := hrel_perm.subset hw
      have hwg : w ≠ loGe := fun h => not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]) (h ▸ hwp)
      rw [hpkfr w hwg, hz w hwp]

/-! ## Arithmetic & Small Helpers for Fused `bHi + norm` -/

theorem nrm_p_eq : p = 2 ^ 256 - 2 ^ 32 - 977 := by
  have := secpC_add_p
  simp only [secpC] at this
  omega

theorem nrm_f_val (L M H : Nat) (w : Bool) (hL : L < 2 ^ 10) (hM : M < 2 ^ 22) (hH : H < 2 ^ 223) :
    ((w ^^ (!w && (decide (2 ^ 10 ≤ L + 977) && decide (M = 2 ^ 22 - 1)))) && decide (H = 2 ^ 223 - 1)) =
      decide (p ≤ L + 2 ^ 10 * M + 2 ^ 32 * w.toNat + 2 ^ 33 * H) := by
  rw [nrm_p_eq]
  apply Bool.eq_iff_iff.mpr
  cases w <;> simp <;> (clear * - hH hL hM; omega)

theorem runCX1 (c t : Wire) (s : State) (m : List Bool) :
    (run [.CX c t] m s).phase = s.phase ∧ (∀ v, v ≠ t → (run [.CX c t] m s).basis v = s.basis v) ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) := by
  refine ⟨rfl, fun v hv => ?_, ?_⟩
  · simp only [run_CX_cons, run_nil]; (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])
  · simp only [run_CX_cons, run_nil]; (simp (disch := first | assumption | exact Ne.symm (by assumption)) only [ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_self, ECDSAAdd.Entrant.W4_Toom4_Sem.writeBit_of_ne])

theorem acOuts_hi_le8 (bits : List Wire) (target : Wire) (pool : Pool)
    (hlen : bits.length = 224) (hav : 31 ≤ pool.length) :
    (acOuts (andChainKbank bits target pool).2.1).length ≤ 8 := by
  cases h : (andChainKbank bits target pool).2.1 with
  | flat bs => simp [acOuts]
  | oneLvl blocks newCur =>
    simp only [acOuts, List.length_map]
    exact hiChain_blocks_le8 bits target pool hlen hav blocks newCur h
  | clean bs => simp [acOuts]

private theorem fused_w32_fwd_run (bHi c32 c32b w32 : Wire)
    (h1 : bHi ≠ c32) (h2 : bHi ≠ c32b) (h3 : bHi ≠ w32)
    (h4 : c32 ≠ c32b) (h5 : c32 ≠ w32) (h6 : c32b ≠ w32)
    (s : State) (m : List Bool) (hc32b : s.basis c32b = false) :
    run [.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] m s =
      ⟨s.phase, writeBit (writeBit s.basis c32b (s.basis bHi && s.basis c32))
        w32 (s.basis w32 ^^ (s.basis c32 && !s.basis bHi))⟩ := by
  simp only [run_CCX_cons, run_CX_cons, run_nil]
  congr 1; funext q
  by_cases hqw : q = w32
  · subst hqw
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
    rw [hc32b]; cases s.basis bHi <;> cases s.basis c32 <;> cases s.basis q <;> rfl
  · by_cases hqb : q = c32b
    · subst hqb
      simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
      rw [hc32b]; simp
    · by_cases hqc : q = c32
      · subst hqc
        simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
        revert hc32b; cases s.basis bHi <;> cases s.basis q <;> cases s.basis c32b <;> simp
      · simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]

private theorem fused_w32_rev_run (bHi c32 c32b w32 : Wire)
    (h1 : bHi ≠ c32) (h2 : bHi ≠ c32b) (h3 : bHi ≠ w32)
    (h4 : c32 ≠ c32b) (h5 : c32 ≠ w32) (h6 : c32b ≠ w32)
    (s : State) (m : List Bool) (hc32b : s.basis c32b = (s.basis bHi && s.basis c32)) :
    run [.CX c32b c32, .CX c32 w32, .CX c32b c32, .measureX c32b [] [.CZ bHi c32]] m s =
      ⟨s.phase, writeBit (writeBit s.basis w32 (s.basis w32 ^^ (s.basis c32 && !s.basis bHi))) c32b false⟩ := by
  have hsp : ([.CX c32b c32, .CX c32 w32, .CX c32b c32, .measureX c32b [] [.CZ bHi c32]] : Program) =
      ([.CX c32b c32, .CX c32 w32, .CX c32b c32] : Program) ++ [.measureX c32b [] [.CZ bHi c32]] := rfl
  rw [hsp]; obtain ⟨ma, mb, hr⟩ := run_append2 _ _ m s; rw [hr]
  have ha : run [.CX c32b c32, .CX c32 w32, .CX c32b c32] ma s =
      ⟨s.phase, writeBit s.basis w32 (s.basis w32 ^^ (s.basis c32 && !s.basis bHi))⟩ := by
    simp only [run_CX_cons, run_nil]
    congr 1; funext q
    by_cases hqw : q = w32
    · subst hqw
      simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
      rw [hc32b]; cases s.basis bHi <;> cases s.basis c32 <;> cases s.basis q <;> rfl
    · by_cases hqc : q = c32
      · subst hqc
        simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
        cases s.basis q <;> cases s.basis c32b <;> rfl
      · simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne]
  rw [ha]
  exact measureX_and_peel bHi c32 c32b h2 h4 _ mb (by
    simp (disch := first | assumption | exact Ne.symm (by assumption)) only [writeBit_self, writeBit_of_ne, hc32b])

/-! ### Split-adder macro lemmas for `fusedBhiNormFwd/Rev` (bit-10 and bit-49 splits) -/

theorem split_add_arith10 (L M k : Nat) (c : Bool) (hL : L < 2 ^ 10) (hM : M < 2 ^ 22) (hk : k < 2 ^ 10)
    (hc : c = decide (2 ^ 10 ≤ L + k)) :
    (L + k) % 2 ^ 10 + 2 ^ 10 * ((M + 0 + c.toNat) % 2 ^ 22) = (L + 2 ^ 10 * M + k) % 2 ^ 32 ∧
    decide (2 ^ 22 ≤ M + 0 + c.toNat) = decide (2 ^ 32 ≤ L + 2 ^ 10 * M + k) := by
  have e1 : (2 : Nat) ^ 10 = 1024 := by norm_num
  have e2 : (2 : Nat) ^ 22 = 4194304 := by norm_num
  have e3 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  rw [e1] at hL hk hc; rw [e2] at hM; rw [e1, e2, e3]
  cases c
  · have h : ¬ 1024 ≤ L + k := by simpa using hc.symm
    refine ⟨by simp only [Bool.toNat_false]; omega, ?_⟩
    simp only [Bool.toNat_false, decide_eq_decide]; omega
  · have h : 1024 ≤ L + k := by simpa using hc.symm
    refine ⟨by simp only [Bool.toNat_true]; omega, ?_⟩
    simp only [Bool.toNat_true, decide_eq_decide]; omega

theorem split_sub_arith10 (L M k : Nat) (c : Bool) (hL : L < 2 ^ 10) (hM : M < 2 ^ 22) (hk : k < 2 ^ 10)
    (hc : c = decide (L < k)) :
    (2 ^ 10 + L - k) % 2 ^ 10 + 2 ^ 10 * ((M + 2 ^ 22 - (0 + c.toNat)) % 2 ^ 22) =
      (2 ^ 32 + (L + 2 ^ 10 * M) - k) % 2 ^ 32 ∧
    decide (M < 0 + c.toNat) = decide (L + 2 ^ 10 * M < k) := by
  have e1 : (2 : Nat) ^ 10 = 1024 := by norm_num
  have e2 : (2 : Nat) ^ 22 = 4194304 := by norm_num
  have e3 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  rw [e1] at hL hk; rw [e2] at hM; rw [e1, e2, e3]
  cases c
  · have h : ¬ L < k := by simpa using hc.symm
    refine ⟨by simp only [Bool.toNat_false]; omega, ?_⟩
    simp only [Bool.toNat_false, decide_eq_decide]; omega
  · have h : L < k := by simpa using hc.symm
    refine ⟨by simp only [Bool.toNat_true]; omega, ?_⟩
    simp only [Bool.toNat_true, decide_eq_decide]; omega

theorem split_add_arith17 (L M x : Nat) (c : Bool) (hL : L < 2 ^ 17) (hM : M < 2 ^ 16) (hx : x ≤ 2)
    (hc : c = decide (2 ^ 17 ≤ L + x)) :
    (L + x) % 2 ^ 17 + 2 ^ 17 * ((M + 0 + c.toNat) % 2 ^ 16) = (L + 2 ^ 17 * M + x) % 2 ^ 33 ∧
    c = decide ((L + x) % 2 ^ 17 < x) := by
  have e1 : (2 : Nat) ^ 17 = 131072 := by norm_num
  have e2 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have e3 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  rw [e1] at hL hc; rw [e2] at hM; rw [e1, e2, e3]
  cases c
  · have h : ¬ 131072 ≤ L + x := by simpa using hc.symm
    refine ⟨by simp only [Bool.toNat_false]; omega, ?_⟩
    symm; simp only [decide_eq_false_iff_not]; omega
  · have h : 131072 ≤ L + x := by simpa using hc.symm
    refine ⟨by simp only [Bool.toNat_true]; omega, ?_⟩
    symm; simp only [decide_eq_true_eq]; omega

theorem split_sub_arith17 (L M x : Nat) (c : Bool) (hL : L < 2 ^ 17) (hM : M < 2 ^ 16) (hx : x ≤ 2)
    (hc : c = decide (L < x)) :
    (L + 2 ^ 17 - x) % 2 ^ 17 + 2 ^ 17 * ((M + 2 ^ 16 - (0 + c.toNat)) % 2 ^ 16) =
      (L + 2 ^ 17 * M + 2 ^ 33 - x) % 2 ^ 33 := by
  have e1 : (2 : Nat) ^ 17 = 131072 := by norm_num
  have e2 : (2 : Nat) ^ 16 = 65536 := by norm_num
  have e3 : (2 : Nat) ^ 33 = 8589934592 := by norm_num
  rw [e1] at hL; rw [e2] at hM; rw [e1, e2, e3]
  cases c
  · have h : ¬ L < x := by simpa using hc.symm
    simp only [Bool.toNat_false]; omega
  · have h : L < x := by simpa using hc.symm
    simp only [Bool.toNat_true]; omega

/-- `pLo977` (forward): `L32 += f·977` split at bit 10; the split carry `c10` is left live. -/
theorem lo977_fwd_spec (f c10 c32 : Wire) (L10 M22 cs9 cs21 : List Wire)
    (hL : L10.length = 10) (hM : M22.length = 22) (h9 : cs9.length = 9) (h21 : cs21.length = 21)
    (hnd9 : (f :: c10 :: c32 :: (L10 ++ M22 ++ cs9)).Nodup)
    (hnd21 : (f :: c10 :: c32 :: (L10 ++ M22 ++ cs21)).Nodup)
    (s : State) (m : List Bool) (hz9 : AllZero cs9 s.basis) (hz21 : AllZero cs21 s.basis)
    (h10 : s.basis c10 = false) :
    let s' := run (addFlagConstK f 977 L10 cs9 (some c10) ++ addGidney [] M22 cs21 (some c10) (some c32)) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ L10 ++ M22 ++ [c10, c32] → s'.basis w = s.basis w) ∧
    regValue (L10 ++ M22) s'.basis =
      (regValue (L10 ++ M22) s.basis + (if s.basis f then 977 else 0)) % 2 ^ 32 ∧
    s'.basis c32 = (s.basis c32 ^^
      decide (2 ^ 32 ≤ regValue (L10 ++ M22) s.basis + (if s.basis f then 977 else 0))) ∧
    s'.basis c10 = decide (2 ^ 10 ≤ regValue L10 s.basis + (if s.basis f then 977 else 0)) ∧
    s'.basis c10 = decide (regValue L10 s'.basis < (if s.basis f then 977 else 0)) := by
  intro s'
  obtain ⟨m1, m2, hrun⟩ := run_append2 (addFlagConstK f 977 L10 cs9 (some c10))
    (addGidney [] M22 cs21 (some c10) (some c32)) m s
  have hndA : (f :: (L10 ++ cs9 ++ optL (some c10))).Nodup :=
    nodup_of_count_le hnd9 (fun q => by simp [count_cons_eq, optL]; try omega)
  obtain ⟨hAp, hAfr, hAv, hAco⟩ :=
    addFlagConstK_spec f 977 L10 cs9 (some c10) (by omega) (by omega) hndA s m1 hz9
  set s1 := run (addFlagConstK f 977 L10 cs9 (some c10)) m1 s with hs1
  have hndB : ([] ++ M22 ++ cs21 ++ optL (some c10) ++ optL (some c32)).Nodup :=
    nodup_of_count_le hnd21 (fun q => by simp [count_cons_eq, optL]; try omega)
  have hz21' : AllZero cs21 s1.basis := fun w hw => by
    have hwL : w ∉ L10 := dmnm (l1 := cs21) hnd21 (fun q => by simp [count_cons_eq]; try omega) hw
    have hw10 : w ≠ c10 := fun h => not_mem_of_nodup_count (sub := cs21) hnd21
      (fun q => by simp [count_cons_eq]; try omega) (h ▸ hw)
    rw [hAfr w (by simp [optL, hwL, hw10])]; exact hz21 w hw
  obtain ⟨hBp, hBv, hBco, hBfr⟩ :=
    addGidney_spec [] M22 cs21 (some c10) (some c32) hndB (by omega) (by simp) (by omega) s1 m2 hz21'
  have hs' : s' = run (addGidney [] M22 cs21 (some c10) (some c32)) m2 s1 := hrun
  have hfL : f ∉ L10 := not_mem_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hf10 : f ≠ c10 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc10M : c10 ∉ M22 := not_mem_of_nodup_count (sub := M22) hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc10c32 : c10 ≠ c32 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc32L : c32 ∉ L10 := not_mem_of_nodup_count (sub := L10) hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hLM : ∀ w ∈ L10, w ∉ M22 := fun w hw => dmnm hnd9 (fun q => by simp [count_cons_eq]; try omega) hw
  have hsf : s1.basis f = s.basis f := hAfr f (by simp [optL, hfL, hf10])
  have hM1 : regValue M22 s1.basis = regValue M22 s.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => hAfr w (by
      simp only [List.mem_append, optL, List.mem_singleton, not_or]
      exact ⟨fun h => hLM w h hw, fun h => hc10M (h ▸ hw)⟩)
  have hc10_1 : s1.basis c10 = decide (2 ^ 10 ≤ regValue L10 s.basis + (if s.basis f then 977 else 0)) := by
    rw [hAco c10 rfl, h10, Bool.false_xor, hL, show (977 : Nat) % 2 ^ 10 = 977 by norm_num]
  have hc32_1 : s1.basis c32 = s.basis c32 := hAfr c32 (by simp [optL, hc32L, hc10c32.symm])
  have hL1 : regValue L10 s'.basis = regValue L10 s1.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      rw [hs']; exact hBfr w (by simp [optL, hLM w hw, (show w ≠ c32 from fun h => hc32L (h ▸ hw))])
  have hLlt : regValue L10 s.basis < 2 ^ 10 := by simpa [hL] using regValue_lt L10 s.basis
  have hMlt : regValue M22 s.basis < 2 ^ 22 := by simpa [hM] using regValue_lt M22 s.basis
  have hk : (if s.basis f then 977 else 0) < 2 ^ 10 := by split <;> norm_num
  have har := split_add_arith10 (regValue L10 s.basis) (regValue M22 s.basis)
    (if s.basis f then 977 else 0) (s1.basis c10) hLlt hMlt hk hc10_1
  have hc10' : s'.basis c10 = s1.basis c10 := by rw [hs', hBfr c10 (by simp [optL, hc10M, hc10c32])]
  refine ⟨by rw [hs', hBp, hAp], fun w hw => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rw [hs', hBfr w (by simp [optL, hw.1.2, hw.2.2]), hAfr w (by simp [optL, hw.1.1, hw.2.1])]
  · rw [regValue_append_eq, regValue_append_eq, hL, hL1, hs', hBv, hAv, hL, hM, hM1,
      show (977 : Nat) % 2 ^ 10 = 977 by norm_num, regValue_nil_eq, optVal_some]
    exact har.1
  · rw [hs', hBco c32 rfl, hM, regValue_nil_eq, optVal_some, hc32_1, hM1, har.2, regValue_append_eq, hL]
  · rw [hc10', hc10_1]
  · rw [hc10', hc10_1, hL1, hAv, hL, show (977 : Nat) % 2 ^ 10 = 977 by norm_num]
    have e1 : (2 : Nat) ^ 10 = 1024 := by norm_num
    rw [e1] at hLlt hk ⊢
    apply decide_eq_decide.mpr
    (clear * - hLlt hk; omega)

/-- `pLo977R` (reverse): `L32 -= f·977`, clearing the split carry `c10` (a borrow at bit 10). -/
theorem lo977_rev_spec (f c10 c32 : Wire) (L10 M22 cs9 cs21 : List Wire)
    (hL : L10.length = 10) (hM : M22.length = 22) (h9 : cs9.length = 9) (h21 : cs21.length = 21)
    (hnd9 : (f :: c10 :: c32 :: (L10 ++ M22 ++ cs9)).Nodup)
    (hnd21 : (f :: c10 :: c32 :: (L10 ++ M22 ++ cs21)).Nodup)
    (s : State) (m : List Bool) (hz9 : AllZero cs9 s.basis) (hz21 : AllZero cs21 s.basis)
    (h10 : s.basis c10 = decide (regValue L10 s.basis < (if s.basis f then 977 else 0))) :
    let s' := run (subGidney [] M22 cs21 (some c10) (some c32) ++ subFlagConstK f 977 L10 cs9 (some c10)) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ L10 ++ M22 ++ [c10, c32] → s'.basis w = s.basis w) ∧
    regValue (L10 ++ M22) s'.basis =
      (2 ^ 32 + regValue (L10 ++ M22) s.basis - (if s.basis f then 977 else 0)) % 2 ^ 32 ∧
    s'.basis c32 = (s.basis c32 ^^
      decide (regValue (L10 ++ M22) s.basis < (if s.basis f then 977 else 0))) ∧
    s'.basis c10 = false := by
  intro s'
  obtain ⟨m1, m2, hrun⟩ := run_append2 (subGidney [] M22 cs21 (some c10) (some c32))
    (subFlagConstK f 977 L10 cs9 (some c10)) m s
  have hndB : ([] ++ M22 ++ cs21 ++ optL (some c10) ++ optL (some c32)).Nodup :=
    nodup_of_count_le hnd21 (fun q => by simp [count_cons_eq, optL]; try omega)
  obtain ⟨hBp, hBv, hBco, hBfr⟩ :=
    subGidney_spec [] M22 cs21 (some c10) (some c32) hndB (by omega) (by simp) (by omega) s m1 hz21
  set s1 := run (subGidney [] M22 cs21 (some c10) (some c32)) m1 s with hs1
  have hfL : f ∉ L10 := not_mem_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hfM : f ∉ M22 := not_mem_of_nodup_count (sub := M22) hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hf10 : f ≠ c10 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hf32 : f ≠ c32 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc10M : c10 ∉ M22 := not_mem_of_nodup_count (sub := M22) hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc10L : c10 ∉ L10 := not_mem_of_nodup_count (sub := L10) hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc10c32 : c10 ≠ c32 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc32L : c32 ∉ L10 := not_mem_of_nodup_count (sub := L10) hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hLM : ∀ w ∈ L10, w ∉ M22 := fun w hw => dmnm hnd9 (fun q => by simp [count_cons_eq]; try omega) hw
  have hndA : (f :: (L10 ++ cs9 ++ optL (some c10))).Nodup :=
    nodup_of_count_le hnd9 (fun q => by simp [count_cons_eq, optL]; try omega)
  have hz9' : AllZero cs9 s1.basis := fun w hw => by
    have hwM : w ∉ M22 := dmnm (l1 := cs9) hnd9 (fun q => by simp [count_cons_eq]; try omega) hw
    have hw32 : w ≠ c32 := fun h => not_mem_of_nodup_count (sub := cs9) hnd9
      (fun q => by simp [count_cons_eq]; try omega) (h ▸ hw)
    rw [hBfr w (by simp [optL, hwM, hw32])]; exact hz9 w hw
  obtain ⟨hAp, hAfr, hAv, hAco⟩ :=
    subFlagConstK_spec f 977 L10 cs9 (some c10) (by omega) (by omega) hndA s1 m2 hz9'
  have hs' : s' = run (subFlagConstK f 977 L10 cs9 (some c10)) m2 s1 := hrun
  have hsf : s1.basis f = s.basis f := hBfr f (by simp [optL, hfM, hf32])
  have hL1 : regValue L10 s1.basis = regValue L10 s.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => hBfr w (by
      simp [optL, hLM w hw, (show w ≠ c32 from fun h => hc32L (h ▸ hw))])
  have hM2 : regValue M22 s'.basis = regValue M22 s1.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      have hwL : w ∉ L10 := fun h => hLM w h hw
      rw [hs']; exact hAfr w (by simp [optL, hwL, (show w ≠ c10 from fun h => hc10M (h ▸ hw))])
  have hc10_1 : s1.basis c10 = s.basis c10 := hBfr c10 (by simp [optL, hc10M, hc10c32])
  have hLlt : regValue L10 s.basis < 2 ^ 10 := by simpa [hL] using regValue_lt L10 s.basis
  have hMlt : regValue M22 s.basis < 2 ^ 22 := by simpa [hM] using regValue_lt M22 s.basis
  have hk : (if s.basis f then 977 else 0) < 2 ^ 10 := by split <;> norm_num
  have har := split_sub_arith10 (regValue L10 s.basis) (regValue M22 s.basis)
    (if s.basis f then 977 else 0) (s.basis c10) hLlt hMlt hk h10
  have h977 : (977 : Nat) % 2 ^ 10 = 977 := by norm_num
  refine ⟨by rw [hs', hAp, hBp], fun w hw => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rw [hs', hAfr w (by simp [optL, hw.1.1, hw.2.1]), hBfr w (by simp [optL, hw.1.2, hw.2.2])]
  · rw [regValue_append_eq, regValue_append_eq, hL, hM2, hs', hAv, hL, hsf, hL1, h977, hBv, hM,
      regValue_nil_eq, optVal_some]
    exact har.1
  · rw [hs', hAfr c32 (by simp [optL, hc32L, hc10c32.symm]), hBco c32 rfl, regValue_nil_eq, optVal_some,
      har.2, regValue_append_eq, hL]
  · rw [hs', hAco c10 rfl, hc10_1, hL, h977, hsf, hL1, h10, Bool.xor_self]

/-- `pHi33` (forward): `M33 += bHi + c32b` split at bit 49; the split carry `kc` is left live. -/
theorem hi33_fwd_spec (bHi c32b kc : Wire) (M17 M16 cs16 cs15 : List Wire)
    (h17 : M17.length = 17) (h16 : M16.length = 16) (hc16 : cs16.length = 16) (hc15 : cs15.length = 15)
    (hndA : (bHi :: c32b :: kc :: (M17 ++ M16 ++ cs16)).Nodup)
    (hndB : (bHi :: c32b :: kc :: (M17 ++ M16 ++ cs15)).Nodup)
    (s : State) (m : List Bool) (hz16 : AllZero cs16 s.basis) (hz15 : AllZero cs15 s.basis)
    (hkc : s.basis kc = false) :
    let s' := run (addGidney [bHi] M17 cs16 (some c32b) (some kc) ++ addGidney [] M16 cs15 (some kc) none) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ M17 ++ M16 ++ [kc] → s'.basis w = s.basis w) ∧
    regValue (M17 ++ M16) s'.basis =
      (regValue (M17 ++ M16) s.basis + ((s.basis bHi).toNat + (s.basis c32b).toNat)) % 2 ^ 33 ∧
    s'.basis kc = decide (regValue M17 s'.basis < (s.basis bHi).toNat + (s.basis c32b).toNat) := by
  intro s'
  obtain ⟨m1, m2, hrun⟩ := run_append2 (addGidney [bHi] M17 cs16 (some c32b) (some kc))
    (addGidney [] M16 cs15 (some kc) none) m s
  have hnd1 : ([bHi] ++ M17 ++ cs16 ++ optL (some c32b) ++ optL (some kc)).Nodup :=
    nodup_of_count_le hndA (fun q => by simp [count_cons_eq, optL]; try omega)
  obtain ⟨hAp, hAv, hAco, hAfr⟩ :=
    addGidney_spec [bHi] M17 cs16 (some c32b) (some kc) hnd1 (by omega) (by simp [h17]) (by omega) s m1 hz16
  set s1 := run (addGidney [bHi] M17 cs16 (some c32b) (some kc)) m1 s with hs1
  have hM17_16 : ∀ w ∈ M17, w ∉ M16 := fun w hw => dmnm hndA (fun q => by simp [count_cons_eq]; try omega) hw
  have hkcM17 : kc ∉ M17 := not_mem_of_nodup_count (sub := M17) hndA (fun q => by simp [count_cons_eq]; try omega)
  have hkcM16 : kc ∉ M16 := not_mem_of_nodup_count (sub := M16) hndA (fun q => by simp [count_cons_eq]; try omega)
  have hz15' : AllZero cs15 s1.basis := fun w hw => by
    have hw17 : w ∉ M17 := dmnm (l1 := cs15) hndB (fun q => by simp [count_cons_eq]; try omega) hw
    have hwkc : w ≠ kc := fun h => not_mem_of_nodup_count (sub := cs15) hndB
      (fun q => by simp [count_cons_eq]; try omega) (h ▸ hw)
    rw [hAfr w (by simp [optL, hw17, hwkc])]; exact hz15 w hw
  have hnd2 : ([] ++ M16 ++ cs15 ++ optL (some kc) ++ optL none).Nodup :=
    nodup_of_count_le hndB (fun q => by simp [count_cons_eq, optL]; try omega)
  obtain ⟨hBp, hBv, -, hBfr⟩ :=
    addGidney_spec [] M16 cs15 (some kc) none hnd2 (by omega) (by simp) (by omega) s1 m2 hz15'
  have hs' : s' = run (addGidney [] M16 cs15 (some kc) none) m2 s1 := hrun
  have hM16_1 : regValue M16 s1.basis = regValue M16 s.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => hAfr w (by
      have h1 : w ∉ M17 := fun h => hM17_16 w h hw
      simp [optL, h1, (show w ≠ kc from fun h => hkcM16 (h ▸ hw))])
  have hM17' : regValue M17 s'.basis = regValue M17 s1.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by rw [hs']; exact hBfr w (by simp [optL, hM17_16 w hw])
  have hkc1 : s1.basis kc = decide (2 ^ 17 ≤ regValue M17 s.basis +
      ((s.basis bHi).toNat + (s.basis c32b).toNat)) := by
    rw [hAco kc rfl, hkc, Bool.false_xor, h17, regValue_singleton_eq, optVal_some, Nat.add_assoc]
  have hLlt : regValue M17 s.basis < 2 ^ 17 := by simpa [h17] using regValue_lt M17 s.basis
  have hMlt : regValue M16 s.basis < 2 ^ 16 := by simpa [h16] using regValue_lt M16 s.basis
  have hx : (s.basis bHi).toNat + (s.basis c32b).toNat ≤ 2 := by
    have := Bool.toNat_le (s.basis bHi); have := Bool.toNat_le (s.basis c32b); omega
  have har := split_add_arith17 (regValue M17 s.basis) (regValue M16 s.basis) _ (s1.basis kc) hLlt hMlt hx hkc1
  have hM17v : regValue M17 s1.basis =
      (regValue M17 s.basis + ((s.basis bHi).toNat + (s.basis c32b).toNat)) % 2 ^ 17 := by
    rw [hAv, h17, regValue_singleton_eq, optVal_some, Nat.add_assoc]
  refine ⟨by rw [hs', hBp, hAp], fun w hw => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rw [hs', hBfr w (by simp [optL, hw.1.2]), hAfr w (by simp [optL, hw.1.1, hw.2])]
  · rw [regValue_append_eq, regValue_append_eq, h17, hM17', hM17v, hs', hBv, h16, regValue_nil_eq,
      optVal_some, hM16_1]
    exact har.1
  · rw [hs', hBfr kc (by simp [optL, hkcM16]), ← hs', hM17', hM17v]
    exact har.2

/-- `pHi33R` (reverse): `M33 -= bHi + c32b`, clearing the split carry `kc` (a borrow at bit 49). -/
theorem hi33_rev_spec (bHi c32b kc : Wire) (M17 M16 cs16 cs15 : List Wire)
    (h17 : M17.length = 17) (h16 : M16.length = 16) (hc16 : cs16.length = 16) (hc15 : cs15.length = 15)
    (hndA : (bHi :: c32b :: kc :: (M17 ++ M16 ++ cs16)).Nodup)
    (hndB : (bHi :: c32b :: kc :: (M17 ++ M16 ++ cs15)).Nodup)
    (s : State) (m : List Bool) (hz16 : AllZero cs16 s.basis) (hz15 : AllZero cs15 s.basis)
    (hkc : s.basis kc = decide (regValue M17 s.basis < (s.basis bHi).toNat + (s.basis c32b).toNat)) :
    let s' := run (subGidney [] M16 cs15 (some kc) none ++ subGidney [bHi] M17 cs16 (some c32b) (some kc)) m s
    s'.phase = s.phase ∧
    (∀ w, w ∉ M17 ++ M16 ++ [kc] → s'.basis w = s.basis w) ∧
    regValue (M17 ++ M16) s'.basis =
      (regValue (M17 ++ M16) s.basis + 2 ^ 33 - ((s.basis bHi).toNat + (s.basis c32b).toNat)) % 2 ^ 33 ∧
    s'.basis kc = false := by
  intro s'
  obtain ⟨m1, m2, hrun⟩ := run_append2 (subGidney [] M16 cs15 (some kc) none)
    (subGidney [bHi] M17 cs16 (some c32b) (some kc)) m s
  have hnd2 : ([] ++ M16 ++ cs15 ++ optL (some kc) ++ optL none).Nodup :=
    nodup_of_count_le hndB (fun q => by simp [count_cons_eq, optL]; try omega)
  obtain ⟨hBp, hBv, -, hBfr⟩ :=
    subGidney_spec [] M16 cs15 (some kc) none hnd2 (by omega) (by simp) (by omega) s m1 hz15
  set s1 := run (subGidney [] M16 cs15 (some kc) none) m1 s with hs1
  have hM17_16 : ∀ w ∈ M17, w ∉ M16 := fun w hw => dmnm hndA (fun q => by simp [count_cons_eq]; try omega) hw
  have hkcM17 : kc ∉ M17 := not_mem_of_nodup_count (sub := M17) hndA (fun q => by simp [count_cons_eq]; try omega)
  have hkcM16 : kc ∉ M16 := not_mem_of_nodup_count (sub := M16) hndA (fun q => by simp [count_cons_eq]; try omega)
  have hbM16 : bHi ∉ M16 := not_mem_of_nodup_count (sub := M16) hndA (fun q => by simp [count_cons_eq]; try omega)
  have hcM16 : c32b ∉ M16 := not_mem_of_nodup_count (sub := M16) hndA (fun q => by simp [count_cons_eq]; try omega)
  have hz16' : AllZero cs16 s1.basis := fun w hw => by
    have hw16 : w ∉ M16 := dmnm (l1 := cs16) hndA (fun q => by simp [count_cons_eq]; try omega) hw
    rw [hBfr w (by simp [optL, hw16])]; exact hz16 w hw
  have hnd1 : ([bHi] ++ M17 ++ cs16 ++ optL (some c32b) ++ optL (some kc)).Nodup :=
    nodup_of_count_le hndA (fun q => by simp [count_cons_eq, optL]; try omega)
  obtain ⟨hAp, hAv, hAco, hAfr⟩ :=
    subGidney_spec [bHi] M17 cs16 (some c32b) (some kc) hnd1 (by omega) (by simp [h17]) (by omega) s1 m2 hz16'
  have hs' : s' = run (subGidney [bHi] M17 cs16 (some c32b) (some kc)) m2 s1 := hrun
  have hM17_1 : regValue M17 s1.basis = regValue M17 s.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => hBfr w (by simp [optL, hM17_16 w hw])
  have hM16' : regValue M16 s'.basis = regValue M16 s1.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      have h1 : w ∉ M17 := fun h => hM17_16 w h hw
      rw [hs']; exact hAfr w (by simp [optL, h1, (show w ≠ kc from fun h => hkcM16 (h ▸ hw))])
  have hb1 : s1.basis bHi = s.basis bHi := hBfr bHi (by simp [optL, hbM16])
  have hc1 : s1.basis c32b = s.basis c32b := hBfr c32b (by simp [optL, hcM16])
  have hkc1 : s1.basis kc = s.basis kc := hBfr kc (by simp [optL, hkcM16])
  have hLlt : regValue M17 s.basis < 2 ^ 17 := by simpa [h17] using regValue_lt M17 s.basis
  have hMlt : regValue M16 s.basis < 2 ^ 16 := by simpa [h16] using regValue_lt M16 s.basis
  have hx : (s.basis bHi).toNat + (s.basis c32b).toNat ≤ 2 := by
    have := Bool.toNat_le (s.basis bHi); have := Bool.toNat_le (s.basis c32b); omega
  have har := split_sub_arith17 (regValue M17 s.basis) (regValue M16 s.basis) _ (s.basis kc) hLlt hMlt hx hkc
  refine ⟨by rw [hs', hAp, hBp], fun w hw => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    rw [hs', hAfr w (by simp [optL, hw.1.1, hw.2]), hBfr w (by simp [optL, hw.1.2])]
  · rw [regValue_append_eq, regValue_append_eq, h17, hM16', hs', hAv, h17, regValue_singleton_eq,
      optVal_some, hb1, hc1, hM17_1, hBv, h16, regValue_nil_eq, optVal_some]
    rw [show regValue M17 s.basis + 2 ^ 17 * regValue M16 s.basis + 2 ^ 33 -
        ((s.basis bHi).toNat + (s.basis c32b).toNat) =
        regValue M17 s.basis + 2 ^ 17 * regValue M16 s.basis + 2 ^ 33 -
        ((s.basis bHi).toNat + (s.basis c32b).toNat) from rfl]
    exact har
  · rw [hs', hAco kc rfl, hkc1, regValue_singleton_eq, optVal_some, hb1, hc1, hM17_1, hkc, Bool.xor_self]

/-- Continuation postcondition for `fusedBhiNormRev` after `fusedBhiNormFwd`. -/
def FusedNormRevReady (Wlo : List Wire) (bHi : Wire) (normSt : FusedNormState)
    (pIn pOut : Pool) (w0Val : Nat) (s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    s2.basis bHi = s1.basis bHi →
    (∀ q, q ∈ Wlo → s2.basis q = s1.basis q) →
    (∀ q, q ∈ pIn → q ∉ pOut → s2.basis q = s1.basis q) →
    let res := fusedBhiNormRev Wlo bHi normSt pRev
    let s3 := run res.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm res.2 pIn ∧
    AllZero res.2 s3.basis ∧
    regValue Wlo s3.basis = w0Val ∧
    ∀ q, q ∉ Wlo ++ pIn → s3.basis q = s2.basis q

set_option maxHeartbeats 8000000 in
theorem fusedBhiNorm_spec (Wlo : List Wire) (bHi : Wire) (pool : Pool)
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
    FusedNormRevReady Wlo bHi res.2.1 pool res.2.2 (regValue Wlo s.basis) s' := by
  obtain ⟨hsplit, hLlen, hMlen, hHlen, h033, -⟩ := wlo_split Wlo hW
  dsimp only [fusedBhiNormFwd]
  set w32 := (Wlo.drop 32).headD 0 with hw32_def
  set L10 := slice Wlo 0 10 with hL10_def
  set M22 := slice Wlo 10 32 with hM22_def
  set H223 := slice Wlo 33 256 with hH223_def
  set L32 := slice Wlo 0 32 with hL32_def
  set M33 := slice Wlo 32 65 with hM33_def
  set T191 := slice Wlo 65 256 with hT191_def
  have hL32_len : L32.length = 32 := slice_length_of_le Wlo 0 32 (by omega)
  have hM33_len : M33.length = 33 := slice_length_of_le Wlo 32 65 (by omega)
  have hT191_len : T191.length = 191 := slice_length_of_le Wlo 65 256 (by omega)
  have h3233 : slice Wlo 32 33 = [w32] := by
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos (show 0 < (Wlo.drop 32).length by simp; omega)
    show (Wlo.drop 32).take (33 - 32) = [w32]
    rw [hw32_def, hx]; rfl
  have hL32_eq : L32 = L10 ++ M22 := slice_split Wlo 0 10 32 (by omega) (by omega)
  have hM33_eq : M33 = w32 :: slice Wlo 33 65 := by
    rw [hM33_def, slice_split Wlo 32 33 65 (by omega) (by omega), h3233, List.singleton_append]
  have hH223_eq : H223 = slice Wlo 33 65 ++ T191 := slice_split Wlo 33 65 256 (by omega) (by omega)
  have hW_split3 : Wlo = L32 ++ M33 ++ T191 := by
    have h0 : Wlo = slice Wlo 0 256 := by rw [← hW, slice_zero_length]
    conv_lhs => rw [h0, slice_split Wlo 0 32 256 (by omega) (by omega),
      slice_split Wlo 32 65 256 (by omega) (by omega), ← List.append_assoc]
  have hW_val3 : ∀ b : BasisState,
      regValue Wlo b = regValue L32 b + 2 ^ 32 * regValue M33 b + 2 ^ 65 * regValue T191 b := fun b => by
    conv_lhs => rw [hW_split3]
    rw [regValue_append_eq, regValue_append_eq, List.length_append, hL32_len, hM33_len]
  have hW_val4 : ∀ b : BasisState,
      regValue Wlo b = regValue L10 b + 2 ^ 10 * regValue M22 b + 2 ^ 32 * (b w32).toNat + 2 ^ 33 * regValue H223 b := fun b => by
    conv_lhs => rw [hsplit]
    rw [regValue_append_eq, regValue_append_eq, regValue_cons_eq, List.length_append, hLlen, hMlen,
      Nat.mul_add, ← Nat.mul_assoc, show 2 ^ 32 * 2 = 2 ^ 33 by norm_num, ← Nat.add_assoc]
  obtain ⟨hp1_len, _, hperm1⟩ := alloc2_perm pool (by omega)
  set f := (alloc2 pool).1 with hf_def
  set loGe := (alloc2 pool).2.1 with hloGe_def
  set p1 := (alloc2 pool).2.2 with hp1_def
  set TL := toggleLoGeBody Wlo loGe p1 with hTL_def
  set A := andChainKbank (loGe :: H223) f TL.2 with hA_def
  obtain ⟨hTL_perm, _, _, _, _⟩ := toggleLoGeBody_spec Wlo loGe p1 hW (by omega)
    (nodup_of_count_le (((hperm1.append_left Wlo).cons bHi).nodup_iff.mpr hnd) (fun q => by simp [count_cons_eq]; try omega))
    s [] (fun w hw => hpool w (hperm1.subset (by simp [hw])))
  have hTL_len : TL.2.length = p1.length := hTL_perm.length_eq
  have hnd_A : (f :: ((loGe :: H223) ++ TL.2)).Nodup := by
    have h0 : (f :: ((loGe :: H223) ++ p1)).Nodup := by
      have hΩ0 : (bHi :: ((L10 ++ M22 ++ (w32 :: H223)) ++ (f :: loGe :: p1))).Nodup := by
        rw [← hsplit]; exact ((hperm1.append_left Wlo).cons bHi).nodup_iff.mpr hnd
      exact nodup_of_count_le hΩ0 (fun q => by simp [count_cons_eq]; try omega)
    exact ((hTL_perm.append_left _).cons f).nodup_iff.mpr h0
  have hA_len_ge : 26 ≤ A.2.2.length := by
    have houts_le : (acOuts A.2.1).length ≤ 8 := acOuts_hi_le8 (loGe :: H223) f TL.2 (by simp [hHlen]) (by omega)
    have hAv0 : AndChainValid (loGe :: H223) TL.2 A.2.2 A.2.1 (run A.1 [] s).basis :=
      (andChainKbank_spec (loGe :: H223) f TL.2 (by rw [show (loGe :: H223).length = 224 by simp [hHlen]]; exact hiFits _ (by omega))
        hnd_A s [] (fun w hw => hpool w (hperm1.subset (by simp [hTL_perm.subset hw])))).2.2.2
    have hlp := hAv0.outs_sub.length_eq
    simp only [List.length_append] at hlp
    omega
  obtain ⟨hp4_len, hperm4⟩ := alloc1_perm A.2.2 (by omega)
  set c32 := (alloc1 A.2.2).1 with hc32_def
  set p4 := (alloc1 A.2.2).2 with hp4_def
  have hp4_ge : 25 ≤ p4.length := by omega
  obtain ⟨hp4a_len, hperm4a⟩ := alloc1_perm p4 (by omega)
  set c10 := (alloc1 p4).1 with hc10_def
  set p4a := (alloc1 p4).2 with hp4a_def
  obtain ⟨hcs9_len, hp4b_len, hperm4b⟩ := alloc_perm 9 p4a (by omega)
  set cs9 := (alloc 9 p4a).1 with hcs9_def
  set p4b := (alloc 9 p4a).2 with hp4b_def
  set p4c := release cs9 p4b with hp4c_def
  have hperm4c : List.Perm p4c p4a := (release_perm cs9 p4b).2.trans hperm4b
  obtain ⟨hcs21_len, hp4d_len, hperm4d⟩ := alloc_perm 21 p4c (by rw [hperm4c.length_eq]; omega)
  set cs21 := (alloc 21 p4c).1 with hcs21_def
  set p4d := (alloc 21 p4c).2 with hp4d_def
  set p5 := release cs21 p4d with hp5_def
  have hperm5 : List.Perm p5 p4a := ((release_perm cs21 p4d).2.trans hperm4d).trans hperm4c
  have hp5_len : p5.length = p4a.length := hperm5.length_eq
  obtain ⟨hp5a_len, hperm5a⟩ := alloc1_perm p5 (by omega)
  set c32b := (alloc1 p5).1 with hc32b_def
  set p5a := (alloc1 p5).2 with hp5a_def
  obtain ⟨hp5b_len, hperm5b⟩ := alloc1_perm p5a (by omega)
  set kc := (alloc1 p5a).1 with hkc_def
  set p5b := (alloc1 p5a).2 with hp5b_def
  obtain ⟨hcs16_len, hp5c_len, hperm5c⟩ := alloc_perm 16 p5b (by omega)
  set cs16 := (alloc 16 p5b).1 with hcs16_def
  set p5c := (alloc 16 p5b).2 with hp5c_def
  set p5d := release cs16 p5c with hp5d_def
  have hperm5d : List.Perm p5d p5b := (release_perm cs16 p5c).2.trans hperm5c
  obtain ⟨hcs15_len, hp5e_len, hperm5e⟩ := alloc_perm 15 p5d (by rw [hperm5d.length_eq]; omega)
  set cs15 := (alloc 15 p5d).1 with hcs15_def
  set p5e := (alloc 15 p5d).2 with hp5e_def
  set p5f := release cs15 p5e with hp5f_def
  have hperm5f : List.Perm p5f p5b := ((release_perm cs15 p5e).2.trans hperm5e).trans hperm5d
  set p6 := release1 c32b p5f with hp6_def
  have hperm6 : List.Perm p6 (c32b :: p5b) := hperm5f.cons c32b
  have hp4_dec : List.Perm (c10 :: c32b :: kc :: p5b) p4 :=
    ((((hperm5b.cons c32b).trans hperm5a).trans hperm5).cons c10).trans hperm4a
  have hp4_eq6 : List.Perm (c10 :: kc :: p6) p4 :=
    (((hperm6.cons kc).trans (List.Perm.swap c32b kc p5b)).cons c10).trans hp4_dec
  have hsub6 : ∀ w ∈ p6, w ∈ p4 := fun w hw => hp4_eq6.subset (by simp [hw])
  set M17 := slice Wlo 32 49 with hM17_def
  set M16 := slice Wlo 49 65 with hM16_def
  have hM17_len : M17.length = 17 := slice_length_of_le Wlo 32 49 (by omega)
  have hM16_len : M16.length = 16 := slice_length_of_le Wlo 49 65 (by omega)
  have hM33_eq2 : M33 = M17 ++ M16 := slice_split Wlo 32 49 65 (by omega) (by omega)
  clear_value p6 p5f p5e cs15 p5d p5c cs16 p5b kc p5a c32b p5 p4d cs21 p4c p4b cs9 p4a c10 M16 M17
  -- Run decomposition (6 top-level blocks)
  obtain ⟨m1, m2, m3, m4, m5, m6, hrun⟩ := drun6
    [.CX w32 loGe] TL.1 A.1
    (fanOut f H223 ++ [.CX f w32])
    ([.CX bHi f] ++ (addFlagConstK f 977 L10 cs9 (some c10) ++ addGidney [] M22 cs21 (some c10) (some c32)) ++
      [.CX bHi f])
    ([.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] ++
      (addGidney [bHi] M17 cs16 (some c32b) (some kc) ++ addGidney [] M16 cs15 (some kc) none) ++
      [.measureX c32b [] [.CZ bHi c32]]) m s
  rw [hrun]
  -- Wire disjointness context
  have hΩ : (bHi :: (L10 ++ M22 ++ (w32 :: H223) ++ (f :: loGe :: p1))).Nodup := by
    rw [← hsplit]; exact ((hperm1.append_left Wlo).cons bHi).nodup_iff.mpr hnd
  have hΩ3 : (bHi :: (L32 ++ M33 ++ T191 ++ (f :: loGe :: p1))).Nodup := by
    rw [← hW_split3]; exact ((hperm1.append_left Wlo).cons bHi).nodup_iff.mpr hnd
  have hbf : bHi ≠ f := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hbg : bHi ≠ loGe := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hbw : bHi ≠ w32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hfg : f ≠ loGe := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hfw : f ≠ w32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hgw : loGe ≠ w32 := ne_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hbW : bHi ∉ Wlo := not_mem_of_nodup_count hnd (fun q => by simp [count_cons_eq]; try omega)
  have hfW : f ∉ Wlo := by rw [hsplit]; exact not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hgW : loGe ∉ Wlo := by rw [hsplit]; exact not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hbp1 : bHi ∉ p1 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hfp1 : f ∉ p1 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hgp1 : loGe ∉ p1 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hWp1 : ∀ w ∈ Wlo, w ∉ p1 := fun w hw => by
    rw [hsplit] at hw; exact dmnm hΩ (fun q => by simp [count_cons_eq]; try omega) hw
  have hwH : w32 ∉ H223 := not_mem_of_nodup_count hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hL32_H : ∀ w ∈ L32, w ∉ H223 := fun w hw => by
    rw [hL32_eq] at hw; rcases List.mem_append.mp hw with h | h
    · exact dmnm hΩ (fun q => by simp [count_cons_eq]; try omega) h
    · exact dmnm hΩ (fun q => by simp [count_cons_eq]; try omega) h
  have hwL32 : w32 ∉ L32 := by
    rw [hL32_eq]; intro hm; rcases List.mem_append.mp hm with h | h
    · exact dmnm (l1 := [w32]) hΩ (fun q => by simp [count_cons_eq]; try omega) (by simp) h
    · exact dmnm (l1 := [w32]) hΩ (fun q => by simp [count_cons_eq]; try omega) (by simp) h
  have hL32_M33 : ∀ w ∈ L32, w ∉ M33 := fun w hw => dmnm hΩ3 (fun q => by simp [count_cons_eq]; try omega) hw
  have hT191_M33 : ∀ w ∈ T191, w ∉ M33 := fun w hw => dmnm hΩ3 (fun q => by simp [count_cons_eq]; try omega) hw
  have hmemW : ∀ w, w ∈ L32 ∨ w ∈ M33 ∨ w ∈ T191 → w ∈ Wlo := fun w hw => by
    rw [hW_split3]; simp only [List.mem_append]; tauto
  have hmemH : ∀ w, w ∈ H223 → w ∈ Wlo := fun w hw => by rw [hsplit]; simp [hw]
  have hwW : w32 ∈ Wlo := by rw [hsplit]; simp
  -- Step 1: [.CX w32 loGe]
  obtain ⟨h1p, h1fr, h1g⟩ := runCX1 w32 loGe s m1
  set s1 := run [.CX w32 loGe] m1 s
  have hg0 : s.basis loGe = false := hpool loGe (hperm1.subset (by simp))
  have hf0 : s.basis f = false := hpool f (hperm1.subset (by simp))
  have h1g' : s1.basis loGe = s.basis w32 := by rw [h1g, hg0, Bool.false_xor]
  -- Step 2: toggleLoGeBody
  have hnd_TL : (loGe :: (Wlo ++ p1)).Nodup := by
    rw [hsplit]; exact nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hz1 : AllZero p1 s1.basis := fun w hw => by
    rw [h1fr w (fun h => hgp1 (h ▸ hw))]; exact hpool w (hperm1.subset (by simp [hw]))
  obtain ⟨h2perm, h2p, h2fr, h2g, h2z⟩ := toggleLoGeBody_spec Wlo loGe p1 hW (by omega) hnd_TL s1 m2 hz1
  set s2 := run TL.1 m2 s1
  -- Step 3: andChainKbank (loGe :: H223) f TL.2
  have hfitsA : andChainFits ((loGe :: H223).length + 1) (loGe :: H223).length TL.2.length := by
    rw [show (loGe :: H223).length = 224 by simp [hHlen]]; exact hiFits _ (by omega)
  obtain ⟨h3p, h3fr, h3f, h3val⟩ := andChainKbank_spec (loGe :: H223) f TL.2 hfitsA hnd_A s2 m3 h2z
  set s3 := run A.1 m3 s2
  have h3val' : AndChainValid (loGe :: H223) TL.2 A.2.2 A.2.1 s3.basis := h3val
  have hA_perm_p1 : List.Perm (acOuts A.2.1 ++ A.2.2) p1 := h3val'.outs_sub.trans h2perm
  have hA2_p1 : ∀ w ∈ A.2.2, w ∈ p1 := fun w hw => hA_perm_p1.subset (List.mem_append_right _ hw)
  have hc32_p1 : c32 ∈ p1 := hA2_p1 c32 (hperm4.subset (by simp))
  have hp4_p1 : ∀ w ∈ p4, w ∈ p1 := fun w hw => hA2_p1 w (hperm4.subset (by simp [hw]))
  have hA_perm_p4 : List.Perm (acOuts A.2.1 ++ (c32 :: p4)) p1 :=
    (hperm4.append_left _).trans hA_perm_p1
  have hA_outs_disj_p4 : ∀ w ∈ acOuts A.2.1, w ≠ c32 ∧ w ∉ p4 := fun w hw => by
    have hnd_ap : (acOuts A.2.1 ++ (c32 :: p4)).Nodup :=
      hA_perm_p4.nodup_iff.mpr (nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega))
    exact ⟨fun h => dmnm (l2 := [c32]) hnd_ap (fun q => by simp [count_cons_eq]; try omega) hw (by simp [h]),
      dmnm hnd_ap (fun q => by simp [count_cons_eq]; try omega) hw⟩
  have hA_z : AllZero A.2.2 s3.basis := by
    cases hst : A.2.1 with
    | flat bs => rw [hst] at h3val'; exact h3val'.2.2.1
    | clean bs => rw [hst] at h3val'; exact h3val'.2.2
    | oneLvl blks nc => rw [hst] at h3val'; exact h3val'.2.1
  -- Exact value of `f` after Step 3
  set F := decide (p ≤ regValue Wlo s.basis) with hF_def
  have hs3_Wlo : ∀ w ∈ Wlo, s3.basis w = s.basis w := fun w hw => by
    have hwf : w ≠ f := fun h => hfW (h ▸ hw)
    have hwg : w ≠ loGe := fun h => hgW (h ▸ hw)
    have hwtl : w ∉ TL.2 := fun h => hWp1 w hw (h2perm.subset h)
    rw [h3fr w (by simp [hwf, hwtl]), h2fr w hwg, h1fr w hwg]
  have hs3_f : s3.basis f = F := by
    have hlo_s2 : s2.basis loGe = (s.basis w32 ^^ (!s.basis w32 &&
        (decide (2 ^ 10 ≤ regValue L10 s.basis + 977) && allBits M22 s.basis))) := by
      rw [h2g, h1g', h1fr w32 hgw.symm,
        (regValue_eq_iff L10 s1.basis s.basis).mpr (fun w hw => h1fr w (fun h => hgW (h ▸ by rw [hsplit]; simp [hw]))),
        allBits_congr M22 s1.basis s.basis (fun w hw => h1fr w (fun h => hgW (h ▸ by rw [hsplit]; simp [hw])))]
    have hH_s2 : allBits H223 s2.basis = decide (regValue H223 s.basis = 2 ^ 223 - 1) := by
      rw [allBits_congr H223 s2.basis s.basis (fun w hw => by
        rw [h2fr w (fun h => hgW (h ▸ hmemH w hw)), h1fr w (fun h => hgW (h ▸ hmemH w hw))]),
        allBits_eq_decide_regValue_max, hHlen]
    have hM_s : allBits M22 s.basis = decide (regValue M22 s.basis = 2 ^ 22 - 1) := by
      rw [allBits_eq_decide_regValue_max, hMlen]
    rw [h3f, h2fr f hfg, h1fr f hfg, hf0, Bool.false_xor, allBits_cons, hlo_s2, hH_s2, hM_s, hF_def, hW_val4 s.basis]
    exact nrm_f_val _ _ _ (s.basis w32)
      (by simpa [hLlen] using regValue_lt L10 s.basis)
      (by simpa [hMlen] using regValue_lt M22 s.basis)
      (by simpa [hHlen] using regValue_lt H223 s.basis)
  have hs3_bHi : s3.basis bHi = s.basis bHi := by
    rw [h3fr bHi (by simp [hbf, (show bHi ∉ TL.2 from fun h => hbp1 (h2perm.subset h))]), h2fr bHi hbg, h1fr bHi hbg]
  -- Step 4: fanOut f H223 ++ [.CX f w32]
  have hnd_fo : (f :: H223).Nodup := nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
  obtain ⟨m4a, m4b, hrun4⟩ := run_append2 (fanOut f H223) [.CX f w32] m4 s3
  have hs4_eq : run (fanOut f H223 ++ [.CX f w32]) m4 s3 =
      ⟨s3.phase, fun q => if q = w32 ∨ q ∈ H223 then s3.basis q ^^ F else s3.basis q⟩ := by
    rw [hrun4, fanOut_run f H223 hnd_fo s3 m4a]
    simp only [run_CX_cons, run_nil]
    congr 1; funext q
    by_cases hqw : q = w32
    · subst hqw; simp [writeBit_self, hwH, show f ∉ H223 from fun h => hfW (hmemH f h), hs3_f]
    · by_cases hqH : q ∈ H223
      · simp [writeBit_of_ne _ _ hqw, hqH, show f ∉ H223 from fun h => hfW (hmemH f h), hs3_f]
      · simp [writeBit_of_ne _ _ hqw, hqH, hqw]
  set s4 := run (fanOut f H223 ++ [.CX f w32]) m4 s3
  have h4p : s4.phase = s3.phase := by rw [hs4_eq]
  have h4fr : ∀ q, q ≠ w32 → q ∉ H223 → s4.basis q = s3.basis q := fun q h1 h2 => by
    rw [hs4_eq]; simp [h1, h2]
  -- Step 5: [.CX bHi f] ++ (pLo10 ++ pLo22) ++ [.CX bHi f]
  have hnd_ap4 : (acOuts A.2.1 ++ (c32 :: p4)).Nodup :=
    hA_perm_p4.nodup_iff.mpr (nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega))
  have hnd_c32p4 : (c32 :: p4).Nodup := List.Nodup.of_append_right hnd_ap4
  have hhp4nd : p4.Nodup := (List.nodup_cons.mp hnd_c32p4).2
  have hc32_notp4 : c32 ∉ p4 := (List.nodup_cons.mp hnd_c32p4).1
  have hnd_c10kc6 : (c10 :: kc :: p6).Nodup := hp4_eq6.nodup_iff.mpr hhp4nd
  have hc10_notp6 : c10 ∉ kc :: p6 := (List.nodup_cons.mp hnd_c10kc6).1
  have hkc_notp6 : kc ∉ p6 := (List.nodup_cons.mp (List.nodup_cons.mp hnd_c10kc6).2).1
  set P5 := addFlagConstK f 977 L10 cs9 (some c10) ++ addGidney [] M22 cs21 (some c10) (some c32) with hP5_def
  obtain ⟨m5a, m5b, m5c, hrun5⟩ := run_append3 [.CX bHi f] P5 [.CX bHi f] m5 s4
  have hΩ9 : (bHi :: (L10 ++ M22 ++ (w32 :: H223) ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: (cs9 ++ p4b)))))).Nodup := by
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: (cs9 ++ p4b))) p1 :=
      ((((hperm4b.cons c10).trans hperm4a).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left _).cons bHi).nodup_iff.mpr hΩ
  have hΩ21 : (bHi :: (L10 ++ M22 ++ (w32 :: H223) ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: (cs21 ++ p4d)))))).Nodup := by
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: (cs21 ++ p4d))) p1 :=
      (((((hperm4d.trans hperm4c).cons c10).trans hperm4a).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left _).cons bHi).nodup_iff.mpr hΩ
  have hnd9 : (f :: c10 :: c32 :: (L10 ++ M22 ++ cs9)).Nodup :=
    nodup_of_count_le hΩ9 (fun q => by simp [count_cons_eq]; try omega)
  have hnd21 : (f :: c10 :: c32 :: (L10 ++ M22 ++ cs21)).Nodup :=
    nodup_of_count_le hΩ21 (fun q => by simp [count_cons_eq]; try omega)
  have hc10_p4 : c10 ∈ p4 := hperm4a.subset (by simp)
  have hcs9_p4 : ∀ w ∈ cs9, w ∈ p4 := fun w hw =>
    hperm4a.subset (List.mem_cons_of_mem _ (hperm4b.subset (List.mem_append_left _ hw)))
  have hcs21_p4 : ∀ w ∈ cs21, w ∈ p4 := fun w hw =>
    hperm4a.subset (List.mem_cons_of_mem _ (hperm4c.subset (hperm4d.subset (List.mem_append_left _ hw))))
  have h5a_eq := runCX1 bHi f s4 m5a
  set s5a := run [.CX bHi f] m5a s4
  have hz_p4_5a : ∀ w ∈ p4, s5a.basis w = false := fun w hwp4 => by
    have hwp1 : w ∈ p1 := hp4_p1 w hwp4
    rw [h5a_eq.2.1 w (fun h => hfp1 (h ▸ hwp1)),
      h4fr w (fun h => hWp1 w32 hwW (h ▸ hwp1)) (fun h => hWp1 w (hmemH w h) hwp1)]
    exact hA_z w (hperm4.subset (by simp [hwp4]))
  obtain ⟨h5bp, h5bfr, h5bv, h5bco32, h5bc10, h5bc10'⟩ :=
    lo977_fwd_spec f c10 c32 L10 M22 cs9 cs21 hLlen hMlen hcs9_len hcs21_len hnd9 hnd21 s5a m5b
      (fun w hw => hz_p4_5a w (hcs9_p4 w hw)) (fun w hw => hz_p4_5a w (hcs21_p4 w hw)) (hz_p4_5a c10 hc10_p4)
  set s5b := run P5 m5b s5a
  have h5c_eq := runCX1 bHi f s5b m5c
  set s5 := run ([.CX bHi f] ++ P5 ++ [.CX bHi f]) m5 s4
  have hs5_def : s5 = run [.CX bHi f] m5c s5b := hrun5
  have h5p : s5.phase = s4.phase := by rw [hs5_def, h5c_eq.1, h5bp, h5a_eq.1]
  have hfc10 : f ≠ c10 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hbc10 : bHi ≠ c10 := fun h => hbp1 (h ▸ hp4_p1 c10 hc10_p4)
  have hc10_c32 : c10 ≠ c32 := ne_of_nodup_count hnd9 (fun q => by simp [count_cons_eq]; try omega)
  have hc10_w32 : c10 ≠ w32 := fun h => hWp1 w32 hwW (h ▸ hp4_p1 c10 hc10_p4)
  have hc10_notW : c10 ∉ Wlo := fun h => hWp1 c10 h (hp4_p1 c10 hc10_p4)
  have hL32_frame : ∀ w, w ∉ L32 → w ≠ c32 → w ≠ c10 → w ∉ L10 ++ M22 ++ [c10, c32] :=
    fun w h1 h2 h3 => by rw [← hL32_eq]; simp [h1, h2, h3]
  have h5fr : ∀ w, w ∉ L32 → w ≠ c32 → w ≠ c10 → s5.basis w = s4.basis w := fun w h1 h2 h3 => by
    rw [hs5_def]
    by_cases hwf : w = f
    · rw [hwf, h5c_eq.2.2,
        h5bfr f (hL32_frame f (fun h => hfW (hmemW f (Or.inl h))) (fun h => hfp1 (h ▸ hc32_p1)) hfc10),
        h5bfr bHi (hL32_frame bHi (fun h => hbW (hmemW bHi (Or.inl h))) (fun h => hbp1 (h ▸ hc32_p1)) hbc10),
        h5a_eq.2.2, h5a_eq.2.1 bHi hbf, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [h5c_eq.2.1 w hwf, h5bfr w (hL32_frame w h1 h2 h3), h5a_eq.2.1 w hwf]
  have h977 : 977 % 2 ^ 32 = 977 := by norm_num
  set red := F ^^ s.basis bHi with hred_def
  have hs5a_f : s5a.basis f = red := by
    rw [h5a_eq.2.2, h4fr f hfw (fun h => hfW (hmemH f h)), h4fr bHi hbw (fun h => hbW (hmemH bHi h)), hs3_f, hs3_bHi]
  have hs5a_L32 : regValue L32 s5a.basis = regValue L32 s.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      rw [h5a_eq.2.1 w (fun h => hfW (hmemW w (Or.inl hw) |> fun hm => h ▸ hm)),
        h4fr w (fun h => hwL32 (h ▸ hw)) (hL32_H w hw), hs3_Wlo w (hmemW w (Or.inl hw))]
  have hs5b_L32 : regValue L32 s5.basis = regValue L32 s5b.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      rw [hs5_def, h5c_eq.2.1 w (fun h => hfW (h ▸ hmemW w (Or.inl hw)))]
  have hs5_L32 : regValue L32 s5.basis = (regValue L32 s.basis + (if red then 977 else 0)) % 2 ^ 32 := by
    rw [hs5b_L32, hL32_eq, h5bv, hs5a_f, ← hL32_eq, hs5a_L32]
  have hc32_5 : s5.basis c32 = decide (2 ^ 32 ≤ regValue L32 s.basis + (if red then 977 else 0)) := by
    rw [hs5_def, h5c_eq.2.1 c32 ((show c32 ≠ f from fun h => hfp1 (h ▸ hc32_p1))), h5bco32,
      h5a_eq.2.1 c32 ((show c32 ≠ f from fun h => hfp1 (h ▸ hc32_p1))),
      h4fr c32 (fun h => hWp1 w32 hwW (h ▸ hc32_p1)) (fun h => hWp1 c32 (hmemH c32 h) hc32_p1),
      hA_z c32 (hperm4.subset (by simp)), Bool.false_xor, ← hL32_eq, hs5a_f, hs5a_L32]
  have hL10_5 : regValue L10 s5.basis = regValue L10 s5b.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      rw [hs5_def, h5c_eq.2.1 w (fun h => hfW (h ▸ (by rw [hsplit]; simp [hw])))]
  have hc10_5 : s5.basis c10 = decide (regValue L10 s5.basis < (if red then 977 else 0)) := by
    rw [hL10_5, hs5_def, h5c_eq.2.1 c10 hfc10.symm, h5bc10', hs5a_f]
  -- Step 6: pHi33 (split at bit 49)
  set P6 := addGidney [bHi] M17 cs16 (some c32b) (some kc) ++ addGidney [] M16 cs15 (some kc) none with hP6_def
  obtain ⟨m6a, m6b, m6c, hrun6⟩ := run_append3
    [.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] P6
    [.measureX c32b [] [.CZ bHi c32]] m6 s5
  have hΩ6 : (bHi :: (L32 ++ M33 ++ T191 ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: c32b :: kc :: p5b))))).Nodup := by
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: c32b :: kc :: p5b)) p1 :=
      ((hp4_dec.cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left (L32 ++ M33 ++ T191)).cons bHi).nodup_iff.mpr hΩ3
  have hΩ16 : (bHi :: (L32 ++ (M17 ++ M16) ++ T191 ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: c32b :: kc :: (cs16 ++ p5c)))))).Nodup := by
    rw [← hM33_eq2]
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: c32b :: kc :: (cs16 ++ p5c))) p1 :=
      ((((((hperm5c.cons kc).cons c32b).cons c10).trans hp4_dec).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left (L32 ++ M33 ++ T191)).cons bHi).nodup_iff.mpr hΩ3
  have hΩ15 : (bHi :: (L32 ++ (M17 ++ M16) ++ T191 ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: c32b :: kc :: (cs15 ++ p5e)))))).Nodup := by
    rw [← hM33_eq2]
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: c32b :: kc :: (cs15 ++ p5e))) p1 :=
      (((((((hperm5e.trans hperm5d).cons kc).cons c32b).cons c10).trans hp4_dec).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left (L32 ++ M33 ++ T191)).cons bHi).nodup_iff.mpr hΩ3
  have hndA6 : (bHi :: c32b :: kc :: (M17 ++ M16 ++ cs16)).Nodup :=
    nodup_of_count_le hΩ16 (fun q => by simp [count_cons_eq]; try omega)
  have hndB6 : (bHi :: c32b :: kc :: (M17 ++ M16 ++ cs15)).Nodup :=
    nodup_of_count_le hΩ15 (fun q => by simp [count_cons_eq]; try omega)
  have hb_c32 : bHi ≠ c32 := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hb_c32b : bHi ≠ c32b := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hb_kc : bHi ≠ kc := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hc32_c32b : c32 ≠ c32b := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hc32_kc : c32 ≠ kc := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hc32b_kc : c32b ≠ kc := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hc10_c32b : c10 ≠ c32b := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hc10_kc : c10 ≠ kc := ne_of_nodup_count hΩ6 (fun q => by simp [count_cons_eq]; try omega)
  have hc32_w32 : c32 ≠ w32 := fun h => hWp1 w32 hwW (h ▸ hc32_p1)
  have hc32b_p4 : c32b ∈ p4 := hp4_dec.subset (by simp)
  have hkc_p4 : kc ∈ p4 := hp4_dec.subset (by simp)
  have hc32b_w32 : c32b ≠ w32 := fun h => hWp1 w32 hwW (h ▸ hp4_p1 c32b hc32b_p4)
  have hkc_w32 : kc ≠ w32 := fun h => hWp1 w32 hwW (h ▸ hp4_p1 kc hkc_p4)
  have hz_p4_5 : ∀ w ∈ p4, w ≠ c10 → s5.basis w = false := fun w hwp4 hw10 => by
    have hwp1 := hp4_p1 w hwp4
    rw [h5fr w (fun h => hWp1 w (hmemW w (Or.inl h)) hwp1) (fun h => hc32_notp4 (h ▸ hwp4)) hw10,
      h4fr w (fun h => hWp1 w32 hwW (h ▸ hwp1)) (fun h => hWp1 w (hmemH w h) hwp1)]
    exact hA_z w (hperm4.subset (by simp [hwp4]))
  have hc32b_5 : s5.basis c32b = false := hz_p4_5 c32b hc32b_p4 hc10_c32b.symm
  have h6a := fused_w32_fwd_run bHi c32 c32b w32 hb_c32 hb_c32b hbw hc32_c32b hc32_w32 hc32b_w32 s5 m6a hc32b_5
  set s6a := run [.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] m6a s5
  have hz6a : ∀ w ∈ kc :: p5b, s6a.basis w = false := fun w hw => by
    have hwp4 : w ∈ p4 := hp4_dec.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
    have hwp1 : w ∈ p1 := hp4_p1 w hwp4
    have hne1 : w ≠ w32 := fun h => hWp1 w32 hwW (h ▸ hwp1)
    have hnd' : (c10 :: c32b :: kc :: p5b).Nodup := hp4_dec.nodup_iff.mpr hhp4nd
    have hne2 : w ≠ c32b := fun h => by
      rw [h] at hw; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 hw
    have hne3 : w ≠ c10 := fun h => by
      rw [h] at hw; exact (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ hw)
    rw [h6a]; simp only [writeBit_of_ne _ _ hne1, writeBit_of_ne _ _ hne2]
    exact hz_p4_5 w hwp4 hne3
  obtain ⟨h6bp, h6bfr, h6bv, h6bkc⟩ :=
    hi33_fwd_spec bHi c32b kc M17 M16 cs16 cs15 hM17_len hM16_len hcs16_len hcs15_len hndA6 hndB6 s6a m6b
      (fun w hw => hz6a w (List.mem_cons_of_mem _ (hperm5c.subset (List.mem_append_left _ hw))))
      (fun w hw => hz6a w (List.mem_cons_of_mem _ (hperm5d.subset (hperm5e.subset (List.mem_append_left _ hw)))))
      (hz6a kc (by simp))
  set s6b := run P6 m6b s6a
  have h6bfr' : ∀ w, w ∉ M33 → w ≠ kc → s6b.basis w = s6a.basis w := fun w h1 h2 =>
    h6bfr w (by rw [← hM33_eq2]; simp [h1, h2])
  have hc32b_notM33 : c32b ∉ M33 := fun h => hWp1 c32b (hmemW c32b (Or.inr (Or.inl h))) (hp4_p1 c32b hc32b_p4)
  have hc32_notM33 : c32 ∉ M33 := fun h => hWp1 c32 (hmemW c32 (Or.inr (Or.inl h))) hc32_p1
  have hb_notM33 : bHi ∉ M33 := fun h => hbW (hmemW bHi (Or.inr (Or.inl h)))
  have hkc_notM33 : kc ∉ M33 := fun h => hWp1 kc (hmemW kc (Or.inr (Or.inl h))) (hp4_p1 kc hkc_p4)
  have hc10_notM33 : c10 ∉ M33 := fun h => hc10_notW (hmemW c10 (Or.inr (Or.inl h)))
  have hc32b_6b : s6b.basis c32b = (s6b.basis bHi && s6b.basis c32) := by
    rw [h6bfr' c32b hc32b_notM33 hc32b_kc, h6bfr' bHi hb_notM33 hb_kc, h6bfr' c32 hc32_notM33 hc32_kc, h6a]
    simp [writeBit_self, writeBit_of_ne _ _ hc32b_w32, writeBit_of_ne _ _ hbw, writeBit_of_ne _ _ hb_c32b,
      writeBit_of_ne _ _ hc32_w32, writeBit_of_ne _ _ hc32_c32b]
  have h6c := measureX_and_peel bHi c32 c32b hb_c32b hc32_c32b s6b m6c hc32b_6b
  set s6 := run ([.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] ++ P6 ++
      [.measureX c32b [] [.CZ bHi c32]]) m6 s5
  have hs6_def : s6 = ⟨s6b.phase, writeBit s6b.basis c32b false⟩ := by rw [← h6c]; exact hrun6
  have h6p : s6.phase = s5.phase := by rw [hs6_def, h6bp, h6a]
  have h6fr : ∀ w, w ∉ M33 → w ≠ c32b → w ≠ kc → s6.basis w = s5.basis w := fun w h1 h2 h3 => by
    rw [hs6_def]; simp only [writeBit_of_ne _ _ h2]
    rw [h6bfr' w h1 h3, h6a]
    have hnw : w ≠ w32 := fun h => h1 (by rw [hM33_eq, h]; simp)
    simp [writeBit_of_ne _ _ hnw, writeBit_of_ne _ _ h2]
  have hs5_bHi : s5.basis bHi = s.basis bHi := by
    rw [h5fr bHi ((show bHi ∉ L32 from fun h => hbW (hmemW bHi (Or.inl h)))) hb_c32 hbc10,
      h4fr bHi hbw (fun h => hbW (hmemH bHi h)), hs3_bHi]
  have hkc_6 : s6.basis kc = decide (regValue M17 s6b.basis < (s6a.basis bHi).toNat + (s6a.basis c32b).toNat) := by
    rw [hs6_def]; dsimp only; rw [writeBit_of_ne _ _ hc32b_kc.symm]; exact h6bkc
  have hs6_p6z : AllZero p6 s6.basis := fun w hw => by
    have hw' : w = c32b ∨ w ∈ p5b := by have := hperm6.subset hw; simpa using this
    rcases hw' with rfl | hw5b
    · rw [hs6_def]; simp [writeBit_self]
    · have hwp4 : w ∈ p4 := hp4_dec.subset (by simp [hw5b])
      have hnd' : (c10 :: c32b :: kc :: p5b).Nodup := hp4_dec.nodup_iff.mpr hhp4nd
      have hne_b : w ≠ c32b := fun h => by
        rw [h] at hw5b; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (List.mem_cons_of_mem _ hw5b)
      have hne_k : w ≠ kc := fun h => by
        rw [h] at hw5b; exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2).1 hw5b
      rw [hs6_def]; dsimp only; rw [writeBit_of_ne _ _ hne_b,
        h6bfr' w (fun h => hWp1 w (hmemW w (Or.inr (Or.inl h))) (hp4_p1 w hwp4)) hne_k]
      exact hz6a w (by simp [hw5b])
  -- Forward numeric value via fusedBhiNorm33_arith!
  have har := fusedBhiNorm33_arith (regValue Wlo s.basis) (s.basis bHi)
    (by simpa [hW] using regValue_lt Wlo s.basis) hBhi
  have hs6_Wlo_val : regValue Wlo s6.basis = (regValue Wlo s.basis + (s.basis bHi).toNat * secpC) % p := by
    rw [hW_val3 s6.basis]
    have hL6 : regValue L32 s6.basis = (regValue Wlo s.basis % 2 ^ 32 + (if red then 977 else 0)) % 2 ^ 32 := by
      have h1 : regValue L32 s6.basis = regValue L32 s5.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => h6fr w (hL32_M33 w hw) (fun h => hWp1 w (hmemW w (Or.inl hw)) (h ▸ hp4_p1 c32b hc32b_p4))
          (fun h => hWp1 w (hmemW w (Or.inl hw)) (h ▸ hp4_p1 kc hkc_p4))
      have h2 : regValue L32 s.basis = regValue Wlo s.basis % 2 ^ 32 := by
        rw [hL32_def, regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
      rw [h1, hs5_L32, h2]
    have hhi_s4 : regValue H223 s4.basis = if F then 2 ^ 223 - 1 - regValue Wlo s.basis / 2 ^ 33 else regValue Wlo s.basis / 2 ^ 33 := by
      have hHs : regValue H223 s.basis = regValue Wlo s.basis / 2 ^ 33 := by
        rw [hH223_def, regValue_slice_eq, Nat.mod_eq_of_lt (by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have := regValue_lt Wlo s.basis; rw [hW] at this
          simpa [show 2 ^ (256 - 33) * 2 ^ 33 = 2 ^ 256 by norm_num] using this)]
      cases hFc : F
      · simp only [Bool.false_eq_true, ↓reduceIte, ← hHs]
        exact (regValue_eq_iff _ _ _).mpr fun w hw => by rw [hs4_eq]; simp [hw, hFc, hs3_Wlo w (hmemH w hw)]
      · simp only [↓reduceIte, ← hHs, ← hHlen]
        exact regValue_not_all H223 s.basis s4.basis fun w hw => by
          rw [hs4_eq]; simp [hw, hFc, hs3_Wlo w (hmemH w hw)]
    have hT6 : regValue T191 s6.basis =
        (if F then 2 ^ 223 - 1 - regValue Wlo s.basis / 2 ^ 33 else regValue Wlo s.basis / 2 ^ 33) / 2 ^ 32 := by
      have h1 : regValue T191 s6.basis = regValue T191 s4.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by
          rw [h6fr w (hT191_M33 w hw) (fun h => hWp1 w (hmemW w (Or.inr (Or.inr hw))) (h ▸ hp4_p1 c32b hc32b_p4))
              (fun h => hWp1 w (hmemW w (Or.inr (Or.inr hw))) (h ▸ hp4_p1 kc hkc_p4)),
            h5fr w (fun h => hL32_H w h (by rw [hH223_eq]; simp [hw])) (fun h => hWp1 w (hmemW w (Or.inr (Or.inr hw))) (h ▸ hc32_p1))
              (fun h => hc10_notW (h ▸ hmemW w (Or.inr (Or.inr hw))))]
      rw [h1, ← hhi_s4]
      have hts : T191 = slice H223 32 223 := by
        rw [hH223_eq]
        show T191 = ((slice Wlo 33 65 ++ T191).drop 32).take (223 - 32)
        rw [List.drop_left' (slice_length_of_le Wlo 33 65 (by omega)), List.take_of_length_le (by rw [hT191_len])]
      rw [hts, regValue_slice_eq, Nat.mod_eq_of_lt (by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have := regValue_lt H223 s4.basis; rw [hHlen] at this
        simpa [show 2 ^ (223 - 32) * 2 ^ 32 = 2 ^ 223 by norm_num] using this)]
    have hM6 : regValue M33 s6.basis =
        (((decide ((regValue Wlo s.basis / 2 ^ 32) % 2 = 1) ^^ F ^^
            (decide (2 ^ 32 ≤ regValue Wlo s.basis % 2 ^ 32 + (if red then 977 else 0)) && !s.basis bHi)).toNat +
          2 * ((if F then 2 ^ 223 - 1 - regValue Wlo s.basis / 2 ^ 33 else regValue Wlo s.basis / 2 ^ 33) % 2 ^ 32)) +
         (s.basis bHi).toNat + (s.basis bHi && decide (2 ^ 32 ≤ regValue Wlo s.basis % 2 ^ 32 + (if red then 977 else 0))).toNat) % 2 ^ 33 := by
      have h1 : regValue M33 s6.basis = regValue M33 s6b.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by
          rw [hs6_def]; simp [writeBit_of_ne _ _ (show w ≠ c32b from fun h => hc32b_notM33 (h ▸ hw))]
      have hL32s : regValue L32 s.basis = regValue Wlo s.basis % 2 ^ 32 := by
        rw [hL32_def, regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
      have hw32s : s.basis w32 = decide ((regValue Wlo s.basis / 2 ^ 32) % 2 = 1) := by
        have hv : regValue [w32] s.basis = (regValue Wlo s.basis / 2 ^ 32) % 2 := by
          rw [← h3233, regValue_slice_eq]; norm_num
        rw [regValue_singleton_eq] at hv
        cases hb : s.basis w32 <;> simp [hb] at hv ⊢ <;> omega
      have hm_in : regValue M33 s6a.basis =
          (decide ((regValue Wlo s.basis / 2 ^ 32) % 2 = 1) ^^ F ^^
            (decide (2 ^ 32 ≤ regValue Wlo s.basis % 2 ^ 32 + (if red then 977 else 0)) && !s.basis bHi)).toNat +
          2 * ((if F then 2 ^ 223 - 1 - regValue Wlo s.basis / 2 ^ 33 else regValue Wlo s.basis / 2 ^ 33) % 2 ^ 32) := by
        rw [hM33_eq, regValue_cons_eq]
        have hw_6a : s6a.basis w32 = (s.basis w32 ^^ F ^^ (s5.basis c32 && !s.basis bHi)) := by
          rw [h6a]; simp only [writeBit_self]
          rw [h5fr w32 hwL32 hc32_w32.symm hc10_w32.symm, hs4_eq]; simp only [true_or, ↓reduceIte, hs3_Wlo w32 hwW, hs5_bHi]
        have hhi32_6a : regValue (slice Wlo 33 65) s6a.basis = regValue H223 s4.basis % 2 ^ 32 := by
          have heq : regValue (slice Wlo 33 65) s6a.basis = regValue (slice Wlo 33 65) s4.basis :=
            (regValue_eq_iff _ _ _).mpr fun w hw => by
              have hwmH : w ∈ H223 := by rw [hH223_eq]; simp [hw]
              have hnw' : w ≠ w32 := fun h => hwH (h ▸ hwmH)
              have hnc32b : w ≠ c32b := fun h => hWp1 w (hmemH w hwmH) (h ▸ hp4_p1 c32b hc32b_p4)
              have hnc32 : w ≠ c32 := fun h => hWp1 w (hmemH w hwmH) (h ▸ hc32_p1)
              rw [h6a]; simp only [writeBit_of_ne _ _ hnw', writeBit_of_ne _ _ hnc32b]
              rw [h5fr w (fun h => hL32_H w h hwmH) hnc32 (fun h => hc10_notW (h ▸ hmemH w hwmH))]
          rw [heq, hH223_eq, regValue_append_eq, slice_length_of_le Wlo 33 65 (by omega),
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [slice_length_of_le Wlo 33 65 (by omega)] using regValue_lt (slice Wlo 33 65) s4.basis)]
        rw [hw_6a, hw32s, hc32_5, hL32s, hhi32_6a, hhi_s4]
      rw [h1, hM33_eq2, h6bv, ← hM33_eq2, hm_in, ← Nat.add_assoc, h6a]
      simp only [writeBit_of_ne _ _ hbw, writeBit_of_ne _ _ hb_c32b, writeBit_of_ne _ _ hc32b_w32, writeBit_self,
        hs5_bHi, hc32_5, hL32s]
    rw [hL6, hM6, hT6]
    exact har.2
  -- Assemble all forward goals + FusedNormRevReady!
  refine ⟨by have := hp4_eq6.length_eq; simp only [List.length_cons] at this; omega,
    fun q hq => hperm1.subset (by simp [hp4_p1 q (hsub6 q hq)]),
    (List.nodup_cons.mp (List.nodup_cons.mp hnd_c10kc6).2).2,
    by rw [h6p, h5p, h4p, h3p, h2p, h1p],
    hs6_Wlo_val,
    hs6_p6z,
    fun q hq => by
      have hqW : q ∉ Wlo := fun h => hq (List.mem_append_left _ h)
      have hqP : q ∉ pool := fun h => hq (List.mem_append_right _ h)
      have hqf : q ≠ f := fun h => hqP (hperm1.subset (by simp [h]))
      have hqg : q ≠ loGe := fun h => hqP (hperm1.subset (by simp [h]))
      have hqp1 : q ∉ p1 := fun h => hqP (hperm1.subset (by simp [h]))
      rw [h6fr q (fun h => hqW (hmemW q (Or.inr (Or.inl h)))) (fun h => hqp1 (h ▸ hp4_p1 c32b hc32b_p4))
          (fun h => hqp1 (h ▸ hp4_p1 kc hkc_p4)),
        h5fr q (fun h => hqW (hmemW q (Or.inl h))) (fun h => hqp1 (h ▸ hc32_p1)) (fun h => hqp1 (h ▸ hp4_p1 c10 hc10_p4)),
        h4fr q (fun h => hqW (h ▸ hwW)) (fun h => hqW (hmemH q h)),
        h3fr q (by simp [hqf, (show q ∉ TL.2 from fun h => hqp1 (h2perm.subset h))]),
        h2fr q hqg, h1fr q hqg],
    ?_⟩
  -- FusedNormRevReady: exact step-by-step inverse back through s5 -> s4 -> s3 -> s0!
  intro pRev sR0 mR hRevPerm hRevZ hRevBhi hRevWlo hRevKept
  dsimp only [fusedBhiNormRev]
  rw [← hM16_def, ← hM17_def]
  have hRev_6 : List.Perm pRev (c32b :: p5b) := hRevPerm.trans hperm6
  have hRev_sub : ∀ w ∈ pRev, w ∈ p4 := fun w hw => hsub6 w (hRevPerm.subset hw)
  have hRev_len : pRev.length = p5b.length + 1 := by rw [hRev_6.length_eq]; rfl
  have hp5b_ge : 21 ≤ p5b.length := by
    have := hp4_dec.length_eq; simp only [List.length_cons] at this; omega
  obtain ⟨hp0a_len, hperm0a⟩ := alloc1_perm pRev (by omega)
  set rc32b := (alloc1 pRev).1 with hrc32b
  set rp0a := (alloc1 pRev).2 with hrp0a
  obtain ⟨hrcs15_len, hp0b_len, hperm0b⟩ := alloc_perm 15 rp0a (by omega)
  set rcs15 := (alloc 15 rp0a).1 with hrcs15
  set rp0b := (alloc 15 rp0a).2 with hrp0b
  set rp0c := release rcs15 rp0b with hrp0c
  have hperm0c : List.Perm rp0c rp0a := (release_perm rcs15 rp0b).2.trans hperm0b
  obtain ⟨hrcs16_len, hp0d_len, hperm0d⟩ := alloc_perm 16 rp0c (by rw [hperm0c.length_eq]; omega)
  set rcs16 := (alloc 16 rp0c).1 with hrcs16
  set rp0d := (alloc 16 rp0c).2 with hrp0d
  set rp0e := release rcs16 rp0d with hrp0e
  have hperm0e : List.Perm rp0e rp0a := ((release_perm rcs16 rp0d).2.trans hperm0d).trans hperm0c
  set rp1 := release1 kc (release1 rc32b rp0e) with hrp1
  have hrp1_perm : List.Perm rp1 (kc :: pRev) := ((hperm0e.cons rc32b).trans hperm0a).cons kc
  have hrp1_p4 : List.Perm (c10 :: rp1) p4 :=
    ((hrp1_perm.trans (hRevPerm.cons kc)).cons c10).trans hp4_eq6
  obtain ⟨hrcs21_len, hp1a_len, hperm1a⟩ := alloc_perm 21 rp1
    (by rw [hrp1_perm.length_eq]; simp only [List.length_cons]; omega)
  set rcs21 := (alloc 21 rp1).1 with hrcs21
  set rp1a := (alloc 21 rp1).2 with hrp1a
  set rp1b := release rcs21 rp1a with hrp1b
  have hperm1b : List.Perm rp1b rp1 := (release_perm rcs21 rp1a).2.trans hperm1a
  obtain ⟨hrcs9_len, hp1c_len, hperm1c⟩ := alloc_perm 9 rp1b
    (by rw [hperm1b.length_eq, hrp1_perm.length_eq]; simp only [List.length_cons]; omega)
  set rcs9 := (alloc 9 rp1b).1 with hrcs9
  set rp1c := (alloc 9 rp1b).2 with hrp1c
  set rp1d := release rcs9 rp1c with hrp1d
  have hperm1d : List.Perm rp1d rp1 := ((release_perm rcs9 rp1c).2.trans hperm1c).trans hperm1b
  set rp2 := release1 c32 (release1 c10 rp1d) with hrp2
  have hrp2_A2 : List.Perm rp2 A.2.2 :=
    (((hperm1d.cons c10).trans hrp1_p4).cons c32).trans hperm4
  set HR := andChainKbankRev A.2.1 f rp2 with hHR_def
  set LR := toggleLoGeBody Wlo loGe HR.2 with hLR_def
  obtain ⟨mr1, mr2, mr3, mr4, mr5, mr6, hrunR⟩ := drun6
    ([.CCX bHi c32 rc32b] ++
      (subGidney [] M16 rcs15 (some kc) none ++ subGidney [bHi] M17 rcs16 (some rc32b) (some kc)) ++
      [.CX rc32b c32, .CX c32 w32, .CX rc32b c32, .measureX rc32b [] [.CZ bHi c32]])
    ([.CX bHi f] ++ (subGidney [] M22 rcs21 (some c10) (some c32) ++ subFlagConstK f 977 L10 rcs9 (some c10)) ++
      [.CX bHi f])
    ([.CX f w32] ++ fanOut f H223)
    HR.1 LR.1 [.CX w32 loGe] mR sR0
  rw [hrunR]
  -- Helper: kept wires (`f, loGe, acOuts, c32, c10, kc`) agree with `s6`!
  have hkept_mem : ∀ w, (w = f ∨ w = loGe ∨ w ∈ acOuts A.2.1 ∨ w = c32 ∨ w = c10 ∨ w = kc) →
      w ∈ pool ∧ w ∉ p6 := fun w hw => by
    have hnd_all : (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: kc :: p6))).Nodup := by
      have hp : List.Perm (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: kc :: p6))) pool :=
        ((((hp4_eq6.cons c32).append_left _).trans hA_perm_p4).cons loGe |>.cons f).trans hperm1
      exact hp.nodup_iff.mpr (nodup_of_count_le hnd (fun q => by simp [count_cons_eq]; try omega))
    refine ⟨?_, ?_⟩
    · rcases hw with rfl | rfl | hw | rfl | rfl | rfl
      · exact hperm1.subset (by simp)
      · exact hperm1.subset (by simp)
      · exact hperm1.subset (by simp [hA_perm_p1.subset (List.mem_append_left _ hw)])
      · exact hperm1.subset (by simp [hc32_p1])
      · exact hperm1.subset (by simp [hp4_p1 _ hc10_p4])
      · exact hperm1.subset (by simp [hp4_p1 _ hkc_p4])
    · rcases hw with rfl | rfl | hw | rfl | rfl | rfl
      · exact not_mem_of_nodup_count hnd_all (fun q => by simp [count_cons_eq]; try omega)
      · exact not_mem_of_nodup_count hnd_all (fun q => by simp [count_cons_eq]; try omega)
      · exact dmnm hnd_all (fun q => by simp [count_cons_eq]; try omega) hw
      · exact not_mem_of_nodup_count hnd_all (fun q => by simp [count_cons_eq]; try omega)
      · exact not_mem_of_nodup_count hnd_all (fun q => by simp [count_cons_eq]; try omega)
      · exact not_mem_of_nodup_count hnd_all (fun q => by simp [count_cons_eq]; try omega)
  have hfkc : f ≠ kc := fun h => hfp1 (h ▸ hp4_p1 kc hkc_p4)
  have hgkc : loGe ≠ kc := fun h => hgp1 (h ▸ hp4_p1 kc hkc_p4)
  have hgc10 : loGe ≠ c10 := fun h => hgp1 (h ▸ hp4_p1 c10 hc10_p4)
  have hR0_f : sR0.basis f = F := by
    have hm := hkept_mem f (Or.inl rfl)
    rw [hRevKept f hm.1 hm.2, h6fr f (fun h => hfW (hmemW f (Or.inr (Or.inl h)))) (fun h => hfp1 (h ▸ hp4_p1 c32b hc32b_p4)) hfkc,
      h5fr f ((show f ∉ L32 from fun h => hfW (hmemW f (Or.inl h)))) ((show f ≠ c32 from fun h => hfp1 (h ▸ hc32_p1))) hfc10,
      h4fr f hfw (fun h => hfW (hmemH f h)), hs3_f]
  have hR0_loGe : sR0.basis loGe = s3.basis loGe := by
    have hm := hkept_mem loGe (Or.inr (Or.inl rfl))
    rw [hRevKept loGe hm.1 hm.2, h6fr loGe (fun h => hgW (hmemW loGe (Or.inr (Or.inl h)))) (fun h => hgp1 (h ▸ hp4_p1 c32b hc32b_p4)) hgkc,
      h5fr loGe (fun h => hgW (hmemW loGe (Or.inl h))) (fun h => hgp1 (h ▸ hc32_p1)) hgc10,
      h4fr loGe hgw (fun h => hgW (hmemH loGe h))]
  have hR0_c32 : sR0.basis c32 = s5.basis c32 := by
    have hm := hkept_mem c32 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [hRevKept c32 hm.1 hm.2, h6fr c32 hc32_notM33 hc32_c32b hc32_kc]
  have hR0_c10 : sR0.basis c10 = s5.basis c10 := by
    have hm := hkept_mem c10 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rw [hRevKept c10 hm.1 hm.2, h6fr c10 hc10_notM33 hc10_c32b hc10_kc]
  have hR0_kc : sR0.basis kc = s6.basis kc := by
    have hm := hkept_mem kc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    rw [hRevKept kc hm.1 hm.2]
  have hR0_outs : ∀ w ∈ acOuts A.2.1, sR0.basis w = s3.basis w := fun w hw => by
    have hm := hkept_mem w (Or.inr (Or.inr (Or.inl hw)))
    have hwp1 := hA_perm_p1.subset (List.mem_append_left _ hw)
    have hdis := hA_outs_disj_p4 w hw
    rw [hRevKept w hm.1 hm.2, h6fr w (fun h => hWp1 w (hmemW w (Or.inr (Or.inl h))) hwp1) (fun h => hdis.2 (h ▸ hc32b_p4))
        (fun h => hdis.2 (h ▸ hkc_p4)),
      h5fr w (fun h => hWp1 w (hmemW w (Or.inl h)) hwp1) hdis.1 (fun h => hdis.2 (h ▸ hc10_p4)),
      h4fr w (fun h => hWp1 w32 hwW (h ▸ hwp1)) (fun h => hWp1 w (hmemH w h) hwp1)]
  have hR0_bHi : sR0.basis bHi = s.basis bHi := by
    rw [hRevBhi, h6fr bHi hb_notM33 hb_c32b hb_kc, hs5_bHi]
  -- Rev Step 1: pHi33R restores M33 to s5's exact basis and clears `kc`!
  have hrc32b_p4 : rc32b ∈ p4 := hRev_sub rc32b (hperm0a.subset (by simp))
  have hrp0a_sub : ∀ w ∈ rp0a, w ∈ pRev := fun w hw => hperm0a.subset (List.mem_cons_of_mem _ hw)
  have hΩR16 : (bHi :: (L32 ++ (M17 ++ M16) ++ T191 ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: kc :: rc32b :: (rcs16 ++ rp0d)))))).Nodup := by
    rw [← hM33_eq2]
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: kc :: rc32b :: (rcs16 ++ rp0d))) p1 :=
      (((((((hperm0d.trans hperm0c).cons rc32b).trans hperm0a).trans hRevPerm).cons kc |>.cons c10 |>.trans hp4_eq6).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left (L32 ++ M33 ++ T191)).cons bHi).nodup_iff.mpr hΩ3
  have hΩR15 : (bHi :: (L32 ++ (M17 ++ M16) ++ T191 ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: kc :: rc32b :: (rcs15 ++ rp0b)))))).Nodup := by
    rw [← hM33_eq2]
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: kc :: rc32b :: (rcs15 ++ rp0b))) p1 :=
      ((((((hperm0b.cons rc32b).trans hperm0a).trans hRevPerm).cons kc |>.cons c10 |>.trans hp4_eq6).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left (L32 ++ M33 ++ T191)).cons bHi).nodup_iff.mpr hΩ3
  have hndRA : (bHi :: rc32b :: kc :: (M17 ++ M16 ++ rcs16)).Nodup :=
    nodup_of_count_le hΩR16 (fun q => by simp [count_cons_eq]; try omega)
  have hndRB : (bHi :: rc32b :: kc :: (M17 ++ M16 ++ rcs15)).Nodup :=
    nodup_of_count_le hΩR15 (fun q => by simp [count_cons_eq]; try omega)
  have hrb_rc32b : bHi ≠ rc32b := ne_of_nodup_count hndRA (fun q => by simp [count_cons_eq]; try omega)
  have hrc32_rc32b : c32 ≠ rc32b := fun h => hc32_notp4 (h ▸ hrc32b_p4)
  have hrc32b_w32 : rc32b ≠ w32 := fun h => hWp1 w32 hwW (h ▸ hp4_p1 rc32b hrc32b_p4)
  have hrc32b_kc : rc32b ≠ kc := ne_of_nodup_count hndRA (fun q => by simp [count_cons_eq]; try omega)
  have hrc32b_notM33 : rc32b ∉ M33 := fun h => hWp1 rc32b (hmemW rc32b (Or.inr (Or.inl h))) (hp4_p1 rc32b hrc32b_p4)
  have hrc32b_0 : sR0.basis rc32b = false := hRevZ rc32b (hperm0a.subset (by simp))
  obtain ⟨mr1a, mr1b, mr1c, hrunR1⟩ := run_append3 [.CCX bHi c32 rc32b]
    (subGidney [] M16 rcs15 (some kc) none ++ subGidney [bHi] M17 rcs16 (some rc32b) (some kc))
    [.CX rc32b c32, .CX c32 w32, .CX rc32b c32, .measureX rc32b [] [.CZ bHi c32]] mr1 sR0
  have hr1a : run [.CCX bHi c32 rc32b] mr1a sR0 = ⟨sR0.phase, writeBit sR0.basis rc32b (sR0.basis bHi && sR0.basis c32)⟩ := by
    simp only [run_CCX_cons, run_nil, hrc32b_0, Bool.false_xor]
  set sR1a := run [.CCX bHi c32 rc32b] mr1a sR0
  have hz_rp0a : ∀ w ∈ rp0a, sR1a.basis w = false := fun w hw => by
    have hne : w ≠ rc32b := fun h => by
      have hnd0 : (rc32b :: rp0a).Nodup := hperm0a.nodup_iff.mpr (hRevPerm.nodup_iff.mpr
        (List.nodup_cons.mp (List.nodup_cons.mp hnd_c10kc6).2).2)
      exact (List.nodup_cons.mp hnd0).1 (h ▸ hw)
    rw [hr1a]; simp only [writeBit_of_ne _ _ hne]; exact hRevZ w (hrp0a_sub w hw)
  have hM17_R1a : regValue M17 sR1a.basis = regValue M17 s6b.basis :=
    (regValue_eq_iff _ _ _).mpr fun w hw => by
      have hwM : w ∈ M33 := by rw [hM33_eq2]; exact List.mem_append_left _ hw
      rw [hr1a]; simp only [writeBit_of_ne _ _ (show w ≠ rc32b from fun h => hrc32b_notM33 (h ▸ hwM))]
      rw [hRevWlo w (hmemW w (Or.inr (Or.inl hwM))), hs6_def]
      simp [writeBit_of_ne _ _ (show w ≠ c32b from fun h => hc32b_notM33 (h ▸ hwM))]
  have hba : sR1a.basis bHi = s6a.basis bHi := by
    rw [hr1a, h6a]; simp [writeBit_of_ne _ _ hrb_rc32b, writeBit_of_ne _ _ hbw, writeBit_of_ne _ _ hb_c32b, hR0_bHi, hs5_bHi]
  have hca : sR1a.basis rc32b = s6a.basis c32b := by
    rw [hr1a, h6a]; simp [writeBit_self, writeBit_of_ne _ _ hc32b_w32, hR0_bHi, hs5_bHi, hR0_c32]
  have hkcR1a : sR1a.basis kc =
      decide (regValue M17 sR1a.basis < (sR1a.basis bHi).toNat + (sR1a.basis rc32b).toNat) := by
    rw [hM17_R1a, hba, hca, hr1a]; simp only [writeBit_of_ne _ _ hrc32b_kc.symm]
    rw [hR0_kc, hkc_6]
  obtain ⟨hr1bp, hr1bfr, hr1bv, hr1bkc⟩ :=
    hi33_rev_spec bHi rc32b kc M17 M16 rcs16 rcs15 hM17_len hM16_len hrcs16_len hrcs15_len hndRA hndRB sR1a mr1b
      (fun w hw => hz_rp0a w (hperm0c.subset (hperm0d.subset (List.mem_append_left _ hw))))
      (fun w hw => hz_rp0a w (hperm0b.subset (List.mem_append_left _ hw))) hkcR1a
  set sR1b := run (subGidney [] M16 rcs15 (some kc) none ++ subGidney [bHi] M17 rcs16 (some rc32b) (some kc)) mr1b sR1a
  have hr1bfr' : ∀ w, w ∉ M33 → w ≠ kc → sR1b.basis w = sR1a.basis w := fun w h1 h2 =>
    hr1bfr w (by rw [← hM33_eq2]; simp [h1, h2])
  have hr1b_rc32b : sR1b.basis rc32b = (sR1b.basis bHi && sR1b.basis c32) := by
    rw [hr1bfr' rc32b hrc32b_notM33 hrc32b_kc, hr1bfr' bHi hb_notM33 hb_kc, hr1bfr' c32 hc32_notM33 hc32_kc, hr1a]
    simp [writeBit_self, writeBit_of_ne _ _ hrb_rc32b, writeBit_of_ne _ _ hrc32_rc32b]
  have hr1c := fused_w32_rev_run bHi c32 rc32b w32 hb_c32 hrb_rc32b hbw hrc32_rc32b hc32_w32 hrc32b_w32 sR1b mr1c hr1b_rc32b
  set sR1 := run ([.CCX bHi c32 rc32b] ++
      (subGidney [] M16 rcs15 (some kc) none ++ subGidney [bHi] M17 rcs16 (some rc32b) (some kc)) ++
      [.CX rc32b c32, .CX c32 w32, .CX rc32b c32, .measureX rc32b [] [.CZ bHi c32]]) mr1 sR0
  have hsR1_def : sR1 = ⟨sR1b.phase, writeBit (writeBit sR1b.basis w32 (sR1b.basis w32 ^^ (sR1b.basis c32 && !sR1b.basis bHi))) rc32b false⟩ := by
    rw [← hr1c]; exact hrunR1
  have hr1p : sR1.phase = sR0.phase := by rw [hsR1_def, hr1bp, hr1a]
  have hr1fr : ∀ w, w ∉ M33 → w ≠ kc → sR1.basis w = sR0.basis w := fun w hw hwk => by
    have hnw : w ≠ w32 := fun h => hw (by rw [hM33_eq, h]; simp)
    rw [hsR1_def]; dsimp only
    by_cases hwb : w = rc32b
    · rw [hwb, writeBit_self, hrc32b_0]
    · rw [writeBit_of_ne _ _ hwb, writeBit_of_ne _ _ hnw, hr1bfr' w hw hwk, hr1a]
      simp [writeBit_of_ne _ _ hwb]
  have hsR1_kc : sR1.basis kc = false := by
    rw [hsR1_def]; dsimp only
    rw [writeBit_of_ne _ _ hrc32b_kc.symm, writeBit_of_ne _ _ hkc_w32]; exact hr1bkc
  have hsR1_M33_bits : ∀ w ∈ M33, sR1.basis w = s5.basis w := by
    have hM_eq : regValue M33 sR1b.basis = regValue M33 s6a.basis := by
      have hM_R1a : regValue M33 sR1a.basis = regValue M33 s6b.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by
          rw [hr1a]; simp only [writeBit_of_ne _ _ (show w ≠ rc32b from fun h => hrc32b_notM33 (h ▸ hw))]
          rw [hRevWlo w (hmemW w (Or.inr (Or.inl hw))), hs6_def]
          simp [writeBit_of_ne _ _ (show w ≠ c32b from fun h => hc32b_notM33 (h ▸ hw))]
      rw [hM33_eq2, hr1bv, ← hM33_eq2, hM_R1a, hM33_eq2, h6bv, ← hM33_eq2, hba, hca]
      have hlt : regValue M33 s6a.basis < 2 ^ 33 := by simpa [hM33_len] using regValue_lt M33 s6a.basis
      have hd : (s6a.basis bHi).toNat + (s6a.basis c32b).toNat ≤ 2 := by
        have := Bool.toNat_le (s6a.basis bHi); have := Bool.toNat_le (s6a.basis c32b); omega
      omega
    have hbits_R1b := (regValue_eq_iff M33 sR1b.basis s6a.basis).mp hM_eq
    intro w hw
    rw [hsR1_def]; dsimp only; rw [writeBit_of_ne _ _ (show w ≠ rc32b from fun h => hrc32b_notM33 (h ▸ hw))]
    by_cases hww : w = w32
    · rw [hww, writeBit_self, hbits_R1b w32 (by rw [hM33_eq]; simp),
        hr1bfr' c32 hc32_notM33 hc32_kc, hr1bfr' bHi hb_notM33 hb_kc, hr1a]
      simp only [writeBit_of_ne _ _ hrc32_rc32b, writeBit_of_ne _ _ hrb_rc32b, hR0_c32, hR0_bHi, ← hs5_bHi]
      rw [h6a]; simp [writeBit_self, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [writeBit_of_ne _ _ hww, hbits_R1b w hw, h6a]
      simp [writeBit_of_ne _ _ hww, writeBit_of_ne _ _ (show w ≠ c32b from fun h => hc32b_notM33 (h ▸ hw))]
  -- Rev Step 2: pLo977R restores L32 to s.basis and clears c32, c10 to false!
  have hz_rp1_R1 : ∀ w ∈ rp1, sR1.basis w = false := fun w hw => by
    have hw' := hrp1_perm.subset hw
    rcases List.mem_cons.mp hw' with rfl | hwp
    · exact hsR1_kc
    · have hwp4 := hRev_sub w hwp
      have hwk : w ≠ kc := fun h => hkc_notp6 (h ▸ hRevPerm.subset hwp)
      rw [hr1fr w (fun h => hWp1 w (hmemW w (Or.inr (Or.inl h))) (hp4_p1 w hwp4)) hwk]
      exact hRevZ w hwp
  have hc10_notrp1 : c10 ∉ rp1 := (List.nodup_cons.mp (hrp1_p4.nodup_iff.mpr hhp4nd)).1
  have hΩR21 : (bHi :: (L10 ++ M22 ++ (w32 :: H223) ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: (rcs21 ++ rp1a)))))).Nodup := by
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: (rcs21 ++ rp1a))) p1 :=
      ((((hperm1a.cons c10).trans hrp1_p4).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left _).cons bHi).nodup_iff.mpr hΩ
  have hΩR9 : (bHi :: (L10 ++ M22 ++ (w32 :: H223) ++
      (f :: loGe :: (acOuts A.2.1 ++ (c32 :: c10 :: (rcs9 ++ rp1c)))))).Nodup := by
    have hp : List.Perm (acOuts A.2.1 ++ (c32 :: c10 :: (rcs9 ++ rp1c))) p1 :=
      (((((hperm1c.trans hperm1b).cons c10).trans hrp1_p4).cons c32).append_left _).trans hA_perm_p4
    exact ((((hp.cons loGe).cons f).append_left _).cons bHi).nodup_iff.mpr hΩ
  have hndR9 : (f :: c10 :: c32 :: (L10 ++ M22 ++ rcs9)).Nodup :=
    nodup_of_count_le hΩR9 (fun q => by simp [count_cons_eq]; try omega)
  have hndR21 : (f :: c10 :: c32 :: (L10 ++ M22 ++ rcs21)).Nodup :=
    nodup_of_count_le hΩR21 (fun q => by simp [count_cons_eq]; try omega)
  obtain ⟨mr2a, mr2b, mr2c, hrunR2⟩ := run_append3 [.CX bHi f]
    (subGidney [] M22 rcs21 (some c10) (some c32) ++ subFlagConstK f 977 L10 rcs9 (some c10)) [.CX bHi f] mr2 sR1
  have hr2a := runCX1 bHi f sR1 mr2a
  set sR2a := run [.CX bHi f] mr2a sR1
  have hz_rp1_R2a : ∀ w ∈ rp1, sR2a.basis w = false := fun w hw => by
    have hwp4 : w ∈ p4 := hrp1_p4.subset (List.mem_cons_of_mem _ hw)
    rw [hr2a.2.1 w (fun h => hfp1 (h ▸ hp4_p1 w hwp4))]; exact hz_rp1_R1 w hw
  have hsR2a_f : sR2a.basis f = red := by
    rw [hr2a.2.2, hr1fr f (fun h => hfW (hmemW f (Or.inr (Or.inl h)))) hfkc, hr1fr bHi hb_notM33 hb_kc, hR0_f, hR0_bHi]
  have hL32_R2a : ∀ w ∈ L32, sR2a.basis w = s5.basis w := fun w hw => by
    rw [hr2a.2.1 w (fun h => hfW (h ▸ hmemW w (Or.inl hw))),
      hr1fr w (hL32_M33 w hw) (fun h => hWp1 w (hmemW w (Or.inl hw)) (h ▸ hp4_p1 kc hkc_p4)),
      hRevWlo w (hmemW w (Or.inl hw)),
      h6fr w (hL32_M33 w hw) (fun h => hWp1 w (hmemW w (Or.inl hw)) (h ▸ hp4_p1 c32b hc32b_p4))
        (fun h => hWp1 w (hmemW w (Or.inl hw)) (h ▸ hp4_p1 kc hkc_p4))]
  have hsR2a_L32 : regValue L32 sR2a.basis = (regValue L32 s.basis + (if red then 977 else 0)) % 2 ^ 32 := by
    rw [← hs5_L32]; exact (regValue_eq_iff _ _ _).mpr hL32_R2a
  have hc10_R2a : sR2a.basis c10 = decide (regValue L10 sR2a.basis < (if sR2a.basis f then 977 else 0)) := by
    have hL10eq : regValue L10 sR2a.basis = regValue L10 s5.basis :=
      (regValue_eq_iff _ _ _).mpr fun w hw => hL32_R2a w (by rw [hL32_eq]; exact List.mem_append_left _ hw)
    rw [hL10eq, hsR2a_f, hr2a.2.1 c10 hfc10.symm,
      hr1fr c10 hc10_notM33 hc10_kc, hR0_c10, hc10_5]
  obtain ⟨hr2bp, hr2bfr, hr2bv, hr2bc32, hr2bc10⟩ :=
    lo977_rev_spec f c10 c32 L10 M22 rcs9 rcs21 hLlen hMlen hrcs9_len hrcs21_len hndR9 hndR21 sR2a mr2b
      (fun w hw => hz_rp1_R2a w (hperm1b.subset (hperm1c.subset (List.mem_append_left _ hw))))
      (fun w hw => hz_rp1_R2a w (hperm1a.subset (List.mem_append_left _ hw))) hc10_R2a
  set sR2b := run (subGidney [] M22 rcs21 (some c10) (some c32) ++ subFlagConstK f 977 L10 rcs9 (some c10)) mr2b sR2a
  have hr2c := runCX1 bHi f sR2b mr2c
  set sR2 := run ([.CX bHi f] ++ (subGidney [] M22 rcs21 (some c10) (some c32) ++ subFlagConstK f 977 L10 rcs9 (some c10)) ++
      [.CX bHi f]) mr2 sR1
  have hsR2_def : sR2 = run [.CX bHi f] mr2c sR2b := hrunR2
  have hr2p : sR2.phase = sR1.phase := by rw [hsR2_def, hr2c.1, hr2bp, hr2a.1]
  have hr2fr : ∀ w, w ∉ L32 → w ≠ c32 → w ≠ c10 → sR2.basis w = sR1.basis w := fun w h1 h2 h3 => by
    rw [hsR2_def]
    by_cases hwf : w = f
    · rw [hwf, hr2c.2.2,
        hr2bfr f (hL32_frame f (fun h => hfW (hmemW f (Or.inl h))) (fun h => hfp1 (h ▸ hc32_p1)) hfc10),
        hr2bfr bHi (hL32_frame bHi (fun h => hbW (hmemW bHi (Or.inl h))) hb_c32 hbc10),
        hr2a.2.2, hr2a.2.1 bHi hbf, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hr2c.2.1 w hwf, hr2bfr w (hL32_frame w h1 h2 h3), hr2a.2.1 w hwf]
  have hsR2_L32 : ∀ w ∈ L32, sR2.basis w = s.basis w := by
    have hv : regValue L32 sR2.basis = regValue L32 s.basis := by
      have heq : regValue L32 sR2.basis = regValue L32 sR2b.basis :=
        (regValue_eq_iff _ _ _).mpr fun w hw => by rw [hsR2_def, hr2c.2.1 w (fun h => hfW (h ▸ hmemW w (Or.inl hw)))]
      rw [heq, hL32_eq, hr2bv, ← hL32_eq, hsR2a_f, hsR2a_L32]
      have hlt : regValue L32 s.basis < 2 ^ 32 := by simpa [hL32_len] using regValue_lt L32 s.basis
      cases red <;> simp <;> omega
    exact (regValue_eq_iff L32 sR2.basis s.basis).mp hv
  have hsR2_c32 : sR2.basis c32 = false := by
    rw [hsR2_def, hr2c.2.1 c32 ((show c32 ≠ f from fun h => hfp1 (h ▸ hc32_p1))), hr2bc32,
      hr2a.2.1 c32 ((show c32 ≠ f from fun h => hfp1 (h ▸ hc32_p1))), hr1fr c32 hc32_notM33 hc32_kc, hR0_c32, hc32_5,
      ← hL32_eq, hsR2a_f, hsR2a_L32]
    have hlt : regValue L32 s.basis < 2 ^ 32 := by simpa [hL32_len] using regValue_lt L32 s.basis
    have hdec : decide ((regValue L32 s.basis + (if red then 977 else 0)) % 2 ^ 32 < (if red then 977 else 0)) =
        decide (2 ^ 32 ≤ regValue L32 s.basis + (if red then 977 else 0)) := by
      rw [decide_eq_decide]; cases red <;> simp <;> omega
    rw [hdec, Bool.xor_self]
  have hsR2_c10 : sR2.basis c10 = false := by
    rw [hsR2_def, hr2c.2.1 c10 hfc10.symm, hr2bc10]
  -- Rev Step 3: [.CX f w32] ++ fanOut f H223 restores Wlo to s.basis!
  have hnd_foR : (f :: (w32 :: H223)).Nodup := nodup_of_count_le hΩ (fun q => by simp [count_cons_eq]; try omega)
  have hsR2_f : sR2.basis f = F := by
    rw [hr2fr f ((show f ∉ L32 from fun h => hfW (hmemW f (Or.inl h)))) ((show f ≠ c32 from fun h => hfp1 (h ▸ hc32_p1))) hfc10,
      hr1fr f (fun h => hfW (hmemW f (Or.inr (Or.inl h)))) hfkc, hR0_f]
  have hr3_eq : run ([.CX f w32] ++ fanOut f H223) mr3 sR2 =
      ⟨sR2.phase, fun q => if q ∈ w32 :: H223 then sR2.basis q ^^ F else sR2.basis q⟩ := by
    rw [show ([.CX f w32] ++ fanOut f H223 : Program) = fanOut f (w32 :: H223) from rfl,
      fanOut_run f (w32 :: H223) hnd_foR sR2 mr3, hsR2_f]
  set sR3 := run ([.CX f w32] ++ fanOut f H223) mr3 sR2
  have hr3p : sR3.phase = sR2.phase := by rw [hr3_eq]
  have hr3fr : ∀ q, q ≠ w32 → q ∉ H223 → sR3.basis q = sR2.basis q := fun q h1 h2 => by
    rw [hr3_eq]; simp [h1, h2]
  have hsR3_Wlo : ∀ w ∈ Wlo, sR3.basis w = s.basis w := by
    intro w hw
    rw [hW_split3] at hw
    rcases List.mem_append.mp hw with hw12 | hwT
    · rcases List.mem_append.mp hw12 with hwL | hwM
      · rw [hr3fr w (fun h => hwL32 (h ▸ hwL)) (hL32_H w hwL)]; exact hsR2_L32 w hwL
      · have hw_in : w ∈ w32 :: H223 := by
          rw [hM33_eq] at hwM; rcases List.mem_cons.mp hwM with rfl | h
          · simp
          · exact List.mem_cons_of_mem _ (by rw [hH223_eq]; exact List.mem_append_left _ h)
        rw [hr3_eq]; simp only [hw_in, ↓reduceIte]
        rw [hr2fr w (fun h => hL32_M33 w h hwM) (fun h => hc32_notM33 (h ▸ hwM)) (fun h => hc10_notM33 (h ▸ hwM)),
          hsR1_M33_bits w hwM,
          h5fr w (fun h => hL32_M33 w h hwM) (fun h => hc32_notM33 (h ▸ hwM)) (fun h => hc10_notM33 (h ▸ hwM)), hs4_eq]
        have hor : w = w32 ∨ w ∈ H223 := List.mem_cons.mp hw_in
        simp [hor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hs3_Wlo w (hmemW w (Or.inr (Or.inl hwM)))]
    · have hwH : w ∈ H223 := by rw [hH223_eq]; simp [hwT]
      rw [hr3_eq]; simp only [List.mem_cons, hwH, or_true, ↓reduceIte]
      rw [hr2fr w (fun h => hL32_H w h hwH) (fun h => hWp1 w (hmemH w hwH) (h ▸ hc32_p1)) (fun h => hc10_notW (h ▸ hmemH w hwH)),
        hr1fr w (hT191_M33 w hwT) (fun h => hWp1 w (hmemH w hwH) (h ▸ hp4_p1 kc hkc_p4)),
        hRevWlo w (hmemW w (Or.inr (Or.inr hwT))),
        h6fr w (hT191_M33 w hwT) (fun h => hWp1 w (hmemH w hwH) (h ▸ hp4_p1 c32b hc32b_p4))
          (fun h => hWp1 w (hmemH w hwH) (h ▸ hp4_p1 kc hkc_p4)),
        h5fr w (fun h => hL32_H w h hwH) (fun h => hWp1 w (hmemH w hwH) (h ▸ hc32_p1)) (fun h => hc10_notW (h ▸ hmemH w hwH)), hs4_eq]
      simp [hwH, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hs3_Wlo w (hmemH w hwH)]
  -- Rev Step 4: andChainKbankRev A.2.1 f rp2 clears f & block outputs!
  have hz_rp2 : AllZero rp2 sR3.basis := fun w hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [hr3fr c32 hc32_w32 (fun h => hWp1 c32 (hmemH c32 h) hc32_p1), hsR2_c32]
    · rcases List.mem_cons.mp hw with hweq | hw
      · rw [hweq, hr3fr c10 hc10_w32 (fun h => hc10_notW (hmemH c10 h)), hsR2_c10]
      · have hwrp1 : w ∈ rp1 := hperm1d.subset hw
        have hwp4 : w ∈ p4 := hrp1_p4.subset (List.mem_cons_of_mem _ hwrp1)
        have hwp1 : w ∈ p1 := hp4_p1 w hwp4
        have hnc10 : w ≠ c10 := fun h => hc10_notrp1 (h ▸ hwrp1)
        rw [hr3fr w (fun h => hWp1 w32 hwW (h ▸ hwp1)) (fun h => hWp1 w (hmemH w h) hwp1),
          hr2fr w (fun h => hWp1 w (hmemW w (Or.inl h)) hwp1) (fun h => hc32_notp4 (h ▸ hwp4)) hnc10]
        exact hz_rp1_R1 w hwrp1
  have hreloc := h3val'.relocate hrp2_A2 hz_rp2
    (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hr3fr loGe hgw (fun h => hgW (hmemH loGe h)),
          hr2fr loGe (fun h => hgW (hmemW loGe (Or.inl h))) (fun h => hgp1 (h ▸ hc32_p1)) hgc10,
          hr1fr loGe (fun h => hgW (hmemW loGe (Or.inr (Or.inl h)))) hgkc, hR0_loGe]
      · rw [hsR3_Wlo w (hmemH w hw), hs3_Wlo w (hmemH w hw)])
    (fun w hw => by
      have hwp1 := hA_perm_p1.subset (List.mem_append_left _ hw)
      have hdis := hA_outs_disj_p4 w hw
      rw [hr3fr w (fun h => hWp1 w32 hwW (h ▸ hwp1)) (fun h => hWp1 w (hmemH w h) hwp1),
        hr2fr w (fun h => hWp1 w (hmemW w (Or.inl h)) hwp1) hdis.1 (fun h => hdis.2 (h ▸ hc10_p4)),
        hr1fr w (fun h => hWp1 w (hmemW w (Or.inr (Or.inl h))) hwp1) (fun h => hdis.2 (h ▸ hkc_p4)), hR0_outs w hw])
  have hnd_HR : (f :: ((loGe :: H223) ++ (acOuts A.2.1 ++ rp2))).Nodup :=
    ((hreloc.2.append_left _).cons f).nodup_iff.mpr hnd_A
  obtain ⟨hr4perm, hr4p, hr4fr, hr4f, hr4z⟩ := andChainKbankRev_spec (loGe :: H223) f (acOuts A.2.1 ++ rp2) rp2 A.2.1
    (fun _ _ => by rw [show (loGe :: H223).length = 224 by simp [hHlen], hreloc.2.length_eq]; exact hiFits _ (by omega))
    hnd_HR sR3 mr4 hreloc.1
  set sR4 := run HR.1 mr4 sR3
  have hr4_p1 : List.Perm HR.2 p1 := (hr4perm.trans hreloc.2).trans h2perm
  have hr4f_0 : sR4.basis f = false := by
    rw [hr4f, hr3fr f hfw (fun h => hfW (hmemH f h)), hsR2_f]
    have hall : allBits (loGe :: H223) sR3.basis = allBits (loGe :: H223) s2.basis := by
      apply allBits_congr; intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hr3fr loGe hgw (fun h => hgW (hmemH loGe h)),
          hr2fr loGe (fun h => hgW (hmemW loGe (Or.inl h))) (fun h => hgp1 (h ▸ hc32_p1)) hgc10,
          hr1fr loGe (fun h => hgW (hmemW loGe (Or.inr (Or.inl h)))) hgkc, hR0_loGe,
          h3fr loGe (by simp [hfg.symm, (show loGe ∉ TL.2 from fun h => hgp1 (h2perm.subset h))])]
      · rw [hsR3_Wlo w (hmemH w hw), h2fr w (fun h => hgW (h ▸ hmemH w hw)), h1fr w (fun h => hgW (h ▸ hmemH w hw))]
    have hF_eq : allBits (loGe :: H223) s2.basis = F := by
      have := h3f; rw [h2fr f hfg, h1fr f hfg, hf0, Bool.false_xor] at this; rw [← this, hs3_f]
    rw [hall, hF_eq, Bool.xor_self]
  -- Rev Step 5: toggleLoGeBody Wlo loGe HR.2
  have hnd_LR : (loGe :: (Wlo ++ HR.2)).Nodup := ((hr4_p1.append_left Wlo).cons loGe).nodup_iff.mpr hnd_TL
  obtain ⟨hr5perm, hr5p, hr5fr, hr5g, hr5z⟩ :=
    toggleLoGeBody_spec Wlo loGe HR.2 hW (by rw [hr4_p1.length_eq]; omega) hnd_LR sR4 mr5 hr4z
  set sR5 := run LR.1 mr5 sR4
  -- Rev Step 6: [.CX w32 loGe]
  obtain ⟨hr6p, hr6fr, hr6g⟩ := runCX1 w32 loGe sR5 mr6
  set sR6 := run [.CX w32 loGe] mr6 sR5
  have hsR4_Wlo : ∀ w ∈ Wlo, sR4.basis w = s.basis w := fun w hw => by
    rw [hr4fr w (by
      have h' : w ∉ acOuts A.2.1 ++ rp2 := fun h => hWp1 w hw (h2perm.subset (hreloc.2.subset h))
      simp only [List.mem_append, not_or] at h'
      simp [(show w ≠ f from fun h => hfW (h ▸ hw)), h']),
      hsR3_Wlo w hw]
  have hsR6_loGe : sR6.basis loGe = false := by
    rw [hr6g, hr5g, hr5fr w32 hgw.symm, hsR4_Wlo w32 hwW,
      hr4fr loGe (by
        have h' : loGe ∉ acOuts A.2.1 ++ rp2 := fun h => hgp1 (h2perm.subset (hreloc.2.subset h))
        simp only [List.mem_append, not_or] at h'
        simp [hfg.symm, h']),
      hr3fr loGe hgw (fun h => hgW (hmemH loGe h)),
      hr2fr loGe (fun h => hgW (hmemW loGe (Or.inl h))) (fun h => hgp1 (h ▸ hc32_p1)) hgc10,
      hr1fr loGe (fun h => hgW (hmemW loGe (Or.inr (Or.inl h)))) hgkc, hR0_loGe,
      h3fr loGe (by simp [hfg.symm, (show loGe ∉ TL.2 from fun h => hgp1 (h2perm.subset h))]), h2g, h1g', h1fr w32 hgw.symm]
    have hL10_eq : regValue L10 sR4.basis = regValue L10 s1.basis :=
      (regValue_eq_iff _ _ _).mpr fun w hw => by
        rw [hsR4_Wlo w (by rw [hsplit]; simp [hw]), h1fr w (fun h => hgW (h ▸ by rw [hsplit]; simp [hw]))]
    have hM22_eq : allBits M22 sR4.basis = allBits M22 s1.basis :=
      allBits_congr _ _ _ fun w hw => by
        rw [hsR4_Wlo w (by rw [hsplit]; simp [hw]), h1fr w (fun h => hgW (h ▸ by rw [hsplit]; simp [hw]))]
    rw [hL10_eq, hM22_eq]
    cases s.basis w32 <;> cases (decide (2 ^ 10 ≤ regValue L10 s1.basis + 977) && allBits M22 s1.basis) <;> rfl
  have hfin_perm : List.Perm (release [f, loGe] LR.2) pool := by
    have hrel : release [f, loGe] LR.2 = loGe :: f :: LR.2 := rfl
    rw [hrel]
    exact (((hr5perm.trans hr4_p1).cons f).cons loGe).trans ((List.Perm.swap f loGe p1).trans hperm1)
  refine ⟨by rw [hr6p, hr5p, hr4p, hr3p, hr2p, hr1p], hfin_perm, ?_, ?_, ?_⟩
  · intro w hw
    have hrel : release [f, loGe] LR.2 = loGe :: f :: LR.2 := rfl
    rw [hrel] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hsR6_loGe
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [hr6fr f hfg, hr5fr f hfg, hr4f_0]
      · have hwp1 := (hr5perm.trans hr4_p1).subset hw
        rw [hr6fr w (fun h => hgp1 (h ▸ hwp1)), hr5z w hw]
  · exact (regValue_eq_iff Wlo sR6.basis s.basis).mpr fun w hw => by
      rw [hr6fr w (fun h => hgW (h ▸ hw)), hr5fr w (fun h => hgW (h ▸ hw)), hsR4_Wlo w hw]
  · intro q hq
    have hqW : q ∉ Wlo := fun h => hq (List.mem_append_left _ h)
    have hqP : q ∉ pool := fun h => hq (List.mem_append_right _ h)
    have hqf : q ≠ f := fun h => hqP (hperm1.subset (by simp [h]))
    have hqg : q ≠ loGe := fun h => hqP (hperm1.subset (by simp [h]))
    have hqp1 : q ∉ p1 := fun h => hqP (hperm1.subset (by simp [h]))
    rw [hr6fr q hqg, hr5fr q hqg,
      hr4fr q (by
        have h' : q ∉ acOuts A.2.1 ++ rp2 := fun h => hqp1 (h2perm.subset (hreloc.2.subset h))
        simp only [List.mem_append, not_or] at h'
        simp [hqf, h']),
      hr3fr q (fun h => hqW (h ▸ hwW)) (fun h => hqW (hmemH q h)),
      hr2fr q (fun h => hqW (hmemW q (Or.inl h))) (fun h => hqp1 (h ▸ hc32_p1)) (fun h => hqp1 (h ▸ hp4_p1 c10 hc10_p4)),
      hr1fr q (fun h => hqW (hmemW q (Or.inr (Or.inl h)))) (fun h => hqp1 (h ▸ hp4_p1 kc hkc_p4))]
end ECDSAAdd.Entrant.W4_Toom4_Sem56
end

