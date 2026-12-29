import ShorECDLP.Submission.Entrant.SQCSTRK

set_option Elab.async false

/-!
# `SQCSTRKOpt.lean`: Increment 1.2 Optimized `SQC_STRK` Squarer (`29,574 + 157*g` Tof, `badMult = 158`)

Upgrades the three dominant overhead terms of `SQCSTRK.sqcStrkCoreSub` (`30,660 + 197*g`, `badMult = 198`)
at `g ≤ 26` (`33,656` Tof at `g = 26`, `-3,495` Tof/win vs `37,151`, `badMult = 158`):
1. `8 × leaf1Wrap`: computes `D = (~lo32) ++ dHi = (2^62 - 1) + (B - 1) * pa` in `61` Tof fwd / `0` rev,
   collapsing `6` folds → `3` folds of `D` and replacing `leaf1ExtraWrap` with `leaf1ExtraWrapD`
   (`foldWrapped32 .none` + 95-Tof `mul977Oop`). Saves `61 + 3*g` Tof & `3` guards per call (`-1,112` Tof at `g = 26`).
2. `8 × leaf2(none)`: replaces `limbSum2` with zero-hold `addOopPad` (`+32` wires) and computes 96-bit `D`
   in `63` Tof fwd / `0` rev, collapsing `4` folds → `2` folds of `D`. Saves `2*g - 1` Tof & `2` guards per call (`-408` Tof at `g = 26`).
3. `6 × leafSeq(m = 34)`: replaces 6-adder sequential `limbSumSeq` (`198` Tof) with 3-adder out-of-place
   binary tree (`97` Tof fwd / `0` rev) + zero-zpad `foldManyPad`. Saves `101` Tof per call (`-606` Tof).
All pure public `~lo32`/`~hi` shifts are absorbed into `secpCPtriOpt` (`0` Tof).
-/

namespace ShorECDLP.Entrant.SQCSTRKOpt
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.BalancedInverse ECDSAAdd.Baselines ECDSAAdd.Challenge
open ShorECDLP.Entrant.SQCSTRK
open Instr
open scoped Classical
noncomputable section

attribute [local irreducible] addKeep subKept ptriLeafFwd ptriLeafRev redc16Fwd redc16Inv
  foldWindowed foldMany xorConstBits limbSum2Fwd limbSum2Rev limbSumSeqAdd limbSumSeqSub
  mul977KeepN mul977UnkeepN subKeep2xFwd subKeep2xRev foldWrapped32
  leafCoreProg leaf1ExtraWrap leaf2ExtraWrap leaf1WrapProg leaf2WrapProg

local instance : NeZero ECDSAAdd.p := ⟨by norm_num [ECDSAAdd.p]⟩

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 600
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

-- ============================================================================
-- SECTION 1: `andFwd`/`andRev` & UNIFIED `addOopPad`/`eraseOopPad`
-- ============================================================================

def andFwd (a b t : Wire) : Program := [CCX a b t]
def andRev (a b t : Wire) : Program := [Instr.measureX t [] [Correction.CZ a b]]

private theorem notRegister_val (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    (run (notRegister r) m s).phase = s.phase ∧
    (∀ w, w ∉ r → (run (notRegister r) m s).basis w = s.basis w) ∧
    regValue r (run (notRegister r) m s).basis = 2 ^ r.length - 1 - regValue r s.basis := by
  have h1 := notRegister_correct r hnd s m
  have h2 := notRegister_spec r hnd (regValue r s.basis) s m rfl
  refine ⟨by rw [h1], fun w hw => by rw [h1]; simp [hw], h2.2⟩

private theorem notRegister_basis_mem (r : List Wire) (hnd : r.Nodup) (u : Wire) (hu : u ∈ r) (s : State) (m : List Bool) :
    (run (notRegister r) m s).basis u = !s.basis u := by
  rw [notRegister_correct r hnd s m]; simp [hu]


private theorem notRegister_wires_sub (r : List Wire) : ECDSAAdd.wires (notRegister r) ⊆ r.toFinset := by
  intro w hw
  induction r with
  | nil => simp [notRegister, ECDSAAdd.wires] at hw
  | cons d ds ih =>
    simp [notRegister, ECDSAAdd.wires, Instr.wires] at hw
    rcases hw with rfl | h'
    · exact List.mem_toFinset.mpr List.mem_cons_self
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih h')))

private theorem notRegister_phys (r : List Wire) : GatePhysical (notRegister r) := by
  intro i hi
  simp [notRegister] at hi
  rcases hi with ⟨w, _, rfl⟩
  trivial

attribute [local irreducible] notRegister copyRegister

private theorem regValue_nil (b : Wire → Bool) : regValue [] b = 0 := rfl

private theorem regValue_cons (w : Wire) (ws : List Wire) (b : Wire → Bool) :
    regValue (w :: ws) b = (b w).toNat + 2 * regValue ws b := by
  cases h : b w <;> simp [regValue, h]

private theorem regValue_one (w : Wire) (b : Wire → Bool) : regValue [w] b = (b w).toNat := by
  cases h : b w <;> simp [regValue, h]

private theorem run_meas_zero_irrel (p : Program) (s : State) (m1 m2 : List Bool)
    (hm : measurementCount p = 0) : run p m1 s = run p m2 s := by
  induction p generalizing s m1 m2 with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | X t => exact ih _ m1 m2 hm
    | CX c t => exact ih _ m1 m2 hm
    | CCX a b t => exact ih _ m1 m2 hm
    | measureX t c₀ c₁ => simp [measurementCount] at hm

private theorem secpC_fp_eq : ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = (secpC : ECDSAAdd.Fp) := by
  have h := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) secp_p_add_c
  simp only [Nat.cast_add, ZMod.natCast_self, zero_add] at h
  exact h.symm

private theorem run_append2 (p1 p2 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2, run (p1 ++ p2) m s = run p2 m2 (run p1 m1 s) := by
  simp only [run_append]; exact ⟨_, _, rfl⟩

private theorem run_append3 (p1 p2 p3 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3, run (p1 ++ p2 ++ p3) m s = run p3 m3 (run p2 m2 (run p1 m1 s)) := by
  simp only [run_append]; exact ⟨_, _, _, rfl⟩

private theorem run_append4 (p1 p2 p3 p4 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4, run (p1 ++ p2 ++ p3 ++ p4) m s = run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))) := by
  simp only [run_append]; exact ⟨_, _, _, _, rfl⟩

private theorem run_append5 (p1 p2 p3 p4 p5 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5, run (p1 ++ p2 ++ p3 ++ p4 ++ p5) m s =
      run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, rfl⟩

private theorem run_append6 (p1 p2 p3 p4 p5 p6 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) m s =
      run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, rfl⟩

private theorem run_append7 (p1 p2 p3 p4 p5 p6 p7 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7) m s =
      run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, rfl⟩

private theorem run_append8 (p1 p2 p3 p4 p5 p6 p7 p8 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8) m s =
      run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, rfl⟩

private theorem run_append9 (p1 p2 p3 p4 p5 p6 p7 p8 p9 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9) m s =
      run p9 m9 (run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private theorem run_append11 (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11) m s =
      run p11 m11 (run p10 m10 (run p9 m9 (run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩

private theorem basis_eq_of_regValue_eq (r : List Wire) (b1 b2 : Wire → Bool)
    (heq : regValue r b1 = regValue r b2) : ∀ w ∈ r, b1 w = b2 w := by
  induction r with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    rw [regValue_cons, regValue_cons] at heq
    have hbx : (b1 x).toNat = (b2 x).toNat := by cases h1 : b1 x <;> cases h2 : b2 x <;> simp [h1, h2] at heq ⊢ <;> omega
    have hbx' : b1 x = b2 x := by cases h1 : b1 x <;> cases h2 : b2 x <;> simp [h1, h2] at hbx ⊢
    have htl : regValue xs b1 = regValue xs b2 := by omega
    intro w hw; rcases List.mem_cons.mp hw with rfl | hm
    · exact hbx'
    · exact ih htl w hm

private theorem regValue_all_false (r : List Wire) (b : Wire → Bool) (h0 : ∀ u ∈ r, b u = false) :
    regValue r b = 0 := by
  induction r with
  | nil => rfl
  | cons x xs ih => rw [regValue_cons, h0 x List.mem_cons_self, ih (fun u hu => h0 u (List.mem_cons_of_mem _ hu))]; rfl

private theorem all_false_of_regValue_zero (r : List Wire) (b : Wire → Bool) (h0 : regValue r b = 0) :
    ∀ u ∈ r, b u = false := by
  have hz : regValue r (fun _ => false) = 0 := regValue_all_false r (fun _ => false) (fun _ _ => rfl)
  exact basis_eq_of_regValue_eq r b (fun _ => false) (h0.trans hz.symm)

private theorem copyRegister_none_zero (src dst : List Wire) (hlen : src.length = dst.length)
    (hnd : (src ++ dst).Nodup) (s : State) (m : List Bool) (hd0 : ∀ u ∈ dst, s.basis u = false) :
    let t := run (copyRegister none src dst) m s
    t.phase = s.phase ∧ (∀ w, w ∉ dst → t.basis w = s.basis w) ∧ regValue dst t.basis = regValue src s.basis := by
  have h := copyRegister_correct none src dst hlen hnd (by simp) s m
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, regValue_all_false dst s.basis hd0]; simp [copyValue]

private theorem copyRegister_none_uncompute (src dst : List Wire) (hlen : src.length = dst.length)
    (hnd : (src ++ dst).Nodup) (s : State) (m : List Bool) (heq : regValue dst s.basis = regValue src s.basis) :
    let t := run (copyRegister none src dst) m s
    t.phase = s.phase ∧ (∀ w, w ∉ dst → t.basis w = s.basis w) ∧ (∀ u ∈ dst, t.basis u = false) := by
  have h := copyRegister_correct none src dst hlen hnd (by simp) s m
  refine ⟨h.1, h.2.1, all_false_of_regValue_zero dst _ ?_⟩
  rw [h.2.2, heq]; simp [copyValue]



private theorem run_append10 (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10) m s =
      run p10 m10 (run p9 m9 (run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

private theorem run_append13 (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13,
      run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++ p11 ++ p12 ++ p13) m s =
        run p13 m13 (run p12 m12 (run p11 m11 (run p10 m10 (run p9 m9 (run p8 m8 (run p7 m7
          (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

private theorem nodup_of_append_left {A B : List Wire} (h : (A ++ B).Nodup) : A.Nodup :=
  (List.nodup_append.mp h).1

private theorem nodup_of_append_right {A B : List Wire} (h : (A ++ B).Nodup) : B.Nodup :=
  (List.nodup_append.mp h).2.1

private theorem disj_of_append {A B : List Wire} (h : (A ++ B).Nodup) : ∀ u ∈ A, u ∉ B :=
  fun u hu hm => (List.nodup_append.mp h).2.2 u hu u hm rfl

private theorem disj_symm {A B : List Wire} (h : ∀ u ∈ A, u ∉ B) : ∀ u ∈ B, u ∉ A :=
  fun u hb ha => h u ha hb

private theorem nodup_append2 {A B : List Wire} (hA : A.Nodup) (hB : B.Nodup)
    (hAB : ∀ u ∈ A, u ∉ B) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA, hB, fun a ha b hb heq => hAB a ha (heq ▸ hb)⟩

private theorem nodup_append3 {A B C : List Wire} (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (hAB : ∀ u ∈ A, u ∉ B) (hAC : ∀ u ∈ A, u ∉ C) (hBC : ∀ u ∈ B, u ∉ C) :
    (A ++ B ++ C).Nodup :=
  nodup_append2 (nodup_append2 hA hB hAB) hC (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hAC u h
    · exact hBC u h)

private theorem slice_nodup {L : List Wire} (hnd : L.Nodup) (a n : Nat) : ((L.drop a).take n).Nodup :=
  (hnd.sublist (List.drop_sublist a L)).sublist (List.take_sublist n _)

private theorem slice_sub {L : List Wire} (a n : Nat) : ∀ u ∈ (L.drop a).take n, u ∈ L :=
  fun _ hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)

private theorem work_slice_disj {L : List Wire} (hnd : L.Nodup) {a1 n1 a2 n2 : Nat}
    (hsep : a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1) :
    ∀ u ∈ (L.drop a1).take n1, u ∉ (L.drop a2).take n2 := by
  intro u h1 h2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h2
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hi hj
  simp only [List.getElem_take, List.getElem_drop] at he
  have heq : a1 + i = a2 + j := (List.Nodup.getElem_inj_iff hnd).mp he.symm
  omega

private theorem work_take_disj {L : List Wire} (hnd : L.Nodup) {n1 a2 n2 : Nat}
    (hsep : n1 ≤ a2) : ∀ u ∈ L.take n1, u ∉ (L.drop a2).take n2 := by
  simpa using work_slice_disj hnd (a1 := 0) (n1 := n1) (a2 := a2) (n2 := n2) (Or.inl (by omega))

private theorem slice_disj_drop {L : List Wire} (hnd : L.Nodup) {a1 n1 a2 : Nat}
    (hsep : a1 + n1 ≤ a2) : ∀ u ∈ (L.drop a1).take n1, u ∉ L.drop a2 := by
  intro u h1 h2
  have h2' : u ∈ (L.drop a2).take L.length := by rwa [List.take_of_length_le (by simp)]
  exact work_slice_disj hnd (Or.inl hsep) u h1 h2'

theorem andFwd_counts (a b t : Wire) :
    toffoliCount (andFwd a b t) = 1 ∧ measurementCount (andFwd a b t) = 0 ∧ gateSlots (andFwd a b t) = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem andRev_counts (a b t : Wire) :
    toffoliCount (andRev a b t) = 0 ∧ measurementCount (andRev a b t) = 1 ∧ gateSlots (andRev a b t) = 2 :=
  ⟨rfl, rfl, rfl⟩

theorem andFwd_wires (a b t : Wire) : ECDSAAdd.wires (andFwd a b t) = {a, b, t} := by
  ext w; simp [andFwd, ECDSAAdd.wires, Instr.wires]

theorem andRev_wires (a b t : Wire) : ECDSAAdd.wires (andRev a b t) = {a, b, t} := by
  ext w; simp [andRev, ECDSAAdd.wires, Instr.wires, correctionWires]; tauto

theorem andFwd_physical (a b t : Wire) (hat : a ≠ t) (hbt : b ≠ t) : GatePhysical (andFwd a b t) := by
  intro i hi; simp [andFwd] at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hat, hbt]

theorem andRev_physical (a b t : Wire) : GatePhysical (andRev a b t) := by
  intro i hi; simp [andRev] at hi; subst hi; trivial

theorem andFwd_correct (a b t : Wire) (s : State) (m : List Bool) :
    run (andFwd a b t) m s = ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩ := by
  simp [andFwd, run]

theorem andRev_correct (a b t : Wire) (ha : a ≠ t) (hb : b ≠ t) (s : State)
    (ht : s.basis t = (s.basis a && s.basis b)) (m : List Bool) :
    run (andRev a b t) m s = ⟨s.phase, writeBit s.basis t false⟩ := by
  simp only [andRev, run]
  cases hm : m.headD false <;> simp [measureAndCorrect, correct, writeBit, ha, hb, ht]

/-- Unified out-of-place ripple adder (`a.length ≤ b.length`, `1 ≤ b.length`, `out.length = b.length + cout.toNat`).
    Starts with `out[0]` holding `cin` and `out.drop 1` all `false`.
    Writes exact `(a + b + cin) % 2^out.length` into `out` in `b.length - (!cout).toNat` Toffolis, `0` measurements, `0` ancillas! -/
def addOopPad (cout : Bool) : List Wire → List Wire → List Wire → Program
  | [], [], [_] => []
  | [a0], [b0], [cin] => if cout then [] else [CX a0 cin, CX b0 cin]
  | [], [b0], [cin] => if cout then [] else [CX b0 cin]
  | a0 :: as, b0 :: bs, cin :: c :: cs =>
      majority a0 b0 cin c ++ addOopPad cout as bs (c :: cs) ++ [CX a0 cin, CX b0 cin]
  | [], b0 :: bs, cin :: c :: cs =>
      andFwd b0 cin c ++ addOopPad cout [] bs (c :: cs) ++ [CX b0 cin]
  | _, _, _ => []

/-- Exact `0`-Toffoli inverse of `addOopPad` (`b.length - (!cout).toNat` measurements). -/
def eraseOopPad (cout : Bool) : List Wire → List Wire → List Wire → Program
  | [], [], [_] => []
  | [a0], [b0], [cin] => if cout then [] else [CX b0 cin, CX a0 cin]
  | [], [b0], [cin] => if cout then [] else [CX b0 cin]
  | a0 :: as, b0 :: bs, cin :: c :: cs =>
      [CX b0 cin, CX a0 cin] ++ eraseOopPad cout as bs (c :: cs) ++ eraseCarry a0 b0 cin c
  | [], b0 :: bs, cin :: c :: cs =>
      [CX b0 cin] ++ eraseOopPad cout [] bs (c :: cs) ++ andRev b0 cin c
  | _, _, _ => []

theorem addOopPad_counts (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true) :
    toffoliCount (addOopPad cout a b out) = b.length - (if cout then 0 else 1) ∧
    measurementCount (addOopPad cout a b out) = 0 ∧
    gateSlots (addOopPad cout a b out) ≤ 8 * b.length := by
  induction b generalizing a out with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
    subst ha
    have hc : cout = true := by cases cout <;> simp_all
    subst hc
    cases out with
    | nil => simp at ho
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
      subst hxs; simp [addOopPad, toffoliCount, measurementCount, gateSlots]
  | cons b0 bs ih =>
    cases out with
    | nil => simp only [List.length_nil, List.length_cons] at ho; omega
    | cons cin rest =>
      cases rest with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; omega))
        have hc : cout = false := by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; try omega); rfl
        subst hbs; subst hc
        cases a with
        | nil => simp [addOopPad, toffoliCount, measurementCount, gateSlots, instructionSlots]
        | cons a0 as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
          subst has; simp [addOopPad, toffoliCount, measurementCount, gateSlots, instructionSlots]
      | cons c cs =>
        have hlen_bs : 1 ≤ bs.length ∨ cout = true := by
          cases cout <;> (simp at ho ⊢; try omega)
        cases a with
        | nil =>
          have h := ih [] (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
          have h1 : toffoliCount [CX b0 cin] = 0 ∧ measurementCount [CX b0 cin] = 0 ∧ gateSlots [CX b0 cin] = 1 := ⟨rfl, rfl, rfl⟩
          simp only [addOopPad, toffoliCount_append, measurementCount_append, gateSlots_append,
            (andFwd_counts b0 cin c).1, (andFwd_counts b0 cin c).2.1, (andFwd_counts b0 cin c).2.2,
            h1.1, h1.2.1, h1.2.2, h.1, h.2.1, List.length_cons]
          cases cout <;> simp at ho hlen_bs ⊢ <;> omega
        | cons a0 as =>
          have h := ih as (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
          have h1 : toffoliCount [CX a0 cin, CX b0 cin] = 0 ∧ measurementCount [CX a0 cin, CX b0 cin] = 0 ∧ gateSlots [CX a0 cin, CX b0 cin] = 2 := ⟨rfl, rfl, rfl⟩
          have hm1 : toffoliCount (majority a0 b0 cin c) = 1 := rfl
          have hm2 : measurementCount (majority a0 b0 cin c) = 0 := rfl
          simp only [addOopPad, toffoliCount_append, measurementCount_append, gateSlots_append,
            hm1, hm2, majority_gateSlots, h1.1, h1.2.1, h1.2.2, h.1, h.2.1, List.length_cons]
          cases cout <;> simp at ho hlen_bs ⊢ <;> omega

theorem eraseOopPad_counts (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true) :
    toffoliCount (eraseOopPad cout a b out) = 0 ∧
    measurementCount (eraseOopPad cout a b out) = b.length - (if cout then 0 else 1) ∧
    gateSlots (eraseOopPad cout a b out) ≤ 6 * b.length := by
  induction b generalizing a out with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
    subst ha
    have hc : cout = true := by cases cout <;> simp_all
    subst hc
    cases out with
    | nil => simp at ho
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
      subst hxs; simp [eraseOopPad, toffoliCount, measurementCount, gateSlots]
  | cons b0 bs ih =>
    cases out with
    | nil => simp only [List.length_nil, List.length_cons] at ho; omega
    | cons cin rest =>
      cases rest with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; omega))
        have hc : cout = false := by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; try omega); rfl
        subst hbs; subst hc
        cases a with
        | nil => simp [eraseOopPad, toffoliCount, measurementCount, gateSlots, instructionSlots]
        | cons a0 as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
          subst has; simp [eraseOopPad, toffoliCount, measurementCount, gateSlots, instructionSlots]
      | cons c cs =>
        have hlen_bs : 1 ≤ bs.length ∨ cout = true := by
          cases cout <;> (simp at ho ⊢; try omega)
        cases a with
        | nil =>
          have h := ih [] (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
          have h1 : toffoliCount [CX b0 cin] = 0 ∧ measurementCount [CX b0 cin] = 0 ∧ gateSlots [CX b0 cin] = 1 := ⟨rfl, rfl, rfl⟩
          simp only [eraseOopPad, toffoliCount_append, measurementCount_append, gateSlots_append,
            (andRev_counts b0 cin c).1, (andRev_counts b0 cin c).2.1, (andRev_counts b0 cin c).2.2,
            h1.1, h1.2.1, h1.2.2, h.1, h.2.1, List.length_cons]
          cases cout <;> simp at ho hlen_bs ⊢ <;> omega
        | cons a0 as =>
          have h := ih as (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
          have h1 : toffoliCount [CX b0 cin, CX a0 cin] = 0 ∧ measurementCount [CX b0 cin, CX a0 cin] = 0 ∧ gateSlots [CX b0 cin, CX a0 cin] = 2 := ⟨rfl, rfl, rfl⟩
          have he1 : toffoliCount (eraseCarry a0 b0 cin c) = 0 := rfl
          have he2 : measurementCount (eraseCarry a0 b0 cin c) = 1 := rfl
          simp only [eraseOopPad, toffoliCount_append, measurementCount_append, gateSlots_append,
            he1, he2, eraseCarry_gateSlots, h1.1, h1.2.1, h1.2.2, h.1, h.2.1, List.length_cons]
          cases cout <;> simp at ho hlen_bs ⊢ <;> omega

/-- Convenience constructor for `addOopPad` wire conditions from `(a ++ b ++ out).Nodup`. -/
private theorem oop_conds_of_nodup {a b out : List Wire} (hab : a.length ≤ b.length) (hnd : (a ++ b ++ out).Nodup) :
    (∀ u ∈ a, u ∉ out) ∧ (∀ u ∈ b, u ∉ out) ∧ out.Nodup ∧ (∀ i (hi : i < a.length), a[i] ≠ b[i]'(by omega)) := by
  have hcnt := List.nodup_iff_count.mp hnd
  refine ⟨fun u hu hm => ?_, fun u hu hm => ?_, ?_, fun i hi heq => ?_⟩
  · have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  · have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  · have := hcnt a[i]; have p1 := List.count_pos_iff.mpr (List.getElem_mem hi)
    have p2 := List.count_pos_iff.mpr (heq ▸ List.getElem_mem (show i < b.length by omega))
    simp only [List.count_append] at this; omega

theorem addOopPad_props (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (ha_disj : ∀ u ∈ a, u ∉ out) (hb_disj : ∀ u ∈ b, u ∉ out) (ho_nd : out.Nodup)
    (hab_ne : ∀ i (hi : i < a.length), a[i] ≠ b[i]'(by omega)) :
    ECDSAAdd.wires (addOopPad cout a b out) ⊆ (a ++ b ++ out).toFinset ∧
    GatePhysical (addOopPad cout a b out) := by
  induction b generalizing a out with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
    subst ha
    have hc : cout = true := by cases cout <;> simp_all
    subst hc
    cases out with
    | nil => simp at ho
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
      subst hxs; exact ⟨by simp [addOopPad, ECDSAAdd.wires], by intro i hi; simp [addOopPad] at hi⟩
  | cons b0 bs ih =>
    cases out with
    | nil => simp only [List.length_nil, List.length_cons] at ho; omega
    | cons cin rest =>
      have hbc : b0 ≠ cin := fun e => hb_disj b0 List.mem_cons_self (e ▸ List.mem_cons_self)
      cases rest with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; omega))
        have hc : cout = false := by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; try omega); rfl
        subst hbs; subst hc
        cases a with
        | nil =>
          refine ⟨fun w hw => ?_, fun i hi => ?_⟩
          · simp [addOopPad, ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
          · simp [addOopPad] at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hbc]
        | cons a0 as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
          subst has
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          refine ⟨fun w hw => ?_, fun i hi => ?_⟩
          · simp [addOopPad, ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
          · simp [addOopPad] at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hac, hbc]
      | cons c cs =>
        have hlen_bs : 1 ≤ bs.length ∨ cout = true := by cases cout <;> (simp at ho ⊢; try omega)
        have ⟨hcin_not_sub, ho_sub⟩ := List.nodup_cons.mp ho_nd
        have hcc2 : cin ≠ c := fun e => hcin_not_sub (e ▸ List.mem_cons_self)
        have hbc2 : b0 ≠ c := fun e => hb_disj b0 List.mem_cons_self (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
        cases a with
        | nil =>
          have h := ih [] (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
            (fun _ h => by cases h) (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simp at hi)
          refine ⟨fun w hw => ?_, ?_⟩
          · simp only [addOopPad, wires_append, Finset.mem_union] at hw
            rcases hw with (hw | hw) | hw
            · rw [andFwd_wires] at hw; simp at hw ⊢; tauto
            · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢; tauto
            · simp [ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
          · simp only [addOopPad, gatePhysical_append]
            refine ⟨⟨andFwd_physical b0 cin c hbc2 hcc2, h.2⟩, fun i hi => ?_⟩
            simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hbc]
        | cons a0 as =>
          have h := ih as (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
            (fun u hu hm => ha_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simpa using hab_ne (i + 1) (by simp; omega))
          have hab0 : a0 ≠ b0 := hab_ne 0 (by simp)
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          have hac2 : a0 ≠ c := fun e => ha_disj a0 List.mem_cons_self (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
          have hmaj_nd : [a0, b0, cin, c].Nodup := by
            simp [List.nodup_cons, hab0, hac, hac2, hbc, hbc2, hcc2]
          refine ⟨fun w hw => ?_, ?_⟩
          · simp only [addOopPad, wires_append, Finset.mem_union] at hw
            rcases hw with (hw | hw) | hw
            · simp [majority, ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_append, List.mem_cons]; tauto
            · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢; tauto
            · simp [ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_append, List.mem_cons]; tauto
          · simp only [addOopPad, gatePhysical_append]
            refine ⟨⟨majority_physical a0 b0 cin c hmaj_nd, h.2⟩, fun i hi => ?_⟩
            simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hac, hbc]

theorem eraseOopPad_props (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (ha_disj : ∀ u ∈ a, u ∉ out) (hb_disj : ∀ u ∈ b, u ∉ out) (ho_nd : out.Nodup)
    (hab_ne : ∀ i (hi : i < a.length), a[i] ≠ b[i]'(by omega)) :
    ECDSAAdd.wires (eraseOopPad cout a b out) ⊆ (a ++ b ++ out).toFinset ∧
    GatePhysical (eraseOopPad cout a b out) := by
  induction b generalizing a out with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
    subst ha
    have hc : cout = true := by cases cout <;> simp_all
    subst hc
    cases out with
    | nil => simp at ho
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
      subst hxs; exact ⟨by simp [eraseOopPad, ECDSAAdd.wires], by intro i hi; simp [eraseOopPad] at hi⟩
  | cons b0 bs ih =>
    cases out with
    | nil => simp only [List.length_nil, List.length_cons] at ho; omega
    | cons cin rest =>
      have hbc : b0 ≠ cin := fun e => hb_disj b0 List.mem_cons_self (e ▸ List.mem_cons_self)
      cases rest with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; omega))
        have hc : cout = false := by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; try omega); rfl
        subst hbs; subst hc
        cases a with
        | nil =>
          refine ⟨fun w hw => ?_, fun i hi => ?_⟩
          · simp [eraseOopPad, ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
          · simp [eraseOopPad] at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hbc]
        | cons a0 as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
          subst has
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          refine ⟨fun w hw => ?_, fun i hi => ?_⟩
          · simp [eraseOopPad, ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
          · simp [eraseOopPad] at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hac, hbc]
      | cons c cs =>
        have hlen_bs : 1 ≤ bs.length ∨ cout = true := by cases cout <;> (simp at ho ⊢; try omega)
        have ⟨_, ho_sub⟩ := List.nodup_cons.mp ho_nd
        cases a with
        | nil =>
          have h := ih [] (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
            (fun _ h => by cases h) (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simp at hi)
          refine ⟨fun w hw => ?_, ?_⟩
          · simp only [eraseOopPad, wires_append, Finset.mem_union] at hw
            rcases hw with (hw | hw) | hw
            · simp [ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
            · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢; tauto
            · rw [andRev_wires] at hw; simp at hw ⊢; tauto
          · simp only [eraseOopPad, gatePhysical_append]
            refine ⟨⟨fun i hi => ?_, h.2⟩, andRev_physical b0 cin c⟩
            simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hbc]
        | cons a0 as =>
          have h := ih as (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
            (fun u hu hm => ha_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simpa using hab_ne (i + 1) (by simp; omega))
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          refine ⟨fun w hw => ?_, ?_⟩
          · simp only [eraseOopPad, wires_append, Finset.mem_union] at hw
            rcases hw with (hw | hw) | hw
            · simp [ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_append, List.mem_cons]; tauto
            · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢; tauto
            · rw [eraseCarry_wires] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons]; tauto
          · simp only [eraseOopPad, gatePhysical_append]
            refine ⟨⟨fun i hi => ?_, h.2⟩, eraseCarry_physical a0 b0 cin c⟩
            simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hac, hbc]

private theorem add_bit_mod_step (a b cin : Bool) (A B : Nat) (k : Nat) :
    ((a ^^ b ^^ cin).toNat + 2 * ((A + B + (carryBit a b cin).toNat) % 2 ^ k)) =
      ((a.toNat + 2 * A) + (b.toNat + 2 * B) + cin.toNat) % 2 ^ (k + 1) := by
  have h1 : (a.toNat + b.toNat + cin.toNat) = (a ^^ b ^^ cin).toNat + 2 * (carryBit a b cin).toNat := by
    cases a <;> cases b <;> cases cin <;> decide
  have h2 : (a.toNat + 2 * A) + (b.toNat + 2 * B) + cin.toNat =
      (a ^^ b ^^ cin).toNat + 2 * (A + B + (carryBit a b cin).toNat) := by omega
  rw [h2, pow_succ']
  have hbit : (a ^^ b ^^ cin).toNat < 2 := by cases (a ^^ b ^^ cin) <;> decide
  have hdiv := Nat.div_add_mod (A + B + (carryBit a b cin).toNat) (2 ^ k)
  have hlt := Nat.mod_lt (A + B + (carryBit a b cin).toNat) (Nat.two_pow_pos k)
  have hmul : (a ^^ b ^^ cin).toNat + 2 * (A + B + (carryBit a b cin).toNat) =
      ((a ^^ b ^^ cin).toNat + 2 * ((A + B + (carryBit a b cin).toNat) % 2 ^ k)) +
      (2 * 2 ^ k) * ((A + B + (carryBit a b cin).toNat) / 2 ^ k) := by
    conv_lhs => rw [← hdiv]
    ring
  conv_rhs => rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem add_bit_mod_step_zero (b cin : Bool) (B : Nat) (k : Nat) :
    ((b ^^ cin).toNat + 2 * ((B + (b && cin).toNat) % 2 ^ k)) =
      ((b.toNat + 2 * B) + cin.toNat) % 2 ^ (k + 1) := by
  have h := add_bit_mod_step false b cin 0 B k
  have hc : carryBit false b cin = (b && cin) := by cases b <;> cases cin <;> decide
  simpa [hc] using h

theorem addOopPad_correct (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (ha_disj : ∀ u ∈ a, u ∉ out) (hb_disj : ∀ u ∈ b, u ∉ out) (ho_nd : out.Nodup)
    (hab_ne : ∀ i (hi : i < a.length), a[i] ≠ b[i]'(by omega))
    (s : State) (m : List Bool)
    (ho0 : ∀ u ∈ out.drop 1, s.basis u = false) :
    let t := run (addOopPad cout a b out) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ out → t.basis w = s.basis w) ∧
    regValue out t.basis = (regValue a s.basis + regValue b s.basis + (s.basis (out.headD 0)).toNat) % 2 ^ out.length := by
  induction b generalizing a out s m with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
    subst ha
    have hc : cout = true := by cases cout <;> simp_all
    subst hc
    cases out with
    | nil => simp at ho
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
      subst hxs
      have hlt : (s.basis x).toNat < 2 := by cases s.basis x <;> decide
      refine ⟨rfl, fun _ _ => rfl, ?_⟩
      simp only [addOopPad, run, regValue_one, regValue_nil, List.headD, List.length_singleton, pow_one, Nat.zero_add, Nat.mod_eq_of_lt hlt]
  | cons b0 bs ih =>
    cases out with
    | nil => simp only [List.length_nil, List.length_cons] at ho; omega
    | cons cin rest =>
      have hbc : b0 ≠ cin := fun e => hb_disj b0 List.mem_cons_self (e ▸ List.mem_cons_self)
      cases rest with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; omega))
        have hc : cout = false := by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; try omega); rfl
        subst hbs; subst hc
        cases a with
        | nil =>
          refine ⟨by simp [addOopPad, run], fun w hw => by simp [addOopPad, run, writeBit, Function.update, show w ≠ cin from by simpa using hw], ?_⟩
          simp only [addOopPad, Bool.false_eq_true, ↓reduceIte, run, regValue_one, List.headD, List.length_singleton, pow_one, writeBit, Function.update_self, Nat.zero_add]; change _ = (0 + (s.basis b0).toNat + (s.basis cin).toNat) % 2; cases s.basis b0 <;> cases s.basis cin <;> decide
        | cons a0 as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
          subst has
          refine ⟨by simp [addOopPad, run], fun w hw => by simp [addOopPad, run, writeBit, Function.update, show w ≠ cin from by simpa using hw], ?_⟩
          simp only [addOopPad, Bool.false_eq_true, ↓reduceIte, run, regValue_one, List.headD, List.length_singleton, pow_one, writeBit, Function.update_self, Function.update_of_ne hbc]; cases s.basis a0 <;> cases s.basis b0 <;> cases s.basis cin <;> decide
      | cons c cs =>
        have hlen_bs : 1 ≤ bs.length ∨ cout = true := by cases cout <;> (simp at ho ⊢; try omega)
        have ⟨hcin_not_sub, ho_sub⟩ := List.nodup_cons.mp ho_nd
        have ⟨hc_not_cs, _⟩ := List.nodup_cons.mp ho_sub
        have hc0 : s.basis c = false := ho0 c (by simp)
        have hcs0 : ∀ u ∈ cs, s.basis u = false := fun u hu => ho0 u (by simp [hu])
        have hcc2 : cin ≠ c := fun e => hcin_not_sub (e ▸ List.mem_cons_self)
        have hbc2 : b0 ≠ c := fun e => hb_disj b0 List.mem_cons_self (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
        have hb0_not_sub : b0 ∉ c :: cs := fun hm => hb_disj b0 List.mem_cons_self (List.mem_cons_of_mem _ hm)
        cases a with
        | nil =>
          simp only [addOopPad]
          obtain ⟨m1, m2, m3, hm_eq⟩ := run_append3 (andFwd b0 cin c) (addOopPad cout [] bs (c :: cs)) [CX b0 cin] m s
          rw [hm_eq]
          set s1 := run (andFwd b0 cin c) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis c (s.basis b0 && s.basis cin)⟩ := by
            dsimp only [s1]; rw [andFwd_correct, hc0, Bool.false_xor]
          have hrec := ih [] (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
            (fun _ h => by cases h) (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simp at hi) s1 m2 (fun u hu => by
              rw [hs1]; have huc : u ≠ c := fun e => hc_not_cs (e ▸ hu)
              simp [writeBit, Function.update, huc, hcs0 u hu])
          set s2 := run (addOopPad cout [] bs (c :: cs)) m2 s1
          have hs2_b0 : s2.basis b0 = s.basis b0 := by rw [hrec.2.1 b0 hb0_not_sub, hs1]; simp [writeBit, Function.update, hbc2]
          have hs2_cin : s2.basis cin = s.basis cin := by rw [hrec.2.1 cin hcin_not_sub, hs1]; simp [writeBit, Function.update, hcc2]
          have hs1_bs : regValue bs s1.basis = regValue bs s.basis := regValue_congr _ _ _ (fun u hu => by
            rw [hs1]; have huc : u ≠ c := fun e => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
            simp [writeBit, Function.update, huc])
          have hs1_c : s1.basis c = (s.basis b0 && s.basis cin) := by rw [hs1]; simp [writeBit]
          have hstep : run [CX b0 cin] m3 s2 = ⟨s2.phase, writeBit s2.basis cin (s2.basis cin ^^ s2.basis b0)⟩ := by simp [run]
          rw [hstep]
          refine ⟨by rw [hrec.1, hs1], fun w hw => ?_, ?_⟩
          · have hwc : w ≠ cin := fun e => hw (e ▸ List.mem_cons_self)
            have hws : w ∉ c :: cs := fun hm => hw (List.mem_cons_of_mem _ hm)
            have hwc2 : w ≠ c := fun e => hws (e ▸ List.mem_cons_self)
            simp only [writeBit, Function.update_of_ne hwc]
            rw [hrec.2.1 w hws, hs1]; simp [writeBit, Function.update, hwc2]
          · have hrv_tail : regValue (c :: cs) (writeBit s2.basis cin (s2.basis cin ^^ s2.basis b0)) = regValue (c :: cs) s2.basis :=
              regValue_congr _ _ _ (fun u hu => by
                have hne : u ≠ cin := fun e => hcin_not_sub (e ▸ hu)
                simp [writeBit, Function.update, hne])
            simp only [regValue_nil, List.headD, List.length_cons, Nat.zero_add] at hrec ⊢
            rw [regValue_cons cin (c :: cs), regValue_cons b0 bs, hrv_tail, hrec.2.2, hs1_bs, hs1_c, writeBit, Function.update_self, hs2_cin, hs2_b0, Bool.xor_comm]
            simpa [Nat.zero_add] using add_bit_mod_step_zero (s.basis b0) (s.basis cin) (regValue bs s.basis) (cs.length + 1)
        | cons a0 as =>
          have hab0 : a0 ≠ b0 := hab_ne 0 (by simp)
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          have hac2 : a0 ≠ c := fun e => ha_disj a0 List.mem_cons_self (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
          have ha0_not_sub : a0 ∉ c :: cs := fun hm => ha_disj a0 List.mem_cons_self (List.mem_cons_of_mem _ hm)
          have hmaj_nd : [a0, b0, cin, c].Nodup := by
            simp [List.nodup_cons, hab0, hac, hac2, hbc, hbc2, hcc2]
          simp only [addOopPad]
          obtain ⟨m1, m2, m3, hm_eq⟩ := run_append3 (majority a0 b0 cin c) (addOopPad cout as bs (c :: cs)) [CX a0 cin, CX b0 cin] m s
          rw [hm_eq]
          set s1 := run (majority a0 b0 cin c) m1 s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis c (carryBit (s.basis a0) (s.basis b0) (s.basis cin))⟩ := by
            dsimp only [s1]; rw [majority_correct a0 b0 cin c hmaj_nd, hc0, Bool.false_xor]
          have hrec := ih as (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
            (fun u hu hm => ha_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simpa using hab_ne (i + 1) (by simp; omega)) s1 m2 (fun u hu => by
              rw [hs1]; have huc : u ≠ c := fun e => hc_not_cs (e ▸ hu)
              simp [writeBit, Function.update, huc, hcs0 u hu])
          set s2 := run (addOopPad cout as bs (c :: cs)) m2 s1
          have hs2_a0 : s2.basis a0 = s.basis a0 := by rw [hrec.2.1 a0 ha0_not_sub, hs1]; simp [writeBit, Function.update, hac2]
          have hs2_b0 : s2.basis b0 = s.basis b0 := by rw [hrec.2.1 b0 hb0_not_sub, hs1]; simp [writeBit, Function.update, hbc2]
          have hs2_cin : s2.basis cin = s.basis cin := by rw [hrec.2.1 cin hcin_not_sub, hs1]; simp [writeBit, Function.update, hcc2]
          have hs1_as : regValue as s1.basis = regValue as s.basis := regValue_congr _ _ _ (fun u hu => by
            rw [hs1]; have huc : u ≠ c := fun e => ha_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
            simp [writeBit, Function.update, huc])
          have hs1_bs : regValue bs s1.basis = regValue bs s.basis := regValue_congr _ _ _ (fun u hu => by
            rw [hs1]; have huc : u ≠ c := fun e => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
            simp [writeBit, Function.update, huc])
          have hs1_c : s1.basis c = carryBit (s.basis a0) (s.basis b0) (s.basis cin) := by rw [hs1]; simp [writeBit]
          have hstep : run [CX a0 cin, CX b0 cin] m3 s2 =
              ⟨s2.phase, writeBit s2.basis cin ((s2.basis cin ^^ s2.basis a0) ^^ s2.basis b0)⟩ := by
            simp only [run, writeBit]; congr 1; funext w
            by_cases hw : w = cin <;> simp [Function.update, hw, hbc]
          rw [hstep]
          refine ⟨by rw [hrec.1, hs1], fun w hw => ?_, ?_⟩
          · have hwc : w ≠ cin := fun e => hw (e ▸ List.mem_cons_self)
            have hws : w ∉ c :: cs := fun hm => hw (List.mem_cons_of_mem _ hm)
            have hwc2 : w ≠ c := fun e => hws (e ▸ List.mem_cons_self)
            simp only [writeBit, Function.update_of_ne hwc]
            rw [hrec.2.1 w hws, hs1]; simp [writeBit, Function.update, hwc2]
          · have hrv_tail : regValue (c :: cs) (writeBit s2.basis cin ((s2.basis cin ^^ s2.basis a0) ^^ s2.basis b0)) = regValue (c :: cs) s2.basis :=
              regValue_congr _ _ _ (fun u hu => by
                have hne : u ≠ cin := fun e => hcin_not_sub (e ▸ hu)
                simp [writeBit, Function.update, hne])
            simp only [List.headD, List.length_cons] at hrec ⊢
            rw [regValue_cons cin (c :: cs), regValue_cons a0 as, regValue_cons b0 bs, hrv_tail, hrec.2.2, hs1_as, hs1_bs, hs1_c, writeBit, Function.update_self, hs2_cin, hs2_a0, hs2_b0]
            have hxor : ((s.basis cin ^^ s.basis a0) ^^ s.basis b0) = (s.basis a0 ^^ s.basis b0 ^^ s.basis cin) := by
              cases s.basis a0 <;> cases s.basis b0 <;> cases s.basis cin <;> decide
            rw [hxor]
            exact add_bit_mod_step (s.basis a0) (s.basis b0) (s.basis cin) (regValue as s.basis) (regValue bs s.basis) (cs.length + 1)

theorem eraseOopPad_roundtrip (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (ha_disj : ∀ u ∈ a, u ∉ out) (hb_disj : ∀ u ∈ b, u ∉ out) (ho_nd : out.Nodup)
    (hab_ne : ∀ i (hi : i < a.length), a[i] ≠ b[i]'(by omega))
    (s t : State) (m : List Bool)
    (ho0 : ∀ u ∈ out.drop 1, s.basis u = false)
    (hagree : ∀ w ∈ a ++ b ++ out, t.basis w = (run (addOopPad cout a b out) [] s).basis w) :
    let u := run (eraseOopPad cout a b out) m t
    u.phase = t.phase ∧
    (∀ w ∈ out, u.basis w = s.basis w) ∧
    (∀ w, w ∉ out → u.basis w = t.basis w) := by
  induction b generalizing a out s t m with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
    subst ha
    have hc : cout = true := by cases cout <;> simp_all
    subst hc
    cases out with
    | nil => simp at ho
    | cons x xs =>
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
      subst hxs
      refine ⟨rfl, fun w hw => ?_, fun _ _ => rfl⟩
      have hw' : w = x := by simpa using hw
      subst hw'; exact hagree w (by simp)
  | cons b0 bs ih =>
    cases out with
    | nil => simp only [List.length_nil, List.length_cons] at ho; omega
    | cons cin rest =>
      have hbc : b0 ≠ cin := fun e => hb_disj b0 List.mem_cons_self (e ▸ List.mem_cons_self)
      cases rest with
      | nil =>
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; omega))
        have hc : cout = false := by cases cout <;> (simp only [List.length_cons, List.length_nil, Bool.toNat_true, Bool.toNat_false] at ho; try omega); rfl
        subst hbs; subst hc
        cases a with
        | nil =>
          have htb : t.basis b0 = s.basis b0 := by simpa [addOopPad, run, writeBit, Function.update, hbc] using hagree b0 (by simp)
          have htc : t.basis cin = (s.basis cin ^^ s.basis b0) := by simpa [addOopPad, run, writeBit] using hagree cin (by simp)
          refine ⟨by simp [eraseOopPad, run], fun w hw => ?_, fun w hw => by simp [eraseOopPad, run, writeBit, Function.update, show w ≠ cin from by simpa using hw]⟩
          have hw' : w = cin := by simpa using hw
          subst hw'; simp [eraseOopPad, run, writeBit, htb, htc]
        | cons a0 as =>
          have has : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hab)
          subst has
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          have hta : t.basis a0 = s.basis a0 := by simpa [addOopPad, run, writeBit, Function.update, hac] using hagree a0 (by simp)
          have htb : t.basis b0 = s.basis b0 := by simpa [addOopPad, run, writeBit, Function.update, hbc] using hagree b0 (by simp)
          have htc : t.basis cin = ((s.basis cin ^^ s.basis a0) ^^ s.basis b0) := by
            simpa [addOopPad, run, writeBit, Function.update, hbc] using hagree cin (by simp)
          refine ⟨by simp [eraseOopPad, run], fun w hw => ?_, fun w hw => by simp [eraseOopPad, run, writeBit, Function.update, show w ≠ cin from by simpa using hw]⟩
          have hw' : w = cin := by simpa using hw
          subst hw'; simp only [eraseOopPad, Bool.false_eq_true, ↓reduceIte, run, writeBit, Function.update_self, Function.update_of_ne hac, hta, htb, htc]
          cases s.basis a0 <;> cases s.basis b0 <;> cases s.basis w <;> decide
      | cons c cs =>
        have hlen_bs : 1 ≤ bs.length ∨ cout = true := by cases cout <;> (simp at ho ⊢; try omega)
        have ⟨hcin_not_sub, ho_sub⟩ := List.nodup_cons.mp ho_nd
        have ⟨hc_not_cs, _⟩ := List.nodup_cons.mp ho_sub
        have hc0 : s.basis c = false := ho0 c (by simp)
        have hcs0 : ∀ u ∈ cs, s.basis u = false := fun u hu => ho0 u (by simp [hu])
        have hcc2 : cin ≠ c := fun e => hcin_not_sub (e ▸ List.mem_cons_self)
        have hbc2 : b0 ≠ c := fun e => hb_disj b0 List.mem_cons_self (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
        have hb0_not_sub : b0 ∉ c :: cs := fun hm => hb_disj b0 List.mem_cons_self (List.mem_cons_of_mem _ hm)
        cases a with
        | nil =>
          set s1 := run (andFwd b0 cin c) [] s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis c (s.basis b0 && s.basis cin)⟩ := by
            dsimp only [s1]; rw [andFwd_correct, hc0, Bool.false_xor]
          have hfwd0 := addOopPad_correct cout [] bs (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
            (fun _ h => by cases h) (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simp at hi) s1 [] (fun u hu => by
              rw [hs1]; have huc : u ≠ c := fun e => hc_not_cs (e ▸ hu)
              simp [writeBit, Function.update, huc, hcs0 u hu])
          set s2 := run (addOopPad cout [] bs (c :: cs)) [] s1
          have hfwd_eq : run (addOopPad cout [] (b0 :: bs) (cin :: c :: cs)) [] s =
              ⟨s2.phase, writeBit s2.basis cin (s2.basis cin ^^ s2.basis b0)⟩ := by
            simp only [addOopPad, run_append, List.take_nil, List.drop_nil]; rfl
          have hs2_b0 : s2.basis b0 = s.basis b0 := by rw [hfwd0.2.1 b0 hb0_not_sub, hs1]; simp [writeBit, Function.update, hbc2]
          have hs2_cin : s2.basis cin = s.basis cin := by rw [hfwd0.2.1 cin hcin_not_sub, hs1]; simp [writeBit, Function.update, hcc2]
          simp only [eraseOopPad]
          obtain ⟨m1, m2, m3, hm_eq⟩ := run_append3 [CX b0 cin] (eraseOopPad cout [] bs (c :: cs)) (andRev b0 cin c) m t
          rw [hm_eq]
          set t1 := run [CX b0 cin] m1 t
          have ht1_eq : t1 = ⟨t.phase, writeBit t.basis cin (t.basis cin ^^ t.basis b0)⟩ := by simp [t1, run]
          have ht1_ag : ∀ w ∈ [] ++ bs ++ (c :: cs), t1.basis w = s2.basis w := fun w hw => by
            have hwc : w ≠ cin := by
              simp only [List.nil_append, List.mem_append] at hw
              rcases hw with hm | hm
              · exact fun e => hb_disj w (List.mem_cons_of_mem _ hm) (e ▸ List.mem_cons_self)
              · exact fun e => hcin_not_sub (e ▸ hm)
            rw [ht1_eq]; simp only [writeBit, Function.update_of_ne hwc]
            have ha := hagree w (by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto)
            rw [hfwd_eq] at ha; simpa [writeBit, Function.update, hwc] using ha
          have hrec := ih [] (c :: cs) (by simp) (by simp at ho ⊢; omega) hlen_bs
            (fun _ h => by cases h) (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simp at hi) s1 t1 m2 (fun u hu => by
              rw [hs1]; have huc : u ≠ c := fun e => hc_not_cs (e ▸ hu)
              simp [writeBit, Function.update, huc, hcs0 u hu]) ht1_ag
          set t2 := run (eraseOopPad cout [] bs (c :: cs)) m2 t1
          have ht2_b0 : t2.basis b0 = s.basis b0 := by
            rw [hrec.2.2 b0 hb0_not_sub, ht1_eq]; simp only [writeBit, Function.update_of_ne hbc]
            have ha := hagree b0 (by simp); rw [hfwd_eq] at ha; simpa [writeBit, Function.update, hbc, hs2_b0] using ha
          have ht2_cin : t2.basis cin = s.basis cin := by
            rw [hrec.2.2 cin hcin_not_sub, ht1_eq]; simp only [writeBit, Function.update_self]
            have ha1 := hagree cin (by simp); have ha2 := hagree b0 (by simp)
            rw [hfwd_eq] at ha1 ha2
            simp only [writeBit, Function.update_self, Function.update_of_ne hbc, hs2_b0, hs2_cin] at ha1 ha2
            rw [ha1, ha2]; cases s.basis cin <;> cases s.basis b0 <;> decide
          have ht2_c : t2.basis c = (t2.basis b0 && t2.basis cin) := by
            rw [hrec.2.1 c List.mem_cons_self, hs1, ht2_b0, ht2_cin]; simp [writeBit]
          rw [andRev_correct b0 cin c hbc2 hcc2 t2 ht2_c m3]
          refine ⟨by rw [hrec.1, ht1_eq], fun w hw => ?_, fun w hw => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw'
            · simp [writeBit, Function.update, hcc2, ht2_cin]
            · rcases List.mem_cons.mp hw' with rfl | hw''
              · simp [writeBit, hc0]
              · have hwc : w ≠ c := fun e => hc_not_cs (e ▸ hw'')
                simp only [writeBit, Function.update_of_ne hwc]
                rw [hrec.2.1 w (List.mem_cons_of_mem _ hw''), hs1]; simp [writeBit, Function.update, hwc]
          · have hwc : w ≠ cin := fun e => hw (e ▸ List.mem_cons_self)
            have hws : w ∉ c :: cs := fun hm => hw (List.mem_cons_of_mem _ hm)
            have hwc2 : w ≠ c := fun e => hws (e ▸ List.mem_cons_self)
            simp only [writeBit, Function.update_of_ne hwc2]
            rw [hrec.2.2 w hws, ht1_eq]; simp [writeBit, Function.update, hwc]
        | cons a0 as =>
          have hab0 : a0 ≠ b0 := hab_ne 0 (by simp)
          have hac : a0 ≠ cin := fun e => ha_disj a0 List.mem_cons_self (e ▸ List.mem_cons_self)
          have hac2 : a0 ≠ c := fun e => ha_disj a0 List.mem_cons_self (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))
          have ha0_not_sub : a0 ∉ c :: cs := fun hm => ha_disj a0 List.mem_cons_self (List.mem_cons_of_mem _ hm)
          have hmaj_nd : [a0, b0, cin, c].Nodup := by
            simp [List.nodup_cons, hab0, hac, hac2, hbc, hbc2, hcc2]
          set s1 := run (majority a0 b0 cin c) [] s
          have hs1 : s1 = ⟨s.phase, writeBit s.basis c (carryBit (s.basis a0) (s.basis b0) (s.basis cin))⟩ := by
            dsimp only [s1]; rw [majority_correct a0 b0 cin c hmaj_nd, hc0, Bool.false_xor]
          have hfwd0 := addOopPad_correct cout as bs (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
            (fun u hu hm => ha_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simpa using hab_ne (i + 1) (by simp; omega)) s1 [] (fun u hu => by
              rw [hs1]; have huc : u ≠ c := fun e => hc_not_cs (e ▸ hu)
              simp [writeBit, Function.update, huc, hcs0 u hu])
          set s2 := run (addOopPad cout as bs (c :: cs)) [] s1
          have hfwd_eq : run (addOopPad cout (a0 :: as) (b0 :: bs) (cin :: c :: cs)) [] s =
              ⟨s2.phase, writeBit s2.basis cin ((s2.basis cin ^^ s2.basis a0) ^^ s2.basis b0)⟩ := by
            simp only [addOopPad, run_append, List.take_nil, List.drop_nil]
            change run [CX a0 cin, CX b0 cin] [] s2 = _
            simp only [run, writeBit]; congr 1; funext w; by_cases hw : w = cin <;> simp [Function.update, hw, hbc]
          have hs2_a0 : s2.basis a0 = s.basis a0 := by rw [hfwd0.2.1 a0 ha0_not_sub, hs1]; simp [writeBit, Function.update, hac2]
          have hs2_b0 : s2.basis b0 = s.basis b0 := by rw [hfwd0.2.1 b0 hb0_not_sub, hs1]; simp [writeBit, Function.update, hbc2]
          have hs2_cin : s2.basis cin = s.basis cin := by rw [hfwd0.2.1 cin hcin_not_sub, hs1]; simp [writeBit, Function.update, hcc2]
          simp only [eraseOopPad]
          obtain ⟨m1, m2, m3, hm_eq⟩ := run_append3 [CX b0 cin, CX a0 cin] (eraseOopPad cout as bs (c :: cs)) (eraseCarry a0 b0 cin c) m t
          rw [hm_eq]
          set t1 := run [CX b0 cin, CX a0 cin] m1 t
          have ht1_eq : t1 = ⟨t.phase, writeBit t.basis cin ((t.basis cin ^^ t.basis b0) ^^ t.basis a0)⟩ := by
            dsimp only [t1]; simp only [run, writeBit]; congr 1; funext w; by_cases hw : w = cin <;> simp [Function.update, hw, hac]
          have ht1_ag : ∀ w ∈ as ++ bs ++ (c :: cs), t1.basis w = s2.basis w := fun w hw => by
            have hwc : w ≠ cin := by
              simp only [List.mem_append] at hw
              rcases hw with (hm | hm) | hm
              · exact fun e => ha_disj w (List.mem_cons_of_mem _ hm) (e ▸ List.mem_cons_self)
              · exact fun e => hb_disj w (List.mem_cons_of_mem _ hm) (e ▸ List.mem_cons_self)
              · exact fun e => hcin_not_sub (e ▸ hm)
            rw [ht1_eq]; simp only [writeBit, Function.update_of_ne hwc]
            have ha := hagree w (by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto)
            rw [hfwd_eq] at ha; simpa [writeBit, Function.update, hwc] using ha
          have hrec := ih as (c :: cs) (by simp at hab; omega) (by simp at ho ⊢; omega) hlen_bs
            (fun u hu hm => ha_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            (fun u hu hm => hb_disj u (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm))
            ho_sub (fun i hi => by simpa using hab_ne (i + 1) (by simp; omega)) s1 t1 m2 (fun u hu => by
              rw [hs1]; have huc : u ≠ c := fun e => hc_not_cs (e ▸ hu)
              simp [writeBit, Function.update, huc, hcs0 u hu]) ht1_ag
          set t2 := run (eraseOopPad cout as bs (c :: cs)) m2 t1
          have ht2_a0 : t2.basis a0 = s.basis a0 := by
            rw [hrec.2.2 a0 ha0_not_sub, ht1_eq]; simp only [writeBit, Function.update_of_ne hac]
            have ha := hagree a0 (by simp); rw [hfwd_eq] at ha; simpa [writeBit, Function.update, hac, hs2_a0] using ha
          have ht2_b0 : t2.basis b0 = s.basis b0 := by
            rw [hrec.2.2 b0 hb0_not_sub, ht1_eq]; simp only [writeBit, Function.update_of_ne hbc]
            have ha := hagree b0 (by simp); rw [hfwd_eq] at ha; simpa [writeBit, Function.update, hbc, hs2_b0] using ha
          have ht2_cin : t2.basis cin = s.basis cin := by
            rw [hrec.2.2 cin hcin_not_sub, ht1_eq]; simp only [writeBit, Function.update_self]
            have ha1 := hagree cin (by simp); have ha2 := hagree a0 (by simp); have ha3 := hagree b0 (by simp)
            rw [hfwd_eq] at ha1 ha2 ha3
            simp only [writeBit, Function.update_self, Function.update_of_ne hac, Function.update_of_ne hbc, hs2_a0, hs2_b0, hs2_cin] at ha1 ha2 ha3
            rw [ha1, ha2, ha3]; cases s.basis a0 <;> cases s.basis b0 <;> cases s.basis cin <;> decide
          have ht2_c : t2.basis c = carryBit (t2.basis a0) (t2.basis b0) (t2.basis cin) := by
            rw [hrec.2.1 c List.mem_cons_self, hs1, ht2_a0, ht2_b0, ht2_cin]; simp [writeBit]
          rw [eraseCarry_correct a0 b0 cin c hac2 hbc2 hcc2 t2 ht2_c m3]
          refine ⟨by rw [hrec.1, ht1_eq], fun w hw => ?_, fun w hw => ?_⟩
          · rcases List.mem_cons.mp hw with rfl | hw'
            · simp [writeBit, Function.update, hcc2, ht2_cin]
            · rcases List.mem_cons.mp hw' with rfl | hw''
              · simp [writeBit, hc0]
              · have hwc : w ≠ c := fun e => hc_not_cs (e ▸ hw'')
                simp only [writeBit, Function.update_of_ne hwc]
                rw [hrec.2.1 w (List.mem_cons_of_mem _ hw''), hs1]; simp [writeBit, Function.update, hwc]
          · have hwc : w ≠ cin := fun e => hw (e ▸ List.mem_cons_self)
            have hws : w ∉ c :: cs := fun hm => hw (List.mem_cons_of_mem _ hm)
            have hwc2 : w ≠ c := fun e => hws (e ▸ List.mem_cons_self)
            simp only [writeBit, Function.update_of_ne hwc2]
            rw [hrec.2.2 w hws, ht1_eq]; simp [writeBit, Function.update, hwc]

attribute [local irreducible] addOopPad eraseOopPad

/-- Out-of-place `b + (~a)` (restoring `a` untouched): `notRegister a ++ addOopPad cout a b out ++ notRegister a`. -/
def addNotOopFwd (cout : Bool) (a b out : List Wire) : Program :=
  notRegister a ++ addOopPad cout a b out ++ notRegister a

def addNotOopRev (cout : Bool) (a b out : List Wire) : Program :=
  notRegister a ++ eraseOopPad cout a b out ++ notRegister a

theorem addNotOopFwd_counts (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true) :
    toffoliCount (addNotOopFwd cout a b out) = b.length - (if cout then 0 else 1) ∧
    measurementCount (addNotOopFwd cout a b out) = 0 ∧
    gateSlots (addNotOopFwd cout a b out) ≤ 10 * b.length := by
  have ha := addOopPad_counts cout a b out hab ho hb
  have hn := notRegister_counts a
  have hns := notRegister_gateSlots a
  simp only [addNotOopFwd, toffoliCount_append, measurementCount_append, gateSlots_append,
    ha.1, ha.2.1, hn.1, hn.2, hns]
  exact ⟨by omega, trivial, by have := ha.2.2; omega⟩

theorem addNotOopRev_counts (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true) :
    toffoliCount (addNotOopRev cout a b out) = 0 ∧
    measurementCount (addNotOopRev cout a b out) = b.length - (if cout then 0 else 1) ∧
    gateSlots (addNotOopRev cout a b out) ≤ 8 * b.length := by
  have ha := eraseOopPad_counts cout a b out hab ho hb
  have hn := notRegister_counts a
  have hns := notRegister_gateSlots a
  simp only [addNotOopRev, toffoliCount_append, measurementCount_append, gateSlots_append,
    ha.1, ha.2.1, hn.1, hn.2, hns]
  exact ⟨trivial, by omega, by have := ha.2.2; omega⟩

theorem addNotOopFwd_props (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ out).Nodup) :
    ECDSAAdd.wires (addNotOopFwd cout a b out) ⊆ (a ++ b ++ out).toFinset ∧
    GatePhysical (addNotOopFwd cout a b out) := by
  have hc := oop_conds_of_nodup hab hnd
  have ha := addOopPad_props cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hnw : ECDSAAdd.wires (notRegister a) ⊆ (a ++ b ++ out).toFinset := fun w hw => by
    have hm := List.mem_toFinset.mp (notRegister_wires_sub a hw); simp only [List.mem_toFinset, List.mem_append]; tauto
  simp only [addNotOopFwd, wires_append, gatePhysical_append]
  exact ⟨Finset.union_subset (Finset.union_subset hnw ha.1) hnw, ⟨⟨notRegister_phys a, ha.2⟩, notRegister_phys a⟩⟩

theorem addNotOopRev_props (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ out).Nodup) :
    ECDSAAdd.wires (addNotOopRev cout a b out) ⊆ (a ++ b ++ out).toFinset ∧
    GatePhysical (addNotOopRev cout a b out) := by
  have hc := oop_conds_of_nodup hab hnd
  have ha := eraseOopPad_props cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hnw : ECDSAAdd.wires (notRegister a) ⊆ (a ++ b ++ out).toFinset := fun w hw => by
    have hm := List.mem_toFinset.mp (notRegister_wires_sub a hw); simp only [List.mem_toFinset, List.mem_append]; tauto
  simp only [addNotOopRev, wires_append, gatePhysical_append]
  exact ⟨Finset.union_subset (Finset.union_subset hnw ha.1) hnw, ⟨⟨notRegister_phys a, ha.2⟩, notRegister_phys a⟩⟩

theorem addNotOopFwd_correct (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ out).Nodup) (s : State) (m : List Bool) (ho0 : ∀ u ∈ out, s.basis u = false) :
    let t := run (addNotOopFwd cout a b out) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ out → t.basis w = s.basis w) ∧
    regValue out t.basis = (2 ^ a.length - 1 - regValue a s.basis + regValue b s.basis) % 2 ^ out.length := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_a : a.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hdisj_ab : ∀ u ∈ b, u ∉ a := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  have hdisj_ao : ∀ u ∈ out, u ∉ a := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  have hc := oop_conds_of_nodup hab hnd
  dsimp only [addNotOopFwd]
  obtain ⟨m1, m2, m3, hm_eq⟩ := run_append3 (notRegister a) (addOopPad cout a b out) (notRegister a) m s
  rw [hm_eq]
  set s1 := run (notRegister a) m1 s
  have h1 := notRegister_val a hnd_a s m1
  have hs1_b : regValue b s1.basis = regValue b s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj_ab u hu))
  have hs1_o : ∀ u ∈ out, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj_ao u hu)).trans (ho0 u hu)
  have hhd_mem : out.headD 0 ∈ out := by cases out with | nil => cases cout <;> (simp at ho hb; try omega) | cons x xs => simp
  set s2 := run (addOopPad cout a b out) m2 s1
  have h2 := addOopPad_correct cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 s1 m2 (fun u hu => hs1_o u (List.mem_of_mem_drop hu))
  set s3 := run (notRegister a) m3 s2
  have h3 := notRegister_val a hnd_a s2 m3
  refine ⟨h3.1.trans (h2.1.trans h1.1), fun w hw => ?_, ?_⟩
  · by_cases hma : w ∈ a
    · rw [notRegister_basis_mem a hnd_a w hma s2 m3, h2.2.1 w hw, notRegister_basis_mem a hnd_a w hma s m1, Bool.not_not]
    · rw [h3.2.1 w hma, h2.2.1 w hw, h1.2.1 w hma]
  · rw [regValue_congr out s3.basis s2.basis (fun u hu => h3.2.1 u (hdisj_ao u hu)), h2.2.2, h1.2.2, hs1_b, hs1_o _ hhd_mem, Bool.toNat_false, Nat.add_zero]

theorem addNotOopRev_roundtrip (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ out).Nodup) (s t : State) (m : List Bool)
    (ho0 : ∀ u ∈ out, s.basis u = false)
    (hagree : ∀ w ∈ a ++ b ++ out, t.basis w = (run (addNotOopFwd cout a b out) [] s).basis w) :
    let u := run (addNotOopRev cout a b out) m t
    u.phase = t.phase ∧ (∀ w ∈ out, u.basis w = false) ∧ (∀ w, w ∉ out → u.basis w = t.basis w) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_a : a.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hdisj_ao : ∀ u ∈ out, u ∉ a := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  have hc := oop_conds_of_nodup hab hnd
  set s1 := run (notRegister a) [] s
  have h1 := notRegister_val a hnd_a s []
  have hs1_o : ∀ u ∈ out, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj_ao u hu)).trans (ho0 u hu)
  set s2 := run (addOopPad cout a b out) [] s1
  have h2 := addOopPad_correct cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 s1 [] (fun u hu => hs1_o u (List.mem_of_mem_drop hu))
  have hfwd_eq : run (addNotOopFwd cout a b out) [] s = run (notRegister a) [] s2 := by
    simp only [addNotOopFwd, run_append, List.take_nil, List.drop_nil]; rfl
  dsimp only [addNotOopRev]
  obtain ⟨m1, m2, m3, hm_eq⟩ := run_append3 (notRegister a) (eraseOopPad cout a b out) (notRegister a) m t
  rw [hm_eq]
  set t1 := run (notRegister a) m1 t
  have ht1 := notRegister_val a hnd_a t m1
  have ht1_ag : ∀ w ∈ a ++ b ++ out, t1.basis w = s2.basis w := fun w hw => by
    have hag := hagree w hw; rw [hfwd_eq] at hag
    by_cases hma : w ∈ a
    · rw [notRegister_basis_mem a hnd_a w hma t m1, hag, notRegister_basis_mem a hnd_a w hma s2 [], Bool.not_not]
    · rw [ht1.2.1 w hma, hag, (notRegister_val a hnd_a s2 []).2.1 w hma]
  set t2 := run (eraseOopPad cout a b out) m2 t1
  have ht2 := eraseOopPad_roundtrip cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 s1 t1 m2 (fun u hu => hs1_o u (List.mem_of_mem_drop hu)) ht1_ag
  set t3 := run (notRegister a) m3 t2
  have ht3 := notRegister_val a hnd_a t2 m3
  refine ⟨ht3.1.trans (ht2.1.trans ht1.1), fun w hw => ?_, fun w hw => ?_⟩
  · rw [ht3.2.1 w (hdisj_ao w hw), ht2.2.1 w hw, hs1_o w hw]
  · by_cases hma : w ∈ a
    · rw [notRegister_basis_mem a hnd_a w hma t2 m3, ht2.2.2 w hw, notRegister_basis_mem a hnd_a w hma t m1, Bool.not_not]
    · rw [ht3.2.1 w hma, ht2.2.2 w hw, ht1.2.1 w hma]

attribute [local irreducible] addNotOopFwd addNotOopRev

-- ============================================================================
-- SECTION 2: ZERO-ZPAD `incInPlace`, `addInPlacePad`, `subInPlacePad`, `foldWindowedPad`
-- ============================================================================

def incInPlace : Wire → List Wire → List Wire → Program
  | cin, [b], [] => [CX cin b]
  | cin, b :: bs, c :: cs => andFwd b cin c ++ incInPlace c bs cs ++ andRev b cin c ++ [CX cin b]
  | _, _, _ => []

def addInPlacePad : List Wire → List Wire → List Wire → Wire → Program
  | [], dst, car, cin => incInPlace cin dst car
  | a :: as, b :: bs, c :: cs, cin =>
      majority a b cin c ++ addInPlacePad as bs cs c ++ eraseCarry a b cin c ++ [CX a b, CX cin b]
  | _, _, _, _ => []

def subInPlacePad (src dst car : List Wire) (cin : Wire) : Program :=
  notRegister dst ++ addInPlacePad src dst car cin ++ notRegister dst

theorem incInPlace_counts (cin : Wire) (dst car : List Wire)
    (hd : 1 ≤ dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (incInPlace cin dst car) = dst.length - 1 ∧
    measurementCount (incInPlace cin dst car) = dst.length - 1 ∧
    gateSlots (incInPlace cin dst car) ≤ 4 * dst.length := by
  induction dst generalizing cin car with
  | nil => simp at hd
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hcar : car = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst hcar; simp [incInPlace, toffoliCount, measurementCount, gateSlots, instructionSlots]
    | cons b' bs' =>
      cases car with
      | nil => simp at hc
      | cons c cs =>
        have h := ih c cs (by simp) (by simpa using hc)
        have h1 : toffoliCount [CX cin b] = 0 ∧ measurementCount [CX cin b] = 0 ∧ gateSlots [CX cin b] = 1 := ⟨rfl, rfl, rfl⟩
        have h22 := h.2.2; simp only [List.length_cons] at h22
        simp only [incInPlace, toffoliCount_append, measurementCount_append, gateSlots_append,
          (andFwd_counts b cin c).1, (andFwd_counts b cin c).2.1, (andFwd_counts b cin c).2.2,
          (andRev_counts b cin c).1, (andRev_counts b cin c).2.1, (andRev_counts b cin c).2.2,
          h1.1, h1.2.1, h1.2.2, h.1, h.2.1, List.length_cons]
        exact ⟨by omega, by omega, by omega⟩

theorem incInPlace_props (cin : Wire) (dst car : List Wire)
    (hd : 1 ≤ dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (dst ++ car)).Nodup) :
    ECDSAAdd.wires (incInPlace cin dst car) ⊆ (cin :: (dst ++ car)).toFinset ∧
    GatePhysical (incInPlace cin dst car) := by
  induction dst generalizing cin car with
  | nil => simp at hd
  | cons b bs ih =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    cases bs with
    | nil =>
      have hcar : car = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst hcar
      refine ⟨fun w hw => ?_, fun i hi => ?_⟩
      · simp [incInPlace, ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
      · simp [incInPlace] at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hcb]
    | cons b' bs' =>
      cases car with
      | nil => simp at hc
      | cons c cs =>
        have hnd_sub : (c :: ((b' :: bs') ++ cs)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have h := ih c cs (by simp) (by simpa using hc) hnd_sub
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hcc : cin ≠ c := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        refine ⟨fun w hw => ?_, ?_⟩
        · simp only [incInPlace, wires_append, Finset.mem_union] at hw
          rcases hw with ((hw | hw) | hw) | hw
          · rw [andFwd_wires] at hw; simp at hw ⊢; tauto
          · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
          · rw [andRev_wires] at hw; simp at hw ⊢; tauto
          · simp [ECDSAAdd.wires, Instr.wires] at hw; simp; tauto
        · simp only [incInPlace, gatePhysical_append]
          refine ⟨⟨⟨andFwd_physical b cin c hbc hcc, h.2⟩, andRev_physical b cin c⟩, fun i hi => ?_⟩
          simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hcb]

theorem incInPlace_correct (cin : Wire) (dst car : List Wire)
    (hd : 1 ≤ dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (dst ++ car)).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) :
    let t := run (incInPlace cin dst car) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ dst → t.basis w = s.basis w) ∧
    regValue dst t.basis = (regValue dst s.basis + (s.basis cin).toNat) % 2 ^ dst.length := by
  induction dst generalizing cin car s m with
  | nil => simp at hd
  | cons b bs ih =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    cases bs with
    | nil =>
      have hcar : car = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst hcar
      refine ⟨by simp [incInPlace, run], fun w hw => by simp [incInPlace, run, writeBit, Function.update, show w ≠ b from by simpa using hw], ?_⟩
      simp only [incInPlace, run, regValue_one, List.length_singleton, pow_one, writeBit, Function.update_self]
      cases s.basis b <;> cases s.basis cin <;> decide
    | cons b' bs' =>
      cases car with
      | nil => simp at hc
      | cons c cs =>
        have hnd_sub : (c :: ((b' :: bs') ++ cs)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hcc : cin ≠ c := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hb_n : b ∉ b' :: bs' := fun hm => by have := hcnt b; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hcin_n : cin ∉ b' :: bs' := fun hm => by have := hcnt cin; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hc_n : c ∉ b' :: bs' := fun hm => by have := hcnt c; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        dsimp only [incInPlace]
        obtain ⟨m1, m2, m3, m4, hm_eq⟩ := run_append4 (andFwd b cin c) (incInPlace c (b' :: bs') cs) (andRev b cin c) [CX cin b] m s
        rw [hm_eq]
        set s1 := run (andFwd b cin c) m1 s
        have hs1 : s1 = ⟨s.phase, writeBit s.basis c (s.basis b && s.basis cin)⟩ := by
          dsimp only [s1]; rw [andFwd_correct, hcar0 c List.mem_cons_self, Bool.false_xor]
        have hrec := ih c cs (by simp) (by simpa using hc) hnd_sub s1 m2 (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => by
            have := hcnt c; have p := List.count_pos_iff.mpr (e ▸ hu); simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
          simp [writeBit, Function.update, huc, hcar0 u (List.mem_cons_of_mem _ hu)])
        set s2 := run (incInPlace c (b' :: bs') cs) m2 s1
        have hs2_b : s2.basis b = s.basis b := by rw [hrec.2.1 b hb_n, hs1]; simp [writeBit, Function.update, hbc]
        have hs2_cin : s2.basis cin = s.basis cin := by rw [hrec.2.1 cin hcin_n, hs1]; simp [writeBit, Function.update, hcc]
        have hs2_c : s2.basis c = (s2.basis b && s2.basis cin) := by rw [hrec.2.1 c hc_n, hs1, hs2_b, hs2_cin]; simp [writeBit]
        set s3 := run (andRev b cin c) m3 s2
        have hs3 : s3 = ⟨s2.phase, writeBit s2.basis c false⟩ := andRev_correct b cin c hbc hcc s2 hs2_c m3
        have hstep : run [CX cin b] m4 s3 = ⟨s3.phase, writeBit s3.basis b (s3.basis b ^^ s3.basis cin)⟩ := by simp [run]
        rw [hstep]
        have hs1_tail : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := regValue_congr _ _ _ (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => hc_n (e ▸ hu); simp [writeBit, Function.update, huc])
        have hs1_c : s1.basis c = (s.basis b && s.basis cin) := by rw [hs1]; simp [writeBit]
        refine ⟨by rw [hs3, hrec.1, hs1], fun w hw => ?_, ?_⟩
        · have hwb : w ≠ b := fun e => hw (e ▸ List.mem_cons_self)
          have hwt : w ∉ b' :: bs' := fun hm => hw (List.mem_cons_of_mem _ hm)
          rw [hs3]; simp only [writeBit, Function.update_of_ne hwb]
          by_cases hwc : w = c
          · subst hwc; simp only [Function.update_self]; exact (hcar0 _ List.mem_cons_self).symm
          · simp only [Function.update_of_ne hwc]; rw [hrec.2.1 w hwt, hs1]; simp [writeBit, Function.update, hwc]
        · have hrv_t : regValue (b' :: bs') (writeBit s3.basis b (s3.basis b ^^ s3.basis cin)) = regValue (b' :: bs') s2.basis :=
            regValue_congr _ _ _ (fun u hu => by
              have hub : u ≠ b := fun e => hb_n (e ▸ hu)
              have huc : u ≠ c := fun e => hc_n (e ▸ hu)
              rw [hs3]; simp [writeBit, Function.update, hub, huc])
          simp only [List.length_cons] at hrec ⊢
          rw [regValue_cons b (b' :: bs'), regValue_cons b (b' :: bs'), hrv_t, hrec.2.2, hs1_tail, hs1_c, writeBit, Function.update_self, hs3]
          simp only [writeBit, Function.update_of_ne hbc, Function.update_of_ne hcc, hs2_b, hs2_cin]
          exact add_bit_mod_step_zero (s.basis b) (s.basis cin) (regValue (b' :: bs') s.basis) (bs'.length + 1)

theorem addInPlacePad_counts (src dst car : List Wire) (cin : Wire)
    (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (addInPlacePad src dst car cin) = dst.length - 1 ∧
    measurementCount (addInPlacePad src dst car cin) = dst.length - 1 ∧
    gateSlots (addInPlacePad src dst car cin) ≤ 12 * dst.length := by
  induction src generalizing dst car cin with
  | nil =>
    have h := incInPlace_counts cin dst car (by omega) hc
    dsimp only [addInPlacePad]; exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩
  | cons a as ih =>
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have h := ih bs cs c (by simp at hsd; omega) (by simpa using hc)
        have hm1 : toffoliCount (majority a b cin c) = 1 ∧ measurementCount (majority a b cin c) = 0 := ⟨rfl, rfl⟩
        have he1 : toffoliCount (eraseCarry a b cin c) = 0 ∧ measurementCount (eraseCarry a b cin c) = 1 := ⟨rfl, rfl⟩
        have hcx : toffoliCount [CX a b, CX cin b] = 0 ∧ measurementCount [CX a b, CX cin b] = 0 ∧ gateSlots [CX a b, CX cin b] = 2 := ⟨rfl, rfl, rfl⟩
        have h22 := h.2.2
        simp only [addInPlacePad, toffoliCount_append, measurementCount_append, gateSlots_append,
          hm1.1, hm1.2, he1.1, he1.2, majority_gateSlots, eraseCarry_gateSlots, hcx.1, hcx.2.1, hcx.2.2,
          h.1, h.2.1, List.length_cons]
        exact ⟨by simp at hsd; omega, by simp at hsd; omega, by omega⟩

theorem addInPlacePad_props (src dst car : List Wire) (cin : Wire)
    (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (src ++ dst ++ car)).Nodup) :
    ECDSAAdd.wires (addInPlacePad src dst car cin) ⊆ (cin :: (src ++ dst ++ car)).toFinset ∧
    GatePhysical (addInPlacePad src dst car cin) := by
  induction src generalizing dst car cin with
  | nil => exact incInPlace_props cin dst car (by omega) hc (by simpa using hnd)
  | cons a as ih =>
    have hcnt := List.nodup_iff_count.mp hnd
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have hnd_sub : (c :: (as ++ bs ++ cs)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have h := ih bs cs c (by simp at hsd; omega) (by simpa using hc) hnd_sub
        have hmaj_nd : [a, b, cin, c].Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        refine ⟨fun w hw => ?_, ?_⟩
        · simp only [addInPlacePad, wires_append, Finset.mem_union] at hw
          rcases hw with ((hw | hw) | hw) | hw
          · simp [majority, ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
          · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
          · rw [eraseCarry_wires] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
          · simp [ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
        · simp only [addInPlacePad, gatePhysical_append]
          refine ⟨⟨⟨majority_physical a b cin c hmaj_nd, h.2⟩, eraseCarry_physical a b cin c⟩, fun i hi => ?_⟩
          simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hab, hcb]

theorem addInPlacePad_correct (src dst car : List Wire) (cin : Wire)
    (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (src ++ dst ++ car)).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) :
    let t := run (addInPlacePad src dst car cin) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ dst → t.basis w = s.basis w) ∧
    regValue dst t.basis = (regValue src s.basis + regValue dst s.basis + (s.basis cin).toNat) % 2 ^ dst.length := by
  induction src generalizing dst car cin s m with
  | nil =>
    have h := incInPlace_correct cin dst car (by omega) hc (by simpa using hnd) s m hcar0
    simpa [addInPlacePad, regValue] using h
  | cons a as ih =>
    have hcnt := List.nodup_iff_count.mp hnd
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have hnd_sub : (c :: (as ++ bs ++ cs)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have hmaj_nd : [a, b, cin, c].Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        have hac : a ≠ c := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hcc : cin ≠ c := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have ha_n : a ∉ bs := fun hm => by have := hcnt a; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hb_n : b ∉ bs := fun hm => by have := hcnt b; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hcin_n : cin ∉ bs := fun hm => by have := hcnt cin; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hc_n : c ∉ bs := fun hm => by have := hcnt c; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        dsimp only [addInPlacePad]
        obtain ⟨m1, m2, m3, m4, hm_eq⟩ := run_append4 (majority a b cin c) (addInPlacePad as bs cs c) (eraseCarry a b cin c) [CX a b, CX cin b] m s
        rw [hm_eq]
        set s1 := run (majority a b cin c) m1 s
        have hs1 : s1 = ⟨s.phase, writeBit s.basis c (carryBit (s.basis a) (s.basis b) (s.basis cin))⟩ := by
          dsimp only [s1]; rw [majority_correct a b cin c hmaj_nd, hcar0 c List.mem_cons_self, Bool.false_xor]
        have hrec := ih bs cs c (by simp at hsd; omega) (by simpa using hc) hnd_sub s1 m2 (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => by
            have := hcnt c; have p := List.count_pos_iff.mpr (e ▸ hu); simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
          simp [writeBit, Function.update, huc, hcar0 u (List.mem_cons_of_mem _ hu)])
        set s2 := run (addInPlacePad as bs cs c) m2 s1
        have hs2_a : s2.basis a = s.basis a := by rw [hrec.2.1 a ha_n, hs1]; simp [writeBit, Function.update, hac]
        have hs2_b : s2.basis b = s.basis b := by rw [hrec.2.1 b hb_n, hs1]; simp [writeBit, Function.update, hbc]
        have hs2_cin : s2.basis cin = s.basis cin := by rw [hrec.2.1 cin hcin_n, hs1]; simp [writeBit, Function.update, hcc]
        have hs2_c : s2.basis c = carryBit (s2.basis a) (s2.basis b) (s2.basis cin) := by
          rw [hrec.2.1 c hc_n, hs1, hs2_a, hs2_b, hs2_cin]; simp [writeBit]
        set s3 := run (eraseCarry a b cin c) m3 s2
        have hs3 : s3 = ⟨s2.phase, writeBit s2.basis c false⟩ := eraseCarry_correct a b cin c hac hbc hcc s2 hs2_c m3
        have hstep : run [CX a b, CX cin b] m4 s3 =
            ⟨s3.phase, writeBit s3.basis b ((s3.basis b ^^ s3.basis a) ^^ s3.basis cin)⟩ := by
          simp only [run, writeBit]; congr 1; funext w; by_cases hw : w = b <;> simp [Function.update, hw, hcb]
        rw [hstep]
        have hs1_as : regValue as s1.basis = regValue as s.basis := regValue_congr _ _ _ (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => by
            have := hcnt c; have p := List.count_pos_iff.mpr (e ▸ hu); simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
          simp [writeBit, Function.update, huc])
        have hs1_bs : regValue bs s1.basis = regValue bs s.basis := regValue_congr _ _ _ (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => hc_n (e ▸ hu); simp [writeBit, Function.update, huc])
        have hs1_c : s1.basis c = carryBit (s.basis a) (s.basis b) (s.basis cin) := by rw [hs1]; simp [writeBit]
        refine ⟨by rw [hs3, hrec.1, hs1], fun w hw => ?_, ?_⟩
        · have hwb : w ≠ b := fun e => hw (e ▸ List.mem_cons_self)
          have hwt : w ∉ bs := fun hm => hw (List.mem_cons_of_mem _ hm)
          rw [hs3]; simp only [writeBit, Function.update_of_ne hwb]
          by_cases hwc : w = c
          · subst hwc; simp only [Function.update_self]; exact (hcar0 _ List.mem_cons_self).symm
          · simp only [Function.update_of_ne hwc]; rw [hrec.2.1 w hwt, hs1]; simp [writeBit, Function.update, hwc]
        · have hrv_t : regValue bs (writeBit s3.basis b ((s3.basis b ^^ s3.basis a) ^^ s3.basis cin)) = regValue bs s2.basis :=
            regValue_congr _ _ _ (fun u hu => by
              have hub : u ≠ b := fun e => hb_n (e ▸ hu)
              have huc : u ≠ c := fun e => hc_n (e ▸ hu)
              rw [hs3]; simp [writeBit, Function.update, hub, huc])
          simp only [List.length_cons] at hrec ⊢
          rw [regValue_cons b bs, regValue_cons a as, regValue_cons b bs, hrv_t, hrec.2.2, hs1_as, hs1_bs, hs1_c, writeBit, Function.update_self, hs3]
          simp only [writeBit, Function.update_of_ne hac, Function.update_of_ne hbc, Function.update_of_ne hcc, hs2_a, hs2_b, hs2_cin]
          have hxor : ((s.basis b ^^ s.basis a) ^^ s.basis cin) = (s.basis a ^^ s.basis b ^^ s.basis cin) := by
            cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> decide
          rw [hxor]
          exact add_bit_mod_step (s.basis a) (s.basis b) (s.basis cin) (regValue as s.basis) (regValue bs s.basis) bs.length

theorem subInPlacePad_counts (src dst car : List Wire) (cin : Wire)
    (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (subInPlacePad src dst car cin) = dst.length - 1 ∧
    measurementCount (subInPlacePad src dst car cin) = dst.length - 1 ∧
    gateSlots (subInPlacePad src dst car cin) ≤ 14 * dst.length := by
  have ha := addInPlacePad_counts src dst car cin hsd hc
  have hn := notRegister_counts dst
  have hns := notRegister_gateSlots dst
  have ha22 := ha.2.2
  simp only [subInPlacePad, toffoliCount_append, measurementCount_append, gateSlots_append,
    ha.1, ha.2.1, hn.1, hn.2, hns]
  exact ⟨by omega, by omega, by omega⟩

theorem subInPlacePad_props (src dst car : List Wire) (cin : Wire)
    (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (src ++ dst ++ car)).Nodup) :
    ECDSAAdd.wires (subInPlacePad src dst car cin) ⊆ (cin :: (src ++ dst ++ car)).toFinset ∧
    GatePhysical (subInPlacePad src dst car cin) := by
  have ha := addInPlacePad_props src dst car cin hsd hc hnd
  have hnw : ECDSAAdd.wires (notRegister dst) ⊆ (cin :: (src ++ dst ++ car)).toFinset := fun w hw => by
    have hm : w ∈ dst := List.mem_toFinset.mp (notRegister_wires_sub dst hw)
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
  have hnp : GatePhysical (notRegister dst) := notRegister_phys dst
  simp only [subInPlacePad, wires_append, gatePhysical_append]
  exact ⟨Finset.union_subset (Finset.union_subset hnw ha.1) hnw, ⟨⟨hnp, ha.2⟩, hnp⟩⟩

theorem subInPlacePad_correct (src dst car : List Wire) (cin : Wire)
    (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (src ++ dst ++ car)).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) (hcin0 : s.basis cin = false) :
    let t := run (subInPlacePad src dst car cin) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ dst → t.basis w = s.basis w) ∧
    regValue dst t.basis = (regValue dst s.basis + 2 ^ dst.length - regValue src s.basis) % 2 ^ dst.length := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_dst : dst.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this; omega
  simp only [subInPlacePad, run_append]
  generalize m.take _ = m1; generalize m.drop _ = m2
  generalize m1.take _ = m1a; generalize m1.drop _ = m1b
  set s1 := run (notRegister dst) m1a s
  have hs1 := notRegister_val dst hnd_dst s m1a
  have hs1_out : ∀ w, w ∉ dst → s1.basis w = s.basis w := fun w hw => by
    dsimp only [s1]; rw [hs1.2.1 w hw]
  have hs1_src : regValue src s1.basis = regValue src s.basis := regValue_congr _ _ _ (fun u hu => hs1_out u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega))
  have hs1_car : ∀ u ∈ car, s1.basis u = false := fun u hu => (hs1_out u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega)).trans (hcar0 u hu)
  have hs1_cin : s1.basis cin = false := (hs1_out cin (fun hm => by
    have := hcnt cin; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hcin0
  have ha := addInPlacePad_correct src dst car cin hsd hc hnd s1 m1b hs1_car
  set s2 := run (addInPlacePad src dst car cin) m1b s1
  have hs3 := notRegister_val dst hnd_dst s2 m2
  refine ⟨hs3.1.trans (ha.1.trans hs1.1), fun w hw => (hs3.2.1 w hw).trans ((ha.2.1 w hw).trans (hs1_out w hw)), ?_⟩
  rw [hs3.2.2, ha.2.2, hs1_src, hs1.2.2, hs1_cin, Bool.toNat_false, Nat.add_zero]
  set M := 2 ^ dst.length
  set A := regValue src s.basis
  set B := regValue dst s.basis
  have hA : A < M := (regValue_lt src s.basis).trans (Nat.pow_lt_pow_right (by decide) hsd)
  have hB : B < M := regValue_lt dst s.basis
  have hpos : 0 < M := Nat.two_pow_pos _
  by_cases hle : A ≤ B
  · have h1 : A + (M - 1 - B) < M := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : M - 1 - (A + (M - 1 - B)) = B - A := by omega
    have h3 : B + M - A = (B - A) + M := by omega
    rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : A + (M - 1 - B) = (A - 1 - B) + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : M - 1 - (A - 1 - B) = B + M - A := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

attribute [local irreducible] incInPlace addInPlacePad subInPlacePad

/-- Zero-zpad windowed fold (`w + g` scratch wires: `car` length `w + g - 1`, `cin0` length `1`).
    Reuses `SQCSTRK.GoodFold` and `goodFold_bad_card` identically! -/
def foldWindowedPad (isAdd : Bool) (off w g : Nat) (src view car : List Wire) (cin0 : Wire) : Program :=
  if isAdd then addInPlacePad src ((view.drop off).take (w + g)) car cin0
  else subInPlacePad src ((view.drop off).take (w + g)) car cin0

theorem foldWindowedPad_counts (isAdd : Bool) (off w g : Nat) (src view car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) :
    toffoliCount (foldWindowedPad isAdd off w g src view car cin0) = w + g - 1 ∧
    measurementCount (foldWindowedPad isAdd off w g src view car cin0) = w + g - 1 ∧
    gateSlots (foldWindowedPad isAdd off w g src view car cin0) ≤ 14 * (w + g) := by
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  cases isAdd with
  | true =>
    have h := addInPlacePad_counts src ((view.drop off).take (w + g)) car cin0 (by omega) (by omega)
    simp only [foldWindowedPad, ↓reduceIte, hdl] at h ⊢; exact ⟨h.1, h.2.1, by omega⟩
  | false =>
    have h := subInPlacePad_counts src ((view.drop off).take (w + g)) car cin0 (by omega) (by omega)
    simp only [foldWindowedPad, Bool.false_eq_true, ↓reduceIte, hdl] at h ⊢; exact h

theorem foldWindowedPad_props (isAdd : Bool) (off w g : Nat) (src view car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) (hnd : (cin0 :: (src ++ view ++ car)).Nodup) :
    ECDSAAdd.wires (foldWindowedPad isAdd off w g src view car cin0) ⊆ (cin0 :: (src ++ view ++ car)).toFinset ∧
    GatePhysical (foldWindowedPad isAdd off w g src view car cin0) := by
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (cin0 :: (src ++ (view.drop off).take (w + g) ++ car)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp1 := (List.take_append_drop off view).symm
    have hsp2 := (List.take_append_drop (w + g) (view.drop off)).symm
    have hle : ((view.drop off).take (w + g)).count u ≤ view.count u := by
      conv_rhs => rw [hsp1, List.count_append, hsp2, List.count_append]
      omega
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hsub_fin : (cin0 :: (src ++ (view.drop off).take (w + g) ++ car)).toFinset ⊆ (cin0 :: (src ++ view ++ car)).toFinset := by
    intro u hu; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | ((h | h) | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))))
    · exact Or.inr (Or.inr h)
  cases isAdd with
  | true =>
    have h := addInPlacePad_props src ((view.drop off).take (w + g)) car cin0 (by omega) (by omega) hnd_sub
    exact ⟨h.1.trans hsub_fin, h.2⟩
  | false =>
    have h := subInPlacePad_props src ((view.drop off).take (w + g)) car cin0 (by omega) (by omega) hnd_sub
    exact ⟨h.1.trans hsub_fin, h.2⟩

theorem foldWindowedPad_correct (isAdd : Bool) (off w g : Nat) (src view car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) (hnd : (cin0 :: (src ++ view ++ car)).Nodup)
    (s : State) (m : List Bool)
    (hcin : s.basis cin0 = false) (hcar : ∀ u ∈ car, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold isAdd off w g (regValue src s.basis) (regValue view s.basis)) :
    let out := run (foldWindowedPad isAdd off w g src view car cin0) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * ((regValue src s.basis : Nat) : ECDSAAdd.Fp) := by
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (cin0 :: (src ++ (view.drop off).take (w + g) ++ car)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp1 := (List.take_append_drop off view).symm
    have hsp2 := (List.take_append_drop (w + g) (view.drop off)).symm
    have hle : ((view.drop off).take (w + g)).count u ≤ view.count u := by
      conv_rhs => rw [hsp1, List.count_append, hsp2, List.count_append]
      omega
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_v : view.Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this; omega
  have hview_sp : view = view.take off ++ (view.drop off).take (w + g) ++ view.drop (off + (w + g)) := by
    have h1 := (List.take_append_drop off view).symm
    have h2 : view.drop off = (view.drop off).take (w + g) ++ view.drop (off + (w + g)) := by
      simpa [List.drop_drop] using (List.take_append_drop (w + g) (view.drop off)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_v := List.nodup_iff_count.mp (hview_sp ▸ hnd_v)
  have hlo_len : (view.take off).length = off := by simp [hv]; omega
  have hlo_val : regValue (view.take off) s.basis = regValue view s.basis % 2 ^ off :=
    regValue_take_eq view off (by omega) s.basis
  have hmid_val : regValue ((view.drop off).take (w + g)) s.basis = (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) :=
    regValue_slice_eq view off (w + g) (by omega) s.basis
  have hhi_val : regValue (view.drop (off + (w + g))) s.basis = regValue view s.basis / 2 ^ (off + (w + g)) := by
    have h := regValue_drop_eq view (off + (w + g)) (by omega) s.basis; exact h
  have hv_decomp : regValue view s.basis =
      regValue (view.take off) s.basis + 2 ^ off * (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by
    conv_lhs => rw [hview_sp]
    rw [regValue_append, regValue_append, List.length_append, hlo_len, hdl, pow_add]; ring
  set out := run (foldWindowedPad isAdd off w g src view car cin0) m s
  have hout_core : out.phase = s.phase ∧ (∀ u, u ∉ (view.drop off).take (w + g) → out.basis u = s.basis u) ∧
      regValue ((view.drop off).take (w + g)) out.basis =
        if isAdd then (regValue ((view.drop off).take (w + g)) s.basis + regValue src s.basis) % 2 ^ (w + g)
        else (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) - regValue src s.basis) % 2 ^ (w + g) := by
    cases isAdd with
    | true =>
      have h := addInPlacePad_correct src ((view.drop off).take (w + g)) car cin0 (by omega) (by omega) hnd_sub s m hcar
      dsimp only [out, foldWindowedPad] at h ⊢
      simp only [↓reduceIte, hdl, hcin, Bool.toNat_false, Nat.add_zero] at h ⊢
      exact ⟨h.1, h.2.1, by rw [h.2.2, Nat.add_comm (regValue src s.basis)]⟩
    | false =>
      have h := subInPlacePad_correct src ((view.drop off).take (w + g)) car cin0 (by omega) (by omega) hnd_sub s m hcar hcin
      dsimp only [out, foldWindowedPad] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, hdl] at h ⊢
      exact h
  have hlo_eq : regValue (view.take off) out.basis = regValue (view.take off) s.basis :=
    regValue_congr _ _ _ (fun u hu => hout_core.2.1 u (fun hm => by
      have := hcnt_v u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega))
  have hhi_eq : regValue (view.drop (off + (w + g))) out.basis = regValue (view.drop (off + (w + g))) s.basis :=
    regValue_congr _ _ _ (fun u hu => hout_core.2.1 u (fun hm => by
      have := hcnt_v u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega))
  have hv_out_decomp : regValue view out.basis =
      regValue (view.take off) s.basis + 2 ^ off * (regValue ((view.drop off).take (w + g)) out.basis + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by
    conv_lhs => rw [hview_sp]
    rw [regValue_append, regValue_append, List.length_append, hlo_len, hdl, hlo_eq, hhi_eq, pow_add]; ring
  refine ⟨hout_core.1, fun u hu => hout_core.2.1 u (fun hm => hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))), ?_, ?_⟩
  · cases isAdd with
    | true =>
      simp only [GoodFold, ↓reduceIte] at hgood
      have hc2 := hout_core.2.2; simp only [↓reduceIte] at hc2
      rw [hc2, hmid_val, Nat.mod_eq_of_lt hgood.1] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis = regValue view s.basis + 2 ^ off * regValue src s.basis := by
        rw [hv_out_decomp]; conv_rhs => rw [hv_d]
        ring
      rw [heq, Nat.mul_comm]; exact hgood.2
    | false =>
      simp only [GoodFold, Bool.false_eq_true, ↓reduceIte] at hgood
      have hsrc_lt : regValue src s.basis < 2 ^ (w + g) :=
        (regValue_lt src s.basis).trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsub_eq : (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) - regValue src s.basis) % 2 ^ (w + g) =
          regValue ((view.drop off).take (w + g)) s.basis - regValue src s.basis := by
        rw [hmid_val]
        have h1 : (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) + 2 ^ (w + g) - regValue src s.basis =
            ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hc2 := hout_core.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hc2
      rw [hc2, hsub_eq, hmid_val] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis + 2 ^ off * regValue src s.basis = regValue view s.basis := by
        have hle := hgood
        have h1 : ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis =
            (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) := Nat.sub_add_cancel hle
        rw [hv_out_decomp]; conv_rhs => rw [hv_d]
        calc regValue (view.take off) s.basis + 2 ^ off * (((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) + 2 ^ off * regValue src s.basis
            = regValue (view.take off) s.basis + 2 ^ off * ((((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by ring
          _ = _ := by rw [h1]
      omega
  · cases isAdd with
    | true =>
      simp only [GoodFold, ↓reduceIte] at hgood
      have hc2 := hout_core.2.2; simp only [↓reduceIte] at hc2
      rw [hc2, hmid_val, Nat.mod_eq_of_lt hgood.1] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis = regValue view s.basis + 2 ^ off * regValue src s.basis := by
        rw [hv_out_decomp]; conv_rhs => rw [hv_d]
        ring
      rw [heq]; simp only [↓reduceIte, one_mul, Nat.cast_add, Nat.cast_mul]
    | false =>
      simp only [GoodFold, Bool.false_eq_true, ↓reduceIte] at hgood
      have hsrc_lt : regValue src s.basis < 2 ^ (w + g) :=
        (regValue_lt src s.basis).trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsub_eq : (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) - regValue src s.basis) % 2 ^ (w + g) =
          regValue ((view.drop off).take (w + g)) s.basis - regValue src s.basis := by
        rw [hmid_val]
        have h1 : (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) + 2 ^ (w + g) - regValue src s.basis =
            ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hc2 := hout_core.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hc2
      rw [hc2, hsub_eq, hmid_val] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis + 2 ^ off * regValue src s.basis = regValue view s.basis := by
        have h1 : ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis =
            (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) := Nat.sub_add_cancel hgood
        rw [hv_out_decomp]; conv_rhs => rw [hv_d]
        calc regValue (view.take off) s.basis + 2 ^ off * (((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) + 2 ^ off * regValue src s.basis
            = regValue (view.take off) s.basis + 2 ^ off * ((((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by ring
          _ = _ := by rw [h1]
      have hc' := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) heq
      simp only [Nat.cast_add, Nat.cast_mul, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
      linear_combination hc'

def foldManyPad (w g : Nat) (src view car : List Wire) (cin0 : Wire) : List (Nat × Bool) → Program
  | [] => []
  | (off, isAdd) :: rest =>
      foldWindowedPad isAdd off w g src view car cin0 ++ foldManyPad w g src view car cin0 rest

theorem foldManyPad_counts (w g : Nat) (src view car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hc : car.length = w + g - 1) :
    ∀ folds : List (Nat × Bool), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
      toffoliCount (foldManyPad w g src view car cin0 folds) = folds.length * (w + g - 1) ∧
      measurementCount (foldManyPad w g src view car cin0 folds) = folds.length * (w + g - 1) ∧
      gateSlots (foldManyPad w g src view car cin0 folds) ≤ folds.length * (14 * (w + g)) := by
  intro folds; induction folds with
  | nil => intro _; simp [foldManyPad, toffoliCount, measurementCount, gateSlots]
  | cons p rest ih =>
    intro hof; rcases p with ⟨off, isAdd⟩
    have h1 := foldWindowedPad_counts isAdd off w g src view car cin0 hs hg hv (hof _ List.mem_cons_self) hc
    have h2 := ih (fun q hq => hof q (List.mem_cons_of_mem _ hq))
    simp only [foldManyPad, toffoliCount_append, measurementCount_append, gateSlots_append, h1.1, h1.2.1, h2.1, h2.2.1, List.length_cons]
    exact ⟨by ring, by ring, by nlinarith [h1.2.2, h2.2.2]⟩

theorem foldManyPad_props (w g : Nat) (src view car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hc : car.length = w + g - 1)
    (hnd : (cin0 :: (src ++ view ++ car)).Nodup) :
    ∀ folds : List (Nat × Bool), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
      ECDSAAdd.wires (foldManyPad w g src view car cin0 folds) ⊆ (cin0 :: (src ++ view ++ car)).toFinset ∧
      GatePhysical (foldManyPad w g src view car cin0 folds) := by
  intro folds; induction folds with
  | nil => intro _; exact ⟨by simp [foldManyPad, ECDSAAdd.wires], by intro i hi; cases hi⟩
  | cons p rest ih =>
    intro hof; rcases p with ⟨off, isAdd⟩
    have h1 := foldWindowedPad_props isAdd off w g src view car cin0 hs hg hv (hof _ List.mem_cons_self) hc hnd
    have h2 := ih (fun q hq => hof q (List.mem_cons_of_mem _ hq))
    simp only [foldManyPad, wires_append, gatePhysical_append]
    exact ⟨Finset.union_subset h1.1 h2.1, ⟨h1.2, h2.2⟩⟩

theorem foldManyPad_correct (w g : Nat) (src view car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hc : car.length = w + g - 1)
    (hnd : (cin0 :: (src ++ view ++ car)).Nodup) :
    ∀ folds : List (Nat × Bool), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
    ∀ (s : State) (m : List Bool),
    s.basis cin0 = false → (∀ u ∈ car, s.basis u = false) →
    regValue view s.basis < ECDSAAdd.p →
    foldManyGood w g (regValue src s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) folds →
    let out := run (foldManyPad w g src view car cin0 folds) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta (regValue src s.basis) folds := by
  have hcnt := List.nodup_iff_count.mp hnd
  intro folds; induction folds with
  | nil => intro _ s m _ _ hlt _; exact ⟨rfl, fun _ _ => rfl, hlt, by simp [foldManyPad, run, foldManyDelta]⟩
  | cons p rest ih =>
    intro hof s m hcin hcar hlt hgood; rcases p with ⟨off, isAdd⟩
    dsimp only [foldManyPad]
    obtain ⟨m1, m2, hm_eq⟩ := run_append2 (foldWindowedPad isAdd off w g src view car cin0) (foldManyPad w g src view car cin0 rest) m s
    rw [hm_eq]
    have h1 := foldWindowedPad_correct isAdd off w g src view car cin0 hs hg hv (hof _ List.mem_cons_self) hc hnd s m1 hcin hcar hlt
      (by have hg1 := hgood.1; rwa [ZMod.val_natCast_of_lt hlt] at hg1)
    set s1 := run (foldWindowedPad isAdd off w g src view car cin0) m1 s
    have hsrc_eq : regValue src s1.basis = regValue src s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at this; omega))
    have hcin1 : s1.basis cin0 = false := (h1.2.1 cin0 (fun hm => by
      have := hcnt cin0; have p := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hcin
    have hcar1 : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at this; omega)).trans (hcar u hu)
    have h2 := ih (fun q hq => hof q (List.mem_cons_of_mem _ hq)) s1 m2 hcin1 hcar1 h1.2.2.1
      (by rw [hsrc_eq, h1.2.2.2]; exact hgood.2)
    refine ⟨h2.1.trans h1.1, fun u hu => (h2.2.1 u hu).trans (h1.2.1 u hu), h2.2.2.1, ?_⟩
    rw [h2.2.2.2, hsrc_eq, h1.2.2.2]; simp only [foldManyDelta]; ring

attribute [local irreducible] foldWindowedPad foldManyPad

/-- Zero-`cin0` in-place adder (`1 ≤ src.length < dst.length`, `car.length + 1 = dst.length`):
    bit 0 uses `andFwd`/`andRev` directly (`0` `cin0` wire!), bits `1..` delegate to `addInPlacePad`. -/
def addInPlacePad0 : List Wire → List Wire → List Wire → Program
  | a :: as, b :: bs, c :: cs =>
      andFwd a b c ++ addInPlacePad as bs cs c ++ andRev a b c ++ [CX a b]
  | _, _, _ => []

def subInPlacePad0 (src dst car : List Wire) : Program :=
  notRegister dst ++ addInPlacePad0 src dst car ++ notRegister dst

theorem addInPlacePad0_counts (src dst car : List Wire)
    (hs : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (addInPlacePad0 src dst car) = dst.length - 1 ∧
    measurementCount (addInPlacePad0 src dst car) = dst.length - 1 ∧
    gateSlots (addInPlacePad0 src dst car) ≤ 12 * dst.length := by
  cases src with
  | nil => simp at hs
  | cons a as =>
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have h := addInPlacePad_counts as bs cs c (by simp at hsd; omega) (by simpa using hc)
        have hcx : toffoliCount [CX a b] = 0 ∧ measurementCount [CX a b] = 0 ∧ gateSlots [CX a b] = 1 := ⟨rfl, rfl, rfl⟩
        have h22 := h.2.2
        simp only [addInPlacePad0, toffoliCount_append, measurementCount_append, gateSlots_append,
          (andFwd_counts a b c).1, (andFwd_counts a b c).2.1, (andFwd_counts a b c).2.2,
          (andRev_counts a b c).1, (andRev_counts a b c).2.1, (andRev_counts a b c).2.2,
          hcx.1, hcx.2.1, hcx.2.2, h.1, h.2.1, List.length_cons]
        simp only [List.length_cons] at hsd
        exact ⟨by omega, by omega, by omega⟩

theorem addInPlacePad0_props (src dst car : List Wire)
    (hs : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (src ++ dst ++ car).Nodup) :
    ECDSAAdd.wires (addInPlacePad0 src dst car) ⊆ (src ++ dst ++ car).toFinset ∧
    GatePhysical (addInPlacePad0 src dst car) := by
  have hcnt := List.nodup_iff_count.mp hnd
  cases src with
  | nil => simp at hs
  | cons a as =>
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have hnd_sub : (c :: (as ++ bs ++ cs)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have h := addInPlacePad_props as bs cs c (by simp at hsd; omega) (by simpa using hc) hnd_sub
        have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hac : a ≠ c := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        refine ⟨fun w hw => ?_, ?_⟩
        · simp only [addInPlacePad0, wires_append, Finset.mem_union] at hw
          rcases hw with ((hw | hw) | hw) | hw
          · rw [andFwd_wires] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
          · have hm := List.mem_toFinset.mp (h.1 hw); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
          · rw [andRev_wires] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
          · simp [ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
        · simp only [addInPlacePad0, gatePhysical_append]
          refine ⟨⟨⟨andFwd_physical a b c hac hbc, h.2⟩, andRev_physical a b c⟩, fun i hi => ?_⟩
          simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hab]

theorem addInPlacePad0_correct (src dst car : List Wire)
    (hs : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (src ++ dst ++ car).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) :
    let t := run (addInPlacePad0 src dst car) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ dst → t.basis w = s.basis w) ∧
    regValue dst t.basis = (regValue src s.basis + regValue dst s.basis) % 2 ^ dst.length := by
  have hcnt := List.nodup_iff_count.mp hnd
  cases src with
  | nil => simp at hs
  | cons a as =>
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have hnd_sub : (c :: (as ++ bs ++ cs)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        have hac : a ≠ c := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have ha_n : a ∉ bs := fun hm => by have := hcnt a; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hb_n : b ∉ bs := fun hm => by have := hcnt b; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        have hc_n : c ∉ bs := fun hm => by have := hcnt c; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
        dsimp only [addInPlacePad0]
        obtain ⟨m1, m2, m3, m4, hm_eq⟩ := run_append4 (andFwd a b c) (addInPlacePad as bs cs c) (andRev a b c) [CX a b] m s
        rw [hm_eq]
        set s1 := run (andFwd a b c) m1 s
        have hs1 : s1 = ⟨s.phase, writeBit s.basis c (s.basis a && s.basis b)⟩ := by
          dsimp only [s1]; rw [andFwd_correct, hcar0 c List.mem_cons_self, Bool.false_xor]
        have hrec := addInPlacePad_correct as bs cs c (by simp at hsd; omega) (by simpa using hc) hnd_sub s1 m2 (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => by
            have := hcnt c; have p := List.count_pos_iff.mpr (e ▸ hu); simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
          simp [writeBit, Function.update, huc, hcar0 u (List.mem_cons_of_mem _ hu)])
        set s2 := run (addInPlacePad as bs cs c) m2 s1
        have hs2_a : s2.basis a = s.basis a := by rw [hrec.2.1 a ha_n, hs1]; simp [writeBit, Function.update, hac]
        have hs2_b : s2.basis b = s.basis b := by rw [hrec.2.1 b hb_n, hs1]; simp [writeBit, Function.update, hbc]
        have hs2_c : s2.basis c = (s2.basis a && s2.basis b) := by rw [hrec.2.1 c hc_n, hs1, hs2_a, hs2_b]; simp [writeBit]
        set s3 := run (andRev a b c) m3 s2
        have hs3 : s3 = ⟨s2.phase, writeBit s2.basis c false⟩ := andRev_correct a b c hac hbc s2 hs2_c m3
        have hstep : run [CX a b] m4 s3 = ⟨s3.phase, writeBit s3.basis b (s3.basis b ^^ s3.basis a)⟩ := by simp [run]
        rw [hstep]
        have hs1_as : regValue as s1.basis = regValue as s.basis := regValue_congr _ _ _ (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => by
            have := hcnt c; have p := List.count_pos_iff.mpr (e ▸ hu); simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
          simp [writeBit, Function.update, huc])
        have hs1_bs : regValue bs s1.basis = regValue bs s.basis := regValue_congr _ _ _ (fun u hu => by
          rw [hs1]; have huc : u ≠ c := fun e => hc_n (e ▸ hu); simp [writeBit, Function.update, huc])
        have hs1_c : s1.basis c = (s.basis a && s.basis b) := by rw [hs1]; simp [writeBit]
        refine ⟨by rw [hs3, hrec.1, hs1], fun w hw => ?_, ?_⟩
        · have hwb : w ≠ b := fun e => hw (e ▸ List.mem_cons_self)
          have hwt : w ∉ bs := fun hm => hw (List.mem_cons_of_mem _ hm)
          rw [hs3]; simp only [writeBit, Function.update_of_ne hwb]
          by_cases hwc : w = c
          · subst hwc; simp only [Function.update_self]; exact (hcar0 _ List.mem_cons_self).symm
          · simp only [Function.update_of_ne hwc]; rw [hrec.2.1 w hwt, hs1]; simp [writeBit, Function.update, hwc]
        · have hrv_t : regValue bs (writeBit s3.basis b (s3.basis b ^^ s3.basis a)) = regValue bs s2.basis :=
            regValue_congr _ _ _ (fun u hu => by
              have hub : u ≠ b := fun e => hb_n (e ▸ hu)
              have huc : u ≠ c := fun e => hc_n (e ▸ hu)
              rw [hs3]; simp [writeBit, Function.update, hub, huc])
          simp only [List.length_cons] at hrec ⊢
          rw [regValue_cons b bs, regValue_cons a as, regValue_cons b bs, hrv_t, hrec.2.2, hs1_as, hs1_bs, hs1_c, writeBit, Function.update_self, hs3]
          simp only [writeBit, Function.update_of_ne hac, Function.update_of_ne hbc, hs2_a, hs2_b]
          have hstep' := add_bit_mod_step (s.basis a) (s.basis b) false (regValue as s.basis) (regValue bs s.basis) bs.length
          have hc0 : carryBit (s.basis a) (s.basis b) false = (s.basis a && s.basis b) := by cases s.basis a <;> cases s.basis b <;> decide
          have hx0 : (s.basis b ^^ s.basis a) = (s.basis a ^^ s.basis b ^^ false) := by cases s.basis a <;> cases s.basis b <;> decide
          rw [hx0, ← hc0]; simpa using hstep'

theorem subInPlacePad0_counts (src dst car : List Wire)
    (hs : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (subInPlacePad0 src dst car) = dst.length - 1 ∧
    measurementCount (subInPlacePad0 src dst car) = dst.length - 1 ∧
    gateSlots (subInPlacePad0 src dst car) ≤ 14 * dst.length := by
  have ha := addInPlacePad0_counts src dst car hs hsd hc
  have hn := notRegister_counts dst
  have hns := notRegister_gateSlots dst
  have ha22 := ha.2.2
  simp only [subInPlacePad0, toffoliCount_append, measurementCount_append, gateSlots_append,
    ha.1, ha.2.1, hn.1, hn.2, hns]
  exact ⟨by omega, by omega, by omega⟩

theorem subInPlacePad0_props (src dst car : List Wire)
    (hs : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (src ++ dst ++ car).Nodup) :
    ECDSAAdd.wires (subInPlacePad0 src dst car) ⊆ (src ++ dst ++ car).toFinset ∧
    GatePhysical (subInPlacePad0 src dst car) := by
  have ha := addInPlacePad0_props src dst car hs hsd hc hnd
  have hnw : ECDSAAdd.wires (notRegister dst) ⊆ (src ++ dst ++ car).toFinset := fun w hw => by
    have hm : w ∈ dst := List.mem_toFinset.mp (notRegister_wires_sub dst hw)
    simp only [List.mem_toFinset, List.mem_append]; tauto
  have hnp : GatePhysical (notRegister dst) := notRegister_phys dst
  simp only [subInPlacePad0, wires_append, gatePhysical_append]
  exact ⟨Finset.union_subset (Finset.union_subset hnw ha.1) hnw, ⟨⟨hnp, ha.2⟩, hnp⟩⟩

theorem subInPlacePad0_correct (src dst car : List Wire)
    (hs : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (src ++ dst ++ car).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) :
    let t := run (subInPlacePad0 src dst car) m s
    t.phase = s.phase ∧
    (∀ w, w ∉ dst → t.basis w = s.basis w) ∧
    regValue dst t.basis = (regValue dst s.basis + 2 ^ dst.length - regValue src s.basis) % 2 ^ dst.length := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_dst : dst.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_append] at this; omega
  simp only [subInPlacePad0, run_append]
  generalize m.take _ = m1; generalize m.drop _ = m2
  generalize m1.take _ = m1a; generalize m1.drop _ = m1b
  set s1 := run (notRegister dst) m1a s
  have hs1 := notRegister_val dst hnd_dst s m1a
  have hs1_out : ∀ w, w ∉ dst → s1.basis w = s.basis w := fun w hw => by dsimp only [s1]; rw [hs1.2.1 w hw]
  have hs1_src : regValue src s1.basis = regValue src s.basis := regValue_congr _ _ _ (fun u hu => hs1_out u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega))
  have hs1_car : ∀ u ∈ car, s1.basis u = false := fun u hu => (hs1_out u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega)).trans (hcar0 u hu)
  have ha := addInPlacePad0_correct src dst car hs hsd hc hnd s1 m1b hs1_car
  set s2 := run (addInPlacePad0 src dst car) m1b s1
  have hs3 := notRegister_val dst hnd_dst s2 m2
  refine ⟨hs3.1.trans (ha.1.trans hs1.1), fun w hw => (hs3.2.1 w hw).trans ((ha.2.1 w hw).trans (hs1_out w hw)), ?_⟩
  rw [hs3.2.2, ha.2.2, hs1_src, hs1.2.2]
  set M := 2 ^ dst.length
  set A := regValue src s.basis
  set B := regValue dst s.basis
  have hA : A < M := (regValue_lt src s.basis).trans (Nat.pow_lt_pow_right (by decide) hsd)
  have hB : B < M := regValue_lt dst s.basis
  have hpos : 0 < M := Nat.two_pow_pos _
  by_cases hle : A ≤ B
  · have h1 : A + (M - 1 - B) < M := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : M - 1 - (A + (M - 1 - B)) = B - A := by omega
    have h3 : B + M - A = (B - A) + M := by omega
    rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : A + (M - 1 - B) = (A - 1 - B) + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : M - 1 - (A - 1 - B) = B + M - A := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

/-- Zero-`cin0` windowed fold (`w + g - 1` scratch wires ONLY, `1 ≤ w`). -/
def foldWindowedPad0 (isAdd : Bool) (off w g : Nat) (src view car : List Wire) : Program :=
  if isAdd then addInPlacePad0 src ((view.drop off).take (w + g)) car
  else subInPlacePad0 src ((view.drop off).take (w + g)) car

theorem foldWindowedPad0_counts (isAdd : Bool) (off w g : Nat) (src view car : List Wire)
    (hw1 : 1 ≤ w) (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) :
    toffoliCount (foldWindowedPad0 isAdd off w g src view car) = w + g - 1 ∧
    measurementCount (foldWindowedPad0 isAdd off w g src view car) = w + g - 1 ∧
    gateSlots (foldWindowedPad0 isAdd off w g src view car) ≤ 14 * (w + g) := by
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  cases isAdd with
  | true =>
    have h := addInPlacePad0_counts src ((view.drop off).take (w + g)) car (by omega) (by omega) (by omega)
    simp only [foldWindowedPad0, ↓reduceIte, hdl] at h ⊢; exact ⟨h.1, h.2.1, by omega⟩
  | false =>
    have h := subInPlacePad0_counts src ((view.drop off).take (w + g)) car (by omega) (by omega) (by omega)
    simp only [foldWindowedPad0, Bool.false_eq_true, ↓reduceIte, hdl] at h ⊢; exact h

theorem foldWindowedPad0_props (isAdd : Bool) (off w g : Nat) (src view car : List Wire)
    (hw1 : 1 ≤ w) (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) (hnd : (src ++ view ++ car).Nodup) :
    ECDSAAdd.wires (foldWindowedPad0 isAdd off w g src view car) ⊆ (src ++ view ++ car).toFinset ∧
    GatePhysical (foldWindowedPad0 isAdd off w g src view car) := by
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (src ++ (view.drop off).take (w + g) ++ car).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp1 := (List.take_append_drop off view).symm
    have hsp2 := (List.take_append_drop (w + g) (view.drop off)).symm
    have hle : ((view.drop off).take (w + g)).count u ≤ view.count u := by
      conv_rhs => rw [hsp1, List.count_append, hsp2, List.count_append]
      omega
    simp only [List.count_append] at hu ⊢; omega
  have hsub_fin : (src ++ (view.drop off).take (w + g) ++ car).toFinset ⊆ (src ++ view ++ car).toFinset := by
    intro u hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr h
  cases isAdd with
  | true =>
    have h := addInPlacePad0_props src ((view.drop off).take (w + g)) car (by omega) (by omega) (by omega) hnd_sub
    exact ⟨h.1.trans hsub_fin, h.2⟩
  | false =>
    have h := subInPlacePad0_props src ((view.drop off).take (w + g)) car (by omega) (by omega) (by omega) hnd_sub
    exact ⟨h.1.trans hsub_fin, h.2⟩

theorem foldWindowedPad0_correct (isAdd : Bool) (off w g : Nat) (src view car : List Wire)
    (hw1 : 1 ≤ w) (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) (hnd : (src ++ view ++ car).Nodup)
    (s : State) (m : List Bool) (hcar : ∀ u ∈ car, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold isAdd off w g (regValue src s.basis) (regValue view s.basis)) :
    let out := run (foldWindowedPad0 isAdd off w g src view car) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * ((regValue src s.basis : Nat) : ECDSAAdd.Fp) := by
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (src ++ (view.drop off).take (w + g) ++ car).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp1 := (List.take_append_drop off view).symm
    have hsp2 := (List.take_append_drop (w + g) (view.drop off)).symm
    have hle : ((view.drop off).take (w + g)).count u ≤ view.count u := by
      conv_rhs => rw [hsp1, List.count_append, hsp2, List.count_append]
      omega
    simp only [List.count_append] at hu ⊢; omega
  have hnd_v : view.Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hview_sp : view = view.take off ++ (view.drop off).take (w + g) ++ view.drop (off + (w + g)) := by
    have h1 := (List.take_append_drop off view).symm
    have h2 : view.drop off = (view.drop off).take (w + g) ++ view.drop (off + (w + g)) := by
      simpa [List.drop_drop] using (List.take_append_drop (w + g) (view.drop off)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_v := List.nodup_iff_count.mp (hview_sp ▸ hnd_v)
  have hlo_len : (view.take off).length = off := by simp [hv]; omega
  have hmid_val : regValue ((view.drop off).take (w + g)) s.basis = (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) :=
    regValue_slice_eq view off (w + g) (by omega) s.basis
  have hv_decomp : regValue view s.basis =
      regValue (view.take off) s.basis + 2 ^ off * (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by
    conv_lhs => rw [hview_sp]
    rw [regValue_append, regValue_append, List.length_append, hlo_len, hdl, pow_add]; ring
  set out := run (foldWindowedPad0 isAdd off w g src view car) m s
  have hout_core : out.phase = s.phase ∧ (∀ u, u ∉ (view.drop off).take (w + g) → out.basis u = s.basis u) ∧
      regValue ((view.drop off).take (w + g)) out.basis =
        if isAdd then (regValue ((view.drop off).take (w + g)) s.basis + regValue src s.basis) % 2 ^ (w + g)
        else (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) - regValue src s.basis) % 2 ^ (w + g) := by
    cases isAdd with
    | true =>
      have h := addInPlacePad0_correct src ((view.drop off).take (w + g)) car (by omega) (by omega) (by omega) hnd_sub s m hcar
      dsimp only [out, foldWindowedPad0] at h ⊢
      simp only [↓reduceIte, hdl] at h ⊢
      exact ⟨h.1, h.2.1, by rw [h.2.2, Nat.add_comm (regValue src s.basis)]⟩
    | false =>
      have h := subInPlacePad0_correct src ((view.drop off).take (w + g)) car (by omega) (by omega) (by omega) hnd_sub s m hcar
      dsimp only [out, foldWindowedPad0] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, hdl] at h ⊢
      exact h
  have hlo_eq : regValue (view.take off) out.basis = regValue (view.take off) s.basis :=
    regValue_congr _ _ _ (fun u hu => hout_core.2.1 u (fun hm => by
      have := hcnt_v u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega))
  have hhi_eq : regValue (view.drop (off + (w + g))) out.basis = regValue (view.drop (off + (w + g))) s.basis :=
    regValue_congr _ _ _ (fun u hu => hout_core.2.1 u (fun hm => by
      have := hcnt_v u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega))
  have hv_out_decomp : regValue view out.basis =
      regValue (view.take off) s.basis + 2 ^ off * (regValue ((view.drop off).take (w + g)) out.basis + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by
    conv_lhs => rw [hview_sp]
    rw [regValue_append, regValue_append, List.length_append, hlo_len, hdl, hlo_eq, hhi_eq, pow_add]; ring
  refine ⟨hout_core.1, fun u hu => hout_core.2.1 u (fun hm => hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))), ?_, ?_⟩
  · cases isAdd with
    | true =>
      simp only [GoodFold, ↓reduceIte] at hgood
      have hc2 := hout_core.2.2; simp only [↓reduceIte] at hc2
      rw [hc2, hmid_val, Nat.mod_eq_of_lt hgood.1] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis = regValue view s.basis + 2 ^ off * regValue src s.basis := by
        calc regValue view out.basis
            = regValue (view.take off) s.basis + 2 ^ off * (regValue view s.basis / 2 ^ off % 2 ^ (w + g) + regValue src s.basis + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := hv_out_decomp
          _ = (regValue (view.take off) s.basis + 2 ^ off * (regValue view s.basis / 2 ^ off % 2 ^ (w + g) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis)) + 2 ^ off * regValue src s.basis := by
              generalize regValue view s.basis / 2 ^ off % 2 ^ (w + g) = M
              generalize regValue (view.drop (off + (w + g))) s.basis = H
              ring
          _ = regValue view s.basis + 2 ^ off * regValue src s.basis := by rw [← hv_d]
      rw [heq, Nat.mul_comm]; exact hgood.2
    | false =>
      simp only [GoodFold, Bool.false_eq_true, ↓reduceIte] at hgood
      have hsrc_lt : regValue src s.basis < 2 ^ (w + g) :=
        (regValue_lt src s.basis).trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsub_eq : (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) - regValue src s.basis) % 2 ^ (w + g) =
          regValue ((view.drop off).take (w + g)) s.basis - regValue src s.basis := by
        rw [hmid_val]
        have h1 : (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) + 2 ^ (w + g) - regValue src s.basis =
            ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hc2 := hout_core.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hc2
      rw [hc2, hsub_eq, hmid_val] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis + 2 ^ off * regValue src s.basis = regValue view s.basis := by
        have h1 : ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis =
            (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) := Nat.sub_add_cancel hgood
        rw [hv_out_decomp]; conv_rhs => rw [hv_d]
        calc regValue (view.take off) s.basis + 2 ^ off * (((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) + 2 ^ off * regValue src s.basis
            = regValue (view.take off) s.basis + 2 ^ off * ((((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by ring
          _ = _ := by rw [h1]
      omega
  · cases isAdd with
    | true =>
      simp only [GoodFold, ↓reduceIte] at hgood
      have hc2 := hout_core.2.2; simp only [↓reduceIte] at hc2
      rw [hc2, hmid_val, Nat.mod_eq_of_lt hgood.1] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis = regValue view s.basis + 2 ^ off * regValue src s.basis := by
        calc regValue view out.basis
            = regValue (view.take off) s.basis + 2 ^ off * (regValue view s.basis / 2 ^ off % 2 ^ (w + g) + regValue src s.basis + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := hv_out_decomp
          _ = (regValue (view.take off) s.basis + 2 ^ off * (regValue view s.basis / 2 ^ off % 2 ^ (w + g) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis)) + 2 ^ off * regValue src s.basis := by
              generalize regValue view s.basis / 2 ^ off % 2 ^ (w + g) = M
              generalize regValue (view.drop (off + (w + g))) s.basis = H
              ring
          _ = regValue view s.basis + 2 ^ off * regValue src s.basis := by rw [← hv_d]
      rw [heq]; simp only [↓reduceIte, one_mul, Nat.cast_add, Nat.cast_mul]
    | false =>
      simp only [GoodFold, Bool.false_eq_true, ↓reduceIte] at hgood
      have hsrc_lt : regValue src s.basis < 2 ^ (w + g) :=
        (regValue_lt src s.basis).trans (Nat.pow_lt_pow_right (by decide) (by omega))
      have hsub_eq : (regValue ((view.drop off).take (w + g)) s.basis + 2 ^ (w + g) - regValue src s.basis) % 2 ^ (w + g) =
          regValue ((view.drop off).take (w + g)) s.basis - regValue src s.basis := by
        rw [hmid_val]
        have h1 : (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) + 2 ^ (w + g) - regValue src s.basis =
            ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hc2 := hout_core.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hc2
      rw [hc2, hsub_eq, hmid_val] at hv_out_decomp
      have hv_d := hv_decomp; rw [hmid_val] at hv_d
      have heq : regValue view out.basis + 2 ^ off * regValue src s.basis = regValue view s.basis := by
        have h1 : ((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis =
            (regValue view s.basis / 2 ^ off) % 2 ^ (w + g) := Nat.sub_add_cancel hgood
        rw [hv_out_decomp]; conv_rhs => rw [hv_d]
        calc regValue (view.take off) s.basis + 2 ^ off * (((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) + 2 ^ off * regValue src s.basis
            = regValue (view.take off) s.basis + 2 ^ off * ((((regValue view s.basis / 2 ^ off) % 2 ^ (w + g) - regValue src s.basis) + regValue src s.basis) + 2 ^ (w + g) * regValue (view.drop (off + (w + g))) s.basis) := by ring
          _ = _ := by rw [h1]
      have hc' := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) heq
      simp only [Nat.cast_add, Nat.cast_mul, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
      linear_combination hc'

attribute [local irreducible] addInPlacePad0 subInPlacePad0 foldWindowedPad0

-- ============================================================================
-- SECTION 3: `dHiFwd`/`dHiRev` (`w ∈ {62, 64}`) & `mul977OopFwd`/`mul977OopRev` (`w = 31`)
-- ============================================================================

/-- Computes `dHi = pa + (~hi)` (exact `w`-bit integer, ZERO overflow!) into clean `dHi` (`w` wires)
    in `w - 1` Toffolis forward, `0` reverse (`w = 62` → `61` Tof; `w = 64` → `63` Tof).
    Combined with `~lo32`: `D = (~lo32) + 2^32 * dHi = (2^w - 1) + (2^32 - 1) * pa`. -/
def dHiFwd (pa dHi : List Wire) : Program :=
  let lo32 := pa.take 32
  let hi := pa.drop 32
  notRegister hi ++
  addOopPad true hi lo32 (dHi.take 33) ++
  notRegister hi ++
  addOopPad false [] hi (dHi.drop 32)

def dHiRev (pa dHi : List Wire) : Program :=
  let lo32 := pa.take 32
  let hi := pa.drop 32
  eraseOopPad false [] hi (dHi.drop 32) ++
  notRegister hi ++
  eraseOopPad true hi lo32 (dHi.take 33) ++
  notRegister hi

theorem dHiFwd_counts (w : Nat) (hw : 33 ≤ w ∧ w ≤ 64) (pa dHi : List Wire)
    (hp : pa.length = w) (hd : dHi.length = w) :
    toffoliCount (dHiFwd pa dHi) = w - 1 ∧ measurementCount (dHiFwd pa dHi) = 0 ∧
    gateSlots (dHiFwd pa dHi) ≤ 10 * w := by
  have h1 := addOopPad_counts true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl)
  have h2 := addOopPad_counts false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega))
  have hn := notRegister_counts (pa.drop 32)
  have hns : gateSlots (notRegister (pa.drop 32)) = w - 32 := by rw [notRegister_gateSlots]; simp [hp]
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  simp only [List.length_take, List.length_drop, hp, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s
  unfold dHiFwd; simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, hn.1, hn.2, hns]
  have hmin : min 32 w = 32 := Nat.min_eq_left (by have := hw.1; omega)
  rw [hmin] at h1t h1s
  have := hw.1; have := hw.2; exact ⟨by omega, trivial, by omega⟩

theorem dHiRev_counts (w : Nat) (hw : 33 ≤ w ∧ w ≤ 64) (pa dHi : List Wire)
    (hp : pa.length = w) (hd : dHi.length = w) :
    toffoliCount (dHiRev pa dHi) = 0 ∧ measurementCount (dHiRev pa dHi) = w - 1 ∧
    gateSlots (dHiRev pa dHi) ≤ 8 * w := by
  have h1 := eraseOopPad_counts true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl)
  have h2 := eraseOopPad_counts false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega))
  have hn := notRegister_counts (pa.drop 32)
  have hns : gateSlots (notRegister (pa.drop 32)) = w - 32 := by rw [notRegister_gateSlots]; simp [hp]
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  simp only [List.length_take, List.length_drop, hp, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s
  unfold dHiRev; simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, hn.1, hn.2, hns]
  have hmin : min 32 w = 32 := Nat.min_eq_left (by have := hw.1; omega)
  rw [hmin] at h1m h1s
  have := hw.1; have := hw.2; exact ⟨trivial, by omega, by omega⟩

theorem dHiFwd_props (w : Nat) (hw : 33 ≤ w ∧ w ≤ 64) (pa dHi : List Wire)
    (hp : pa.length = w) (hd : dHi.length = w) (hnd : (pa ++ dHi).Nodup) :
    ECDSAAdd.wires (dHiFwd pa dHi) ⊆ (pa ++ dHi).toFinset ∧ GatePhysical (dHiFwd pa dHi) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hpa_sp : pa = pa.take 32 ++ pa.drop 32 := (List.take_append_drop 32 pa).symm
  have hnd1 : (pa.drop 32 ++ pa.take 32 ++ dHi.take 33).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 33 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append] at hu ⊢; omega
  have hnd2 : ([] ++ pa.drop 32 ++ dHi.drop 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 32 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append, List.count_nil] at hu ⊢; omega
  have hc1 := oop_conds_of_nodup (by simp [hp]; omega) hnd1
  have hc2 := oop_conds_of_nodup (by simp) hnd2
  have hp1 := addOopPad_props true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
  have hp2 := addOopPad_props false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega)) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hnw : ECDSAAdd.wires (notRegister (pa.drop 32)) ⊆ (pa ++ dHi).toFinset := fun u hu =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_toFinset.mp (notRegister_wires_sub _ hu))))
  have hnp : GatePhysical (notRegister (pa.drop 32)) := notRegister_phys (pa.drop 32)
  unfold dHiFwd; simp only [wires_append, gatePhysical_append]
  refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset hnw (fun u hu => ?_)) hnw) (fun u hu => ?_), ⟨⟨⟨hnp, hp1.2⟩, hnp⟩, hp2.2⟩⟩
  · have hm := List.mem_toFinset.mp (hp1.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (List.mem_of_mem_take h)
  · have hm := List.mem_toFinset.mp (hp2.1 hu); simp only [List.mem_toFinset, List.mem_append, List.not_mem_nil, false_or] at hm ⊢
    rcases hm with h | h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inr (List.mem_of_mem_drop h)

theorem dHiRev_props (w : Nat) (hw : 33 ≤ w ∧ w ≤ 64) (pa dHi : List Wire)
    (hp : pa.length = w) (hd : dHi.length = w) (hnd : (pa ++ dHi).Nodup) :
    ECDSAAdd.wires (dHiRev pa dHi) ⊆ (pa ++ dHi).toFinset ∧ GatePhysical (dHiRev pa dHi) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hpa_sp : pa = pa.take 32 ++ pa.drop 32 := (List.take_append_drop 32 pa).symm
  have hnd1 : (pa.drop 32 ++ pa.take 32 ++ dHi.take 33).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 33 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append] at hu ⊢; omega
  have hnd2 : ([] ++ pa.drop 32 ++ dHi.drop 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 32 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append, List.count_nil] at hu ⊢; omega
  have hc1 := oop_conds_of_nodup (by simp [hp]; omega) hnd1
  have hc2 := oop_conds_of_nodup (by simp) hnd2
  have hp1 := eraseOopPad_props true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
  have hp2 := eraseOopPad_props false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega)) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hnw : ECDSAAdd.wires (notRegister (pa.drop 32)) ⊆ (pa ++ dHi).toFinset := fun u hu =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_toFinset.mp (notRegister_wires_sub _ hu))))
  have hnp : GatePhysical (notRegister (pa.drop 32)) := notRegister_phys (pa.drop 32)
  unfold dHiRev; simp only [wires_append, gatePhysical_append]
  refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset (fun u hu => ?_) hnw) (fun u hu => ?_)) hnw, ⟨⟨⟨hp2.2, hnp⟩, hp1.2⟩, hnp⟩⟩
  · have hm := List.mem_toFinset.mp (hp2.1 hu); simp only [List.mem_toFinset, List.mem_append, List.not_mem_nil, false_or] at hm ⊢
    rcases hm with h | h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inr (List.mem_of_mem_drop h)
  · have hm := List.mem_toFinset.mp (hp1.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inl (List.mem_of_mem_take h)
    · exact Or.inr (List.mem_of_mem_take h)

theorem dHiFwd_correct (w : Nat) (hw : 33 ≤ w ∧ w ≤ 64) (pa dHi : List Wire)
    (hp : pa.length = w) (hd : dHi.length = w) (hnd : (pa ++ dHi).Nodup)
    (s : State) (m : List Bool) (hd0 : ∀ u ∈ dHi, s.basis u = false) :
    let t := run (dHiFwd pa dHi) m s
    t.phase = s.phase ∧
    (∀ u, u ∉ dHi → t.basis u = s.basis u) ∧
    (2 ^ 32 - 1 - regValue (pa.take 32) s.basis) + 2 ^ 32 * regValue dHi t.basis =
      (2 ^ w - 1) + (2 ^ 32 - 1) * regValue pa s.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hpa_sp : pa = pa.take 32 ++ pa.drop 32 := (List.take_append_drop 32 pa).symm
  have hnd_hi : (pa.drop 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    conv at hu => lhs; rw [hpa_sp]; simp only [List.count_append]
    omega
  have hnd1 : (pa.drop 32 ++ pa.take 32 ++ dHi.take 33).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 33 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append] at hu ⊢; omega
  have hnd2 : ([] ++ pa.drop 32 ++ dHi.drop 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 32 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append, List.count_nil] at hu ⊢; omega
  have hd_sp32 : dHi = dHi.take 32 ++ dHi.drop 32 := (List.take_append_drop 32 dHi).symm
  have hd_take33 : dHi.take 33 = dHi.take 32 ++ [(dHi.drop 32).headD 0] := by
    have h1 : dHi.take 33 = dHi.take 32 ++ (dHi.drop 32).take 1 := by
      rw [show (33 : Nat) = 32 + 1 from rfl, List.take_add]
    rw [h1]; congr 1
    cases h : dHi.drop 32 with
    | nil =>
      have hlen : (dHi.drop 32).length = w - 32 := by simp [hd]
      rw [h] at hlen; simp at hlen; omega
    | cons x xs => rfl
  unfold dHiFwd; dsimp only
  obtain ⟨m1, m2, m3, m4, hm_eq⟩ := run_append4 (notRegister (pa.drop 32)) (addOopPad true (pa.drop 32) (pa.take 32) (dHi.take 33)) (notRegister (pa.drop 32)) (addOopPad false [] (pa.drop 32) (dHi.drop 32)) m s
  rw [hm_eq]
  set s1 := run (notRegister (pa.drop 32)) m1 s
  have h1 := notRegister_val (pa.drop 32) hnd_hi s m1
  have hs1_lo : regValue (pa.take 32) s1.basis = regValue (pa.take 32) s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
    have := hcnt u; conv at this => lhs; rw [hpa_sp]; simp only [List.count_append]
    have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; omega))
  have hs1_d : ∀ u ∈ dHi, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; conv at this => lhs; rw [hpa_sp]; simp only [List.count_append]
    have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; omega)).trans (hd0 u hu)
  have hc1 := oop_conds_of_nodup (by simp [hp]; omega) hnd1
  have hc2 := oop_conds_of_nodup (by simp) hnd2
  set s2 := run (addOopPad true (pa.drop 32) (pa.take 32) (dHi.take 33)) m2 s1
  have h2 := addOopPad_correct true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2 s1 m2
    (fun u hu => hs1_d u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  have hs1_hd : s1.basis ((dHi.take 33).headD 0) = false := by
    have hne : 0 < (dHi.take 33).length := by simp [hd]; omega
    have hmem : (dHi.take 33).headD 0 ∈ dHi.take 33 := by
      cases h : dHi.take 33 with | nil => rw [h] at hne; simp at hne | cons x _ => exact List.mem_cons_self
    exact hs1_d _ (List.mem_of_mem_take hmem)
  set s3 := run (notRegister (pa.drop 32)) m3 s2
  have h3 := notRegister_val (pa.drop 32) hnd_hi s2 m3
  have hs3_hi : regValue (pa.drop 32) s3.basis = regValue (pa.drop 32) s.basis := by
    have h2hi : ∀ u ∈ pa.drop 32, s2.basis u = s1.basis u := fun u hu => h2.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hu); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_append] at this; omega)
    have h2eq : regValue (pa.drop 32) s2.basis = regValue (pa.drop 32) s1.basis := regValue_congr _ _ _ h2hi
    rw [h3.2.2, h2eq, h1.2.2]
    have hlt := regValue_lt (pa.drop 32) s.basis; omega
  have hs3_d : ∀ u ∈ dHi, s3.basis u = s2.basis u := fun u hu => h3.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
    simp only [List.count_append] at this; omega)
  have hs3_drop33 : ∀ u ∈ (dHi.drop 32).drop 1, s3.basis u = false := fun u hu => by
    have hmem : u ∈ dHi.drop 33 := by simpa [List.drop_drop] using hu
    rw [hs3_d u (List.mem_of_mem_drop hmem), h2.2.1 u (fun hm => by
      have := hcnt u; have hd_sp := (List.take_append_drop 33 dHi).symm
      conv at this => lhs; rw [hd_sp]; simp only [List.count_append]
      have p1 := List.count_pos_iff.mpr hmem; have p2 := List.count_pos_iff.mpr hm; omega),
      hs1_d u (List.mem_of_mem_drop hmem)]
  set s4 := run (addOopPad false [] (pa.drop 32) (dHi.drop 32)) m4 s3
  have h4 := addOopPad_correct false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega)) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2 s3 m4 hs3_drop33
  refine ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)), fun u hu => ?_, ?_⟩
  · have hnd32 : u ∉ dHi.drop 32 := fun hm => hu (List.mem_of_mem_drop hm)
    have hnt33 : u ∉ dHi.take 33 := fun hm => hu (List.mem_of_mem_take hm)
    rw [h4.2.1 u hnd32]
    by_cases hhi : u ∈ pa.drop 32
    · have ha : s3.basis u = !(s2.basis u) := by
        -- notRegister flips u twice
        exact notRegister_basis_mem (pa.drop 32) hnd_hi u hhi s2 m3
      have hfl1 := notRegister_basis_mem (pa.drop 32) hnd_hi u hhi s m1
      rw [ha, h2.2.1 u hnt33, hfl1, Bool.not_not]
    · rw [h3.2.1 u hhi, h2.2.1 u hnt33, h1.2.1 u hhi]
  · have hd_take32_eq : regValue (dHi.take 32) s4.basis = regValue (dHi.take 32) s2.basis :=
      regValue_congr _ _ _ (fun u hu => by
        rw [h4.2.1 u (fun hm => by
          have := hcnt u; conv at this => lhs; rw [hd_sp32]; simp only [List.count_append]
          have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; omega),
          hs3_d u (List.mem_of_mem_take hu)])
    have hpa_val : regValue pa s.basis = regValue (pa.take 32) s.basis + 2 ^ 32 * regValue (pa.drop 32) s.basis := by
      conv_lhs => rw [hpa_sp]
      rw [regValue_append, show (pa.take 32).length = 32 by simp [hp]; omega]
    have h2_val : regValue (dHi.take 32) s2.basis + 2 ^ 32 * (s2.basis ((dHi.drop 32).headD 0)).toNat =
        (2 ^ (w - 32) - 1 - regValue (pa.drop 32) s.basis) + regValue (pa.take 32) s.basis := by
      have hr : regValue (dHi.take 33) s2.basis =
          (regValue (pa.drop 32) s1.basis + regValue (pa.take 32) s1.basis +
            (s1.basis ((dHi.take 33).headD 0)).toNat) % 2 ^ (dHi.take 33).length := h2.2.2
      rw [hs1_lo, h1.2.2, hs1_hd, Bool.toNat_false, Nat.add_zero, show (pa.drop 32).length = w - 32 by simp [hp],
          show (dHi.take 33).length = 33 by simp [hd]; omega] at hr
      rw [hd_take33, regValue_append, show (dHi.take 32).length = 32 by simp [hd]; omega, regValue_one] at hr
      have hsum_lt : (2 ^ (w - 32) - 1 - regValue (pa.drop 32) s.basis) + regValue (pa.take 32) s.basis < 2 ^ 33 := by
        have hlo := regValue_lt (pa.take 32) s.basis
        have hlt_lo : (pa.take 32).length = 32 := by simp [hp]; omega
        rw [hlt_lo] at hlo
        have hp_le : 2 ^ (w - 32) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rwa [Nat.mod_eq_of_lt hsum_lt] at hr
    have hc32_eq : s3.basis ((dHi.drop 32).headD 0) = s2.basis ((dHi.drop 32).headD 0) := by
      have hmem : (dHi.drop 32).headD 0 ∈ dHi := by
        cases h : dHi.drop 32 with
        | nil =>
      have hlen : (dHi.drop 32).length = w - 32 := by simp [hd]
      rw [h] at hlen; simp at hlen; omega
        | cons x _ => exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
      exact hs3_d _ hmem
    have h4_val : regValue (dHi.drop 32) s4.basis =
        regValue (pa.drop 32) s.basis + (s2.basis ((dHi.drop 32).headD 0)).toNat := by
      have hr := h4.2.2
      simp only [regValue_nil, Nat.zero_add, show (dHi.drop 32).length = w - 32 by simp [hd]] at hr
      rw [hs3_hi, hc32_eq] at hr
      have hhi_lt : regValue (pa.drop 32) s.basis < 2 ^ (w - 32) := by
        have := regValue_lt (pa.drop 32) s.basis; rwa [show (pa.drop 32).length = w - 32 by simp [hp]] at this
      have hc_le : (s2.basis ((dHi.drop 32).headD 0)).toNat ≤ 1 := by cases s2.basis ((dHi.drop 32).headD 0) <;> decide
      have hno_ov : regValue (pa.drop 32) s.basis + (s2.basis ((dHi.drop 32).headD 0)).toNat < 2 ^ (w - 32) := by
        by_contra hge
        have hhi_max : regValue (pa.drop 32) s.basis = 2 ^ (w - 32) - 1 := by omega
        have hc1 : (s2.basis ((dHi.drop 32).headD 0)).toNat = 1 := by omega
        have hlo_lt : regValue (pa.take 32) s.basis < 2 ^ 32 := by
          have := regValue_lt (pa.take 32) s.basis; rwa [show (pa.take 32).length = 32 by simp [hp]; omega] at this
        rw [hhi_max, hc1] at h2_val; omega
      rwa [Nat.mod_eq_of_lt hno_ov] at hr
    have hd_full : regValue dHi s4.basis = regValue (dHi.take 32) s2.basis + 2 ^ 32 * regValue (dHi.drop 32) s4.basis := by
      conv_lhs => rw [hd_sp32]
      rw [regValue_append, show (dHi.take 32).length = 32 by simp [hd]; omega, hd_take32_eq]
    have hpow : 2 ^ 32 * 2 ^ (w - 32) = 2 ^ w := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hlo_lt : regValue (pa.take 32) s.basis < 2 ^ 32 := by
      have := regValue_lt (pa.take 32) s.basis; rwa [show (pa.take 32).length = 32 by simp [hp]; omega] at this
    have hhi_lt : regValue (pa.drop 32) s.basis < 2 ^ (w - 32) := by
      have := regValue_lt (pa.drop 32) s.basis; rwa [show (pa.drop 32).length = w - 32 by simp [hp]] at this
    have h1_pos : 1 ≤ 2 ^ (w - 32) := Nat.one_le_pow _ _ (by decide)
    rw [hd_full, h4_val, hpa_val]
    zify [Nat.le_sub_one_of_lt hlo_lt, Nat.le_sub_one_of_lt hhi_lt, h1_pos, Nat.one_le_pow w 2 (by decide), show (1 : Nat) ≤ 2 ^ 32 by decide] at h2_val ⊢
    have hpowZ : ((2 ^ 32 : Nat) : Int) * ((2 ^ (w - 32) : Nat) : Int) = ((2 ^ w : Nat) : Int) := by exact_mod_cast hpow
    nlinarith [hpowZ]

theorem dHiRev_roundtrip (w : Nat) (hw : 33 ≤ w ∧ w ≤ 64) (pa dHi : List Wire)
    (hp : pa.length = w) (hd : dHi.length = w) (hnd : (pa ++ dHi).Nodup)
    (s t : State) (m : List Bool) (hd0 : ∀ u ∈ dHi, s.basis u = false)
    (hagree : ∀ u ∈ pa ++ dHi, t.basis u = (run (dHiFwd pa dHi) [] s).basis u) :
    let u := run (dHiRev pa dHi) m t
    u.phase = t.phase ∧
    (∀ q ∈ dHi, u.basis q = false) ∧
    (∀ q, q ∉ dHi → u.basis q = t.basis q) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hpa_sp : pa = pa.take 32 ++ pa.drop 32 := (List.take_append_drop 32 pa).symm
  have hnd_hi : (pa.drop 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    conv at hu => lhs; rw [hpa_sp]; simp only [List.count_append]
    omega
  have hnd1 : (pa.drop 32 ++ pa.take 32 ++ dHi.take 33).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 33 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append] at hu ⊢; omega
  have hnd2 : ([] ++ pa.drop 32 ++ dHi.drop 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hd_sp := (List.take_append_drop 32 dHi).symm
    conv at hu => lhs; rw [hpa_sp, hd_sp]; simp only [List.count_append]
    simp only [List.count_append, List.count_nil] at hu ⊢; omega
  set s1 := run (notRegister (pa.drop 32)) [] s
  set s2 := run (addOopPad true (pa.drop 32) (pa.take 32) (dHi.take 33)) [] s1
  set s3 := run (notRegister (pa.drop 32)) [] s2
  have hs1 := notRegister_val (pa.drop 32) hnd_hi s []
  have hs1_d : ∀ u ∈ dHi, s1.basis u = false := fun u hu => (hs1.2.1 u (fun hm => by
    have := hcnt u; conv at this => lhs; rw [hpa_sp]; simp only [List.count_append]
    have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; omega)).trans (hd0 u hu)
  have hc1 := oop_conds_of_nodup (by simp [hp]; omega) hnd1
  have hc2 := oop_conds_of_nodup (by simp) hnd2
  have hs2 := addOopPad_correct true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2 s1 []
    (fun u hu => hs1_d u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  have hs3 := notRegister_val (pa.drop 32) hnd_hi s2 []
  have hs3_drop33 : ∀ u ∈ (dHi.drop 32).drop 1, s3.basis u = false := fun u hu => by
    have hmem : u ∈ dHi.drop 33 := by simpa [List.drop_drop] using hu
    rw [hs3.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hmem); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
      simp only [List.count_append] at this; omega),
      hs2.2.1 u (fun hm => by
        have := hcnt u; have hd_sp := (List.take_append_drop 33 dHi).symm
        conv at this => lhs; rw [hd_sp]; simp only [List.count_append]
        have p1 := List.count_pos_iff.mpr hmem; have p2 := List.count_pos_iff.mpr hm; omega),
      hs1_d u (List.mem_of_mem_drop hmem)]
  have hfwd_eq : run (dHiFwd pa dHi) [] s = run (addOopPad false [] (pa.drop 32) (dHi.drop 32)) [] s3 := by
    dsimp only [s3, s2, s1, dHiFwd]; simp only [run_append, List.take_nil, List.drop_nil]
  unfold dHiRev; dsimp only
  obtain ⟨m1, m2, m3, m4, hm_eq⟩ := run_append4 (eraseOopPad false [] (pa.drop 32) (dHi.drop 32)) (notRegister (pa.drop 32)) (eraseOopPad true (pa.drop 32) (pa.take 32) (dHi.take 33)) (notRegister (pa.drop 32)) m t
  rw [hm_eq]
  have h4 := eraseOopPad_roundtrip false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega))
    hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2 s3 t m1 hs3_drop33 (fun u hu => by
      rw [← hfwd_eq]; exact hagree u (by
        simp only [List.mem_append, List.not_mem_nil, false_or] at hu ⊢
        rcases hu with h | h
        · exact Or.inl (List.mem_of_mem_drop h)
        · exact Or.inr (List.mem_of_mem_drop h)))
  set t1 := run (eraseOopPad false [] (pa.drop 32) (dHi.drop 32)) m1 t
  set t2 := run (notRegister (pa.drop 32)) m2 t1
  have ht2 := notRegister_val (pa.drop 32) hnd_hi t1 m2
  have hs4 := addOopPad_correct false [] (pa.drop 32) (dHi.drop 32) (by simp) (by simp [hp, hd]) (Or.inl (by simp [hp]; have := hw.1; omega)) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2 s3 [] hs3_drop33
  have ht2_ag : ∀ u ∈ pa.drop 32 ++ pa.take 32 ++ dHi.take 33, t2.basis u = s2.basis u := fun u hu => by
    simp only [List.mem_append] at hu
    rcases hu with (h | h) | h
    · have hnd32 : u ∉ dHi.drop 32 := fun hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop h); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
        simp only [List.count_append] at this; omega
      have hfl1 := notRegister_basis_mem (pa.drop 32) hnd_hi u h t1 m2
      have hfl2 := notRegister_basis_mem (pa.drop 32) hnd_hi u h s2 []
      have hag := hagree u (List.mem_append_left _ (List.mem_of_mem_drop h))
      rw [hfwd_eq, hs4.2.1 u hnd32] at hag
      rw [hfl1, h4.2.2 u hnd32, hag, hfl2, Bool.not_not]
    · have hnhi : u ∉ pa.drop 32 := fun hm => by
        have := hcnt u; conv at this => lhs; rw [hpa_sp]; simp only [List.count_append]
        have p1 := List.count_pos_iff.mpr h; have p2 := List.count_pos_iff.mpr hm; omega
      have hnd32 : u ∉ dHi.drop 32 := fun hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take h); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
        simp only [List.count_append] at this; omega
      rw [ht2.2.1 u hnhi, h4.2.2 u hnd32]
      have hag := hagree u (List.mem_append_left _ (List.mem_of_mem_take h))
      rw [hfwd_eq, hs4.2.1 u hnd32, hs3.2.1 u hnhi] at hag; exact hag
    · have hnhi : u ∉ pa.drop 32 := fun hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take h); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
        simp only [List.count_append] at this; omega
      rw [ht2.2.1 u hnhi]
      by_cases h32 : u ∈ dHi.drop 32
      · rw [h4.2.1 u h32, hs3.2.1 u hnhi]
      · rw [h4.2.2 u h32]
        have hag := hagree u (List.mem_append_right _ (List.mem_of_mem_take h))
        rw [hfwd_eq, hs4.2.1 u h32, hs3.2.1 u hnhi] at hag; exact hag
  have h1 := eraseOopPad_roundtrip true (pa.drop 32) (pa.take 32) (dHi.take 33) (by simp [hp]; omega) (by simp [hp, hd]; omega) (Or.inr rfl)
    hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2 s1 t2 m3 (fun u hu => hs1_d u (List.mem_of_mem_take (List.mem_of_mem_drop hu))) ht2_ag
  set t3 := run (eraseOopPad true (pa.drop 32) (pa.take 32) (dHi.take 33)) m3 t2
  have ht4 := notRegister_val (pa.drop 32) hnd_hi t3 m4
  refine ⟨ht4.1.trans (h1.1.trans (ht2.1.trans h4.1)), fun q hq => ?_, fun q hq => ?_⟩
  · have hnhi : q ∉ pa.drop 32 := fun hm => by
      have := hcnt q; have p1 := List.count_pos_iff.mpr hq; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
      simp only [List.count_append] at this; omega
    rw [ht4.2.1 q hnhi]
    by_cases h33 : q ∈ dHi.take 33
    · rw [h1.2.1 q h33, hs1_d q hq]
    · have h32 : q ∈ dHi.drop 32 := by
        have hsp := (List.take_append_drop 33 dHi).symm
        have hm : q ∈ dHi.take 33 ++ dHi.drop 33 := hsp ▸ hq
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact absurd hm1 h33
        · have hsub : dHi.drop 33 = (dHi.drop 32).drop 1 := by simp [List.drop_drop]
          exact List.mem_of_mem_drop (hsub ▸ hm2)
      have h33' : q ∈ (dHi.drop 32).drop 1 := by
        have hsp := (List.take_append_drop 33 dHi).symm
        have hm : q ∈ dHi.take 33 ++ dHi.drop 33 := hsp ▸ hq
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact absurd hm1 h33
        · simpa [List.drop_drop] using hm2
      rw [h1.2.2 q h33, ht2.2.1 q hnhi, h4.2.1 q h32, hs3_drop33 q h33']
  · have hnd32 : q ∉ dHi.drop 32 := fun hm => hq (List.mem_of_mem_drop hm)
    have hnt33 : q ∉ dHi.take 33 := fun hm => hq (List.mem_of_mem_take hm)
    by_cases hhi : q ∈ pa.drop 32
    · have hfl4 := notRegister_basis_mem (pa.drop 32) hnd_hi q hhi t3 m4
      have hfl2 := notRegister_basis_mem (pa.drop 32) hnd_hi q hhi t1 m2
      rw [hfl4, h1.2.2 q hnt33, hfl2, Bool.not_not, h4.2.2 q hnd32]
    · rw [ht4.2.1 q hhi, h1.2.2 q hnt33, ht2.2.1 q hhi, h4.2.2 q hnd32]

attribute [local irreducible] dHiFwd dHiRev

-- ============================================================================
-- SECTION 3b: `mul977OopFwd` / `mul977OopRev` (31-bit `x` → 41-bit `977*x`, 95 Tof, 98 wires)
-- ============================================================================

/-- Out-of-place `977 * x` for 31-bit `x` using `work98` (`98` clean wires = `a_hi (32) ++ b_hi (31) ++ c_hi (35)`).
    Output wire list is `mul977Out x work98 := x.take 4 ++ work98.take 2 ++ work98.drop 63` (length `41`).
    Costs `95` Toffolis forward, `0` reverse (`95` measurements). -/
def mul977Out (x work98 : List Wire) : List Wire :=
  x.take 4 ++ work98.take 2 ++ work98.drop 63

def mul977OopFwd (x work98 : List Wire) : Program :=
  let a_hi := work98.take 32
  let b_hi := (work98.drop 32).take 31
  let c_hi := work98.drop 63
  let ab := (a_hi.drop 2).take 4 ++ b_hi
  addOopPad true (x.drop 4) x a_hi ++
  addOopPad false (a_hi.drop 6) x b_hi ++
  notRegister ab ++
  addOopPad false x ab c_hi ++
  notRegister ab ++
  notRegister c_hi

def mul977OopRev (x work98 : List Wire) : Program :=
  let a_hi := work98.take 32
  let b_hi := (work98.drop 32).take 31
  let c_hi := work98.drop 63
  let ab := (a_hi.drop 2).take 4 ++ b_hi
  notRegister c_hi ++
  notRegister ab ++
  eraseOopPad false x ab c_hi ++
  notRegister ab ++
  eraseOopPad false (a_hi.drop 6) x b_hi ++
  eraseOopPad true (x.drop 4) x a_hi

theorem mul977Out_len (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98) :
    (mul977Out x work98).length = 41 := by
  simp [mul977Out, hx, hw]

theorem mul977OopFwd_counts (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98) :
    toffoliCount (mul977OopFwd x work98) = 95 ∧ measurementCount (mul977OopFwd x work98) = 0 ∧
    gateSlots (mul977OopFwd x work98) ≤ 1000 := by
  have h1 := addOopPad_counts true (x.drop 4) x (work98.take 32) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl)
  have h2 := addOopPad_counts false ((work98.take 32).drop 6) x ((work98.drop 32).take 31) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx]))
  have h3 := addOopPad_counts false x (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31) (work98.drop 63)
    (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw]))
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  simp only [List.length_append, List.length_take, List.length_drop, hx, hw, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s
  have hna := notRegister_counts (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31)
  have hnc := notRegister_counts (work98.drop 63)
  unfold mul977OopFwd; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, hna.1, hna.2, hnc.1, hnc.2, notRegister_gateSlots,
    List.length_append, List.length_take, List.length_drop, hx, hw]
  exact ⟨by omega, trivial, by omega⟩

theorem mul977OopRev_counts (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98) :
    toffoliCount (mul977OopRev x work98) = 0 ∧ measurementCount (mul977OopRev x work98) = 95 ∧
    gateSlots (mul977OopRev x work98) ≤ 900 := by
  have h1 := eraseOopPad_counts true (x.drop 4) x (work98.take 32) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl)
  have h2 := eraseOopPad_counts false ((work98.take 32).drop 6) x ((work98.drop 32).take 31) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx]))
  have h3 := eraseOopPad_counts false x (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31) (work98.drop 63)
    (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw]))
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  simp only [List.length_append, List.length_take, List.length_drop, hx, hw, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s
  have hna := notRegister_counts (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31)
  have hnc := notRegister_counts (work98.drop 63)
  unfold mul977OopRev; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, hna.1, hna.2, hnc.1, hnc.2, notRegister_gateSlots,
    List.length_append, List.length_take, List.length_drop, hx, hw]
  exact ⟨trivial, by omega, by omega⟩

private theorem mul977_conds (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98)
    (hnd : (x ++ work98).Nodup) :
    let a_hi := work98.take 32
    let b_hi := (work98.drop 32).take 31
    let c_hi := work98.drop 63
    let ab := (a_hi.drop 2).take 4 ++ b_hi
    ((∀ u ∈ x.drop 4, u ∉ a_hi) ∧ (∀ u ∈ x, u ∉ a_hi) ∧ a_hi.Nodup ∧
      ∀ i (hi : i < (x.drop 4).length), (x.drop 4)[i] ≠ x[i]'(by simp [hx] at hi ⊢; omega)) ∧
    ((a_hi.drop 6 ++ x ++ b_hi).Nodup) ∧
    ((x ++ ab ++ c_hi).Nodup) ∧
    ab.Nodup ∧ c_hi.Nodup ∧ (mul977Out x work98).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hw_sp : work98 = work98.take 32 ++ (work98.drop 32).take 31 ++ work98.drop 63 := by
    have h1 := (List.take_append_drop 32 work98).symm
    have h2 : work98.drop 32 = (work98.drop 32).take 31 ++ work98.drop 63 := by
      simpa [List.drop_drop] using (List.take_append_drop 31 (work98.drop 32)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hx_nd : x.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have ha_sp : work98.take 32 = (work98.take 32).take 2 ++ ((work98.take 32).drop 2).take 4 ++ (work98.take 32).drop 6 := by
    have h1 := (List.take_append_drop 2 (work98.take 32)).symm
    have h2 : (work98.take 32).drop 2 = ((work98.take 32).drop 2).take 4 ++ (work98.take 32).drop 6 := by
      simpa [List.drop_drop] using (List.take_append_drop 4 ((work98.take 32).drop 2)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_a := List.nodup_iff_count.mp (ha_sp ▸ hw_sp ▸ hnd)
  refine ⟨⟨fun u hu hm => ?_, fun u hu hm => ?_, ?_, fun i hi heq => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := hcnt_w u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hu); have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  · have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt_w u; simp only [List.count_append] at this; omega
  · have hget : (x.drop 4)[i] = x[4 + i]'(by simp [hx] at hi ⊢; omega) := List.getElem_drop
    rw [hget] at heq
    have hinj := (List.nodup_iff_injective_getElem.mp hx_nd) (a₁ := ⟨4 + i, by simp [hx] at hi ⊢; omega⟩) (a₂ := ⟨i, by simp [hx] at hi ⊢; omega⟩) heq
    simp only [Fin.mk.injEq] at hinj; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt_a u; simp only [List.count_append] at this ⊢; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt_a u; simp only [List.count_append] at this ⊢; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt_a u; simp only [List.count_append] at this ⊢; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt_a u; simp only [List.count_append] at this ⊢; omega
  · apply List.nodup_iff_count.mpr; intro u; have := hcnt_a u
    have hx_sp := (List.take_append_drop 4 x).symm
    have hle : (x.take 4).count u ≤ x.count u := by
      conv_rhs => rw [hx_sp, List.count_append]
      omega
    have ht2 : work98.take 2 = (work98.take 32).take 2 := by simp [List.take_take]
    simp only [mul977Out, ht2, List.count_append] at this ⊢; omega

theorem mul977OopFwd_props (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98)
    (hnd : (x ++ work98).Nodup) :
    ECDSAAdd.wires (mul977OopFwd x work98) ⊆ (x ++ work98).toFinset ∧ GatePhysical (mul977OopFwd x work98) := by
  have hm := mul977_conds x work98 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  have hp1 := addOopPad_props true (x.drop 4) x (work98.take 32) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2
  have hp2 := addOopPad_props false ((work98.take 32).drop 6) x ((work98.drop 32).take 31) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hp3 := addOopPad_props false x (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31) (work98.drop 63) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hnw_ab : ECDSAAdd.wires (notRegister (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31)) ⊆ (x ++ work98).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hnw_c : ECDSAAdd.wires (notRegister (work98.drop 63)) ⊆ (x ++ work98).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    exact Or.inr (List.mem_of_mem_drop hu)
  unfold mul977OopFwd; dsimp only; simp only [wires_append, gatePhysical_append]
  refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) hnw_ab) ?_) hnw_ab) hnw_c,
    ⟨⟨⟨⟨⟨hp1.2, hp2.2⟩, notRegister_phys _⟩, hp3.2⟩, notRegister_phys _⟩, notRegister_phys _⟩⟩
  · intro u hu; have h := List.mem_toFinset.mp (hp1.1 hu); simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_take h)
  · intro u hu; have h := List.mem_toFinset.mp (hp2.1 hu); simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop h))
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  · intro u hu; have h := List.mem_toFinset.mp (hp3.1 hu); simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with (h | (h | h)) | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inr (List.mem_of_mem_drop h)

theorem mul977OopRev_props (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98)
    (hnd : (x ++ work98).Nodup) :
    ECDSAAdd.wires (mul977OopRev x work98) ⊆ (x ++ work98).toFinset ∧ GatePhysical (mul977OopRev x work98) := by
  have hm := mul977_conds x work98 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  have hp1 := eraseOopPad_props true (x.drop 4) x (work98.take 32) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2
  have hp2 := eraseOopPad_props false ((work98.take 32).drop 6) x ((work98.drop 32).take 31) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hp3 := eraseOopPad_props false x (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31) (work98.drop 63) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hnw_ab : ECDSAAdd.wires (notRegister (((work98.take 32).drop 2).take 4 ++ (work98.drop 32).take 31)) ⊆ (x ++ work98).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hnw_c : ECDSAAdd.wires (notRegister (work98.drop 63)) ⊆ (x ++ work98).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    exact Or.inr (List.mem_of_mem_drop hu)
  unfold mul977OopRev; dsimp only; simp only [wires_append, gatePhysical_append]
  refine ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hnw_c hnw_ab) ?_) hnw_ab) ?_) ?_,
    ⟨⟨⟨⟨⟨notRegister_phys _, notRegister_phys _⟩, hp3.2⟩, notRegister_phys _⟩, hp2.2⟩, hp1.2⟩⟩
  · intro u hu; have h := List.mem_toFinset.mp (hp3.1 hu); simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with (h | (h | h)) | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inr (List.mem_of_mem_drop h)
  · intro u hu; have h := List.mem_toFinset.mp (hp2.1 hu); simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop h))
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  · intro u hu; have h := List.mem_toFinset.mp (hp1.1 hu); simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_take h)

theorem mul977OopFwd_correct (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98)
    (hnd : (x ++ work98).Nodup) (s : State) (m : List Bool) (hw0 : ∀ u ∈ work98, s.basis u = false) :
    let t := run (mul977OopFwd x work98) m s
    t.phase = s.phase ∧
    (∀ u, u ∉ work98 → t.basis u = s.basis u) ∧
    regValue (mul977Out x work98) t.basis = 977 * regValue x s.basis := by
  have hm := mul977_conds x work98 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  set a_hi := work98.take 32
  set b_hi := (work98.drop 32).take 31
  set c_hi := work98.drop 63
  set ab := (a_hi.drop 2).take 4 ++ b_hi
  have hw_sp : work98 = a_hi ++ b_hi ++ c_hi := by
    have h1 := (List.take_append_drop 32 work98).symm
    have h2 : work98.drop 32 = b_hi ++ c_hi := by simpa [b_hi, c_hi, List.drop_drop] using (List.take_append_drop 31 (work98.drop 32)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have ha_sp : a_hi = a_hi.take 2 ++ (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by
    have h1 := (List.take_append_drop 2 a_hi).symm
    have h2 : a_hi.drop 2 = (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by simpa [List.drop_drop] using (List.take_append_drop 4 (a_hi.drop 2)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_a := List.nodup_iff_count.mp (ha_sp ▸ hw_sp ▸ hnd)
  have hdisj_x_w : ∀ u ∈ x, u ∉ work98 := fun u hu hmw => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw
    simp only [List.count_append] at this; omega
  have hdisj_ab_x : ∀ u ∈ x, u ∉ ab := fun u hu hma => hdisj_x_w u hu (by
    simp only [ab, List.mem_append] at hma; rcases hma with h | h
    · exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hdisj_c_a : ∀ u ∈ a_hi, u ∉ c_hi := fun u hu hmc => by
    have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmc
    simp only [List.count_append] at this; omega
  have hdisj_b_a : ∀ u ∈ a_hi, u ∉ b_hi := fun u hu hmb => by
    have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmb
    simp only [List.count_append] at this; omega
  have hdisj_c_b : ∀ u ∈ b_hi, u ∉ c_hi := fun u hu hmc => by
    have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmc
    simp only [List.count_append] at this; omega
  have hdisj_c_ab : ∀ u ∈ c_hi, u ∉ ab := fun u hu hma => by
    have := hcnt_a u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hma
    simp only [ab, List.count_append] at this p2; omega
  have hdisj_a2_ab : ∀ u ∈ a_hi.take 2, u ∉ ab := fun u hu hma => by
    have := hcnt_a u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hma
    simp only [ab, List.count_append] at this p2; omega
  unfold mul977OopFwd; dsimp only
  obtain ⟨m1, m2, m3, m4, m5, m6, hm_eq⟩ := run_append6
    (addOopPad true (x.drop 4) x a_hi) (addOopPad false (a_hi.drop 6) x b_hi)
    (notRegister ab) (addOopPad false x ab c_hi) (notRegister ab) (notRegister c_hi) m s
  rw [hm_eq]
  set s1 := run (addOopPad true (x.drop 4) x a_hi) m1 s
  have h1 := addOopPad_correct true (x.drop 4) x a_hi (by simp [hx]) (by simp [a_hi, hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2 s m1
    (fun u hu => hw0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  have ha_hd0 : s.basis (a_hi.headD 0) = false := by
    cases h : a_hi with
    | nil =>
      have hlen : a_hi.length = 32 := by simp [a_hi, hw]
      rw [h] at hlen; simp at hlen
    | cons y _ => exact hw0 y (List.mem_of_mem_take (h ▸ List.mem_cons_self))
  have hs1_x : regValue x s1.basis = regValue x s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (hm.1.2.1 u hu))
  have hs1_b0 : ∀ u ∈ b_hi, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm' => hdisj_b_a u hm' hu)).trans (hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hs1_c0 : ∀ u ∈ c_hi, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm' => hdisj_c_a u hm' hu)).trans (hw0 u (List.mem_of_mem_drop hu))
  set s2 := run (addOopPad false (a_hi.drop 6) x b_hi) m2 s1
  have h2 := addOopPad_correct false (a_hi.drop 6) x b_hi (by simp [a_hi, hx, hw]) (by simp [b_hi, hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2 s1 m2
    (fun u hu => hs1_b0 u (List.mem_of_mem_drop hu))
  have hb_hd0 : s1.basis (b_hi.headD 0) = false := by
    cases h : b_hi with
    | nil =>
      have hlen : b_hi.length = 31 := by simp [b_hi, hw]
      rw [h] at hlen; simp at hlen
    | cons y _ => exact hs1_b0 y (h ▸ List.mem_cons_self)
  have hs2_a : ∀ u ∈ a_hi, s2.basis u = s1.basis u := fun u hu => h2.2.1 u (hdisj_b_a u hu)
  have hs2_x : regValue x s2.basis = regValue x s.basis := (regValue_congr _ _ _ (fun u hu => h2.2.1 u (hc2.2.1 u hu))).trans hs1_x
  have hs2_c0 : ∀ u ∈ c_hi, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm' => hdisj_c_b u hm' hu)).trans (hs1_c0 u hu)
  set s3 := run (notRegister ab) m3 s2
  have h3 := notRegister_val ab hm.2.2.2.1 s2 m3
  have hs3_x : regValue x s3.basis = regValue x s.basis := (regValue_congr _ _ _ (fun u hu => h3.2.1 u (hdisj_ab_x u hu))).trans hs2_x
  have hs3_c0 : ∀ u ∈ c_hi, s3.basis u = false := fun u hu => (h3.2.1 u (hdisj_c_ab u hu)).trans (hs2_c0 u hu)
  set s4 := run (addOopPad false x ab c_hi) m4 s3
  have h4 := addOopPad_correct false x ab c_hi (by simp [ab, a_hi, b_hi, hx, hw]) (by simp [c_hi, ab, a_hi, b_hi, hw]) (Or.inl (by simp [ab, b_hi, hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2 s3 m4
    (fun u hu => hs3_c0 u (List.mem_of_mem_drop hu))
  have hc_hd0 : s3.basis (c_hi.headD 0) = false := by
    cases h : c_hi with
    | nil =>
      have hlen : c_hi.length = 35 := by simp [c_hi, hw]
      rw [h] at hlen; simp at hlen
    | cons y _ => exact hs3_c0 y (h ▸ List.mem_cons_self)
  set s5 := run (notRegister ab) m5 s4
  have h5 := notRegister_val ab hm.2.2.2.1 s4 m5
  set s6 := run (notRegister c_hi) m6 s5
  have h6 := notRegister_val c_hi hm.2.2.2.2.1 s5 m6
  refine ⟨h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))), fun u hu => ?_, ?_⟩
  · have hna : u ∉ a_hi := fun hm' => hu (List.mem_of_mem_take hm')
    have hnb : u ∉ b_hi := fun hm' => hu (List.mem_of_mem_drop (List.mem_of_mem_take hm'))
    have hnc : u ∉ c_hi := fun hm' => hu (List.mem_of_mem_drop hm')
    have hnab : u ∉ ab := fun hm' => by
      simp only [ab, List.mem_append] at hm'; rcases hm' with h' | h'
      · exact hna (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact hnb h'
    rw [h6.2.1 u hnc, h5.2.1 u hnab, h4.2.1 u hnc, h3.2.1 u hnab, h2.2.1 u hnb, h1.2.1 u hna]
  · -- Exact 977 * X arithmetic!
    have hx4_eq : regValue (x.take 4) s6.basis = regValue x s.basis % 2 ^ 4 := by
      have hsame : regValue (x.take 4) s6.basis = regValue (x.take 4) s.basis :=
        regValue_congr _ _ _ (fun u hu => by
          have hnw := hdisj_x_w u (List.mem_of_mem_take hu)
          have hna : u ∉ a_hi := fun hm' => hnw (List.mem_of_mem_take hm')
          have hnb : u ∉ b_hi := fun hm' => hnw (List.mem_of_mem_drop (List.mem_of_mem_take hm'))
          have hnc : u ∉ c_hi := fun hm' => hnw (List.mem_of_mem_drop hm')
          have hnab := hdisj_ab_x u (List.mem_of_mem_take hu)
          rw [h6.2.1 u hnc, h5.2.1 u hnab, h4.2.1 u hnc, h3.2.1 u hnab, h2.2.1 u hnb, h1.2.1 u hna])
      rw [hsame]; exact regValue_take_eq x 4 (by omega) s.basis
    have ha2_eq : regValue (a_hi.take 2) s6.basis = regValue a_hi s1.basis % 2 ^ 2 := by
      have hsame : regValue (a_hi.take 2) s6.basis = regValue (a_hi.take 2) s1.basis :=
        regValue_congr _ _ _ (fun u hu => by
          have hua := List.mem_of_mem_take hu
          rw [h6.2.1 u (hdisj_c_a u hua), h5.2.1 u (hdisj_a2_ab u hu), h4.2.1 u (hdisj_c_a u hua),
              h3.2.1 u (hdisj_a2_ab u hu), hs2_a u hua])
      rw [hsame]; exact regValue_take_eq a_hi 2 (by simp [a_hi, hw]) s1.basis
    have hX_lt : regValue x s.basis < 2 ^ 31 := by have := regValue_lt x s.basis; rwa [hx] at this
    set X := regValue x s.basis
    have hA_val : regValue a_hi s1.basis = X / 2 ^ 4 + X := by
      have hr := h1.2.2
      rw [regValue_drop_eq x 4 (by omega), ha_hd0, Bool.toNat_false, Nat.add_zero, show a_hi.length = 32 by simp [a_hi, hw]] at hr
      rwa [Nat.mod_eq_of_lt (by omega)] at hr
    have hB_val : regValue b_hi s2.basis = (regValue a_hi s1.basis / 2 ^ 6 + X) % 2 ^ 31 := by
      have hr := h2.2.2
      rw [regValue_drop_eq a_hi 6 (by simp [a_hi, hw]), hs1_x, hb_hd0, Bool.toNat_false, Nat.add_zero, show b_hi.length = 31 by simp [b_hi, hw]] at hr
      exact hr
    have hAB_val : regValue ab s2.basis = (regValue a_hi s1.basis / 2 ^ 2) % 2 ^ 4 + 2 ^ 4 * regValue b_hi s2.basis := by
      simp only [ab, regValue_append, show ((a_hi.drop 2).take 4).length = 4 by simp [a_hi, hw]]
      have hsame : regValue ((a_hi.drop 2).take 4) s2.basis = regValue ((a_hi.drop 2).take 4) s1.basis :=
        regValue_congr _ _ _ (fun u hu => hs2_a u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [hsame, regValue_slice_eq a_hi 2 4 (by simp [a_hi, hw])]
    have hC_val : regValue c_hi s6.basis = (regValue ab s2.basis + 2 ^ 35 - X) % 2 ^ 35 := by
      have hc5 : regValue c_hi s5.basis = regValue c_hi s4.basis :=
        regValue_congr _ _ _ (fun u hu => h5.2.1 u (hdisj_c_ab u hu))
      rw [h6.2.2, hc5, h4.2.2, hs3_x, h3.2.2, hc_hd0, Bool.toNat_false, Nat.add_zero,
          show c_hi.length = 35 by simp [c_hi, hw], show ab.length = 35 by simp [ab, a_hi, b_hi, hw]]
      have hab_lt : regValue ab s2.basis < 2 ^ 35 := by have := regValue_lt ab s2.basis; rwa [show ab.length = 35 by simp [ab, a_hi, b_hi, hw]] at this
      by_cases hle : X ≤ regValue ab s2.basis
      · have hlt' : X + (2 ^ 35 - 1 - regValue ab s2.basis) < 2 ^ 35 := by omega
        rw [Nat.mod_eq_of_lt hlt']
        have h1' : regValue ab s2.basis + 2 ^ 35 - X = (regValue ab s2.basis - X) + 2 ^ 35 := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have h1' : X + (2 ^ 35 - 1 - regValue ab s2.basis) = (X - 1 - regValue ab s2.basis) + 2 ^ 35 := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- Now combine: `mul977Out x work98 = x.take 4 ++ a_hi.take 2 ++ c_hi`
    have hout_eq : regValue (mul977Out x work98) s6.basis =
        X % 2 ^ 4 + 2 ^ 4 * (regValue a_hi s1.basis % 2 ^ 2) + 2 ^ 6 * regValue c_hi s6.basis := by
      simp only [mul977Out, regValue_append, List.length_append, show (x.take 4).length = 4 by simp [hx],
        show (work98.take 2).length = 2 by simp [hw]]
      have ha2_alias : work98.take 2 = a_hi.take 2 := by simp [a_hi, List.take_take]
      rw [hx4_eq, ha2_alias, ha2_eq]
    rw [hout_eq, hC_val, hAB_val, hB_val, hA_val]
    -- Pure Nat arithmetic: `X < 2^31`, `977 * X = X % 16 + 16 * ((X/16 + X) % 4) + 64 * (((X/16 + X)/4 % 16 + 16 * (((X/16 + X)/64 + X) % 2^31) + 2^35 - X) % 2^35)`!
    have h17 : X % 16 + 16 * (X / 16 + X) = 17 * X := by omega
    have hA_split : (X / 16 + X) = (X / 16 + X) % 4 + 4 * (((X / 16 + X) / 4) % 16 + 16 * ((X / 16 + X) / 64)) := by omega
    have hmod_mul : (16 * (((X / 16 + X) / 64 + X) % 2 ^ 31)) % 2 ^ 35 = (16 * ((X / 16 + X) / 64 + X)) % 2 ^ 35 := by
      have hdiv := Nat.div_add_mod ((X / 16 + X) / 64 + X) (2 ^ 31)
      have hmul : 16 * ((X / 16 + X) / 64 + X) = 16 * (((X / 16 + X) / 64 + X) % 2 ^ 31) + 2 ^ 35 * (((X / 16 + X) / 64 + X) / 2 ^ 31) := by
        have : 16 * 2 ^ 31 = 2 ^ 35 := by decide
        omega
      rw [hmul, Nat.add_mul_mod_self_left]
    have htop_val : ((X / 16 + X) / 4 % 16 + 16 * (((X / 16 + X) / 64 + X) % 2 ^ 31) + 2 ^ 35 - X) % 2 ^ 35 =
        ((X / 16 + X) / 4 + 15 * X) := by
      have htarget_lt : (X / 16 + X) / 4 + 15 * X < 2 ^ 35 := by omega
      have hsum_eq : (X / 16 + X) / 4 % 16 + 16 * ((X / 16 + X) / 64 + X) = (X / 16 + X) / 4 + 16 * X := by omega
      have hq : ((X / 16 + X) / 64 + X) / 2 ^ 31 ≤ 1 := by omega
      have hdiv := Nat.div_add_mod ((X / 16 + X) / 64 + X) (2 ^ 31)
      have hmod_lt := Nat.mod_lt ((X / 16 + X) / 64 + X) (Nat.two_pow_pos 31)
      have hkey : ((X / 16 + X) / 4 % 16 + 16 * (((X / 16 + X) / 64 + X) % 2 ^ 31) + 2 ^ 35 - X) =
          ((X / 16 + X) / 4 + 15 * X) + (1 - ((X / 16 + X) / 64 + X) / 2 ^ 31) * 2 ^ 35 := by omega
      rw [hkey, Nat.mul_comm (1 - _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htarget_lt]
    simp only [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ 4 = 16 by decide, show (2 : Nat) ^ 6 = 64 by decide]
    rw [htop_val]; omega

theorem mul977OopRev_roundtrip (x work98 : List Wire) (hx : x.length = 31) (hw : work98.length = 98)
    (hnd : (x ++ work98).Nodup) (s t : State) (m : List Bool) (hw0 : ∀ u ∈ work98, s.basis u = false)
    (hagree : ∀ u ∈ x ++ work98, t.basis u = (run (mul977OopFwd x work98) [] s).basis u) :
    let u := run (mul977OopRev x work98) m t
    u.phase = t.phase ∧
    (∀ q ∈ work98, u.basis q = false) ∧
    (∀ q, q ∉ work98 → u.basis q = t.basis q) := by
  have hm := mul977_conds x work98 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  set a_hi := work98.take 32
  set b_hi := (work98.drop 32).take 31
  set c_hi := work98.drop 63
  set ab := (a_hi.drop 2).take 4 ++ b_hi
  have hw_sp : work98 = a_hi ++ b_hi ++ c_hi := by
    have h1 := (List.take_append_drop 32 work98).symm
    have h2 : work98.drop 32 = b_hi ++ c_hi := by simpa [b_hi, c_hi, List.drop_drop] using (List.take_append_drop 31 (work98.drop 32)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have ha_sp : a_hi = a_hi.take 2 ++ (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by
    have h1 := (List.take_append_drop 2 a_hi).symm
    have h2 : a_hi.drop 2 = (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by simpa [List.drop_drop] using (List.take_append_drop 4 (a_hi.drop 2)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_a := List.nodup_iff_count.mp (ha_sp ▸ hw_sp ▸ hnd)
  have hdisj_b_a : ∀ u ∈ a_hi, u ∉ b_hi := fun u hu hmb => by have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmb; simp only [List.count_append] at this; omega
  have hdisj_c_a : ∀ u ∈ a_hi, u ∉ c_hi := fun u hu hmc => by have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmc; simp only [List.count_append] at this; omega
  have hdisj_c_b : ∀ u ∈ b_hi, u ∉ c_hi := fun u hu hmc => by have := hcnt_w u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmc; simp only [List.count_append] at this; omega
  have hdisj_c_ab : ∀ u ∈ c_hi, u ∉ ab := fun u hu hma => by have := hcnt_a u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hma; simp only [ab, List.count_append] at this p2; omega
  have hdisj_x_w : ∀ u ∈ x, u ∉ work98 := fun u hu hmw => by have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw; simp only [List.count_append] at this; omega
  have hdisj_ab_x : ∀ u ∈ x, u ∉ ab := fun u hu hma => hdisj_x_w u hu (by simp only [ab, List.mem_append] at hma; rcases hma with h | h; exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)); exact List.mem_of_mem_drop (List.mem_of_mem_take h))
  -- Step states of mul977OopFwd on s:
  set s1 := run (addOopPad true (x.drop 4) x a_hi) [] s
  set s2 := run (addOopPad false (a_hi.drop 6) x b_hi) [] s1
  set s3 := run (notRegister ab) [] s2
  set s4 := run (addOopPad false x ab c_hi) [] s3
  set s5 := run (notRegister ab) [] s4
  set s6 := run (notRegister c_hi) [] s5
  have hs6_eq : s6 = run (mul977OopFwd x work98) [] s := by
    dsimp only [s6, s5, s4, s3, s2, s1, mul977OopFwd, a_hi, b_hi, c_hi, ab]; simp only [run_append, List.take_nil, List.drop_nil]
  have hs1 := addOopPad_correct true (x.drop 4) x a_hi (by simp [hx]) (by simp [a_hi, hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2 s [] (fun u hu => hw0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  have hs1_b0 : ∀ u ∈ b_hi, s1.basis u = false := fun u hu => (hs1.2.1 u (fun hm' => hdisj_b_a u hm' hu)).trans (hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hs1_c0 : ∀ u ∈ c_hi, s1.basis u = false := fun u hu => (hs1.2.1 u (fun hm' => hdisj_c_a u hm' hu)).trans (hw0 u (List.mem_of_mem_drop hu))
  have hs2 := addOopPad_correct false (a_hi.drop 6) x b_hi (by simp [a_hi, hx, hw]) (by simp [b_hi, hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2 s1 [] (fun u hu => hs1_b0 u (List.mem_of_mem_drop hu))
  have hs2_c0 : ∀ u ∈ c_hi, s2.basis u = false := fun u hu => (hs2.2.1 u (fun hm' => hdisj_c_b u hm' hu)).trans (hs1_c0 u hu)
  have hs3 := notRegister_val ab hm.2.2.2.1 s2 []
  have hs3_c0 : ∀ u ∈ c_hi, s3.basis u = false := fun u hu => (hs3.2.1 u (hdisj_c_ab u hu)).trans (hs2_c0 u hu)
  have hs4 := addOopPad_correct false x ab c_hi (by simp [ab, a_hi, b_hi, hx, hw]) (by simp [c_hi, ab, a_hi, b_hi, hw]) (Or.inl (by simp [ab, b_hi, hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2 s3 [] (fun u hu => hs3_c0 u (List.mem_of_mem_drop hu))
  have hs5 := notRegister_val ab hm.2.2.2.1 s4 []
  have hs6 := notRegister_val c_hi hm.2.2.2.2.1 s5 []
  -- Step states of mul977OopRev on t:
  unfold mul977OopRev; dsimp only
  obtain ⟨m1, m2, m3, m4, m5, m6, hm_eq⟩ := run_append6
    (notRegister c_hi) (notRegister ab) (eraseOopPad false x ab c_hi)
    (notRegister ab) (eraseOopPad false (a_hi.drop 6) x b_hi) (eraseOopPad true (x.drop 4) x a_hi) m t
  rw [hm_eq]
  set t1 := run (notRegister c_hi) m1 t
  set t2 := run (notRegister ab) m2 t1
  set t3 := run (eraseOopPad false x ab c_hi) m3 t2
  set t4 := run (notRegister ab) m4 t3
  set t5 := run (eraseOopPad false (a_hi.drop 6) x b_hi) m5 t4
  have ht1 := notRegister_val c_hi hm.2.2.2.2.1 t m1
  have ht2 := notRegister_val ab hm.2.2.2.1 t1 m2
  have ht2_ag : ∀ u ∈ x ++ work98, t2.basis u = s4.basis u := fun u hu => by
    have hag := hs6_eq ▸ hagree u hu
    by_cases huc : u ∈ c_hi
    · have hfl_t := notRegister_basis_mem c_hi hm.2.2.2.2.1 u huc t m1
      have hfl_s := notRegister_basis_mem c_hi hm.2.2.2.2.1 u huc s5 []
      rw [ht2.2.1 u (hdisj_c_ab u huc), hfl_t, hag, hfl_s, Bool.not_not, hs5.2.1 u (hdisj_c_ab u huc)]
    · by_cases huab : u ∈ ab
      · have hfl_t := notRegister_basis_mem ab hm.2.2.2.1 u huab t1 m2
        have hfl_s := notRegister_basis_mem ab hm.2.2.2.1 u huab s4 []
        rw [hfl_t, ht1.2.1 u huc, hag, hs6.2.1 u huc, hfl_s, Bool.not_not]
      · rw [ht2.2.1 u huab, ht1.2.1 u huc, hag, hs6.2.1 u huc, hs5.2.1 u huab]
  have hr3 := eraseOopPad_roundtrip false x ab c_hi (by simp [ab, a_hi, b_hi, hx, hw]) (by simp [c_hi, ab, a_hi, b_hi, hw]) (Or.inl (by simp [ab, b_hi, hw]))
    hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2 s3 t2 m3 (fun u hu => hs3_c0 u (List.mem_of_mem_drop hu))
    (fun u hu => ht2_ag u (by
      simp only [ab, List.mem_append] at hu ⊢
      rcases hu with (h | (h | h)) | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
      · exact Or.inr (List.mem_of_mem_drop h)))
  have ht4 := notRegister_val ab hm.2.2.2.1 t3 m4
  have ht4_ag : ∀ u ∈ x ++ work98, t4.basis u = s2.basis u := fun u hu => by
    by_cases huc : u ∈ c_hi
    · rw [ht4.2.1 u (hdisj_c_ab u huc), hr3.2.1 u huc, hs3.2.1 u (hdisj_c_ab u huc)]
    · by_cases huab : u ∈ ab
      · have hfl_t := notRegister_basis_mem ab hm.2.2.2.1 u huab t3 m4
        have hfl_s := notRegister_basis_mem ab hm.2.2.2.1 u huab s2 []
        rw [hfl_t, hr3.2.2 u huc, ht2_ag u hu, hs4.2.1 u huc, hfl_s, Bool.not_not]
      · rw [ht4.2.1 u huab, hr3.2.2 u huc, ht2_ag u hu, hs4.2.1 u huc, hs3.2.1 u huab]
  have hr2 := eraseOopPad_roundtrip false (a_hi.drop 6) x b_hi (by simp [a_hi, hx, hw]) (by simp [b_hi, hx, hw]) (Or.inl (by simp [hx]))
    hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2 s1 t4 m5 (fun u hu => hs1_b0 u (List.mem_of_mem_drop hu))
    (fun u hu => ht4_ag u (by
      simp only [List.mem_append] at hu ⊢
      rcases hu with (h | h) | h
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop h))
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  have ht5_ag : ∀ u ∈ x ++ work98, t5.basis u = s1.basis u := fun u hu => by
    by_cases hub : u ∈ b_hi
    · exact hr2.2.1 u hub
    · rw [hr2.2.2 u hub, ht4_ag u hu, hs2.2.1 u hub]
  have hr1 := eraseOopPad_roundtrip true (x.drop 4) x a_hi (by simp [hx]) (by simp [a_hi, hx, hw]) (Or.inr rfl)
    hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2 s t5 m6 (fun u hu => hw0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
    (fun u hu => ht5_ag u (by
      simp only [List.mem_append] at hu ⊢
      rcases hu with (h | h) | h
      · exact Or.inl (List.mem_of_mem_drop h)
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_take h)))
  refine ⟨hr1.1.trans (hr2.1.trans (ht4.1.trans (hr3.1.trans (ht2.1.trans ht1.1)))), fun q hq => ?_, fun q hq => ?_⟩
  · by_cases hqa : q ∈ a_hi
    · rw [hr1.2.1 q hqa, hw0 q hq]
    · rw [hr1.2.2 q hqa, ht5_ag q (List.mem_append_right _ hq), hs1.2.1 q hqa, hw0 q hq]
  · have hna : q ∉ a_hi := fun hm' => hq (List.mem_of_mem_take hm')
    have hnb : q ∉ b_hi := fun hm' => hq (List.mem_of_mem_drop (List.mem_of_mem_take hm'))
    have hnc : q ∉ c_hi := fun hm' => hq (List.mem_of_mem_drop hm')
    have hnab : q ∉ ab := fun hm' => by
      simp only [ab, List.mem_append] at hm'; rcases hm' with h' | h'
      · exact hna (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact hnb h'
    rw [hr1.2.2 q hna, hr2.2.2 q hnb, ht4.2.1 q hnab, hr3.2.2 q hnc, ht2.2.1 q hnab, ht1.2.1 q hnc]

attribute [local irreducible] mul977OopFwd mul977OopRev


def leaf1ExtraWrapD (wrapPos : Bool) (g : Nat) (dReg view scratch : List Wire) : Program :=
  let lo31 := dReg.take 31
  let mid32 := (dReg.drop 31).take 32
  let hi31 := dReg.drop 63
  let work98 := scratch.take 98
  let car41 := (scratch.drop 98).take (40 + g)
  let cin41 := scratch.getD (138 + g) 0
  foldWindowedPad wrapPos 193 31 g lo31 view (scratch.take (30 + g)) (scratch.getD (30 + g) 0) ++
  foldWrapped32 wrapPos .none g mid32 view scratch ++
  foldWindowedPad wrapPos 32 31 g hi31 view (scratch.take (30 + g)) (scratch.getD (30 + g) 0) ++
  mul977OopFwd hi31 work98 ++
  foldWindowedPad wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41 ++
  mul977OopRev hi31 work98

def GoodLeaf1ExtraD (wrapPos : Bool) (g dVal : Nat) (v : ECDSAAdd.Fp) : Prop :=
  let lo : Nat := dVal % 2 ^ 31
  let mid : Nat := (dVal / 2 ^ 31) % 2 ^ 32
  let hi : Nat := dVal / 2 ^ 63
  let v1 := v + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp)
  let v2 := v1 + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (mid : ECDSAAdd.Fp)
  let v3 := v2 + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) * (hi : ECDSAAdd.Fp)
  GoodFold wrapPos 193 31 g lo v.val ∧
  GoodFoldWrapped32 wrapPos 33 g mid 0 v1.val ∧
  GoodFold wrapPos 32 31 g hi v2.val ∧
  GoodFold wrapPos 0 41 g (977 * hi) v3.val

theorem goodLeaf1ExtraD_bad_card (wrapPos : Bool) (g dVal : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (hd : dVal < 2 ^ 94) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf1ExtraD wrapPos g dVal v)).card ≤
      4 * 2 ^ (256 - g) + (if wrapPos then 10 else 0) * 2 ^ 221 := by
  set lo := dVal % 2 ^ 31
  set mid := (dVal / 2 ^ 31) % 2 ^ 32
  set hi := dVal / 2 ^ 63
  have hlo : lo < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
  have hmid : mid < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hhi : hi < 2 ^ 31 := Nat.div_lt_of_lt_mul (by rw [show 2 ^ 63 * 2 ^ 31 = 2 ^ 94 by rw [← pow_add]]; exact hd)
  have h977 : 977 * hi < 2 ^ 41 := by omega
  set d1 : ECDSAAdd.Fp := (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp)
  set d2 : ECDSAAdd.Fp := (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (mid : ECDSAAdd.Fp)
  set d3 : ECDSAAdd.Fp := (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) * (hi : ECDSAAdd.Fp)
  let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold wrapPos 193 31 g lo v.val)
  let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapPos 33 g mid 0 (v + d1).val)
  let B3 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold wrapPos 32 31 g hi (v + d1 + d2).val)
  let B4 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold wrapPos 0 41 g (977 * hi) (v + d1 + d2 + d3).val)
  have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf1ExtraD wrapPos g dVal v) ⊆ ((B1 ∪ B2) ∪ B3) ∪ B4 := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3, B4, GoodLeaf1ExtraD] at hv ⊢
    by_contra hnot; push_neg at hnot; exact hv ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
  have h1 : B1.card ≤ 2 ^ (256 - g) + (if wrapPos then 2 ^ (193 + 31) else 0) := goodFold_bad_card wrapPos 193 31 g lo hlo (by omega)
  have h2 : B2.card ≤ 2 ^ (256 - g) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel heq
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapPos 33 g mid 0 x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFoldWrapped32_bad_card wrapPos 33 g mid 0 hg (by omega) hmid (Or.inl ⟨rfl, by omega, by omega⟩))
  have h3 : B3.card ≤ 2 ^ (256 - g) + (if wrapPos then 2 ^ (32 + 31) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel (add_right_cancel heq)
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold wrapPos 32 31 g hi x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B3] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card wrapPos 32 31 g hi hhi (by omega))
  have h4 : B4.card ≤ 2 ^ (256 - g) + (if wrapPos then 2 ^ (0 + 41) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2 + d3) (B4 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel (add_right_cancel (add_right_cancel heq))
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2 + d3) (B4 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold wrapPos 0 41 g (977 * hi) x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B4] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card wrapPos 0 41 g (977 * hi) h977 (by omega))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
  have hp224 : 2 ^ (193 + 31) = 8 * 2 ^ 221 := by rw [show 193 + 31 = 3 + 221 by decide, pow_add]; norm_num
  have hp63 : 2 ^ (32 + 31) ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by decide)
  have hp41 : 2 ^ (0 + 41) ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by decide)
  cases wrapPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h3 h4 ⊢ <;> omega

theorem leaf1ExtraWrapD_counts (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (dReg view scratch : List Wire) (hd : dReg.length = 94) (hv : view.length = 256)
    (hsc : 139 + g ≤ scratch.length) :
    toffoliCount (leaf1ExtraWrapD wrapPos g dReg view scratch) = 291 + 4 * g ∧
    measurementCount (leaf1ExtraWrapD wrapPos g dReg view scratch) = 291 + 4 * g := by
  have hf1 := foldWindowedPad_counts wrapPos 193 31 g (dReg.take 31) view (scratch.take (30 + g)) (scratch.getD (30 + g) 0) (by simp [hd]) (by omega) hv (by omega) (by simp; omega)
  have hw := foldWrapped32_counts wrapPos .none g hg (by omega) ((dReg.drop 31).take 32) view scratch (by simp [hd]) hv (by omega)
  have hf2 := foldWindowedPad_counts wrapPos 32 31 g (dReg.drop 63) view (scratch.take (30 + g)) (scratch.getD (30 + g) 0) (by simp [hd]) (by omega) hv (by omega) (by simp; omega)
  have hm1 := mul977OopFwd_counts (dReg.drop 63) (scratch.take 98) (by simp [hd]) (by simp; omega)
  have hm2 := mul977OopRev_counts (dReg.drop 63) (scratch.take 98) (by simp [hd]) (by simp; omega)
  have hf3 := foldWindowedPad_counts wrapPos 0 41 g (mul977Out (dReg.drop 63) (scratch.take 98)) view ((scratch.drop 98).take (40 + g)) (scratch.getD (138 + g) 0)
    (mul977Out_len _ _ (by simp [hd]) (by simp; omega)) (by omega) hv (by omega) (by simp; omega)
  unfold leaf1ExtraWrapD; dsimp only
  simp only [toffoliCount_append, measurementCount_append, hf1.1, hf1.2.1, hw.1, hw.2, hf2.1, hf2.2.1,
    hm1.1, hm1.2.1, hm2.1, hm2.2.1, hf3.1, hf3.2.1, WrapExtra.andTof, WrapExtra.wc]
  exact ⟨by omega, by omega⟩

theorem leaf1ExtraWrapD_props (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (dReg view scratch : List Wire) (hd : dReg.length = 94) (hv : view.length = 256)
    (hsc : 139 + g ≤ scratch.length) (hnd : (dReg ++ view ++ scratch).Nodup) :
    ECDSAAdd.wires (leaf1ExtraWrapD wrapPos g dReg view scratch) ⊆ (dReg ++ view ++ scratch).toFinset ∧
    GatePhysical (leaf1ExtraWrapD wrapPos g dReg view scratch) ∧
    gateSlots (leaf1ExtraWrapD wrapPos g dReg view scratch) ≤ 7500 + 80 * g := by
  set lo31 := dReg.take 31
  set mid32 := (dReg.drop 31).take 32
  set hi31 := dReg.drop 63
  set work98 := scratch.take 98
  set car41 := (scratch.drop 98).take (40 + g)
  set cin41 := scratch.getD (138 + g) 0
  set car31 := scratch.take (30 + g)
  set cin31 := scratch.getD (30 + g) 0
  have hd_sp : dReg = lo31 ++ mid32 ++ hi31 := by
    have h1 := (List.take_append_drop 31 dReg).symm
    have h2 : dReg.drop 31 = mid32 ++ hi31 := by simpa [mid32, hi31, List.drop_drop] using (List.take_append_drop 32 (dReg.drop 31)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcin31_eq : cin31 = scratch[30 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin41_eq : cin41 = scratch[138 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp1 : scratch = car31 ++ [cin31] ++ scratch.drop (31 + g) := by
    have h1 := (List.take_append_drop (30 + g) scratch).symm
    have h2 : scratch.drop (30 + g) = [cin31] ++ scratch.drop (31 + g) := by
      simpa [← hcin31_eq, show (30 + g) + 1 = 31 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 30 + g) (by omega)
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hsc_sp2 : scratch = work98 ++ car41 ++ [cin41] ++ scratch.drop (139 + g) := by
    have h1 := (List.take_append_drop 98 scratch).symm
    have h2 : scratch.drop 98 = car41 ++ scratch.drop (138 + g) := by
      simpa [car41, List.drop_drop, show 98 + (40 + g) = 138 + g by omega] using (List.take_append_drop (40 + g) (scratch.drop 98)).symm
    have h3 : scratch.drop (138 + g) = [cin41] ++ scratch.drop (139 + g) := by
      simpa [← hcin41_eq, show (138 + g) + 1 = 139 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 138 + g) (by omega)
    simp only [List.append_assoc]; rw [← h3, ← h2, ← h1]
  have hcnt := List.nodup_iff_count.mp (hd_sp ▸ hnd)
  have hcnt1 := List.nodup_iff_count.mp (hsc_sp1 ▸ hd_sp ▸ hnd)
  have hcnt2 := List.nodup_iff_count.mp (hsc_sp2 ▸ hd_sp ▸ hnd)
  have hnd_lo : (cin31 :: (lo31 ++ view ++ car31)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_mid : (mid32 ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd_hi : (cin31 :: (hi31 ++ view ++ car31)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_mul : (hi31 ++ work98).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt2 u; simp only [List.count_append] at this ⊢; omega
  have hnd_f41 : (cin41 :: (mul977Out hi31 work98 ++ view ++ car41)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt2 u
    have hhi_le : (hi31.take 4).count u ≤ hi31.count u := by
      conv_rhs => rw [← List.take_append_drop 4 hi31, List.count_append]
      omega
    have hw_sp' : work98 = work98.take 2 ++ (work98.drop 2).take 61 ++ work98.drop 63 := by
      have a1 := (List.take_append_drop 2 work98).symm
      have a2 : work98.drop 2 = (work98.drop 2).take 61 ++ work98.drop 63 := by simpa [List.drop_drop] using (List.take_append_drop 61 (work98.drop 2)).symm
      simp only [List.append_assoc]; rw [← a2, ← a1]
    have hw_le : (work98.take 2).count u + (work98.drop 63).count u ≤ work98.count u := by
      conv_rhs => rw [hw_sp', List.count_append, List.count_append]
      omega
    simp only [mul977Out, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hp1 := foldWindowedPad_props wrapPos 193 31 g lo31 view car31 cin31 (by simp [lo31, hd]) (by omega) hv (by omega) (by simp [car31]; omega) hnd_lo
  have hc1 := foldWindowedPad_counts wrapPos 193 31 g lo31 view car31 cin31 (by simp [lo31, hd]) (by omega) hv (by omega) (by simp [car31]; omega)
  have hp2 := foldWrapped32_props wrapPos .none g hg (by omega) mid32 view scratch (by simp [mid32, hd]) hv (by omega) hnd_mid
  have hp3 := foldWindowedPad_props wrapPos 32 31 g hi31 view car31 cin31 (by simp [hi31, hd]) (by omega) hv (by omega) (by simp [car31]; omega) hnd_hi
  have hc3 := foldWindowedPad_counts wrapPos 32 31 g hi31 view car31 cin31 (by simp [hi31, hd]) (by omega) hv (by omega) (by simp [car31]; omega)
  have hp4 := mul977OopFwd_props hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega) hnd_mul
  have hc4 := mul977OopFwd_counts hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega)
  have hp5 := foldWindowedPad_props wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41 (mul977Out_len _ _ (by simp [hi31, hd]) (by simp [work98]; omega)) (by omega) hv (by omega) (by simp [car41]; omega) hnd_f41
  have hc5 := foldWindowedPad_counts wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41 (mul977Out_len _ _ (by simp [hi31, hd]) (by simp [work98]; omega)) (by omega) hv (by omega) (by simp [car41]; omega)
  have hp6 := mul977OopRev_props hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega) hnd_mul
  have hc6 := mul977OopRev_counts hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega)
  have hcin31_m : cin31 ∈ scratch := hcin31_eq ▸ List.getElem_mem _
  have hcin41_m : cin41 ∈ scratch := hcin41_eq ▸ List.getElem_mem _
  have hdef : leaf1ExtraWrapD wrapPos g dReg view scratch =
      foldWindowedPad wrapPos 193 31 g lo31 view car31 cin31 ++ foldWrapped32 wrapPos .none g mid32 view scratch ++
      foldWindowedPad wrapPos 32 31 g hi31 view car31 cin31 ++ mul977OopFwd hi31 work98 ++
      foldWindowedPad wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41 ++ mul977OopRev hi31 work98 := rfl
  rw [hdef]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨hp1.2, hp2.2.1⟩, hp3.2⟩, hp4.2⟩, hp5.2⟩, hp6.2⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with ((((h | h) | h) | h) | h) | h
    · have hm := List.mem_toFinset.mp (hp1.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hcin31_m
      · exact Or.inl (Or.inl (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_take h')
    · have hm := List.mem_toFinset.mp (hp2.1 h); simp only [WrapExtra.toList, List.nil_append, List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h')))
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    · have hm := List.mem_toFinset.mp (hp3.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hcin31_m
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_take h')
    · have hm := List.mem_toFinset.mp (hp4.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inr (List.mem_of_mem_take h')
    · have hm := List.mem_toFinset.mp (hp5.1 h); simp only [mul977Out, List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((((h' | h') | h') | h') | h')
      · exact Or.inr hcin41_m
      · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h')))
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp6.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inr (List.mem_of_mem_take h')
  · have h2s := hp2.2.2
    omega

theorem leaf1ExtraWrapD_correct (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (dReg view scratch : List Wire) (hd : dReg.length = 94) (hv : view.length = 256)
    (hsc : 139 + g ≤ scratch.length) (hnd : (dReg ++ view ++ scratch).Nodup)
    (s : State) (mBits : List Bool) (hs0 : ∀ u ∈ scratch, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodLeaf1ExtraD wrapPos g (regValue dReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (leaf1ExtraWrapD wrapPos g dReg view scratch) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * B ^ 6 * ((2 * regValue dReg s.basis : Nat) : ECDSAAdd.Fp) := by
  set lo31 := dReg.take 31
  set mid32 := (dReg.drop 31).take 32
  set hi31 := dReg.drop 63
  set work98 := scratch.take 98
  set car41 := (scratch.drop 98).take (40 + g)
  set cin41 := scratch.getD (138 + g) 0
  set car31 := scratch.take (30 + g)
  set cin31 := scratch.getD (30 + g) 0
  have hd_sp : dReg = lo31 ++ mid32 ++ hi31 := by
    have h1 := (List.take_append_drop 31 dReg).symm
    have h2 : dReg.drop 31 = mid32 ++ hi31 := by simpa [mid32, hi31, List.drop_drop] using (List.take_append_drop 32 (dReg.drop 31)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcin31_eq : cin31 = scratch[30 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin41_eq : cin41 = scratch[138 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp1 : scratch = car31 ++ [cin31] ++ scratch.drop (31 + g) := by
    have h1 := (List.take_append_drop (30 + g) scratch).symm
    have h2 : scratch.drop (30 + g) = [cin31] ++ scratch.drop (31 + g) := by
      simpa [← hcin31_eq, show (30 + g) + 1 = 31 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 30 + g) (by omega)
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hsc_sp2 : scratch = work98 ++ car41 ++ [cin41] ++ scratch.drop (139 + g) := by
    have h1 := (List.take_append_drop 98 scratch).symm
    have h2 : scratch.drop 98 = car41 ++ scratch.drop (138 + g) := by
      simpa [car41, List.drop_drop, show 98 + (40 + g) = 138 + g by omega] using (List.take_append_drop (40 + g) (scratch.drop 98)).symm
    have h3 : scratch.drop (138 + g) = [cin41] ++ scratch.drop (139 + g) := by
      simpa [← hcin41_eq, show (138 + g) + 1 = 139 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 138 + g) (by omega)
    simp only [List.append_assoc]; rw [← h3, ← h2, ← h1]
  have hcnt := List.nodup_iff_count.mp (hd_sp ▸ hnd)
  have hcnt1 := List.nodup_iff_count.mp (hsc_sp1 ▸ hd_sp ▸ hnd)
  have hcnt2 := List.nodup_iff_count.mp (hsc_sp2 ▸ hd_sp ▸ hnd)
  have hnd_lo : (cin31 :: (lo31 ++ view ++ car31)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_mid : (mid32 ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd_hi : (cin31 :: (hi31 ++ view ++ car31)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_mul : (hi31 ++ work98).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt2 u; simp only [List.count_append] at this ⊢; omega
  have hnd_f41 : (cin41 :: (mul977Out hi31 work98 ++ view ++ car41)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt2 u
    have hhi_le : (hi31.take 4).count u ≤ hi31.count u := by
      conv_rhs => rw [← List.take_append_drop 4 hi31, List.count_append]
      omega
    have hw_sp' : work98 = work98.take 2 ++ (work98.drop 2).take 61 ++ work98.drop 63 := by
      have a1 := (List.take_append_drop 2 work98).symm
      have a2 : work98.drop 2 = (work98.drop 2).take 61 ++ work98.drop 63 := by simpa [List.drop_drop] using (List.take_append_drop 61 (work98.drop 2)).symm
      simp only [List.append_assoc]; rw [← a2, ← a1]
    have hw_le : (work98.take 2).count u + (work98.drop 63).count u ≤ work98.count u := by
      conv_rhs => rw [hw_sp', List.count_append, List.count_append]
      omega
    simp only [mul977Out, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hlo_v : regValue lo31 s.basis = regValue dReg s.basis % 2 ^ 31 := regValue_take_eq dReg 31 (by omega) s.basis
  have hmid_v : regValue mid32 s.basis = (regValue dReg s.basis / 2 ^ 31) % 2 ^ 32 := regValue_slice_eq dReg 31 32 (by omega) s.basis
  have hhi_v : regValue hi31 s.basis = regValue dReg s.basis / 2 ^ 63 := regValue_drop_eq dReg 63 (by omega) s.basis
  have hdisj_dv : ∀ u ∈ dReg, u ∉ view := fun u hu hmv => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmv
    simp only [List.count_append] at this; omega
  have hdisj_sv : ∀ u ∈ scratch, u ∉ view := fun u hu hmv => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmv
    simp only [List.count_append] at this; omega
  have hcin31_m : cin31 ∈ scratch := hcin31_eq ▸ List.getElem_mem _
  have hcin41_m : cin41 ∈ scratch := hcin41_eq ▸ List.getElem_mem _
  rw [show leaf1ExtraWrapD wrapPos g dReg view scratch =
      foldWindowedPad wrapPos 193 31 g lo31 view car31 cin31 ++
      foldWrapped32 wrapPos .none g mid32 view scratch ++
      foldWindowedPad wrapPos 32 31 g hi31 view car31 cin31 ++
      mul977OopFwd hi31 work98 ++
      foldWindowedPad wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41 ++
      mul977OopRev hi31 work98 from rfl]
  obtain ⟨m1, m2, m3, m4, m5, m6, hm_eq⟩ := run_append6
    (foldWindowedPad wrapPos 193 31 g lo31 view car31 cin31)
    (foldWrapped32 wrapPos .none g mid32 view scratch)
    (foldWindowedPad wrapPos 32 31 g hi31 view car31 cin31)
    (mul977OopFwd hi31 work98)
    (foldWindowedPad wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41)
    (mul977OopRev hi31 work98) mBits s
  rw [hm_eq]
  set s1 := run (foldWindowedPad wrapPos 193 31 g lo31 view car31 cin31) m1 s
  have h1 := foldWindowedPad_correct wrapPos 193 31 g lo31 view car31 cin31 (by simp [lo31, hd]) (by omega) hv (by omega) (by simp [car31]; omega) hnd_lo s m1
    (hs0 _ hcin31_m) (fun u hu => hs0 u (List.mem_of_mem_take hu)) hv_lt
    (by rw [hlo_v]; have := hgood.1; rwa [ZMod.val_natCast_of_lt hv_lt] at this)
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj_sv u hu)).trans (hs0 u hu)
  have hs1_mid : regValue mid32 s1.basis = regValue mid32 s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj_dv u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
  have hs1_hi : regValue hi31 s1.basis = regValue hi31 s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj_dv u (List.mem_of_mem_drop hu)))
  set s2 := run (foldWrapped32 wrapPos .none g mid32 view scratch) m2 s1
  have h2 := foldWrapped32_correct wrapPos .none g hg (by omega) mid32 view scratch (by simp [mid32, hd]) hv (by omega) hnd_mid s1 m2 hs1_sc h1.2.2.1
    (by rw [hs1_mid, hmid_v]; dsimp only [WrapExtra.wc, WrapExtra.val]
        have := hgood.2.1; rw [← hlo_v, ← h1.2.2.2, ZMod.val_natCast_of_lt h1.2.2.1] at this; exact this)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (hdisj_sv u hu)).trans (hs1_sc u hu)
  have hs2_hi : regValue hi31 s2.basis = regValue hi31 s.basis := (regValue_congr _ _ _ (fun u hu => h2.2.1 u (hdisj_dv u (List.mem_of_mem_drop hu)))).trans hs1_hi
  set s3 := run (foldWindowedPad wrapPos 32 31 g hi31 view car31 cin31) m3 s2
  have h3 := foldWindowedPad_correct wrapPos 32 31 g hi31 view car31 cin31 (by simp [hi31, hd]) (by omega) hv (by omega) (by simp [car31]; omega) hnd_hi s2 m3
    (hs2_sc _ hcin31_m) (fun u hu => hs2_sc u (List.mem_of_mem_take hu)) h2.2.2.1
    (by rw [hs2_hi, hhi_v]; have := hgood.2.2.1
        have h2v : ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) = ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * ((regValue dReg s.basis % 2 ^ 31 : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (((regValue dReg s.basis / 2 ^ 31) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) := by
          rw [h2.2.2.2, h1.2.2.2, hlo_v, hs1_mid, hmid_v]; dsimp only [WrapExtra.val]; simp
        rw [← h2v, ZMod.val_natCast_of_lt h2.2.2.1] at this; exact this)
  have hs3_sc : ∀ u ∈ scratch, s3.basis u = false := fun u hu => (h3.2.1 u (hdisj_sv u hu)).trans (hs2_sc u hu)
  have hs3_hi : regValue hi31 s3.basis = regValue hi31 s.basis := (regValue_congr _ _ _ (fun u hu => h3.2.1 u (hdisj_dv u (List.mem_of_mem_drop hu)))).trans hs2_hi
  set s4 := run (mul977OopFwd hi31 work98) m4 s3
  have h4 := mul977OopFwd_correct hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega) hnd_mul s3 m4 (fun u hu => hs3_sc u (List.mem_of_mem_take hu))
  have hs4_v : regValue view s4.basis = regValue view s3.basis := regValue_congr _ _ _ (fun u hu => h4.2.1 u (fun hm => hdisj_sv u (List.mem_of_mem_take hm) hu))
  have hs4_cin41 : s4.basis cin41 = false := (h4.2.1 cin41 (fun hm => by
    have := hcnt2 cin41; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans (hs3_sc _ hcin41_m)
  have hs4_car41 : ∀ u ∈ car41, s4.basis u = false := fun u hu => (h4.2.1 u (fun hm => by
    have := hcnt2 u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, List.count_nil] at this; omega)).trans (hs3_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  set s5 := run (foldWindowedPad wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41) m5 s4
  have h5 := foldWindowedPad_correct wrapPos 0 41 g (mul977Out hi31 work98) view car41 cin41 (mul977Out_len _ _ (by simp [hi31, hd]) (by simp [work98]; omega)) (by omega) hv (by omega) (by simp [car41]; omega) hnd_f41 s4 m5
    hs4_cin41 hs4_car41 (by rw [hs4_v]; exact h3.2.2.1)
    (by rw [h4.2.2, hs3_hi, hhi_v, hs4_v]
        have := hgood.2.2.2
        have h3v : ((regValue view s3.basis : Nat) : ECDSAAdd.Fp) = ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * ((regValue dReg s.basis % 2 ^ 31 : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (((regValue dReg s.basis / 2 ^ 31) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) * ((regValue dReg s.basis / 2 ^ 63 : Nat) : ECDSAAdd.Fp) := by
          rw [h3.2.2.2, h2.2.2.2, h1.2.2.2, hlo_v, hs1_mid, hmid_v, hs2_hi, hhi_v]; dsimp only [WrapExtra.val]; simp
        rw [← h3v, ZMod.val_natCast_of_lt h3.2.2.1] at this; exact this)
  have hm4_eq : s4 = run (mul977OopFwd hi31 work98) [] s3 :=
    run_meas_zero_irrel _ s3 m4 [] (mul977OopFwd_counts hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega)).2.1
  set s6 := run (mul977OopRev hi31 work98) m6 s5
  have h6 := mul977OopRev_roundtrip hi31 work98 (by simp [hi31, hd]) (by simp [work98]; omega) hnd_mul s3 s5 m6
    (fun u hu => hs3_sc u (List.mem_of_mem_take hu))
    (fun u hu => by
      have hnv : u ∉ view := fun hmv => by
        rcases List.mem_append.mp hu with h' | h'
        · exact hdisj_dv u (List.mem_of_mem_drop h') hmv
        · exact hdisj_sv u (List.mem_of_mem_take h') hmv
      rw [← hm4_eq, h5.2.1 u hnv])
  have hs6_v : regValue view s6.basis = regValue view s5.basis := regValue_congr _ _ _ (fun u hu => h6.2.2 u (fun hm => hdisj_sv u (List.mem_of_mem_take hm) hu))
  refine ⟨h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))), fun u hu => ?_, by rw [hs6_v]; exact h5.2.2.1, ?_⟩
  · by_cases hw' : u ∈ work98
    · rw [h6.2.1 u hw', hs0 u (List.mem_of_mem_take hw')]
    · rw [h6.2.2 u hw', h5.2.1 u hu, h4.2.1 u hw', h3.2.1 u hu, h2.2.1 u hu, h1.2.1 u hu]
  · rw [hs6_v, h5.2.2.2, hs4_v, h4.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2, hs3_hi, hs2_hi, hs1_mid, hlo_v, hmid_v, hhi_v]
    dsimp only [WrapExtra.val]
    set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    have hD_split : 2 * regValue dReg s.basis =
        2 * (regValue dReg s.basis % 2 ^ 31) + 2 ^ 32 * ((regValue dReg s.basis / 2 ^ 31) % 2 ^ 32) + 2 ^ 64 * (regValue dReg s.basis / 2 ^ 63) := by
      have hd1 := Nat.div_add_mod (regValue dReg s.basis) (2 ^ 31)
      have hd2 := Nat.div_add_mod (regValue dReg s.basis / 2 ^ 31) (2 ^ 32)
      have hdiv : (regValue dReg s.basis / 2 ^ 31) / 2 ^ 32 = regValue dReg s.basis / 2 ^ 63 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hdiv] at hd2; omega
    have h2D : ((2 * regValue dReg s.basis : Nat) : ECDSAAdd.Fp) =
        2 * ((regValue dReg s.basis % 2 ^ 31 : Nat) : ECDSAAdd.Fp) + B * (((regValue dReg s.basis / 2 ^ 31) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) +
        B ^ 2 * ((regValue dReg s.basis / 2 ^ 63 : Nat) : ECDSAAdd.Fp) := by
      rw [hD_split]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, B, ← Nat.cast_pow, ← pow_mul]
    have h193 : ((2 ^ 193 : Nat) : ECDSAAdd.Fp) = 2 * B ^ 6 := by
      dsimp only [B]; push_cast; ring
    have h224 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := by
      dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have hB8 : B ^ 8 = B + (977 : ECDSAAdd.Fp) := by
      have h1' : B ^ 8 = ((2 ^ 256 : Nat) : ECDSAAdd.Fp) := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
      rw [h1', secpC_fp_eq]; unfold secpC; simp only [Nat.cast_add, Nat.cast_ofNat, B]
    rw [h2D, h193, h224]; simp only [pow_zero, Nat.cast_one, Int.cast_zero, mul_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    cases wrapPos <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linear_combination ((regValue dReg s.basis / 2 ^ 63 : Nat) : ECDSAAdd.Fp) * hB8
    · linear_combination -((regValue dReg s.basis / 2 ^ 63 : Nat) : ECDSAAdd.Fp) * hB8

attribute [local irreducible] leaf1ExtraWrapD

/-- Upgraded `leaf1Wrap` using 94-bit `D = (2^62 - 1) + (B - 1) * pa`:
    3 folds of `D` + `leaf1ExtraWrapD`. Costs `1096 + 7 * g` Tof, `badMult = 7`. -/
def leaf1WrapDProg (g : Nat) (x view work : List Wire) (wrapPos : Bool) : Program :=
  let prodAct := work.take 62
  let leafHold := (work.drop 62).take 465
  let dHi := (work.drop 527).take 62
  let scratch := work.drop 589
  let z0 := scratch.getD 0 0
  let lo32 := prodAct.take 32
  let dReg := lo32 ++ dHi
  ptriLeafFwd z0 x prodAct leafHold ++
  dHiFwd prodAct dHi ++
  notRegister lo32 ++
  foldManyPad 94 g dReg view (scratch.take (93 + g)) (scratch.getD (93 + g) 0) [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] ++
  leaf1ExtraWrapD wrapPos g dReg view scratch ++
  notRegister lo32 ++
  dHiRev prodAct dHi ++
  ptriLeafRev z0 x prodAct leafHold

/-- Upgraded `leaf2(none)` using `addOopPad` (`0` sumHold!) + 96-bit `D = (2^64 - 1) + (B - 1) * pa`:
    2 folds of `D`. Costs `781 + 2 * g` Tof (for `folds.length = 2`), `badMult = folds.length`. -/
def leaf2DProg (g : Nat) (ya yb view work : List Wire) (folds : List (Nat × Bool)) : Program :=
  let xBuf := work.take 33
  let prodAct := (work.drop 33).take 64
  let leafHold := (work.drop 97).take 496
  let dHi := (work.drop 593).take 64
  let scratch := work.drop 657
  let z0 := scratch.getD 0 0
  let lo32 := prodAct.take 32
  let dReg := lo32 ++ dHi
  addOopPad true ya yb xBuf ++
  ptriLeafFwd z0 xBuf prodAct leafHold ++
  dHiFwd prodAct dHi ++
  notRegister lo32 ++
  foldManyPad 96 g dReg view (scratch.take (95 + g)) (scratch.getD (95 + g) 0) (folds.map (fun p => (p.1 + 1, p.2))) ++
  notRegister lo32 ++
  dHiRev prodAct dHi ++
  ptriLeafRev z0 xBuf prodAct leafHold ++
  eraseOopPad true ya yb xBuf

/-- Upgraded `leafSeq(m = 34)` using 3-adder out-of-place binary tree (`97` Tof fwd, `0` rev) + `foldManyPad`:
    Costs `625 + folds.length * (65 + g)` Tof (`755 + 2 * g` for `folds.length = 2`), fits in `786` pool wires at `g ≤ 26`! -/
def leafSeq34TreeProg (g : Nat) (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool)) : Program :=
  let s01 := work.take 33
  let s23 := (work.drop 33).take 33
  let xBuf := (work.drop 66).take 34
  let prodAct := (work.drop 100).take 66
  let leafHold := (work.drop 166).take 528
  let scratch := work.drop 694
  let z0 := scratch.getD 0 0
  addOopPad true y0 y1 s01 ++
  addOopPad true y2 y3 s23 ++
  addOopPad true s01 s23 xBuf ++
  ptriLeafFwd z0 xBuf prodAct leafHold ++
  foldManyPad 66 g prodAct view (scratch.take (65 + g)) (scratch.getD (65 + g) 0) (folds.map (fun p => (p.1 + 1, p.2))) ++
  ptriLeafRev z0 xBuf prodAct leafHold ++
  eraseOopPad true s01 s23 xBuf ++
  eraseOopPad true y2 y3 s23 ++
  eraseOopPad true y0 y1 s01



private theorem yLimb_len (yReg : List Wire) (hy : yReg.length = 256) (k : Nat) (hk : k < 8) :
    (yLimb yReg k).length = 32 := by
  simp [yLimb, hy]; omega

private theorem yLimb_val (yReg : List Wire) (hy : yReg.length = 256) (k : Nat) (hk : k < 8) (b : Wire → Bool) :
    regValue (yLimb yReg k) b = (regValue yReg b / 2 ^ (32 * k)) % 2 ^ 32 := by
  simpa [yLimb] using regValue_slice_eq yReg (32 * k) 32 (by omega) b

private theorem yLimb_disj (yReg : List Wire) (hy : yReg.length = 256) (hnd : yReg.Nodup)
    (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    ∀ u ∈ yLimb yReg i, u ∉ yLimb yReg j := by
  intro u hui huj
  rcases List.mem_iff_getElem.mp hui with ⟨a, ha, rfl⟩
  rcases List.mem_iff_getElem.mp huj with ⟨b, hb, heq⟩
  simp only [yLimb, List.length_take, List.length_drop, hy] at ha hb
  have ha' : a < 32 := by omega
  have hb' : b < 32 := by omega
  have h1 : (yLimb yReg i)[a]'(by simp [yLimb, hy]; omega) = yReg[32 * i + a]'(by omega) := by
    simp [yLimb]
  have h2 : (yLimb yReg j)[b]'(by simp [yLimb, hy]; omega) = yReg[32 * j + b]'(by omega) := by
    simp [yLimb]
  rw [h1, h2] at heq
  have heq' : (fun k : Fin yReg.length => yReg[k]) ⟨32 * i + a, by omega⟩ = (fun k : Fin yReg.length => yReg[k]) ⟨32 * j + b, by omega⟩ := heq.symm
  have hidx := (List.nodup_iff_injective_getElem.mp hnd) heq'
  simp only [Fin.mk.injEq] at hidx
  omega

private theorem yLimb_sub_mem (yReg : List Wire) (k : Nat) (u : Wire) (hu : u ∈ yLimb yReg k) : u ∈ yReg :=
  List.mem_of_mem_drop (List.mem_of_mem_take hu)

theorem leaf1WrapDProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length) :
    toffoliCount (leaf1WrapDProg g x view work wrapPos) = 1096 + 7 * g ∧
    measurementCount (leaf1WrapDProg g x view work wrapPos) = 1096 + 7 * g := by
  set prodAct := work.take 62
  set leafHold := (work.drop 62).take 465
  set dHi := (work.drop 527).take 62
  set scratch := work.drop 589
  set z0 := scratch.getD 0 0
  set lo32 := prodAct.take 32
  set dReg := lo32 ++ dHi
  have hpa : prodAct.length = 62 := by simp [prodAct]; omega
  have hho : leafHold.length = 465 := by simp [leafHold]; omega
  have hdhi : dHi.length = 62 := by simp [dHi]; omega
  have hsc : 197 ≤ scratch.length := by simp [scratch]; omega
  have hd : dReg.length = 94 := by simp [dReg, lo32, hpa, hdhi]
  have hp1 := ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hp2 := ptriLeafRev_counts z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hdh1 := dHiFwd_counts 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hdh2 := dHiRev_counts 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hn := notRegister_counts lo32
  have hfm := foldManyPad_counts 94 g dReg view (scratch.take (93 + g)) (scratch.getD (93 + g) 0) hd (by omega) hv (by simp; omega)
    [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
  have hex := leaf1ExtraWrapD_counts wrapPos g hg hg27 dReg view scratch hd hv (by omega)
  have hdef : leaf1WrapDProg g x view work wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 94 g dReg view (scratch.take (93 + g)) (scratch.getD (93 + g) 0) [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] ++
      leaf1ExtraWrapD wrapPos g dReg view scratch ++ notRegister lo32 ++ dHiRev prodAct dHi ++ ptriLeafRev z0 x prodAct leafHold := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append, hp1.1, hp1.2, hp2.1, hp2.2,
    hdh1.1, hdh1.2.1, hdh2.1, hdh2.2.1, hn.1, hn.2, hfm.1, hfm.2.1, hex.1, hex.2, hx, List.length_cons, List.length_nil]
  exact ⟨by omega, by omega⟩

theorem leaf1WrapDProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup) :
    ECDSAAdd.wires (leaf1WrapDProg g x view work wrapPos) ⊆ (x ++ view ++ work).toFinset ∧
    GatePhysical (leaf1WrapDProg g x view work wrapPos) ∧
    gateSlots (leaf1WrapDProg g x view work wrapPos) ≤ 46000 + 130 * g := by
  set prodAct := work.take 62
  set leafHold := (work.drop 62).take 465
  set dHi := (work.drop 527).take 62
  set scratch := work.drop 589
  set z0 := scratch.getD 0 0
  set lo32 := prodAct.take 32
  set dReg := lo32 ++ dHi
  set car94 := scratch.take (93 + g)
  set cin94 := scratch.getD (93 + g) 0
  have hpa : prodAct.length = 62 := by simp [prodAct]; omega
  have hho : leafHold.length = 465 := by simp [leafHold]; omega
  have hdhi : dHi.length = 62 := by simp [dHi]; omega
  have hsc : 197 ≤ scratch.length := by simp [scratch]; omega
  have hd : dReg.length = 94 := by simp [dReg, lo32, hpa, hdhi]
  have hw_sp : work = prodAct ++ leafHold ++ dHi ++ scratch := by
    have a1 := (List.take_append_drop 62 work).symm
    have a2 : work.drop 62 = leafHold ++ work.drop 527 := by
      simpa [leafHold, List.drop_drop] using (List.take_append_drop 465 (work.drop 62)).symm
    have a3 : work.drop 527 = dHi ++ scratch := by
      simpa [dHi, scratch, List.drop_drop] using (List.take_append_drop 62 (work.drop 527)).symm
    simp only [List.append_assoc]; rw [← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin94_eq : cin94 = scratch[93 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin94_m : cin94 ∈ scratch := hcin94_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = car94 ++ [cin94] ++ scratch.drop (94 + g) := by
    have a1 := (List.take_append_drop (93 + g) scratch).symm
    have a2 : scratch.drop (93 + g) = [cin94] ++ scratch.drop (94 + g) := by
      simpa [← hcin94_eq, show (93 + g) + 1 = 94 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 93 + g) (by omega)
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hlo_le : ∀ u, lo32.count u ≤ prodAct.count u := fun u => by
    dsimp only [lo32]
    conv_rhs => rw [← List.take_append_drop 32 prodAct, List.count_append]
    omega
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hnd_dhi : (prodAct ++ dHi).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have hnd_fm : (cin94 :: (dReg ++ view ++ car94)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; have hl := hlo_le u
    simp only [dReg, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_ex : (dReg ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; have hl := hlo_le u
    simp only [dReg, List.count_append] at hu ⊢; omega
  have hp1 := ptriLeafFwd_props z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hp2 := ptriLeafRev_props z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hdh1 := dHiFwd_props 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi
  have hdh1c := dHiFwd_counts 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hdh2 := dHiRev_props 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi
  have hdh2c := dHiRev_counts 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hnw := notRegister_wires_sub lo32
  have hnp := notRegister_phys lo32
  have hns : gateSlots (notRegister lo32) = 32 := by rw [notRegister_gateSlots]; simp [lo32, hpa]
  have hfm := foldManyPad_props 94 g dReg view car94 cin94 hd (by omega) hv (by simp [car94]; omega) hnd_fm
    [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
  have hfmc := foldManyPad_counts 94 g dReg view car94 cin94 hd (by omega) hv (by simp [car94]; omega)
    [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
  have hex := leaf1ExtraWrapD_props wrapPos g hg hg27 dReg view scratch hd hv (by omega) hnd_ex
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hdhi_m : ∀ u ∈ dHi, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hdef : leaf1WrapDProg g x view work wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 94 g dReg view car94 cin94 [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] ++
      leaf1ExtraWrapD wrapPos g dReg view scratch ++ notRegister lo32 ++ dHiRev prodAct dHi ++ ptriLeafRev z0 x prodAct leafHold := rfl
  rw [hdef]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨hp1.2.1, hdh1.2⟩, hnp⟩, hfm.2⟩, hex.2.1⟩, hnp⟩, hdh2.2⟩, hp2.2.1⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with ((((((h | h) | h) | h) | h) | h) | h) | h
    · have hm := List.mem_toFinset.mp (hp1.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hz0_m)
      · exact Or.inl (Or.inl h')
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (hdh1.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hdhi_m _ h')
    · have hm := List.mem_toFinset.mp (hnw h); exact List.mem_toFinset.mpr (List.mem_append_right _ (hpa_m _ (List.mem_of_mem_take hm)))
    · have hm := List.mem_toFinset.mp (hfm.1 h); simp only [dReg, List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr (hsc_m _ hcin94_m)
      · exact Or.inr (hpa_m _ (List.mem_of_mem_take h'))
      · exact Or.inr (hdhi_m _ h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (hsc_m _ (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hex.1 h); simp only [dReg, List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with ((h' | h') | h') | h'
      · exact Or.inr (hpa_m _ (List.mem_of_mem_take h'))
      · exact Or.inr (hdhi_m _ h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (hsc_m _ h')
    · have hm := List.mem_toFinset.mp (hnw h); exact List.mem_toFinset.mpr (List.mem_append_right _ (hpa_m _ (List.mem_of_mem_take hm)))
    · have hm := List.mem_toFinset.mp (hdh2.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hdhi_m _ h')
    · have hm := List.mem_toFinset.mp (hp2.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hz0_m)
      · exact Or.inl (Or.inl h')
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hho_m _ h')
  · have h1s := hp1.2.2; have h2s := hp2.2.2; have h3s := hdh1c.2.2; have h4s := hdh2c.2.2
    have h5s := hfmc.2.2; have h6s := hex.2.2
    simp only [hx, List.length_cons, List.length_nil] at h1s h2s h5s
    omega

theorem leaf1WrapDProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let pv := ptriVal 32 (regValue x s.basis : Int)
      let dVal := (2 ^ 62 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
      let folds := [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)]
      foldManyGood 94 g dVal ((regValue view s.basis : Nat) : ECDSAAdd.Fp) folds ∧
      GoodLeaf1ExtraD wrapPos g dVal (((regValue view s.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta dVal folds)) :
    let out := run (leaf1WrapDProg g x view work wrapPos) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    let pv := ptriVal 32 (regValue x s.basis : Int)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) *
          (((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp) + (B - 1) * (pv : ECDSAAdd.Fp)) := by
  set prodAct := work.take 62
  set leafHold := (work.drop 62).take 465
  set dHi := (work.drop 527).take 62
  set scratch := work.drop 589
  set z0 := scratch.getD 0 0
  set lo32 := prodAct.take 32
  set dReg := lo32 ++ dHi
  set car94 := scratch.take (93 + g)
  set cin94 := scratch.getD (93 + g) 0
  have hpa : prodAct.length = 62 := by simp [prodAct]; omega
  have hho : leafHold.length = 465 := by simp [leafHold]; omega
  have hdhi : dHi.length = 62 := by simp [dHi]; omega
  have hsc : 197 ≤ scratch.length := by simp [scratch]; omega
  have hd : dReg.length = 94 := by simp [dReg, lo32, hpa, hdhi]
  have hw_sp : work = prodAct ++ leafHold ++ dHi ++ scratch := by
    have a1 := (List.take_append_drop 62 work).symm
    have a2 : work.drop 62 = leafHold ++ work.drop 527 := by
      simpa [leafHold, List.drop_drop] using (List.take_append_drop 465 (work.drop 62)).symm
    have a3 : work.drop 527 = dHi ++ scratch := by
      simpa [dHi, scratch, List.drop_drop] using (List.take_append_drop 62 (work.drop 527)).symm
    simp only [List.append_assoc]; rw [← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin94_eq : cin94 = scratch[93 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin94_m : cin94 ∈ scratch := hcin94_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = car94 ++ [cin94] ++ scratch.drop (94 + g) := by
    have a1 := (List.take_append_drop (93 + g) scratch).symm
    have a2 : scratch.drop (93 + g) = [cin94] ++ scratch.drop (94 + g) := by
      simpa [← hcin94_eq, show (93 + g) + 1 = 94 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 93 + g) (by omega)
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hlo_le : ∀ u, lo32.count u ≤ prodAct.count u := fun u => by
    dsimp only [lo32]
    conv_rhs => rw [← List.take_append_drop 32 prodAct, List.count_append]
    omega
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hnd_dhi : (prodAct ++ dHi).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have hnd_lo : lo32.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; have hl := hlo_le u; simp only [List.count_append] at hu; omega
  have hnd_fm : (cin94 :: (dReg ++ view ++ car94)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; have hl := hlo_le u
    simp only [dReg, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_ex : (dReg ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; have hl := hlo_le u
    simp only [dReg, List.count_append] at hu ⊢; omega
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hdhi_m : ∀ u ∈ dHi, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu hmw => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw
    simp only [List.count_append] at this; omega
  have hdisj_lo_dhi : ∀ u ∈ dHi, u ∉ lo32 := fun u hu hml => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hml)
    simp only [List.count_append] at this; omega
  rw [show leaf1WrapDProg g x view work wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 94 g dReg view car94 cin94 [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] ++
      leaf1ExtraWrapD wrapPos g dReg view scratch ++ notRegister lo32 ++
      dHiRev prodAct dHi ++ ptriLeafRev z0 x prodAct leafHold from rfl]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hm_eq⟩ := run_append8
    (ptriLeafFwd z0 x prodAct leafHold) (dHiFwd prodAct dHi) (notRegister lo32)
    (foldManyPad 94 g dReg view car94 cin94 [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)])
    (leaf1ExtraWrapD wrapPos g dReg view scratch) (notRegister lo32)
    (dHiRev prodAct dHi) (ptriLeafRev z0 x prodAct leafHold) mBits s
  rw [hm_eq]
  set s1 := run (ptriLeafFwd z0 x prodAct leafHold) m1 s
  have h1 := ptriLeafFwd_correct z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s m1
    (hw0 _ (hsc_m _ hz0_m)) (fun u hu => hw0 u (hpa_m u hu)) (fun u hu => hw0 u (hho_m u hu))
  have hs1_eq0 : s1 = run (ptriLeafFwd z0 x prodAct leafHold) [] s :=
    run_meas_zero_irrel _ s m1 [] (ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho])).2
  have hs1_dhi : ∀ u ∈ dHi, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this p2; omega)).trans (hw0 u (hdhi_m u hu))
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this p2; omega)).trans (hw0 u (hsc_m u hu))
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'
    · exact hdisj_vw u hu (hpa_m u h')
    · exact hdisj_vw u hu (hho_m u h')))
  set s2 := run (dHiFwd prodAct dHi) m2 s1
  have h2 := dHiFwd_correct 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi s1 m2 hs1_dhi
  have hs2_eq0 : s2 = run (dHiFwd prodAct dHi) [] s1 :=
    run_meas_zero_irrel _ s1 m2 [] (dHiFwd_counts 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi).2.1
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega)).trans (hs1_sc u hu)
  have hs2_v : regValue view s2.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => hdisj_vw u hu (hdhi_m u hm)))).trans hs1_v
  set s3 := run (notRegister lo32) m3 s2
  have h3 := notRegister_val lo32 hnd_lo s2 m3
  have hs3_sc : ∀ u ∈ scratch, s3.basis u = false := fun u hu => (h3.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at this; omega)).trans (hs2_sc u hu)
  have hs3_v : regValue view s3.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun hm => hdisj_vw u hu (hpa_m u (List.mem_of_mem_take hm))))).trans hs2_v
  have hpa_val : regValue prodAct s1.basis = (ptriVal 32 (regValue x s.basis : Int)).toNat / 2 := by
    have hpb := ptri_bounds (m := 32) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))
    have h2e := h1.2.2; rw [hx] at h2e
    have h2n : 2 * regValue prodAct s1.basis = (ptriVal 32 (regValue x s.basis : Int)).toNat := by
      have hcast : ((2 * regValue prodAct s1.basis : Nat) : Int) = ((ptriVal 32 (regValue x s.basis : Int)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
      exact Int.ofNat.inj hcast
    omega
  have hd_val : regValue dReg s3.basis = (2 ^ 62 - 1) + (2 ^ 32 - 1) * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2) := by
    rw [regValue_append, h3.2.2]
    have hlo_len : lo32.length = 32 := by simp [lo32, hpa]
    have hlo_s2 : regValue lo32 s2.basis = regValue lo32 s1.basis := regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => hdisj_lo_dhi u hm hu))
    have hdhi_s3 : regValue dHi s3.basis = regValue dHi s2.basis := regValue_congr _ _ _ (fun u hu => h3.2.1 u (hdisj_lo_dhi u hu))
    rw [hlo_len, hlo_s2, hdhi_s3, h2.2.2, hpa_val]
  set s4 := run (foldManyPad 94 g dReg view car94 cin94 [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)]) m4 s3
  have h4 := foldManyPad_correct 94 g dReg view car94 cin94 hd (by omega) hv (by simp [car94]; omega) hnd_fm
    [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega) s3 m4
    (hs3_sc _ hcin94_m) (fun u hu => hs3_sc u (List.mem_of_mem_take hu)) (by rw [hs3_v]; exact hv_lt)
    (by rw [hd_val, hs3_v]; exact hgood.1)
  have hs4_sc : ∀ u ∈ scratch, s4.basis u = false := fun u hu => (h4.2.1 u (fun hm => hdisj_vw u hm (hsc_m u hu))).trans (hs3_sc u hu)
  have hs4_d : regValue dReg s4.basis = regValue dReg s3.basis := regValue_congr _ _ _ (fun u hu => h4.2.1 u (fun hm => by
    rcases List.mem_append.mp hu with h' | h'
    · exact hdisj_vw u hm (hpa_m u (List.mem_of_mem_take h'))
    · exact hdisj_vw u hm (hdhi_m u h')))
  set s5 := run (leaf1ExtraWrapD wrapPos g dReg view scratch) m5 s4
  have h5 := leaf1ExtraWrapD_correct wrapPos g hg hg27 dReg view scratch hd hv (by omega) hnd_ex s4 m5 hs4_sc h4.2.2.1
    (by rw [hs4_d, hd_val, h4.2.2.2, hd_val, hs3_v]; exact hgood.2)
  set s6 := run (notRegister lo32) m6 s5
  have h6 := notRegister_val lo32 hnd_lo s5 m6
  have hs6_agree_dhi : ∀ u ∈ prodAct ++ dHi, s6.basis u = s2.basis u := fun u hu => by
    have hnv : u ∉ view := fun hm => by
      rcases List.mem_append.mp hu with h' | h'
      · exact hdisj_vw u hm (hpa_m u h')
      · exact hdisj_vw u hm (hdhi_m u h')
    by_cases hml : u ∈ lo32
    · rw [notRegister_basis_mem lo32 hnd_lo u hml s5 m6, h5.2.1 u hnv, h4.2.1 u hnv, notRegister_basis_mem lo32 hnd_lo u hml s2 m3, Bool.not_not]
    · rw [h6.2.1 u hml, h5.2.1 u hnv, h4.2.1 u hnv, h3.2.1 u hml]
  set s7 := run (dHiRev prodAct dHi) m7 s6
  have h7 := dHiRev_roundtrip 62 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi s1 s6 m7 hs1_dhi (by rw [← hs2_eq0]; exact hs6_agree_dhi)
  have hs7_agree_ptri : ∀ u ∈ z0 :: (x ++ prodAct ++ leafHold), s7.basis u = s1.basis u := fun u hu => by
    have hndhi' : u ∉ dHi := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · have p2 := List.count_pos_iff.mpr hz0_m; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
    have hnv : u ∉ view := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · exact hdisj_vw _ hm (hsc_m _ hz0_m)
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · exact hdisj_vw _ hm (hpa_m _ h')
      · exact hdisj_vw _ hm (hho_m _ h')
    rw [h7.2.2 u hndhi']
    by_cases hml : u ∈ lo32
    · rw [notRegister_basis_mem lo32 hnd_lo u hml s5 m6, h5.2.1 u hnv, h4.2.1 u hnv, notRegister_basis_mem lo32 hnd_lo u hml s2 m3, Bool.not_not, h2.2.1 u hndhi']
    · rw [h6.2.1 u hml, h5.2.1 u hnv, h4.2.1 u hnv, h3.2.1 u hml, h2.2.1 u hndhi']
  set s8 := run (ptriLeafRev z0 x prodAct leafHold) m8 s7
  have h8 := ptriLeafRev_roundtrip z0 x prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s s7 m8
    (fun u hu => hw0 u (hpa_m u hu)) (fun u hu => hw0 u (hho_m u hu)) (by rw [← hs1_eq0]; exact hs7_agree_ptri)
  have hs8_v : regValue view s8.basis = regValue view s5.basis := regValue_congr _ _ _ (fun u hu => by
    have h1' : u ∉ prodAct ++ leafHold := fun hm => by
      rcases List.mem_append.mp hm with h' | h'
      · exact hdisj_vw u hu (hpa_m u h')
      · exact hdisj_vw u hu (hho_m u h')
    have h2' : u ∉ dHi := fun hm => hdisj_vw u hu (hdhi_m u hm)
    have h3' : u ∉ lo32 := fun hm => hdisj_vw u hu (hpa_m u (List.mem_of_mem_take hm))
    rw [h8.2.2.2 u h1', h7.2.2 u h2', h6.2.1 u h3'])
  refine ⟨h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))))), fun u hu => ?_, by rw [hs8_v]; exact h5.2.2.1, ?_⟩
  · by_cases hpa' : u ∈ prodAct
    · rw [h8.2.1 u hpa', hw0 u (hpa_m u hpa')]
    · by_cases hho' : u ∈ leafHold
      · rw [h8.2.2.1 u hho', hw0 u (hho_m u hho')]
      · have hnp' : u ∉ prodAct ++ leafHold := by simp [hpa', hho']
        rw [h8.2.2.2 u hnp']
        by_cases hdhi' : u ∈ dHi
        · rw [h7.2.1 u hdhi', hw0 u (hdhi_m u hdhi')]
        · have hnl : u ∉ lo32 := fun hm => hpa' (List.mem_of_mem_take hm)
          rw [h7.2.2 u hdhi', h6.2.1 u hnl, h5.2.1 u hu, h4.2.1 u hu, h3.2.1 u hnl, h2.2.1 u hdhi', h1.2.1 u hnp']
  · rw [hs8_v, h5.2.2.2, h4.2.2.2, hs4_d, hd_val, hs3_v]
    set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    set dVal := (2 ^ 62 - 1) + (2 ^ 32 - 1) * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2)
    have h2d_cast : ((2 * dVal : Nat) : ECDSAAdd.Fp) =
        ((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp) + (B - 1) * (ptriVal 32 (regValue x s.basis : Int) : ECDSAAdd.Fp) := by
      have h2pa : 2 * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2 : Int) = ptriVal 32 (regValue x s.basis : Int) := by
        have h2e := h1.2.2; rw [hx, hpa_val] at h2e; exact h2e
      have h2d_int : ((2 * dVal : Nat) : Int) = (2 * (2 ^ 62 - 1) : Nat) + ((2 ^ 32 : Int) - 1) * ptriVal 32 (regValue x s.basis : Int) := by
        dsimp only [dVal]; push_cast; linear_combination 4294967295 * h2pa
      have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h2d_int
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_pow, B, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h1_eq : ((2 ^ 1 : Nat) : ECDSAAdd.Fp) = 2 := by simp
    have h65_eq : ((2 ^ 65 : Nat) : ECDSAAdd.Fp) = 2 * B ^ 2 := by
      dsimp only [B]; push_cast; ring
    have h129_eq : ((2 ^ 129 : Nat) : ECDSAAdd.Fp) = 2 * B ^ 4 := by
      dsimp only [B]; push_cast; ring
    have h2d_fp : (2 : ECDSAAdd.Fp) * (dVal : ECDSAAdd.Fp) = ((2 * dVal : Nat) : ECDSAAdd.Fp) := by push_cast; rfl
    simp only [foldManyDelta, add_zero, h1_eq, h65_eq, h129_eq]
    cases wrapPos <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    · linear_combination (-1 + B ^ 2 + B ^ 4 - B ^ 6) * h2d_cast + (-1 + B ^ 2 + B ^ 4) * h2d_fp
    · linear_combination (1 - B ^ 2 - B ^ 4 + B ^ 6) * h2d_cast + (1 - B ^ 2 - B ^ 4) * h2d_fp


theorem leaf2DProg_counts (g : Nat) (hg : 1 ≤ g) (hg27 : g ≤ 27)
    (ya yb view work : List Wire) (folds : List (Nat × Bool))
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 97 + g ≤ 256) :
    toffoliCount (leaf2DProg g ya yb view work folds) = 591 + folds.length * (95 + g) ∧
    measurementCount (leaf2DProg g ya yb view work folds) = 591 + folds.length * (95 + g) := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set dHi := (work.drop 593).take 64
  set scratch := work.drop 657
  set z0 := scratch.getD 0 0
  set lo32 := prodAct.take 32
  set dReg := lo32 ++ dHi
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hdhi : dHi.length = 64 := by simp [dHi]; omega
  have hsc : 129 ≤ scratch.length := by simp [scratch]; omega
  have hd : dReg.length = 96 := by simp [dReg, lo32, hpa, hdhi]
  have hadd := addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have her := eraseOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hp1 := ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hp2 := ptriLeafRev_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hdh1 := dHiFwd_counts 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hdh2 := dHiRev_counts 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hn := notRegister_counts lo32
  have hfm := foldManyPad_counts 96 g dReg view (scratch.take (95 + g)) (scratch.getD (95 + g) 0) hd hg hv (by simp; omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hdef : leaf2DProg g ya yb view work folds =
      addOopPad true ya yb xBuf ++ ptriLeafFwd z0 xBuf prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 96 g dReg view (scratch.take (95 + g)) (scratch.getD (95 + g) 0) (folds.map (fun p => (p.1 + 1, p.2))) ++
      notRegister lo32 ++ dHiRev prodAct dHi ++ ptriLeafRev z0 xBuf prodAct leafHold ++ eraseOopPad true ya yb xBuf := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append, hadd.1, hadd.2.1, her.1, her.2.1,
    hp1.1, hp1.2, hp2.1, hp2.2, hdh1.1, hdh1.2.1, hdh2.1, hdh2.2.1, hn.1, hn.2, hfm.1, hfm.2.1, hb, hx, List.length_map, ↓reduceIte]
  have hsub : 96 + g - 1 = 95 + g := by omega
  rw [hsub]; constructor <;> (norm_num; try ring)

theorem leaf2DProg_props (g : Nat) (hg : 1 ≤ g) (hg27 : g ≤ 27)
    (ya yb view work : List Wire) (folds : List (Nat × Bool))
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 97 + g ≤ 256)
    (hnd : (ya ++ yb ++ view ++ work).Nodup) :
    ECDSAAdd.wires (leaf2DProg g ya yb view work folds) ⊆ (ya ++ yb ++ view ++ work).toFinset ∧
    GatePhysical (leaf2DProg g ya yb view work folds) ∧
    gateSlots (leaf2DProg g ya yb view work folds) ≤ 37000 + folds.length * (14 * (96 + g)) := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set dHi := (work.drop 593).take 64
  set scratch := work.drop 657
  set z0 := scratch.getD 0 0
  set lo32 := prodAct.take 32
  set dReg := lo32 ++ dHi
  set car96 := scratch.take (95 + g)
  set cin96 := scratch.getD (95 + g) 0
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hdhi : dHi.length = 64 := by simp [dHi]; omega
  have hsc : 129 ≤ scratch.length := by simp [scratch]; omega
  have hd : dReg.length = 96 := by simp [dReg, lo32, hpa, hdhi]
  have hw_sp : work = xBuf ++ prodAct ++ leafHold ++ dHi ++ scratch := by
    have a1 := (List.take_append_drop 33 work).symm
    have a2 : work.drop 33 = prodAct ++ work.drop 97 := by
      simpa [prodAct, List.drop_drop] using (List.take_append_drop 64 (work.drop 33)).symm
    have a3 : work.drop 97 = leafHold ++ work.drop 593 := by
      simpa [leafHold, List.drop_drop] using (List.take_append_drop 496 (work.drop 97)).symm
    have a4 : work.drop 593 = dHi ++ scratch := by
      simpa [dHi, scratch, List.drop_drop] using (List.take_append_drop 64 (work.drop 593)).symm
    simp only [List.append_assoc]; rw [← a4, ← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin96_eq : cin96 = scratch[95 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin96_m : cin96 ∈ scratch := hcin96_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = car96 ++ [cin96] ++ scratch.drop (96 + g) := by
    have a1 := (List.take_append_drop (95 + g) scratch).symm
    have a2 : scratch.drop (95 + g) = [cin96] ++ scratch.drop (96 + g) := by
      simpa [← hcin96_eq, show (95 + g) + 1 = 96 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 95 + g) (by omega)
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hlo_le : ∀ u, lo32.count u ≤ prodAct.count u := fun u => by
    dsimp only [lo32]
    conv_rhs => rw [← List.take_append_drop 32 prodAct, List.count_append]
    omega
  have hnd_add : (ya ++ yb ++ xBuf).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have ho_add := oop_conds_of_nodup (by omega) hnd_add
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hnd_dhi : (prodAct ++ dHi).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have hnd_fm : (cin96 :: (dReg ++ view ++ car96)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; have hl := hlo_le u
    simp only [dReg, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hadd := addOopPad_props true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2
  have haddc := addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have her := eraseOopPad_props true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2
  have herc := eraseOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hp1 := ptriLeafFwd_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hp2 := ptriLeafRev_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hdh1 := dHiFwd_props 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi
  have hdh1c := dHiFwd_counts 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hdh2 := dHiRev_props 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi
  have hdh2c := dHiRev_counts 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi
  have hnw := notRegister_wires_sub lo32
  have hnp := notRegister_phys lo32
  have hns : gateSlots (notRegister lo32) = 32 := by rw [notRegister_gateSlots]; simp [lo32, hpa]
  have hfm := foldManyPad_props 96 g dReg view car96 cin96 hd hg hv (by simp [car96]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hfmc := foldManyPad_counts 96 g dReg view car96 cin96 hd hg hv (by simp [car96]; omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hdhi_m : ∀ u ∈ dHi, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hdef : leaf2DProg g ya yb view work folds =
      addOopPad true ya yb xBuf ++ ptriLeafFwd z0 xBuf prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 96 g dReg view car96 cin96 (folds.map (fun p => (p.1 + 1, p.2))) ++
      notRegister lo32 ++ dHiRev prodAct dHi ++ ptriLeafRev z0 xBuf prodAct leafHold ++ eraseOopPad true ya yb xBuf := rfl
  rw [hdef]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨⟨hadd.2, hp1.2.1⟩, hdh1.2⟩, hnp⟩, hfm.2⟩, hnp⟩, hdh2.2⟩, hp2.2.1⟩, her.2⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · have hm := List.mem_toFinset.mp (hadd.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (Or.inl h'))
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr (hx_m _ h')
    · have hm := List.mem_toFinset.mp (hp1.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hz0_m)
      · exact Or.inr (hx_m _ h')
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (hdh1.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hdhi_m _ h')
    · have hm := List.mem_toFinset.mp (hnw h); exact List.mem_toFinset.mpr (List.mem_append_right _ (hpa_m _ (List.mem_of_mem_take hm)))
    · have hm := List.mem_toFinset.mp (hfm.1 h); simp only [dReg, List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr (hsc_m _ hcin96_m)
      · exact Or.inr (hpa_m _ (List.mem_of_mem_take h'))
      · exact Or.inr (hdhi_m _ h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (hsc_m _ (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hnw h); exact List.mem_toFinset.mpr (List.mem_append_right _ (hpa_m _ (List.mem_of_mem_take hm)))
    · have hm := List.mem_toFinset.mp (hdh2.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hdhi_m _ h')
    · have hm := List.mem_toFinset.mp (hp2.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hz0_m)
      · exact Or.inr (hx_m _ h')
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (her.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (Or.inl h'))
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr (hx_m _ h')
  · have h1s := haddc.2.2; have h2s := herc.2.2; have h3s := hp1.2.2; have h4s := hp2.2.2
    have h5s := hdh1c.2.2; have h6s := hdh2c.2.2; have h7s := hfmc.2.2
    simp only [hb, hx, List.length_map] at h1s h2s h3s h4s h7s
    omega

theorem leaf2DProg_correct (g : Nat) (hg : 1 ≤ g) (hg27 : g ≤ 27)
    (ya yb view work : List Wire) (folds : List (Nat × Bool))
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 97 + g ≤ 256)
    (hnd : (ya ++ yb ++ view ++ work).Nodup)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let pv := ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)
      let dVal := (2 ^ 64 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
      foldManyGood 96 g dVal ((regValue view s.basis : Nat) : ECDSAAdd.Fp) (folds.map (fun p => (p.1 + 1, p.2)))) :
    let out := run (leaf2DProg g ya yb view work folds) mBits s
    let pv := ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        foldManyDeltaInt (2 * (2 ^ 64 - 1) + (2 ^ 32 - 1) * pv) folds := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set dHi := (work.drop 593).take 64
  set scratch := work.drop 657
  set z0 := scratch.getD 0 0
  set lo32 := prodAct.take 32
  set dReg := lo32 ++ dHi
  set car96 := scratch.take (95 + g)
  set cin96 := scratch.getD (95 + g) 0
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hdhi : dHi.length = 64 := by simp [dHi]; omega
  have hsc : 129 ≤ scratch.length := by simp [scratch]; omega
  have hd : dReg.length = 96 := by simp [dReg, lo32, hpa, hdhi]
  have hw_sp : work = xBuf ++ prodAct ++ leafHold ++ dHi ++ scratch := by
    have a1 := (List.take_append_drop 33 work).symm
    have a2 : work.drop 33 = prodAct ++ work.drop 97 := by
      simpa [prodAct, List.drop_drop] using (List.take_append_drop 64 (work.drop 33)).symm
    have a3 : work.drop 97 = leafHold ++ work.drop 593 := by
      simpa [leafHold, List.drop_drop] using (List.take_append_drop 496 (work.drop 97)).symm
    have a4 : work.drop 593 = dHi ++ scratch := by
      simpa [dHi, scratch, List.drop_drop] using (List.take_append_drop 64 (work.drop 593)).symm
    simp only [List.append_assoc]; rw [← a4, ← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin96_eq : cin96 = scratch[95 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin96_m : cin96 ∈ scratch := hcin96_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = car96 ++ [cin96] ++ scratch.drop (96 + g) := by
    have a1 := (List.take_append_drop (95 + g) scratch).symm
    have a2 : scratch.drop (95 + g) = [cin96] ++ scratch.drop (96 + g) := by
      simpa [← hcin96_eq, show (95 + g) + 1 = 96 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 95 + g) (by omega)
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hlo_le : ∀ u, lo32.count u ≤ prodAct.count u := fun u => by
    dsimp only [lo32]
    conv_rhs => rw [← List.take_append_drop 32 prodAct, List.count_append]
    omega
  have hnd_add : (ya ++ yb ++ xBuf).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have ho_add := oop_conds_of_nodup (by omega) hnd_add
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hnd_dhi : (prodAct ++ dHi).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have hnd_lo : lo32.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; have hl := hlo_le u; simp only [List.count_append] at hu; omega
  have hnd_fm : (cin96 :: (dReg ++ view ++ car96)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; have hl := hlo_le u
    simp only [dReg, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hdhi_m : ∀ u ∈ dHi, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu hmw => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw
    simp only [List.count_append] at this; omega
  have hdisj_lo_dhi : ∀ u ∈ dHi, u ∉ lo32 := fun u hu hml => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hml)
    simp only [List.count_append] at this; omega
  rw [show leaf2DProg g ya yb view work folds =
      addOopPad true ya yb xBuf ++ ptriLeafFwd z0 xBuf prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 96 g dReg view car96 cin96 (folds.map (fun p => (p.1 + 1, p.2))) ++
      notRegister lo32 ++ dHiRev prodAct dHi ++ ptriLeafRev z0 xBuf prodAct leafHold ++ eraseOopPad true ya yb xBuf from rfl]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hm_eq⟩ := run_append9
    (addOopPad true ya yb xBuf) (ptriLeafFwd z0 xBuf prodAct leafHold) (dHiFwd prodAct dHi) (notRegister lo32)
    (foldManyPad 96 g dReg view car96 cin96 (folds.map (fun p => (p.1 + 1, p.2))))
    (notRegister lo32) (dHiRev prodAct dHi) (ptriLeafRev z0 xBuf prodAct leafHold) (eraseOopPad true ya yb xBuf) mBits s
  rw [hm_eq]
  set s1 := run (addOopPad true ya yb xBuf) m1 s
  have h1 := addOopPad_correct true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2 s m1
    (fun u hu => hw0 u (hx_m u (List.mem_of_mem_drop hu)))
  have hs1_eq0 : s1 = run (addOopPad true ya yb xBuf) [] s :=
    run_meas_zero_irrel _ s m1 [] (addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)).2.1
  have hx0_m : xBuf.headD 0 ∈ xBuf := by cases hxb : xBuf with | nil => simp [hxb] at hx | cons w ws => simp
  have hx_val : regValue xBuf s1.basis = regValue ya s.basis + regValue yb s.basis := by
    have hlt : regValue ya s.basis + regValue yb s.basis < 2 ^ 33 := by
      have ha' := ha ▸ regValue_lt ya s.basis; have hb' := hb ▸ regValue_lt yb s.basis; omega
    have h0 := hw0 _ (hx_m _ hx0_m)
    rw [h1.2.2, h0, hx]; simpa using Nat.mod_eq_of_lt hlt
  have hs1_pa : ∀ u ∈ prodAct, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hpa_m u hu))
  have hs1_ho : ∀ u ∈ leafHold, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hho_m u hu))
  have hs1_dhi : ∀ u ∈ dHi, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hdhi_m u hu))
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hsc_m u hu))
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => hdisj_vw u hu (hx_m u hm)))
  set s2 := run (ptriLeafFwd z0 xBuf prodAct leafHold) m2 s1
  have h2 := ptriLeafFwd_correct z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s1 m2 (hs1_sc _ hz0_m) hs1_pa hs1_ho
  have hs2_eq0 : s2 = run (ptriLeafFwd z0 xBuf prodAct leafHold) [] s1 :=
    run_meas_zero_irrel _ s1 m2 [] (ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])).2
  have hs2_dhi : ∀ u ∈ dHi, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs1_dhi u hu)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs1_sc u hu)
  have hs2_v : regValue view s2.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'
    · exact hdisj_vw u hu (hpa_m u h')
    · exact hdisj_vw u hu (hho_m u h')))).trans hs1_v
  set s3 := run (dHiFwd prodAct dHi) m3 s2
  have h3 := dHiFwd_correct 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi s2 m3 hs2_dhi
  have hs3_eq0 : s3 = run (dHiFwd prodAct dHi) [] s2 :=
    run_meas_zero_irrel _ s2 m3 [] (dHiFwd_counts 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi).2.1
  have hs3_sc : ∀ u ∈ scratch, s3.basis u = false := fun u hu => (h3.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs2_sc u hu)
  have hs3_v : regValue view s3.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun hm => hdisj_vw u hu (hdhi_m u hm)))).trans hs2_v
  set s4 := run (notRegister lo32) m4 s3
  have h4 := notRegister_val lo32 hnd_lo s3 m4
  have hs4_sc : ∀ u ∈ scratch, s4.basis u = false := fun u hu => (h4.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at this; omega)).trans (hs3_sc u hu)
  have hs4_v : regValue view s4.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h4.2.1 u (fun hm => hdisj_vw u hu (hpa_m u (List.mem_of_mem_take hm))))).trans hs3_v
  have hpa_val : regValue prodAct s2.basis = (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat / 2 := by
    have hlt' : regValue ya s.basis + regValue yb s.basis < 2 ^ 33 := by
      have ha' := ha ▸ regValue_lt ya s.basis; have hb' := hb ▸ regValue_lt yb s.basis; omega
    have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hlt')
    have h2e := h2.2.2; rw [hx, hx_val] at h2e
    have h2n : 2 * regValue prodAct s2.basis = (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat := by
      have hcast : ((2 * regValue prodAct s2.basis : Nat) : Int) = ((ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
      exact Int.ofNat.inj hcast
    omega
  have hd_val : regValue dReg s4.basis = (2 ^ 64 - 1) + (2 ^ 32 - 1) * ((ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat / 2) := by
    rw [regValue_append, h4.2.2]
    have hlo_len : lo32.length = 32 := by simp [lo32, hpa]
    have hlo_s3 : regValue lo32 s3.basis = regValue lo32 s2.basis := regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun hm => hdisj_lo_dhi u hm hu))
    have hdhi_s4 : regValue dHi s4.basis = regValue dHi s3.basis := regValue_congr _ _ _ (fun u hu => h4.2.1 u (hdisj_lo_dhi u hu))
    rw [hlo_len, hlo_s3, hdhi_s4, h3.2.2, hpa_val]
  set s5 := run (foldManyPad 96 g dReg view car96 cin96 (folds.map (fun p => (p.1 + 1, p.2)))) m5 s4
  have h5 := foldManyPad_correct 96 g dReg view car96 cin96 hd hg hv (by simp [car96]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega) s4 m5
    (hs4_sc _ hcin96_m) (fun u hu => hs4_sc u (List.mem_of_mem_take hu)) (by rw [hs4_v]; exact hv_lt)
    (by rw [hd_val, hs4_v]; exact hgood)
  set s6 := run (notRegister lo32) m6 s5
  have h6 := notRegister_val lo32 hnd_lo s5 m6
  have hs6_agree_dhi : ∀ u ∈ prodAct ++ dHi, s6.basis u = s3.basis u := fun u hu => by
    have hnv : u ∉ view := fun hm => by
      rcases List.mem_append.mp hu with h' | h'
      · exact hdisj_vw u hm (hpa_m u h')
      · exact hdisj_vw u hm (hdhi_m u h')
    by_cases hml : u ∈ lo32
    · rw [notRegister_basis_mem lo32 hnd_lo u hml s5 m6, h5.2.1 u hnv, notRegister_basis_mem lo32 hnd_lo u hml s3 m4, Bool.not_not]
    · rw [h6.2.1 u hml, h5.2.1 u hnv, h4.2.1 u hml]
  set s7 := run (dHiRev prodAct dHi) m7 s6
  have h7 := dHiRev_roundtrip 64 ⟨by decide, by decide⟩ prodAct dHi hpa hdhi hnd_dhi s2 s6 m7 hs2_dhi (by rw [← hs3_eq0]; exact hs6_agree_dhi)
  have hs7_agree_ptri : ∀ u ∈ z0 :: (xBuf ++ prodAct ++ leafHold), s7.basis u = s2.basis u := fun u hu => by
    have hndhi' : u ∉ dHi := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · have p2 := List.count_pos_iff.mpr hz0_m; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
    have hnv : u ∉ view := fun hm => by
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · exact hdisj_vw _ hm (hsc_m _ hz0_m)
      · exact hdisj_vw _ hm (hx_m _ h')
      · exact hdisj_vw _ hm (hpa_m _ h')
      · exact hdisj_vw _ hm (hho_m _ h')
    rw [h7.2.2 u hndhi']
    by_cases hml : u ∈ lo32
    · rw [notRegister_basis_mem lo32 hnd_lo u hml s5 m6, h5.2.1 u hnv, notRegister_basis_mem lo32 hnd_lo u hml s3 m4, Bool.not_not, h3.2.1 u hndhi']
    · rw [h6.2.1 u hml, h5.2.1 u hnv, h4.2.1 u hml, h3.2.1 u hndhi']
  set s8 := run (ptriLeafRev z0 xBuf prodAct leafHold) m8 s7
  have h8 := ptriLeafRev_roundtrip z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s1 s7 m8 hs1_pa hs1_ho (by rw [← hs2_eq0]; exact hs7_agree_ptri)
  have hs8_agree_add : ∀ u ∈ ya ++ yb ++ xBuf, s8.basis u = s1.basis u := fun u hu => by
    have h1' : u ∉ prodAct ++ leafHold := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this p1; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this p1; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this p1; omega
    have h2' : u ∉ dHi := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
    have h3' : u ∉ lo32 := fun hm => h1' (List.mem_append_left _ (List.mem_of_mem_take hm))
    have h4' : u ∉ view := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · exact hdisj_vw u hm (hx_m u h')
    rw [h8.2.2.2 u h1', h7.2.2 u h2', h6.2.1 u h3', h5.2.1 u h4', h4.2.1 u h3', h3.2.1 u h2', h2.2.1 u h1']
  set s9 := run (eraseOopPad true ya yb xBuf) m9 s8
  have h9 := eraseOopPad_roundtrip true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2 s s8 m9
    (fun u hu => hw0 u (hx_m u (List.mem_of_mem_drop hu))) (by rw [← hs1_eq0]; exact hs8_agree_add)
  have hs9_v : regValue view s9.basis = regValue view s5.basis := regValue_congr _ _ _ (fun u hu => by
    have h0' : u ∉ xBuf := fun hm => hdisj_vw u hu (hx_m u hm)
    have h1' : u ∉ prodAct ++ leafHold := fun hm => by
      rcases List.mem_append.mp hm with h' | h'
      · exact hdisj_vw u hu (hpa_m u h')
      · exact hdisj_vw u hu (hho_m u h')
    have h2' : u ∉ dHi := fun hm => hdisj_vw u hu (hdhi_m u hm)
    have h3' : u ∉ lo32 := fun hm => hdisj_vw u hu (hpa_m u (List.mem_of_mem_take hm))
    rw [h9.2.2 u h0', h8.2.2.2 u h1', h7.2.2 u h2', h6.2.1 u h3'])
  refine ⟨h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))))))), fun u hu => ?_, by rw [hs9_v]; exact h5.2.2.1, ?_⟩
  · by_cases hxb' : u ∈ xBuf
    · exact h9.2.1 u hxb'
    · rw [h9.2.2 u hxb']
      by_cases hpa' : u ∈ prodAct
      · rw [h8.2.1 u hpa', hw0 u (hpa_m u hpa')]
      · by_cases hho' : u ∈ leafHold
        · rw [h8.2.2.1 u hho', hw0 u (hho_m u hho')]
        · have hnp' : u ∉ prodAct ++ leafHold := by simp [hpa', hho']
          rw [h8.2.2.2 u hnp']
          by_cases hdhi' : u ∈ dHi
          · rw [h7.2.1 u hdhi', hw0 u (hdhi_m u hdhi')]
          · have hnl : u ∉ lo32 := fun hm => hpa' (List.mem_of_mem_take hm)
            rw [h7.2.2 u hdhi', h6.2.1 u hnl, h5.2.1 u hu, h4.2.1 u hnl, h3.2.1 u hdhi', h2.2.1 u hnp', h1.2.1 u hxb']
  · rw [hs9_v, h5.2.2.2, hd_val, hs4_v]
    have h2d_int : 2 * (((2 ^ 64 - 1) + (2 ^ 32 - 1) * ((ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat / 2) : Nat) : Int) =
        2 * (2 ^ 64 - 1) + (2 ^ 32 - 1) * ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int) := by
      have h2e := h2.2.2; rw [hx, hx_val, hpa_val] at h2e
      push_cast at h2e ⊢; linear_combination 4294967295 * h2e
    rw [foldManyDelta_shift1 _ _ h2d_int]

theorem leafSeq34TreeProg_counts (g : Nat) (hg : 1 ≤ g) (hg27 : g ≤ 27)
    (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool))
    (h0 : y0.length = 32) (h1 : y1.length = 32) (h2 : y2.length = 32) (h3 : y3.length = 32)
    (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 67 + g ≤ 256) :
    toffoliCount (leafSeq34TreeProg g y0 y1 y2 y3 view work folds) = 625 + folds.length * (65 + g) ∧
    measurementCount (leafSeq34TreeProg g y0 y1 y2 y3 view work folds) = 625 + folds.length * (65 + g) := by
  set s01 := work.take 33
  set s23 := (work.drop 33).take 33
  set xBuf := (work.drop 66).take 34
  set prodAct := (work.drop 100).take 66
  set leafHold := (work.drop 166).take 528
  set scratch := work.drop 694
  set z0 := scratch.getD 0 0
  have ha1 := addOopPad_counts true y0 y1 s01 (by omega) (by simp [s01, h1]; omega) (Or.inr rfl)
  have ha2 := addOopPad_counts true y2 y3 s23 (by omega) (by simp [s23, h3]; omega) (Or.inr rfl)
  have ha3 := addOopPad_counts true s01 s23 xBuf (by simp [s01, s23]; omega) (by simp [xBuf, s23]; omega) (Or.inr rfl)
  have he1 := eraseOopPad_counts true y0 y1 s01 (by omega) (by simp [s01, h1]; omega) (Or.inr rfl)
  have he2 := eraseOopPad_counts true y2 y3 s23 (by omega) (by simp [s23, h3]; omega) (Or.inr rfl)
  have he3 := eraseOopPad_counts true s01 s23 xBuf (by simp [s01, s23]; omega) (by simp [xBuf, s23]; omega) (Or.inr rfl)
  have hx : xBuf.length = 34 := by simp [xBuf]; omega
  have hpa : prodAct.length = 66 := by simp [prodAct]; omega
  have hho : leafHold.length = 528 := by simp [leafHold]; omega
  have hp1 := ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hp2 := ptriLeafRev_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hfm := foldManyPad_counts 66 g prodAct view (scratch.take (65 + g)) (scratch.getD (65 + g) 0) hpa hg hv (by simp [scratch]; omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hs23_len : s23.length = 33 := by simp [s23]; omega
  have hdef : leafSeq34TreeProg g y0 y1 y2 y3 view work folds =
      addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23 ++ addOopPad true s01 s23 xBuf ++
      ptriLeafFwd z0 xBuf prodAct leafHold ++
      foldManyPad 66 g prodAct view (scratch.take (65 + g)) (scratch.getD (65 + g) 0) (folds.map (fun p => (p.1 + 1, p.2))) ++
      ptriLeafRev z0 xBuf prodAct leafHold ++
      eraseOopPad true s01 s23 xBuf ++ eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01 := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append, ha1.1, ha1.2.1, ha2.1, ha2.2.1, ha3.1, ha3.2.1,
    he1.1, he1.2.1, he2.1, he2.2.1, he3.1, he3.2.1, hp1.1, hp1.2, hp2.1, hp2.2, hfm.1, hfm.2.1,
    h1, h3, hs23_len, hx, List.length_map, ↓reduceIte]
  have hsub : 66 + g - 1 = 65 + g := by omega
  rw [hsub]; constructor <;> (norm_num; try ring)

theorem leafSeq34TreeProg_props (g : Nat) (hg : 1 ≤ g) (hg27 : g ≤ 27)
    (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool))
    (h0 : y0.length = 32) (h1 : y1.length = 32) (h2 : y2.length = 32) (h3 : y3.length = 32)
    (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 67 + g ≤ 256)
    (hnd : (y0 ++ y1 ++ y2 ++ y3 ++ view ++ work).Nodup) :
    ECDSAAdd.wires (leafSeq34TreeProg g y0 y1 y2 y3 view work folds) ⊆ (y0 ++ y1 ++ y2 ++ y3 ++ view ++ work).toFinset ∧
    GatePhysical (leafSeq34TreeProg g y0 y1 y2 y3 view work folds) ∧
    gateSlots (leafSeq34TreeProg g y0 y1 y2 y3 view work folds) ≤ 39000 + folds.length * (14 * (66 + g)) := by
  set s01 := work.take 33
  set s23 := (work.drop 33).take 33
  set xBuf := (work.drop 66).take 34
  set prodAct := (work.drop 100).take 66
  set leafHold := (work.drop 166).take 528
  set scratch := work.drop 694
  set z0 := scratch.getD 0 0
  set car66 := scratch.take (65 + g)
  set cin66 := scratch.getD (65 + g) 0
  have hs01 : s01.length = 33 := by simp [s01]; omega
  have hs23 : s23.length = 33 := by simp [s23]; omega
  have hx : xBuf.length = 34 := by simp [xBuf]; omega
  have hpa : prodAct.length = 66 := by simp [prodAct]; omega
  have hho : leafHold.length = 528 := by simp [leafHold]; omega
  have hsc : 93 ≤ scratch.length := by simp [scratch]; omega
  have hw_sp : work = s01 ++ s23 ++ xBuf ++ prodAct ++ leafHold ++ scratch := by
    have a1 := (List.take_append_drop 33 work).symm
    have a2 : work.drop 33 = s23 ++ work.drop 66 := by simpa [s23, List.drop_drop] using (List.take_append_drop 33 (work.drop 33)).symm
    have a3 : work.drop 66 = xBuf ++ work.drop 100 := by simpa [xBuf, List.drop_drop] using (List.take_append_drop 34 (work.drop 66)).symm
    have a4 : work.drop 100 = prodAct ++ work.drop 166 := by simpa [prodAct, List.drop_drop] using (List.take_append_drop 66 (work.drop 100)).symm
    have a5 : work.drop 166 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 528 (work.drop 166)).symm
    simp only [List.append_assoc]; rw [← a5, ← a4, ← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin66_eq : cin66 = scratch[65 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin66_m : cin66 ∈ scratch := hcin66_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = car66 ++ [cin66] ++ scratch.drop (66 + g) := by
    have a1 := (List.take_append_drop (65 + g) scratch).symm
    have a2 : scratch.drop (65 + g) = [cin66] ++ scratch.drop (66 + g) := by
      simpa [← hcin66_eq, show (65 + g) + 1 = 66 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 65 + g) (by omega)
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hnd1 : (y0 ++ y1 ++ s01).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd2 : (y2 ++ y3 ++ s23).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd3 : (s01 ++ s23 ++ xBuf).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho1 := oop_conds_of_nodup (by omega) hnd1
  have ho2 := oop_conds_of_nodup (by omega) hnd2
  have ho3 := oop_conds_of_nodup (by omega) hnd3
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hnd_fm : (cin66 :: (prodAct ++ view ++ car66)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have ha1 := addOopPad_props true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2
  have ha1c := addOopPad_counts true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl)
  have ha2 := addOopPad_props true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl) ho2.1 ho2.2.1 ho2.2.2.1 ho2.2.2.2
  have ha2c := addOopPad_counts true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl)
  have ha3 := addOopPad_props true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl) ho3.1 ho3.2.1 ho3.2.2.1 ho3.2.2.2
  have ha3c := addOopPad_counts true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl)
  have he1 := eraseOopPad_props true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2
  have he1c := eraseOopPad_counts true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl)
  have he2 := eraseOopPad_props true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl) ho2.1 ho2.2.1 ho2.2.2.1 ho2.2.2.2
  have he2c := eraseOopPad_counts true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl)
  have he3 := eraseOopPad_props true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl) ho3.1 ho3.2.1 ho3.2.2.1 ho3.2.2.2
  have he3c := eraseOopPad_counts true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl)
  have hp1 := ptriLeafFwd_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hp2 := ptriLeafRev_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hfm := foldManyPad_props 66 g prodAct view car66 cin66 hpa hg hv (by simp [car66]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hfmc := foldManyPad_counts 66 g prodAct view car66 cin66 hpa hg hv (by simp [car66]; omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hs01_m : ∀ u ∈ s01, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hs23_m : ∀ u ∈ s23, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hdef : leafSeq34TreeProg g y0 y1 y2 y3 view work folds =
      addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23 ++ addOopPad true s01 s23 xBuf ++
      ptriLeafFwd z0 xBuf prodAct leafHold ++ foldManyPad 66 g prodAct view car66 cin66 (folds.map (fun p => (p.1 + 1, p.2))) ++
      ptriLeafRev z0 xBuf prodAct leafHold ++ eraseOopPad true s01 s23 xBuf ++ eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01 := rfl
  rw [hdef]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨⟨ha1.2, ha2.2⟩, ha3.2⟩, hp1.2.1⟩, hfm.2⟩, hp2.2.1⟩, he3.2⟩, he2.2⟩, he1.2⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · have hm := List.mem_toFinset.mp (ha1.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h'))))
      · exact Or.inr (hs01_m _ h')
    · have hm := List.mem_toFinset.mp (ha2.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr (hs23_m _ h')
    · have hm := List.mem_toFinset.mp (ha3.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inr (hs01_m _ h')
      · exact Or.inr (hs23_m _ h')
      · exact Or.inr (hx_m _ h')
    · have hm := List.mem_toFinset.mp (hp1.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hz0_m)
      · exact Or.inr (hx_m _ h')
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (hfm.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hcin66_m)
      · exact Or.inr (hpa_m _ h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (hsc_m _ (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp2.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr (hsc_m _ hz0_m)
      · exact Or.inr (hx_m _ h')
      · exact Or.inr (hpa_m _ h')
      · exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (he3.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inr (hs01_m _ h')
      · exact Or.inr (hs23_m _ h')
      · exact Or.inr (hx_m _ h')
    · have hm := List.mem_toFinset.mp (he2.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inr h')))
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr (hs23_m _ h')
    · have hm := List.mem_toFinset.mp (he1.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h'))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h'))))
      · exact Or.inr (hs01_m _ h')
  · have q1 := ha1c.2.2; have q2 := ha2c.2.2; have q3 := ha3c.2.2; have q4 := he1c.2.2; have q5 := he2c.2.2; have q6 := he3c.2.2
    have q7 := hp1.2.2; have q8 := hp2.2.2; have q9 := hfmc.2.2
    simp only [h1, h3, hs23, hx, List.length_map] at q1 q2 q3 q4 q5 q6 q7 q8 q9
    omega

theorem leafSeq34TreeProg_correct (g : Nat) (hg : 1 ≤ g) (hg27 : g ≤ 27)
    (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool))
    (h0 : y0.length = 32) (h1 : y1.length = 32) (h2 : y2.length = 32) (h3 : y3.length = 32)
    (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 67 + g ≤ 256)
    (hnd : (y0 ++ y1 ++ y2 ++ y3 ++ view ++ work).Nodup)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let s4 : Nat := regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis)
      foldManyGood 66 g ((ptriVal 34 (s4 : Int)).toNat / 2) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) (folds.map (fun p => (p.1 + 1, p.2)))) :
    let out := run (leafSeq34TreeProg g y0 y1 y2 y3 view work folds) mBits s
    let s4 : Nat := regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) + foldManyDeltaInt (ptriVal 34 (s4 : Int)) folds := by
  set s01 := work.take 33
  set s23 := (work.drop 33).take 33
  set xBuf := (work.drop 66).take 34
  set prodAct := (work.drop 100).take 66
  set leafHold := (work.drop 166).take 528
  set scratch := work.drop 694
  set z0 := scratch.getD 0 0
  set car66 := scratch.take (65 + g)
  set cin66 := scratch.getD (65 + g) 0
  have hs01 : s01.length = 33 := by simp [s01]; omega
  have hs23 : s23.length = 33 := by simp [s23]; omega
  have hx : xBuf.length = 34 := by simp [xBuf]; omega
  have hpa : prodAct.length = 66 := by simp [prodAct]; omega
  have hho : leafHold.length = 528 := by simp [leafHold]; omega
  have hsc : 93 ≤ scratch.length := by simp [scratch]; omega
  have hw_sp : work = s01 ++ s23 ++ xBuf ++ prodAct ++ leafHold ++ scratch := by
    have a1 := (List.take_append_drop 33 work).symm
    have a2 : work.drop 33 = s23 ++ work.drop 66 := by simpa [s23, List.drop_drop] using (List.take_append_drop 33 (work.drop 33)).symm
    have a3 : work.drop 66 = xBuf ++ work.drop 100 := by simpa [xBuf, List.drop_drop] using (List.take_append_drop 34 (work.drop 66)).symm
    have a4 : work.drop 100 = prodAct ++ work.drop 166 := by simpa [prodAct, List.drop_drop] using (List.take_append_drop 66 (work.drop 100)).symm
    have a5 : work.drop 166 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 528 (work.drop 166)).symm
    simp only [List.append_assoc]; rw [← a5, ← a4, ← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin66_eq : cin66 = scratch[65 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin66_m : cin66 ∈ scratch := hcin66_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = car66 ++ [cin66] ++ scratch.drop (66 + g) := by
    have a1 := (List.take_append_drop (65 + g) scratch).symm
    have a2 : scratch.drop (65 + g) = [cin66] ++ scratch.drop (66 + g) := by
      simpa [← hcin66_eq, show (65 + g) + 1 = 66 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 65 + g) (by omega)
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hnd1 : (y0 ++ y1 ++ s01).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd2 : (y2 ++ y3 ++ s23).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd3 : (s01 ++ s23 ++ xBuf).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho1 := oop_conds_of_nodup (by omega) hnd1
  have ho2 := oop_conds_of_nodup (by omega) hnd2
  have ho3 := oop_conds_of_nodup (by omega) hnd3
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hnd_fm : (cin66 :: (prodAct ++ view ++ car66)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hs01_m : ∀ u ∈ s01, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hs23_m : ∀ u ∈ s23, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu hmw => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw
    simp only [List.count_append] at this; omega
  rw [show leafSeq34TreeProg g y0 y1 y2 y3 view work folds =
      addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23 ++ addOopPad true s01 s23 xBuf ++
      ptriLeafFwd z0 xBuf prodAct leafHold ++ foldManyPad 66 g prodAct view car66 cin66 (folds.map (fun p => (p.1 + 1, p.2))) ++
      ptriLeafRev z0 xBuf prodAct leafHold ++ eraseOopPad true s01 s23 xBuf ++ eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01 from rfl]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hm_eq⟩ := run_append9
    (addOopPad true y0 y1 s01) (addOopPad true y2 y3 s23) (addOopPad true s01 s23 xBuf)
    (ptriLeafFwd z0 xBuf prodAct leafHold) (foldManyPad 66 g prodAct view car66 cin66 (folds.map (fun p => (p.1 + 1, p.2))))
    (ptriLeafRev z0 xBuf prodAct leafHold) (eraseOopPad true s01 s23 xBuf) (eraseOopPad true y2 y3 s23) (eraseOopPad true y0 y1 s01) mBits s
  rw [hm_eq]
  set s1 := run (addOopPad true y0 y1 s01) m1 s
  have h1c := addOopPad_correct true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2 s m1
    (fun u hu => hw0 u (hs01_m u (List.mem_of_mem_drop hu)))
  have hs1_eq0 : s1 = run (addOopPad true y0 y1 s01) [] s :=
    run_meas_zero_irrel _ s m1 [] (addOopPad_counts true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl)).2.1
  have hs01_hd : s01.headD 0 ∈ s01 := by cases h' : s01 with | nil => simp [h'] at hs01 | cons w ws => simp
  have hs01_val : regValue s01 s1.basis = regValue y0 s.basis + regValue y1 s.basis := by
    have hlt : regValue y0 s.basis + regValue y1 s.basis < 2 ^ 33 := by
      have a := h0 ▸ regValue_lt y0 s.basis; have b := h1 ▸ regValue_lt y1 s.basis; omega
    rw [h1c.2.2, hw0 _ (hs01_m _ hs01_hd), hs01]; simpa using Nat.mod_eq_of_lt hlt
  have hs1_y2 : regValue y2 s1.basis = regValue y2 s.basis := regValue_congr _ _ _ (fun u hu => h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
  have hs1_y3 : regValue y3 s1.basis = regValue y3 s.basis := regValue_congr _ _ _ (fun u hu => h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
  have hs1_s23 : ∀ u ∈ s23, s1.basis u = false := fun u hu => (h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hs23_m u hu))
  have hs1_x : ∀ u ∈ xBuf, s1.basis u = false := fun u hu => (h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hx_m u hu))
  have hs1_pa : ∀ u ∈ prodAct, s1.basis u = false := fun u hu => (h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hpa_m u hu))
  have hs1_ho : ∀ u ∈ leafHold, s1.basis u = false := fun u hu => (h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hho_m u hu))
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hsc_m u hu))
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1c.2.1 u (fun hm => hdisj_vw u hu (hs01_m u hm)))
  set s2 := run (addOopPad true y2 y3 s23) m2 s1
  have h2c := addOopPad_correct true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl) ho2.1 ho2.2.1 ho2.2.2.1 ho2.2.2.2 s1 m2
    (fun u hu => hs1_s23 u (List.mem_of_mem_drop hu))
  have hs2_eq0 : s2 = run (addOopPad true y2 y3 s23) [] s1 :=
    run_meas_zero_irrel _ s1 m2 [] (addOopPad_counts true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl)).2.1
  have hs23_hd : s23.headD 0 ∈ s23 := by cases h' : s23 with | nil => simp [h'] at hs23 | cons w ws => simp
  have hs23_val : regValue s23 s2.basis = regValue y2 s.basis + regValue y3 s.basis := by
    have hlt : regValue y2 s.basis + regValue y3 s.basis < 2 ^ 33 := by
      have a := h2 ▸ regValue_lt y2 s.basis; have b := h3 ▸ regValue_lt y3 s.basis; omega
    rw [h2c.2.2, hs1_y2, hs1_y3, hs1_s23 _ hs23_hd, hs23]; simpa using Nat.mod_eq_of_lt hlt
  have hs2_s01 : regValue s01 s2.basis = regValue s01 s1.basis := regValue_congr _ _ _ (fun u hu => h2c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
  have hs2_x : ∀ u ∈ xBuf, s2.basis u = false := fun u hu => (h2c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs1_x u hu)
  have hs2_pa : ∀ u ∈ prodAct, s2.basis u = false := fun u hu => (h2c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs1_pa u hu)
  have hs2_ho : ∀ u ∈ leafHold, s2.basis u = false := fun u hu => (h2c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs1_ho u hu)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs1_sc u hu)
  have hs2_v : regValue view s2.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h2c.2.1 u (fun hm => hdisj_vw u hu (hs23_m u hm)))).trans hs1_v
  set s3 := run (addOopPad true s01 s23 xBuf) m3 s2
  have h3c := addOopPad_correct true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl) ho3.1 ho3.2.1 ho3.2.2.1 ho3.2.2.2 s2 m3
    (fun u hu => hs2_x u (List.mem_of_mem_drop hu))
  have hs3_eq0 : s3 = run (addOopPad true s01 s23 xBuf) [] s2 :=
    run_meas_zero_irrel _ s2 m3 [] (addOopPad_counts true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl)).2.1
  have hx_hd : xBuf.headD 0 ∈ xBuf := by cases h' : xBuf with | nil => simp [h'] at hx | cons w ws => simp
  have hx_val : regValue xBuf s3.basis = regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis) := by
    have hlt : regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis) < 2 ^ 34 := by
      have a := h0 ▸ regValue_lt y0 s.basis; have b := h1 ▸ regValue_lt y1 s.basis
      have c := h2 ▸ regValue_lt y2 s.basis; have d := h3 ▸ regValue_lt y3 s.basis; omega
    rw [h3c.2.2, hs2_s01, hs01_val, hs23_val, hs2_x _ hx_hd, hx]; simpa using Nat.mod_eq_of_lt hlt
  have hs3_pa : ∀ u ∈ prodAct, s3.basis u = false := fun u hu => (h3c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs2_pa u hu)
  have hs3_ho : ∀ u ∈ leafHold, s3.basis u = false := fun u hu => (h3c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs2_ho u hu)
  have hs3_sc : ∀ u ∈ scratch, s3.basis u = false := fun u hu => (h3c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs2_sc u hu)
  have hs3_v : regValue view s3.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h3c.2.1 u (fun hm => hdisj_vw u hu (hx_m u hm)))).trans hs2_v
  set s4 := run (ptriLeafFwd z0 xBuf prodAct leafHold) m4 s3
  have h4c := ptriLeafFwd_correct z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s3 m4 (hs3_sc _ hz0_m) hs3_pa hs3_ho
  have hs4_eq0 : s4 = run (ptriLeafFwd z0 xBuf prodAct leafHold) [] s3 :=
    run_meas_zero_irrel _ s3 m4 [] (ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])).2
  have hs4_sc : ∀ u ∈ scratch, s4.basis u = false := fun u hu => (h4c.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs3_sc u hu)
  have hs4_v : regValue view s4.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h4c.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'
    · exact hdisj_vw u hu (hpa_m u h')
    · exact hdisj_vw u hu (hho_m u h')))).trans hs3_v
  have hpa_val : regValue prodAct s4.basis =
      (ptriVal 34 ((regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis) : Nat) : Int)).toNat / 2 := by
    have hlt' : regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis) < 2 ^ 34 := by
      have a := h0 ▸ regValue_lt y0 s.basis; have b := h1 ▸ regValue_lt y1 s.basis
      have c := h2 ▸ regValue_lt y2 s.basis; have d := h3 ▸ regValue_lt y3 s.basis; omega
    have hpb := ptri_bounds (m := 34) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hlt')
    have h2e := h4c.2.2; rw [hx, hx_val] at h2e
    have h2n : 2 * regValue prodAct s4.basis =
        (ptriVal 34 ((regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis) : Nat) : Int)).toNat := by
      have hcast : ((2 * regValue prodAct s4.basis : Nat) : Int) =
          ((ptriVal 34 ((regValue y0 s.basis + regValue y1 s.basis + (regValue y2 s.basis + regValue y3 s.basis) : Nat) : Int)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
      exact Int.ofNat.inj hcast
    omega
  set s5 := run (foldManyPad 66 g prodAct view car66 cin66 (folds.map (fun p => (p.1 + 1, p.2)))) m5 s4
  have h5c := foldManyPad_correct 66 g prodAct view car66 cin66 hpa hg hv (by simp [car66]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega) s4 m5
    (hs4_sc _ hcin66_m) (fun u hu => hs4_sc u (List.mem_of_mem_take hu)) (by rw [hs4_v]; exact hv_lt)
    (by rw [hpa_val, hs4_v]; exact hgood)
  set s6 := run (ptriLeafRev z0 xBuf prodAct leafHold) m6 s5
  have h6c := ptriLeafRev_roundtrip z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s3 s5 m6 hs3_pa hs3_ho (by
    rw [← hs4_eq0]; intro u hu; apply h5c.2.1; intro hmv
    simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | ((h' | h') | h')
    · exact hdisj_vw _ hmv (hsc_m _ hz0_m)
    · exact hdisj_vw _ hmv (hx_m _ h')
    · exact hdisj_vw _ hmv (hpa_m _ h')
    · exact hdisj_vw _ hmv (hho_m _ h'))
  have hs6_agree_a3 : ∀ u ∈ s01 ++ s23 ++ xBuf, s6.basis u = s3.basis u := fun u hu => by
    have h1' : u ∉ prodAct ++ leafHold := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this p1; omega)
    have h2' : u ∉ view := fun hm => by
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · exact hdisj_vw u hm (hs01_m _ h')
      · exact hdisj_vw u hm (hs23_m _ h')
      · exact hdisj_vw u hm (hx_m _ h')
    rw [h6c.2.2.2 u h1', h5c.2.1 u h2', h4c.2.1 u h1']
  set s7 := run (eraseOopPad true s01 s23 xBuf) m7 s6
  have h7c := eraseOopPad_roundtrip true s01 s23 xBuf (by omega) (by simp [hx, hs23]) (Or.inr rfl) ho3.1 ho3.2.1 ho3.2.2.1 ho3.2.2.2 s2 s6 m7
    (fun u hu => hs2_x u (List.mem_of_mem_drop hu)) (by rw [← hs3_eq0]; exact hs6_agree_a3)
  have hs7_agree_a2 : ∀ u ∈ y2 ++ y3 ++ s23, s7.basis u = s2.basis u := fun u hu => by
    have h0' : u ∉ xBuf := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    have h1' : u ∉ prodAct ++ leafHold := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this p1; omega)
    have h2' : u ∉ view := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    rw [h7c.2.2 u h0', h6c.2.2.2 u h1', h5c.2.1 u h2', h4c.2.1 u h1', h3c.2.1 u h0']
  set s8 := run (eraseOopPad true y2 y3 s23) m8 s7
  have h8c := eraseOopPad_roundtrip true y2 y3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl) ho2.1 ho2.2.1 ho2.2.2.1 ho2.2.2.2 s1 s7 m8
    (fun u hu => hs1_s23 u (List.mem_of_mem_drop hu)) (by rw [← hs2_eq0]; exact hs7_agree_a2)
  have hs8_agree_a1 : ∀ u ∈ y0 ++ y1 ++ s01, s8.basis u = s1.basis u := fun u hu => by
    have ha' : u ∉ s23 := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    have h0' : u ∉ xBuf := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    have h1' : u ∉ prodAct ++ leafHold := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this p1; omega)
    have h2' : u ∉ view := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hm; simp only [List.mem_append] at hu
      rcases hu with (h' | h') | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    rw [h8c.2.2 u ha', h7c.2.2 u h0', h6c.2.2.2 u h1', h5c.2.1 u h2', h4c.2.1 u h1', h3c.2.1 u h0', h2c.2.1 u ha']
  set s9 := run (eraseOopPad true y0 y1 s01) m9 s8
  have h9c := eraseOopPad_roundtrip true y0 y1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2 s s8 m9
    (fun u hu => hw0 u (hs01_m u (List.mem_of_mem_drop hu))) (by rw [← hs1_eq0]; exact hs8_agree_a1)
  have hs9_v : regValue view s9.basis = regValue view s5.basis := regValue_congr _ _ _ (fun u hu => by
    have hph : u ∉ prodAct ++ leafHold := fun hm => by
      rcases List.mem_append.mp hm with h' | h'
      · exact hdisj_vw u hu (hpa_m u h')
      · exact hdisj_vw u hu (hho_m u h')
    rw [h9c.2.2 u (fun hm => hdisj_vw u hu (hs01_m u hm)),
        h8c.2.2 u (fun hm => hdisj_vw u hu (hs23_m u hm)),
        h7c.2.2 u (fun hm => hdisj_vw u hu (hx_m u hm)),
        h6c.2.2.2 u hph])
  refine ⟨h9c.1.trans (h8c.1.trans (h7c.1.trans (h6c.1.trans (h5c.1.trans (h4c.1.trans (h3c.1.trans (h2c.1.trans h1c.1))))))), fun u hu => ?_, by rw [hs9_v]; exact h5c.2.2.1, ?_⟩
  · by_cases h_s01 : u ∈ s01
    · exact h9c.2.1 u h_s01
    · rw [h9c.2.2 u h_s01]
      by_cases h_s23 : u ∈ s23
      · rw [h8c.2.1 u h_s23, hs1_s23 u h_s23, hw0 u (hs23_m u h_s23)]
      · rw [h8c.2.2 u h_s23]
        by_cases h_x : u ∈ xBuf
        · rw [h7c.2.1 u h_x, hs2_x u h_x, hw0 u (hx_m u h_x)]
        · rw [h7c.2.2 u h_x]
          by_cases h_pa : u ∈ prodAct
          · rw [h6c.2.1 u h_pa, hw0 u (hpa_m u h_pa)]
          · by_cases h_ho : u ∈ leafHold
            · rw [h6c.2.2.1 u h_ho, hw0 u (hho_m u h_ho)]
            · have hnp : u ∉ prodAct ++ leafHold := by simp [h_pa, h_ho]
              rw [h6c.2.2.2 u hnp, h5c.2.1 u hu, h4c.2.1 u hnp, h3c.2.1 u h_x, h2c.2.1 u h_s23, h1c.2.1 u h_s01]
  · rw [hs9_v, h5c.2.2.2, hs4_v]
    have h2e := h4c.2.2; rw [hx, hx_val] at h2e
    rw [foldManyDelta_shift1 _ _ h2e]

attribute [local irreducible] leaf1WrapDProg leaf2DProg leafSeq34TreeProg

-- ============================================================================
-- SECTION 4B: INCREMENT 2.0 `leaf2WrapEProg` (≤786w), `yHalf1OptProg` (≤786w), `yHalf2LeafSeq35OptProg` (≤786w)
-- ============================================================================

/-- Upgraded `leaf2(some wrapPos)` using 31-bit partial copy `paCopy31 = prodAct.take 31` (`0` Tof!):
    splits `E = (~pa) + 2^64 * pa` at bit 95 into `lo95 = (~pa) ++ paCopy31` and `hi33 = pa / 2^31`.
    Fits in `744 ≤ 786` pool wires (`33 + 64 + 496 + 31 + 94 + 26 = 744` at `g = 26`).
    Costs `846 + 4 * g` Tof (`-25` Tof & `-1` guard per call vs `845 + 5 * g`), `badMult = 4`. -/
def leaf2WrapEProg (g : Nat) (ya yb view work : List Wire) (wrapPos : Bool) : Program :=
  let xBuf := work.take 33
  let prodAct := (work.drop 33).take 64
  let leafHold := (work.drop 97).take 496
  let paCopy31 := (work.drop 593).take 31
  let scratch := work.drop 624
  let z0 := scratch.getD 0 0
  let lo95 := prodAct ++ paCopy31
  let hi33 := prodAct.drop 31
  let mid32 := hi33.take 32
  let topW := prodAct.getD 63 0
  addOopPad true ya yb xBuf ++
  ptriLeafFwd z0 xBuf prodAct leafHold ++
  copyRegister none (prodAct.take 31) paCopy31 ++
  notRegister prodAct ++
  foldWindowedPad0 (!wrapPos) 1 95 g lo95 view (scratch.take (94 + g)) ++
  foldWindowedPad0 wrapPos 129 95 g lo95 view (scratch.take (94 + g)) ++
  notRegister hi33 ++
  foldWindowedPad0 (!wrapPos) 96 33 g hi33 view (scratch.take (32 + g)) ++
  foldWrapped32 wrapPos (.same topW) g mid32 view scratch ++
  notRegister (prodAct.take 31) ++
  copyRegister none (prodAct.take 31) paCopy31 ++
  ptriLeafRev z0 xBuf prodAct leafHold ++
  eraseOopPad true ya yb xBuf

def GoodLeaf2WrapE (wrapPos : Bool) (g eVal : Nat) (v : ECDSAAdd.Fp) : Prop :=
  let lo95 : Nat := eVal % 2 ^ 95
  let hi33 : Nat := eVal / 2 ^ 95
  let mid32 : Nat := hi33 % 2 ^ 32
  let top1 : Nat := hi33 / 2 ^ 32
  let v1 := v + (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * (lo95 : ECDSAAdd.Fp)
  let v2 := v1 + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (lo95 : ECDSAAdd.Fp)
  let v3 := v2 + (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 96 : Nat) : ECDSAAdd.Fp) * (hi33 : ECDSAAdd.Fp)
  GoodFold (!wrapPos) 1 95 g lo95 v.val ∧
  GoodFold wrapPos 129 95 g lo95 v1.val ∧
  GoodFold (!wrapPos) 96 33 g hi33 v2.val ∧
  GoodFoldWrapped32 wrapPos 34 g mid32 (top1 : Int) v3.val

theorem goodLeaf2WrapE_bad_card (wrapPos : Bool) (g eVal : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (he : eVal < 2 ^ 128) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2WrapE wrapPos g eVal v)).card ≤
      4 * 2 ^ (256 - g) + (if wrapPos then 8 else 2) * 2 ^ 221 := by
  set lo95 := eVal % 2 ^ 95
  set hi33 := eVal / 2 ^ 95
  set mid32 := hi33 % 2 ^ 32
  set top1 := hi33 / 2 ^ 32
  have hlo : lo95 < 2 ^ 95 := Nat.mod_lt _ (Nat.two_pow_pos 95)
  have hhi : hi33 < 2 ^ 33 := Nat.div_lt_of_lt_mul (by rw [show 2 ^ 95 * 2 ^ 33 = 2 ^ 128 by rw [← pow_add]]; exact he)
  have hmid : mid32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  have htop : top1 ≤ 1 := by
    have : top1 < 2 := Nat.div_lt_of_lt_mul (by rw [show 2 ^ 32 * 2 = 2 ^ 33 by omega]; exact hhi)
    omega
  set d1 : ECDSAAdd.Fp := (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * (lo95 : ECDSAAdd.Fp)
  set d2 : ECDSAAdd.Fp := (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (lo95 : ECDSAAdd.Fp)
  set d3 : ECDSAAdd.Fp := (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 96 : Nat) : ECDSAAdd.Fp) * (hi33 : ECDSAAdd.Fp)
  let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold (!wrapPos) 1 95 g lo95 v.val)
  let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold wrapPos 129 95 g lo95 (v + d1).val)
  let B3 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold (!wrapPos) 96 33 g hi33 (v + d1 + d2).val)
  let B4 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapPos 34 g mid32 (top1 : Int) (v + d1 + d2 + d3).val)
  have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2WrapE wrapPos g eVal v) ⊆ ((B1 ∪ B2) ∪ B3) ∪ B4 := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3, B4, GoodLeaf2WrapE] at hv ⊢
    by_contra hnot; push_neg at hnot; exact hv ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
  have h1 : B1.card ≤ 2 ^ (256 - g) + (if !wrapPos then 2 ^ (1 + 95) else 0) :=
    goodFold_bad_card (!wrapPos) 1 95 g lo95 hlo (by omega)
  have h2 : B2.card ≤ 2 ^ (256 - g) + (if wrapPos then 2 ^ (129 + 95) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ h => add_right_cancel h
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold wrapPos 129 95 g lo95 x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card wrapPos 129 95 g lo95 hlo (by omega))
  have h3 : B3.card ≤ 2 ^ (256 - g) + (if !wrapPos then 2 ^ (96 + 33) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp) := fun a _ b _ h => add_right_cancel (add_right_cancel h)
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold (!wrapPos) 96 33 g hi33 x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B3] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card (!wrapPos) 96 33 g hi33 hhi (by omega))
  have h4 : B4.card ≤ 2 ^ (256 - g) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2 + d3) (B4 : Set ECDSAAdd.Fp) := fun a _ b _ h => add_right_cancel (add_right_cancel (add_right_cancel h))
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2 + d3) (B4 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapPos 34 g mid32 (top1 : Int) x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B4] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFoldWrapped32_bad_card wrapPos 34 g mid32 (top1 : Int) hg (by omega) hmid (Or.inr ⟨rfl, by omega, by omega⟩))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
  have hp96 : 2 ^ (1 + 95) ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by decide)
  have hp129 : 2 ^ (96 + 33) ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by decide)
  have hp224 : 2 ^ (129 + 95) = 8 * 2 ^ 221 := by rw [show 129 + 95 = 3 + 221 by decide, pow_add]; norm_num
  cases wrapPos <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at h1 h2 h3 ⊢ <;> omega

theorem leaf2WrapEProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (ya yb view work : List Wire) (wrapPos : Bool)
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length) :
    toffoliCount (leaf2WrapEProg g ya yb view work wrapPos) = 846 + 4 * g ∧
    measurementCount (leaf2WrapEProg g ya yb view work wrapPos) = 846 + 4 * g := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set paCopy31 := (work.drop 593).take 31
  set scratch := work.drop 624
  set z0 := scratch.getD 0 0
  set lo95 := prodAct ++ paCopy31
  set hi33 := prodAct.drop 31
  set mid32 := hi33.take 32
  set topW := prodAct.getD 63 0
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hpc : paCopy31.length = 31 := by simp [paCopy31]; omega
  have hsc : 162 ≤ scratch.length := by simp [scratch]; omega
  have hlo : lo95.length = 95 := by simp [lo95, hpa, hpc]
  have hhi : hi33.length = 33 := by simp [hi33, hpa]
  have hmid : mid32.length = 32 := by simp [mid32, hhi]
  have hs1 := addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hs2 := eraseOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hp1 := ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hp2 := ptriLeafRev_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hcp := copyRegister_counts none (prodAct.take 31) paCopy31 (by simp [hpa, hpc])
  have hn1 := notRegister_counts prodAct
  have hn2 := notRegister_counts hi33
  have hn3 := notRegister_counts (prodAct.take 31)
  have hf1 := foldWindowedPad0_counts (!wrapPos) 1 95 g lo95 view (scratch.take (94 + g)) (by decide) hlo (by omega) hv (by omega) (by simp; omega)
  have hf2 := foldWindowedPad0_counts wrapPos 129 95 g lo95 view (scratch.take (94 + g)) (by decide) hlo (by omega) hv (by omega) (by simp; omega)
  have hf3 := foldWindowedPad0_counts (!wrapPos) 96 33 g hi33 view (scratch.take (32 + g)) (by decide) hhi (by omega) hv (by omega) (by simp; omega)
  have hf4 := foldWrapped32_counts wrapPos (.same topW) g hg (by omega) mid32 view scratch hmid hv (by omega)
  dsimp only [xBuf, prodAct, leafHold, paCopy31, scratch, z0, lo95, hi33, mid32, topW] at hs1 hs2 hp1 hp2 hcp hn1 hn2 hn3 hf1 hf2 hf3 hf4 hx hpa hho hpc hlo hhi hmid
  unfold leaf2WrapEProg; dsimp only
  simp only [toffoliCount_append, measurementCount_append, hs1.1, hs1.2.1, hs2.1, hs2.2.1,
    hp1.1, hp1.2, hp2.1, hp2.2, hcp.1, hcp.2, hn1.1, hn1.2, hn2.1, hn2.2, hn3.1, hn3.2,
    hf1.1, hf1.2.1, hf2.1, hf2.2.1, hf3.1, hf3.2.1, hf4.1, hf4.2,
    hx, hb, hlo, hhi, hmid, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, WrapExtra.andTof, WrapExtra.wc]
  exact ⟨by omega, by omega⟩

theorem leaf2WrapEProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (ya yb view work : List Wire) (wrapPos : Bool)
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (ya ++ yb ++ view ++ work).Nodup) :
    ECDSAAdd.wires (leaf2WrapEProg g ya yb view work wrapPos) ⊆ (ya ++ yb ++ view ++ work).toFinset ∧
    GatePhysical (leaf2WrapEProg g ya yb view work wrapPos) ∧
    gateSlots (leaf2WrapEProg g ya yb view work wrapPos) ≤ 43000 + 100 * g := by
  have hyabv_nd := nodup_of_append_left hnd
  have hw_nd := nodup_of_append_right hnd
  have hdisj_yabv_w := disj_of_append hnd
  have hyab_nd := nodup_of_append_left hyabv_nd
  have hv_nd := nodup_of_append_right hyabv_nd
  have hdisj_yab_v := disj_of_append hyabv_nd
  have hdisj_ya_w : ∀ u ∈ ya, u ∉ work := fun u hu => hdisj_yabv_w u (List.mem_append_left _ (List.mem_append_left _ hu))
  have hdisj_yb_w : ∀ u ∈ yb, u ∉ work := fun u hu => hdisj_yabv_w u (List.mem_append_left _ (List.mem_append_right _ hu))
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu => hdisj_yabv_w u (List.mem_append_right _ hu)
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set paCopy31 := (work.drop 593).take 31
  set scratch := work.drop 624
  set z0 := scratch.getD 0 0
  set lo95 := prodAct ++ paCopy31
  set hi33 := prodAct.drop 31
  set mid32 := hi33.take 32
  set topW := prodAct.getD 63 0
  set car95 := scratch.take (94 + g)
  set car33 := scratch.take (32 + g)
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hpc : paCopy31.length = 31 := by simp [paCopy31]; omega
  have hsc : 162 ≤ scratch.length := by simp [scratch]; omega
  have hlo : lo95.length = 95 := by simp [lo95, hpa, hpc]
  have hhi : hi33.length = 33 := by simp [hi33, hpa]
  have hmid : mid32.length = 32 := by simp [mid32, hhi]
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun _ hu => List.mem_of_mem_take hu
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := slice_sub 33 64
  have hho_m : ∀ u ∈ leafHold, u ∈ work := slice_sub 97 496
  have hpc_m : ∀ u ∈ paCopy31, u ∈ work := slice_sub 593 31
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun _ hu => List.mem_of_mem_drop hu
  have hlo_m : ∀ u ∈ lo95, u ∈ work := fun u hu => by rcases List.mem_append.mp hu with h | h; exact hpa_m _ h; exact hpc_m _ h
  have hhi_m : ∀ u ∈ hi33, u ∈ work := fun u hu => hpa_m u (List.mem_of_mem_drop hu)
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have htop_eq : topW = prodAct[63]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have htop_m : topW ∈ prodAct := htop_eq ▸ List.getElem_mem _
  have hpa_nd : prodAct.Nodup := slice_nodup hw_nd 33 64
  have hsc_nd : scratch.Nodup := hw_nd.sublist (List.drop_sublist 624 _)
  have hnd_add : (ya ++ yb ++ xBuf).Nodup :=
    nodup_append2 hyab_nd (hw_nd.sublist (List.take_sublist 33 _)) (fun u hu hm => by
      rcases List.mem_append.mp hu with h | h; exact hdisj_ya_w u h (hx_m u hm); exact hdisj_yb_w u h (hx_m u hm))
  have hcond_add := oop_conds_of_nodup (by omega : ya.length ≤ yb.length) hnd_add
  have hnd_xph : (xBuf ++ prodAct ++ leafHold).Nodup :=
    nodup_append3 (hw_nd.sublist (List.take_sublist 33 _)) hpa_nd (slice_nodup hw_nd 97 496)
      (work_take_disj hw_nd (by decide)) (work_take_disj hw_nd (by decide)) (work_slice_disj hw_nd (Or.inl (by decide)))
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := List.nodup_cons.mpr ⟨fun hm => by
    simp only [List.mem_append] at hm; rcases hm with (h | h) | h
    · exact slice_disj_drop hw_nd (a1 := 0) (n1 := 33) (a2 := 624) (by decide) z0 (by simpa using h) hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m, hnd_xph⟩
  have hnd_cp : (prodAct.take 31 ++ paCopy31).Nodup :=
    nodup_append2 (hpa_nd.sublist (List.take_sublist 31 _)) (slice_nodup hw_nd 593 31)
      (fun u hu hm => work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take hu) hm)
  have hnd_lo : lo95.Nodup := nodup_append2 hpa_nd (slice_nodup hw_nd 593 31) (work_slice_disj hw_nd (Or.inl (by decide)))
  have hnd_f1 : (lo95 ++ view ++ car95).Nodup :=
    nodup_append3 hnd_lo hv_nd (hsc_nd.sublist (List.take_sublist _ _))
      (fun u hu hm => hdisj_vw u hm (hlo_m u hu))
      (fun u hu hm => by
        rcases List.mem_append.mp hu with h | h
        · exact slice_disj_drop hw_nd (by decide) u h (List.mem_of_mem_take hm)
        · exact slice_disj_drop hw_nd (by decide) u h (List.mem_of_mem_take hm))
      (fun u hu hm => hdisj_vw u hu (hsc_m u (List.mem_of_mem_take hm)))
  have hnd_f3 : (hi33 ++ view ++ car33).Nodup :=
    nodup_append3 (hpa_nd.sublist (List.drop_sublist 31 _)) hv_nd (hsc_nd.sublist (List.take_sublist _ _))
      (fun u hu hm => hdisj_vw u hm (hhi_m u hu))
      (fun u hu hm => slice_disj_drop hw_nd (by decide) u (List.mem_of_mem_drop hu) (List.mem_of_mem_take hm))
      (fun u hu hm => hdisj_vw u hu (hsc_m u (List.mem_of_mem_take hm)))
  have htop_nmid : topW ∉ mid32 := fun hm => by
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
    simp only [mid32, hi33, List.length_take, List.length_drop, hpa] at hj
    simp only [mid32, hi33, List.getElem_take, List.getElem_drop] at he
    rw [htop_eq] at he
    have heq : 31 + j = 63 := (List.Nodup.getElem_inj_iff hpa_nd).mp he
    omega
  have hnd_f4 : ((WrapExtra.same topW).toList ++ mid32 ++ view ++ scratch).Nodup := by
    simp only [WrapExtra.toList]
    have h1 : ([topW] ++ mid32).Nodup := by simpa using List.nodup_cons.mpr ⟨htop_nmid, slice_nodup hpa_nd 31 32⟩
    refine nodup_append3 h1 hv_nd hsc_nd ?_ ?_ (fun u hu hm => hdisj_vw u hu (hsc_m u hm))
    · intro u hu hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | h'; exact hdisj_vw _ hm (hpa_m _ htop_m); exact hdisj_vw u hm (hhi_m u (List.mem_of_mem_take h'))
    · intro u hu hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | h'; exact slice_disj_drop hw_nd (by decide) _ htop_m hm
      exact slice_disj_drop hw_nd (by decide) u (List.mem_of_mem_drop (List.mem_of_mem_take h')) hm
  have hs1 := addOopPad_props true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) hcond_add.1 hcond_add.2.1 hcond_add.2.2.1 hcond_add.2.2.2
  have hs1c := addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hs2 := eraseOopPad_props true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) hcond_add.1 hcond_add.2.1 hcond_add.2.2.1 hcond_add.2.2.2
  have hs2c := eraseOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hp1 := ptriLeafFwd_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hp2 := ptriLeafRev_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have hcp_w := copyRegister_wires_subset none (prodAct.take 31) paCopy31
  have hcp_p := copyRegister_physical none (prodAct.take 31) paCopy31 hnd_cp (by simp)
  have hcp_s : gateSlots (copyRegister none (prodAct.take 31) paCopy31) = 31 := by rw [copyRegister_gateSlots]; simp [hpa, hpc]
  have hnw1 := notRegister_wires_sub prodAct; have hnp1 := notRegister_phys prodAct; have hns1 : gateSlots (notRegister prodAct) = 64 := by rw [notRegister_gateSlots, hpa]
  have hnw2 := notRegister_wires_sub hi33; have hnp2 := notRegister_phys hi33; have hns2 : gateSlots (notRegister hi33) = 33 := by rw [notRegister_gateSlots, hhi]
  have hnw3 := notRegister_wires_sub (prodAct.take 31); have hnp3 := notRegister_phys (prodAct.take 31); have hns3 : gateSlots (notRegister (prodAct.take 31)) = 31 := by rw [notRegister_gateSlots]; simp [hpa]
  have hf1 := foldWindowedPad0_props (!wrapPos) 1 95 g lo95 view car95 (by decide) hlo (by omega) hv (by omega) (by simp [car95]; omega) hnd_f1
  have hf1c := foldWindowedPad0_counts (!wrapPos) 1 95 g lo95 view car95 (by decide) hlo (by omega) hv (by omega) (by simp [car95]; omega)
  have hf2 := foldWindowedPad0_props wrapPos 129 95 g lo95 view car95 (by decide) hlo (by omega) hv (by omega) (by simp [car95]; omega) hnd_f1
  have hf2c := foldWindowedPad0_counts wrapPos 129 95 g lo95 view car95 (by decide) hlo (by omega) hv (by omega) (by simp [car95]; omega)
  have hf3 := foldWindowedPad0_props (!wrapPos) 96 33 g hi33 view car33 (by decide) hhi (by omega) hv (by omega) (by simp [car33]; omega) hnd_f3
  have hf3c := foldWindowedPad0_counts (!wrapPos) 96 33 g hi33 view car33 (by decide) hhi (by omega) hv (by omega) (by simp [car33]; omega)
  have hf4 := foldWrapped32_props wrapPos (.same topW) g hg (by omega) mid32 view scratch hmid hv (by omega) hnd_f4
  unfold leaf2WrapEProg; dsimp only
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1.2, hp1.2.1⟩, hcp_p⟩, hnp1⟩, hf1.2⟩, hf2.2⟩, hnp2⟩, hf3.2⟩, hf4.2.1⟩, hnp3⟩, hcp_p⟩, hp2.2.1⟩, hs2.2⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · have hm := List.mem_toFinset.mp (hs1.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'; exact Or.inl (Or.inl (Or.inl h')); exact Or.inl (Or.inl (Or.inr h')); exact Or.inr (hx_m _ h')
    · have hm := List.mem_toFinset.mp (hp1.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h'); exact Or.inr (hsc_m _ hz0_m); exact Or.inr (hx_m _ h'); exact Or.inr (hpa_m _ h'); exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (hcp_w h); simp only [Option.toList, List.nil_append, List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'; exact Or.inr (hpa_m _ (List.mem_of_mem_take h')); exact Or.inr (hpc_m _ h')
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (hpa_m _ (List.mem_toFinset.mp (hnw1 h))))
    · have hm := List.mem_toFinset.mp (hf1.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'; exact Or.inr (hlo_m _ h'); exact Or.inl (Or.inr h'); exact Or.inr (hsc_m _ (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hf2.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'; exact Or.inr (hlo_m _ h'); exact Or.inl (Or.inr h'); exact Or.inr (hsc_m _ (List.mem_of_mem_take h'))
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (hhi_m _ (List.mem_toFinset.mp (hnw2 h))))
    · have hm := List.mem_toFinset.mp (hf3.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'; exact Or.inr (hhi_m _ h'); exact Or.inl (Or.inr h'); exact Or.inr (hsc_m _ (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hf4.1 h); simp only [WrapExtra.toList, List.mem_toFinset, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with ((rfl | h') | h') | h'; exact Or.inr (hpa_m _ htop_m); exact Or.inr (hhi_m _ (List.mem_of_mem_take h')); exact Or.inl (Or.inr h'); exact Or.inr (hsc_m _ h')
    · exact List.mem_toFinset.mpr (List.mem_append_right _ (hpa_m _ (List.mem_of_mem_take (List.mem_toFinset.mp (hnw3 h)))))
    · have hm := List.mem_toFinset.mp (hcp_w h); simp only [Option.toList, List.nil_append, List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with h' | h'; exact Or.inr (hpa_m _ (List.mem_of_mem_take h')); exact Or.inr (hpc_m _ h')
    · have hm := List.mem_toFinset.mp (hp2.1 h); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h'); exact Or.inr (hsc_m _ hz0_m); exact Or.inr (hx_m _ h'); exact Or.inr (hpa_m _ h'); exact Or.inr (hho_m _ h')
    · have hm := List.mem_toFinset.mp (hs2.1 h); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'; exact Or.inl (Or.inl (Or.inl h')); exact Or.inl (Or.inl (Or.inr h')); exact Or.inr (hx_m _ h')
  · have h1s := hs1c.2.2; have h2s := hs2c.2.2; have hp1s := hp1.2.2; have hp2s := hp2.2.2
    have hf1s := hf1c.2.2; have hf2s := hf2c.2.2; have hf3s := hf3c.2.2; have hf4s := hf4.2.2
    rw [hb] at h1s h2s; rw [hx] at hp1s hp2s
    dsimp only [xBuf, prodAct, leafHold, paCopy31, scratch, z0, lo95, hi33, mid32, topW, car95, car33] at h1s h2s hp1s hp2s hf1s hf2s hf3s hf4s hcp_s hns1 hns2 hns3
    omega

theorem leaf2WrapEProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (ya yb view work : List Wire) (wrapPos : Bool)
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (ya ++ yb ++ view ++ work).Nodup)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let pv := ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)
      let eVal := (2 ^ 64 - 1) + (2 ^ 64 - 1) * (pv.toNat / 2)
      GoodLeaf2WrapE wrapPos g eVal ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (leaf2WrapEProg g ya yb view work wrapPos) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    let pv := ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * (pv : ECDSAAdd.Fp) +
        (if wrapPos then (-1 : ECDSAAdd.Fp) else 1) * (1 - B ^ 4) * ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp) := by
  have hyabv_nd := nodup_of_append_left hnd
  have hw_nd := nodup_of_append_right hnd
  have hdisj_yabv_w := disj_of_append hnd
  have hyab_nd := nodup_of_append_left hyabv_nd
  have hv_nd := nodup_of_append_right hyabv_nd
  have hdisj_yab_v := disj_of_append hyabv_nd
  have hdisj_ya_w : ∀ u ∈ ya, u ∉ work := fun u hu => hdisj_yabv_w u (List.mem_append_left _ (List.mem_append_left _ hu))
  have hdisj_yb_w : ∀ u ∈ yb, u ∉ work := fun u hu => hdisj_yabv_w u (List.mem_append_left _ (List.mem_append_right _ hu))
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu => hdisj_yabv_w u (List.mem_append_right _ hu)
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set paCopy31 := (work.drop 593).take 31
  set scratch := work.drop 624
  set z0 := scratch.getD 0 0
  set lo95 := prodAct ++ paCopy31
  set hi33 := prodAct.drop 31
  set mid32 := hi33.take 32
  set topW := prodAct.getD 63 0
  set car95 := scratch.take (94 + g)
  set car33 := scratch.take (32 + g)
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hpc : paCopy31.length = 31 := by simp [paCopy31]; omega
  have hsc : 162 ≤ scratch.length := by simp [scratch]; omega
  have hlo : lo95.length = 95 := by simp [lo95, hpa, hpc]
  have hhi : hi33.length = 33 := by simp [hi33, hpa]
  have hmid : mid32.length = 32 := by simp [mid32, hhi]
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun _ hu => List.mem_of_mem_take hu
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := slice_sub 33 64
  have hho_m : ∀ u ∈ leafHold, u ∈ work := slice_sub 97 496
  have hpc_m : ∀ u ∈ paCopy31, u ∈ work := slice_sub 593 31
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun _ hu => List.mem_of_mem_drop hu
  have hlo_m : ∀ u ∈ lo95, u ∈ work := fun u hu => by rcases List.mem_append.mp hu with h | h; exact hpa_m _ h; exact hpc_m _ h
  have hhi_m : ∀ u ∈ hi33, u ∈ work := fun u hu => hpa_m u (List.mem_of_mem_drop hu)
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have htop_eq : topW = prodAct[63]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have htop_m : topW ∈ prodAct := htop_eq ▸ List.getElem_mem _
  have hpa_nd : prodAct.Nodup := slice_nodup hw_nd 33 64
  have hhi_nd : hi33.Nodup := hpa_nd.sublist (List.drop_sublist 31 _)
  have hpa31_nd : (prodAct.take 31).Nodup := hpa_nd.sublist (List.take_sublist 31 _)
  have hsc_nd : scratch.Nodup := hw_nd.sublist (List.drop_sublist 624 _)
  have hdisj_pa_pc : ∀ u ∈ prodAct, u ∉ paCopy31 := work_slice_disj hw_nd (Or.inl (by decide))
  have hdisj_pa31_hi : ∀ u ∈ prodAct.take 31, u ∉ hi33 := fun u h1 h2 =>
    slice_disj_drop hpa_nd (a1 := 0) (n1 := 31) (a2 := 31) (by decide) u (by simpa using h1) h2
  have hnd_add : (ya ++ yb ++ xBuf).Nodup :=
    nodup_append2 hyab_nd (hw_nd.sublist (List.take_sublist 33 _)) (fun u hu hm => by
      rcases List.mem_append.mp hu with h | h; exact hdisj_ya_w u h (hx_m u hm); exact hdisj_yb_w u h (hx_m u hm))
  have hcond_add := oop_conds_of_nodup (by omega : ya.length ≤ yb.length) hnd_add
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := List.nodup_cons.mpr ⟨fun hm => by
    simp only [List.mem_append] at hm; rcases hm with (h | h) | h
    · exact slice_disj_drop hw_nd (a1 := 0) (n1 := 33) (a2 := 624) (by decide) z0 (by simpa using h) hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m,
    nodup_append3 (hw_nd.sublist (List.take_sublist 33 _)) hpa_nd (slice_nodup hw_nd 97 496)
      (work_take_disj hw_nd (by decide)) (work_take_disj hw_nd (by decide)) (work_slice_disj hw_nd (Or.inl (by decide)))⟩
  have hnd_cp : (prodAct.take 31 ++ paCopy31).Nodup :=
    nodup_append2 hpa31_nd (slice_nodup hw_nd 593 31) (fun u hu => hdisj_pa_pc u (List.mem_of_mem_take hu))
  have hnd_lo : lo95.Nodup := nodup_append2 hpa_nd (slice_nodup hw_nd 593 31) hdisj_pa_pc
  have hnd_f1 : (lo95 ++ view ++ car95).Nodup :=
    nodup_append3 hnd_lo hv_nd (hsc_nd.sublist (List.take_sublist _ _))
      (fun u hu hm => hdisj_vw u hm (hlo_m u hu))
      (fun u hu hm => by
        rcases List.mem_append.mp hu with h | h
        · exact slice_disj_drop hw_nd (by decide) u h (List.mem_of_mem_take hm)
        · exact slice_disj_drop hw_nd (by decide) u h (List.mem_of_mem_take hm))
      (fun u hu hm => hdisj_vw u hu (hsc_m u (List.mem_of_mem_take hm)))
  have hnd_f3 : (hi33 ++ view ++ car33).Nodup :=
    nodup_append3 hhi_nd hv_nd (hsc_nd.sublist (List.take_sublist _ _))
      (fun u hu hm => hdisj_vw u hm (hhi_m u hu))
      (fun u hu hm => slice_disj_drop hw_nd (by decide) u (List.mem_of_mem_drop hu) (List.mem_of_mem_take hm))
      (fun u hu hm => hdisj_vw u hu (hsc_m u (List.mem_of_mem_take hm)))
  have htop_nmid : topW ∉ mid32 := fun hm => by
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
    simp only [mid32, hi33, List.length_take, List.length_drop, hpa] at hj
    simp only [mid32, hi33, List.getElem_take, List.getElem_drop] at he
    rw [htop_eq] at he; have heq : 31 + j = 63 := (List.Nodup.getElem_inj_iff hpa_nd).mp he; omega
  have hnd_f4 : ((WrapExtra.same topW).toList ++ mid32 ++ view ++ scratch).Nodup := by
    simp only [WrapExtra.toList]
    have h1 : ([topW] ++ mid32).Nodup := by simpa using List.nodup_cons.mpr ⟨htop_nmid, slice_nodup hpa_nd 31 32⟩
    refine nodup_append3 h1 hv_nd hsc_nd ?_ ?_ (fun u hu hm => hdisj_vw u hu (hsc_m u hm))
    · intro u hu hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | h'; exact hdisj_vw _ hm (hpa_m _ htop_m); exact hdisj_vw u hm (hhi_m u (List.mem_of_mem_take h'))
    · intro u hu hm; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | h'; exact slice_disj_drop hw_nd (by decide) _ htop_m hm
      exact slice_disj_drop hw_nd (by decide) u (List.mem_of_mem_drop (List.mem_of_mem_take h')) hm
  dsimp only [leaf2WrapEProg]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, hm_eq⟩ := run_append13
    (addOopPad true ya yb xBuf) (ptriLeafFwd z0 xBuf prodAct leafHold) (copyRegister none (prodAct.take 31) paCopy31)
    (notRegister prodAct) (foldWindowedPad0 (!wrapPos) 1 95 g lo95 view car95)
    (foldWindowedPad0 wrapPos 129 95 g lo95 view car95) (notRegister hi33)
    (foldWindowedPad0 (!wrapPos) 96 33 g hi33 view car33) (foldWrapped32 wrapPos (.same topW) g mid32 view scratch)
    (notRegister (prodAct.take 31)) (copyRegister none (prodAct.take 31) paCopy31)
    (ptriLeafRev z0 xBuf prodAct leafHold) (eraseOopPad true ya yb xBuf) mBits s
  rw [hm_eq]
  set s1 := run (addOopPad true ya yb xBuf) m1 s
  have h1 := addOopPad_correct true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) hcond_add.1 hcond_add.2.1 hcond_add.2.2.1 hcond_add.2.2.2 s m1
    (fun u hu => hw0 u (hx_m u (List.mem_of_mem_drop hu)))
  have hs1_eq0 : s1 = run (addOopPad true ya yb xBuf) [] s := run_meas_zero_irrel _ s m1 [] (addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)).2.1
  have hhd_x : s.basis (xBuf.headD 0) = false := hw0 _ (hx_m _ (by cases h : xBuf with | nil => simp [h] at hx | cons w ws => simp))
  have hs1_x : regValue xBuf s1.basis = regValue ya s.basis + regValue yb s.basis := by
    rw [h1.2.2, hhd_x, Bool.toNat_false, Nat.add_zero, hx]
    exact Nat.mod_eq_of_lt (by have := ha ▸ regValue_lt ya s.basis; have := hb ▸ regValue_lt yb s.basis; omega)
  have hs1_d33 : ∀ u ∈ work.drop 33, s1.basis u = false := fun u hu =>
    (h1.2.1 u (fun hm => slice_disj_drop hw_nd (a1 := 0) (n1 := 33) (a2 := 33) (by decide) u (by simpa using hm) hu)).trans (hw0 u (List.mem_of_mem_drop hu))
  have hs1_pa : ∀ u ∈ prodAct, s1.basis u = false := fun u hu => hs1_d33 u (List.mem_of_mem_take hu)
  have hs1_ho : ∀ u ∈ leafHold, s1.basis u = false := fun u hu => hs1_d33 u (by have h' := List.mem_of_mem_take hu; rw [show (97 : Nat) = 33 + 64 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h')
  have hs1_pc : ∀ u ∈ paCopy31, s1.basis u = false := fun u hu => hs1_d33 u (by have h' := List.mem_of_mem_take hu; rw [show (593 : Nat) = 33 + 560 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h')
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => hs1_d33 u (by dsimp only [scratch] at hu; rw [show (624 : Nat) = 33 + 591 from rfl, ← List.drop_drop] at hu; exact List.mem_of_mem_drop hu)
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => hdisj_vw u hu (hx_m u hm)))
  set s2 := run (ptriLeafFwd z0 xBuf prodAct leafHold) m2 s1
  have h2 := ptriLeafFwd_correct z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s1 m2 (hs1_sc _ hz0_m) hs1_pa hs1_ho
  have hs2_eq0 : s2 = run (ptriLeafFwd z0 xBuf prodAct leafHold) [] s1 := run_meas_zero_irrel _ s1 m2 [] (ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])).2
  have hs2_pc : ∀ u ∈ paCopy31, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'; exact hdisj_pa_pc u h' hu; exact work_slice_disj hw_nd (Or.inl (by decide)) u h' hu)).trans (hs1_pc u hu)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'; exact slice_disj_drop hw_nd (by decide) u h' hu; exact slice_disj_drop hw_nd (by decide) u h' hu)).trans (hs1_sc u hu)
  have hs2_v : regValue view s2.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'; exact hdisj_vw u hu (hpa_m u h'); exact hdisj_vw u hu (hho_m u h')))).trans hs1_v
  set paVal := (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat / 2
  have hpa_val : regValue prodAct s2.basis = paVal := by
    have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (show regValue ya s.basis + regValue yb s.basis < 2 ^ 33 by have := ha ▸ regValue_lt ya s.basis; have := hb ▸ regValue_lt yb s.basis; omega))
    have h2e := h2.2.2; rw [hx, hs1_x] at h2e
    have h2n : 2 * regValue prodAct s2.basis = (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat := by
      have hcast : ((2 * regValue prodAct s2.basis : Nat) : Int) = ((ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
      exact Int.ofNat.inj hcast
    omega
  have hpa_lt : paVal < 2 ^ 64 := by rw [← hpa_val]; exact hpa ▸ regValue_lt prodAct s2.basis
  set eVal := (2 ^ 64 - 1) + (2 ^ 64 - 1) * paVal
  have he_decomp : eVal = ((2 ^ 64 - 1 - paVal) + 2 ^ 64 * (paVal % 2 ^ 31)) + 2 ^ 95 * (paVal / 2 ^ 31) := by
    have hd := Nat.div_add_mod paVal (2 ^ 31)
    have h95 : 2 ^ 64 * 2 ^ 31 = 2 ^ 95 := by rw [← pow_add]
    dsimp only [eVal]; omega
  have hlo95_lt : (2 ^ 64 - 1 - paVal) + 2 ^ 64 * (paVal % 2 ^ 31) < 2 ^ 95 := by
    have hm := Nat.mod_lt paVal (Nat.two_pow_pos 31); omega
  have he_mod95 : eVal % 2 ^ 95 = (2 ^ 64 - 1 - paVal) + 2 ^ 64 * (paVal % 2 ^ 31) := by
    conv_lhs => rw [he_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo95_lt]
  have he_div95 : eVal / 2 ^ 95 = paVal / 2 ^ 31 := by
    conv_lhs => rw [he_decomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 95), Nat.div_eq_of_lt hlo95_lt, Nat.zero_add]
  set s3 := run (copyRegister none (prodAct.take 31) paCopy31) m3 s2
  have h3 := copyRegister_none_zero (prodAct.take 31) paCopy31 (by simp [hpa, hpc]) hnd_cp s2 m3 hs2_pc
  have hs3_pa : regValue prodAct s3.basis = paVal := (regValue_congr _ _ _ (fun u hu => h3.2.1 u (hdisj_pa_pc u hu))).trans hpa_val
  have hs3_pc : regValue paCopy31 s3.basis = paVal % 2 ^ 31 := by rw [h3.2.2, regValue_take_eq prodAct 31 (by omega), hpa_val]
  have hs3_sc : ∀ u ∈ scratch, s3.basis u = false := fun u hu => (h3.2.1 u (fun hm => slice_disj_drop hw_nd (by decide) u hm hu)).trans (hs2_sc u hu)
  have hs3_v : regValue view s3.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun hm => hdisj_vw u hu (hpc_m u hm)))).trans hs2_v
  set s4 := run (notRegister prodAct) m4 s3
  have h4 := notRegister_val prodAct hpa_nd s3 m4
  have hs4_sc : ∀ u ∈ scratch, s4.basis u = false := fun u hu => (h4.2.1 u (fun hm => slice_disj_drop hw_nd (by decide) u hm hu)).trans (hs3_sc u hu)
  have hs4_v : regValue view s4.basis = regValue view s.basis := (regValue_congr _ _ _ (fun u hu => h4.2.1 u (fun hm => hdisj_vw u hu (hpa_m u hm)))).trans hs3_v
  have hs4_pc : regValue paCopy31 s4.basis = paVal % 2 ^ 31 := (regValue_congr _ _ _ (fun u hu => h4.2.1 u (disj_symm hdisj_pa_pc u hu))).trans hs3_pc
  have hs4_lo95 : regValue lo95 s4.basis = eVal % 2 ^ 95 := by
    rw [regValue_append, h4.2.2, hpa, hs3_pa, hs4_pc, he_mod95]
  set s5 := run (foldWindowedPad0 (!wrapPos) 1 95 g lo95 view car95) m5 s4
  have h5 := foldWindowedPad0_correct (!wrapPos) 1 95 g lo95 view car95 (by decide) hlo (by omega) hv (by omega) (by simp [car95]; omega) hnd_f1 s4 m5
    (fun u hu => hs4_sc u (List.mem_of_mem_take hu)) (by rw [hs4_v]; exact hv_lt)
    (by rw [hs4_lo95, hs4_v]; have := hgood.1; rwa [ZMod.val_natCast_of_lt hv_lt] at this)
  have hs5_sc : ∀ u ∈ scratch, s5.basis u = false := fun u hu => (h5.2.1 u (fun hm => hdisj_vw u hm (hsc_m u hu))).trans (hs4_sc u hu)
  have hs5_lo95 : regValue lo95 s5.basis = eVal % 2 ^ 95 := (regValue_congr _ _ _ (fun u hu => h5.2.1 u (fun hm => hdisj_vw u hm (hlo_m u hu)))).trans hs4_lo95
  set s6 := run (foldWindowedPad0 wrapPos 129 95 g lo95 view car95) m6 s5
  have h6 := foldWindowedPad0_correct wrapPos 129 95 g lo95 view car95 (by decide) hlo (by omega) hv (by omega) (by simp [car95]; omega) hnd_f1 s5 m6
    (fun u hu => hs5_sc u (List.mem_of_mem_take hu)) h5.2.2.1
    (by rw [hs5_lo95]; have := hgood.2.1
        have hv5 : ((regValue view s5.basis : Nat) : ECDSAAdd.Fp) = ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
            (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) := by
          rw [h5.2.2.2, hs4_lo95, hs4_v]
        rw [← hv5, ZMod.val_natCast_of_lt h5.2.2.1] at this; exact this)
  have hs6_sc : ∀ u ∈ scratch, s6.basis u = false := fun u hu => (h6.2.1 u (fun hm => hdisj_vw u hm (hsc_m u hu))).trans (hs5_sc u hu)
  set s7 := run (notRegister hi33) m7 s6
  have h7 := notRegister_val hi33 hhi_nd s6 m7
  have hs7_hi_eq : ∀ u ∈ hi33, s7.basis u = s2.basis u := fun u hu => by
    have hmp : u ∈ prodAct := List.mem_of_mem_drop hu
    have hnv : u ∉ view := fun hm => hdisj_vw u hm (hpa_m u hmp)
    rw [notRegister_basis_mem hi33 hhi_nd u hu s6 m7, h6.2.1 u hnv, h5.2.1 u hnv,
        notRegister_basis_mem prodAct hpa_nd u hmp s3 m4, Bool.not_not, h3.2.1 u (hdisj_pa_pc u hmp)]
  have hs7_hi : regValue hi33 s7.basis = eVal / 2 ^ 95 := by
    rw [regValue_congr hi33 s7.basis s2.basis hs7_hi_eq, regValue_drop_eq prodAct 31 (by omega), hpa_val, he_div95]
  have hs7_sc : ∀ u ∈ scratch, s7.basis u = false := fun u hu => (h7.2.1 u (fun hm => slice_disj_drop hw_nd (by decide) u (List.mem_of_mem_drop hm) hu)).trans (hs6_sc u hu)
  have hs7_v : regValue view s7.basis = regValue view s6.basis := regValue_congr _ _ _ (fun u hu => h7.2.1 u (fun hm => hdisj_vw u hu (hhi_m u hm)))
  set s8 := run (foldWindowedPad0 (!wrapPos) 96 33 g hi33 view car33) m8 s7
  have h8 := foldWindowedPad0_correct (!wrapPos) 96 33 g hi33 view car33 (by decide) hhi (by omega) hv (by omega) (by simp [car33]; omega) hnd_f3 s7 m8
    (fun u hu => hs7_sc u (List.mem_of_mem_take hu)) (by rw [hs7_v]; exact h6.2.2.1)
    (by rw [hs7_hi, hs7_v]; have := hgood.2.2.1
        have hv6 : ((regValue view s6.basis : Nat) : ECDSAAdd.Fp) = ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
            (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) := by
          rw [h6.2.2.2, h5.2.2.2, hs5_lo95, hs4_lo95, hs4_v]
        rw [← hv6, ZMod.val_natCast_of_lt h6.2.2.1] at this; exact this)
  have hs8_sc : ∀ u ∈ scratch, s8.basis u = false := fun u hu => (h8.2.1 u (fun hm => hdisj_vw u hm (hsc_m u hu))).trans (hs7_sc u hu)
  have hs8_hi : regValue hi33 s8.basis = eVal / 2 ^ 95 := (regValue_congr _ _ _ (fun u hu => h8.2.1 u (fun hm => hdisj_vw u hm (hhi_m u hu)))).trans hs7_hi
  have hs8_mid : regValue mid32 s8.basis = (eVal / 2 ^ 95) % 2 ^ 32 := by rw [regValue_take_eq hi33 32 (by omega), hs8_hi]
  have hs8_top : (s8.basis topW).toNat = (eVal / 2 ^ 95) / 2 ^ 32 := by
    have hdrop := regValue_drop_eq hi33 32 (by omega) s8.basis
    have h32 : hi33.drop 32 = [topW] := by
      have ht' : topW = hi33[32]'(by omega) := by rw [htop_eq]; simp [hi33]
      have hnil : hi33.drop 33 = [] := List.drop_eq_nil_of_le (by omega)
      simpa [← ht', hnil] using List.drop_eq_getElem_cons (l := hi33) (i := 32) (by omega)
    rw [h32, regValue_one, hs8_hi] at hdrop; exact hdrop
  set s9 := run (foldWrapped32 wrapPos (.same topW) g mid32 view scratch) m9 s8
  have h9 := foldWrapped32_correct wrapPos (.same topW) g hg (by omega) mid32 view scratch hmid hv (by omega) hnd_f4 s8 m9 hs8_sc h8.2.2.1
    (by rw [hs8_mid]; dsimp only [WrapExtra.wc, WrapExtra.val]
        rw [hs8_top]; have := hgood.2.2.2
        have hv8 : ((regValue view s8.basis : Nat) : ECDSAAdd.Fp) = ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
            (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) +
            (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) +
            (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 96 : Nat) : ECDSAAdd.Fp) * ((eVal / 2 ^ 95 : Nat) : ECDSAAdd.Fp) := by
          rw [h8.2.2.2, hs7_v, hs7_hi, h6.2.2.2, h5.2.2.2, hs5_lo95, hs4_lo95, hs4_v]
        rw [← hv8, ZMod.val_natCast_of_lt h8.2.2.1] at this; exact this)
  set s10 := run (notRegister (prodAct.take 31)) m10 s9
  have h10 := notRegister_val (prodAct.take 31) hpa31_nd s9 m10
  have hs10_pa_eq : ∀ u ∈ prodAct, s10.basis u = s2.basis u := fun u hu => by
    have hnv : u ∉ view := fun hm => hdisj_vw u hm (hpa_m u hu)
    by_cases h31 : u ∈ prodAct.take 31
    · rw [notRegister_basis_mem (prodAct.take 31) hpa31_nd u h31 s9 m10, h9.2.1 u hnv, h8.2.1 u hnv,
          h7.2.1 u (hdisj_pa31_hi u h31), h6.2.1 u hnv, h5.2.1 u hnv,
          notRegister_basis_mem prodAct hpa_nd u hu s3 m4, Bool.not_not, h3.2.1 u (hdisj_pa_pc u hu)]
    · have hhi' : u ∈ hi33 := by
        have hsp := (List.take_append_drop 31 prodAct).symm
        rw [hsp] at hu; rcases List.mem_append.mp hu with h' | h'; exact absurd h' h31; exact h'
      rw [h10.2.1 u h31, h9.2.1 u hnv, h8.2.1 u hnv, hs7_hi_eq u hhi']
  have hs10_pc_eq : regValue paCopy31 s10.basis = regValue (prodAct.take 31) s10.basis := by
    have h1' : regValue paCopy31 s10.basis = paVal % 2 ^ 31 :=
      (regValue_congr _ _ _ (fun u hu => by
        have hnv : u ∉ view := fun hm => hdisj_vw u hm (hpc_m u hu)
        rw [h10.2.1 u (fun hm => hdisj_pa_pc u (List.mem_of_mem_take hm) hu), h9.2.1 u hnv, h8.2.1 u hnv,
            h7.2.1 u (fun hm => hdisj_pa_pc u (List.mem_of_mem_drop hm) hu), h6.2.1 u hnv, h5.2.1 u hnv])).trans hs4_pc
    rw [h1', regValue_congr (prodAct.take 31) s10.basis s2.basis (fun u hu => hs10_pa_eq u (List.mem_of_mem_take hu)),
        regValue_take_eq prodAct 31 (by omega), hpa_val]
  set s11 := run (copyRegister none (prodAct.take 31) paCopy31) m11 s10
  have h11 := copyRegister_none_uncompute (prodAct.take 31) paCopy31 (by simp [hpa, hpc]) hnd_cp s10 m11 hs10_pc_eq
  have hs11_ag_ptri : ∀ u ∈ z0 :: (xBuf ++ prodAct ++ leafHold), s11.basis u = s2.basis u := fun u hu => by
    have hnpc : u ∉ paCopy31 := fun hm => by
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · exact slice_disj_drop hw_nd (by decide) z0 hm hz0_m
      · exact work_take_disj hw_nd (by decide) u h' hm
      · exact hdisj_pa_pc u h' hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u h' hm
    have hnv : u ∉ view := fun hm => by
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · exact hdisj_vw _ hm (hsc_m _ hz0_m)
      · exact hdisj_vw _ hm (hx_m _ h')
      · exact hdisj_vw _ hm (hpa_m _ h')
      · exact hdisj_vw _ hm (hho_m _ h')
    rw [h11.2.1 u hnpc]
    by_cases hmpa : u ∈ prodAct
    · exact hs10_pa_eq u hmpa
    · rw [h10.2.1 u (fun hm => hmpa (List.mem_of_mem_take hm)), h9.2.1 u hnv, h8.2.1 u hnv,
          h7.2.1 u (fun hm => hmpa (List.mem_of_mem_drop hm)), h6.2.1 u hnv, h5.2.1 u hnv,
          h4.2.1 u hmpa, h3.2.1 u hnpc]
  set s12 := run (ptriLeafRev z0 xBuf prodAct leafHold) m12 s11
  have h12 := ptriLeafRev_roundtrip z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s1 s11 m12 hs1_pa hs1_ho (by rw [← hs2_eq0]; exact hs11_ag_ptri)
  have hs12_ag_add : ∀ u ∈ ya ++ yb ++ xBuf, s12.basis u = s1.basis u := fun u hu => by
    have hsub_yabx : ∀ (R : List Wire), (∀ w ∈ R, w ∈ work ∧ w ∉ xBuf) → u ∉ R := fun R hR hm => by
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · exact hdisj_ya_w u h' (hR u hm).1
      · exact hdisj_yb_w u h' (hR u hm).1
      · exact (hR u hm).2 h'
    have h1' : u ∉ prodAct ++ leafHold := hsub_yabx _ (fun w hw => by
      rcases List.mem_append.mp hw with h' | h'
      · exact ⟨hpa_m w h', fun hmx => work_take_disj hw_nd (by decide) w hmx h'⟩
      · exact ⟨hho_m w h', fun hmx => work_take_disj hw_nd (by decide) w hmx h'⟩)
    have h2' : u ∉ paCopy31 := hsub_yabx _ (fun w hw => ⟨hpc_m w hw, fun hmx => work_take_disj hw_nd (by decide) w hmx hw⟩)
    have h3' : u ∉ prodAct := fun hm => h1' (List.mem_append_left _ hm)
    have h4' : u ∉ view := fun hm => by
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · exact hdisj_yab_v u (List.mem_append_left _ h') hm
      · exact hdisj_yab_v u (List.mem_append_right _ h') hm
      · exact hdisj_vw u hm (hx_m u h')
    rw [h12.2.2.2 u h1', h11.2.1 u h2', h10.2.1 u (fun hm => h3' (List.mem_of_mem_take hm)), h9.2.1 u h4',
        h8.2.1 u h4', h7.2.1 u (fun hm => h3' (List.mem_of_mem_drop hm)), h6.2.1 u h4', h5.2.1 u h4',
        h4.2.1 u h3', h3.2.1 u h2', h2.2.1 u h1']
  set s13 := run (eraseOopPad true ya yb xBuf) m13 s12
  have h13 := eraseOopPad_roundtrip true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) hcond_add.1 hcond_add.2.1 hcond_add.2.2.1 hcond_add.2.2.2 s s12 m13
    (fun u hu => hw0 u (hx_m u (List.mem_of_mem_drop hu))) (by rw [← hs1_eq0]; exact hs12_ag_add)
  have hs13_v : regValue view s13.basis = regValue view s9.basis := regValue_congr _ _ _ (fun u hu => by
    rw [h13.2.2 u (fun hm => hdisj_vw u hu (hx_m u hm)),
        h12.2.2.2 u (fun hm => by rcases List.mem_append.mp hm with h' | h'; exact hdisj_vw u hu (hpa_m u h'); exact hdisj_vw u hu (hho_m u h')),
        h11.2.1 u (fun hm => hdisj_vw u hu (hpc_m u hm)),
        h10.2.1 u (fun hm => hdisj_vw u hu (hpa_m u (List.mem_of_mem_take hm)))])
  refine ⟨h13.1.trans (h12.1.trans (h11.1.trans (h10.1.trans (h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))))))))))),
    fun u hu => ?_, by rw [hs13_v]; exact h9.2.2.1, ?_⟩
  · by_cases hmx : u ∈ xBuf
    · exact h13.2.1 u hmx
    · rw [h13.2.2 u hmx]
      by_cases hmpa : u ∈ prodAct
      · rw [h12.2.1 u hmpa, hw0 u (hpa_m u hmpa)]
      · by_cases hmho : u ∈ leafHold
        · rw [h12.2.2.1 u hmho, hw0 u (hho_m u hmho)]
        · have hnp' : u ∉ prodAct ++ leafHold := by simp [hmpa, hmho]
          rw [h12.2.2.2 u hnp']
          by_cases hmpc : u ∈ paCopy31
          · rw [h11.2.2 u hmpc, hw0 u (hpc_m u hmpc)]
          · rw [h11.2.1 u hmpc, h10.2.1 u (fun hm => hmpa (List.mem_of_mem_take hm)), h9.2.1 u hu, h8.2.1 u hu,
                h7.2.1 u (fun hm => hmpa (List.mem_of_mem_drop hm)), h6.2.1 u hu, h5.2.1 u hu, h4.2.1 u hmpa,
                h3.2.1 u hmpc, h2.2.1 u hnp', h1.2.1 u hmx]
  · rw [hs13_v, h9.2.2.2, h8.2.2.2, hs7_v, hs7_hi, h6.2.2.2, h5.2.2.2, hs8_mid, hs5_lo95, hs4_lo95, hs4_v]
    dsimp only [WrapExtra.val]
    rw [hs8_top]
    set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    have hE1_split : 2 * eVal = 2 * (eVal % 2 ^ 95) + 2 ^ 96 * (eVal / 2 ^ 95) := by
      have hd1 := (Nat.div_add_mod eVal (2 ^ 95)).symm
      have h96 : 2 * 2 ^ 95 = 2 ^ 96 := by rw [← pow_succ']
      calc 2 * eVal = 2 * (2 ^ 95 * (eVal / 2 ^ 95) + eVal % 2 ^ 95) := by rw [← hd1]
        _ = 2 * (eVal % 2 ^ 95) + 2 ^ 96 * (eVal / 2 ^ 95) := by rw [Nat.mul_add, ← Nat.mul_assoc, h96, Nat.add_comm]
    have hE1_fp : ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) +
        ((2 ^ 96 : Nat) : ECDSAAdd.Fp) * ((eVal / 2 ^ 95 : Nat) : ECDSAAdd.Fp) = ((2 * eVal : Nat) : ECDSAAdd.Fp) := by
      have h := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hE1_split
      simpa only [pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h.symm
    have hE2_split : 2 ^ 129 * eVal = 2 ^ 129 * (eVal % 2 ^ 95) + 2 ^ 224 * ((eVal / 2 ^ 95) % 2 ^ 32) + 2 ^ 256 * ((eVal / 2 ^ 95) / 2 ^ 32) := by
      have hd1 := (Nat.div_add_mod eVal (2 ^ 95)).symm
      have hd2 := (Nat.div_add_mod (eVal / 2 ^ 95) (2 ^ 32)).symm
      have h129_95 : 2 ^ 129 * 2 ^ 95 = 2 ^ 224 := by rw [← pow_add]
      have h224_32 : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by rw [← pow_add]
      calc 2 ^ 129 * eVal
          = 2 ^ 129 * (2 ^ 95 * (eVal / 2 ^ 95) + eVal % 2 ^ 95) := by rw [← hd1]
        _ = 2 ^ 129 * (eVal % 2 ^ 95) + 2 ^ 224 * (eVal / 2 ^ 95) := by rw [Nat.mul_add, ← Nat.mul_assoc, h129_95, Nat.add_comm]
        _ = 2 ^ 129 * (eVal % 2 ^ 95) + 2 ^ 224 * (2 ^ 32 * ((eVal / 2 ^ 95) / 2 ^ 32) + (eVal / 2 ^ 95) % 2 ^ 32) := by rw [← hd2]
        _ = 2 ^ 129 * (eVal % 2 ^ 95) + 2 ^ 224 * ((eVal / 2 ^ 95) % 2 ^ 32) + 2 ^ 256 * ((eVal / 2 ^ 95) / 2 ^ 32) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, h224_32, Nat.add_comm (2 ^ 256 * _), Nat.add_assoc]
    have hE2_fp : ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((eVal % 2 ^ 95 : Nat) : ECDSAAdd.Fp) +
        ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (((eVal / 2 ^ 95) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) +
        ((2 ^ 256 : Nat) : ECDSAAdd.Fp) * (((eVal / 2 ^ 95) / 2 ^ 32 : Nat) : ECDSAAdd.Fp) =
        B ^ 4 * ((2 * eVal : Nat) : ECDSAAdd.Fp) := by
      have h := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hE2_split
      have h129_eq : ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (eVal : ECDSAAdd.Fp) = B ^ 4 * ((2 * eVal : Nat) : ECDSAAdd.Fp) := by
        have hnat : 2 ^ 129 * eVal = (2 ^ 32) ^ 4 * (2 * eVal) := by rw [← pow_mul, ← Nat.mul_assoc, ← pow_succ]
        have h' := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hnat
        simpa only [B, Nat.cast_mul, Nat.cast_pow] using h'
      simpa only [Nat.cast_add, Nat.cast_mul, h129_eq] using h.symm
    have h2e_cast : ((2 * eVal : Nat) : ECDSAAdd.Fp) =
        ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp) + (B ^ 2 - 1) * (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int) : ECDSAAdd.Fp) := by
      have h2pa : 2 * (paVal : Int) = ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int) := by
        have h2e := h2.2.2; rw [hx, hs1_x, hpa_val] at h2e; exact h2e
      have h2e_int : ((2 * eVal : Nat) : Int) = (2 * (2 ^ 64 - 1) : Nat) + ((2 ^ 64 : Int) - 1) * ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int) := by
        have h64_sub : ((2 ^ 64 - 1 : Nat) : Int) = (2 ^ 64 : Int) - 1 := by norm_num
        have h2pa_nat : ((2 * paVal : Nat) : Int) = ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2pa
        have heq : 2 * eVal = 2 * (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 * paVal) := by dsimp only [eVal]; ring
        rw [heq, Nat.cast_add]; congr 1
        rw [Nat.cast_mul, h64_sub, h2pa_nat]
      have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h2e_int
      have h64 : ((2 ^ 64 : Int) : ECDSAAdd.Fp) = B ^ 2 := by
        have hnat : (2 ^ 64 : Nat) = (2 ^ 32) ^ 2 := by rw [← pow_mul]
        have h' := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hnat
        simpa only [B, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using h'
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, h64] using hcast
    dsimp only [B] at hE2_fp h2e_cast ⊢
    simp only [Int.cast_natCast]
    generalize ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B' at hE2_fp h2e_cast ⊢
    generalize ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp) = c64' at h2e_cast ⊢
    generalize ((2 * eVal : Nat) : ECDSAAdd.Fp) = e2' at hE1_fp hE2_fp h2e_cast
    generalize ((2 ^ 1 : Nat) : ECDSAAdd.Fp) = k1 at hE1_fp ⊢
    generalize ((2 ^ 96 : Nat) : ECDSAAdd.Fp) = k96 at hE1_fp ⊢
    generalize ((2 ^ 129 : Nat) : ECDSAAdd.Fp) = k129 at hE2_fp ⊢
    generalize ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = k224 at hE2_fp ⊢
    generalize ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = k256 at hE2_fp ⊢
    cases wrapPos <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte]
    · linear_combination hE1_fp - hE2_fp + (1 - B' ^ 4) * h2e_cast
    · linear_combination -hE1_fp + hE2_fp + (B' ^ 4 - 1) * h2e_cast

attribute [local irreducible] leaf2WrapEProg

/-- Value-based `eraseOopPad` lemma: erases `out` cleanly to `false` whenever `regValue out = (a + b) % 2^out.length`! -/
private theorem eraseOopPad_by_val (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ out).Nodup) (t : State) (m : List Bool)
    (hval : regValue out t.basis = (regValue a t.basis + regValue b t.basis) % 2 ^ out.length) :
    let u := run (eraseOopPad cout a b out) m t
    u.phase = t.phase ∧ (∀ w ∈ out, u.basis w = false) ∧ (∀ w, w ∉ out → u.basis w = t.basis w) := by
  have hc := oop_conds_of_nodup hab hnd
  let s0 : State := ⟨t.phase, fun w => if w ∈ out then false else t.basis w⟩
  have hs0_o : ∀ u ∈ out, s0.basis u = false := fun u hu => by simp [s0, hu]
  have hs0_a : regValue a s0.basis = regValue a t.basis := regValue_congr _ _ _ (fun u hu => by simp [s0, hc.1 u hu])
  have hs0_b : regValue b s0.basis = regValue b t.basis := regValue_congr _ _ _ (fun u hu => by simp [s0, hc.2.1 u hu])
  have hhd_mem : out.headD 0 ∈ out := by cases out with | nil => cases cout <;> (simp at ho hb; try omega) | cons x xs => simp
  have hfwd := addOopPad_correct cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 s0 [] (fun u hu => hs0_o u (List.mem_of_mem_drop hu))
  have hrv_eq : regValue out t.basis = regValue out (run (addOopPad cout a b out) [] s0).basis := by
    rw [hfwd.2.2, hs0_a, hs0_b, hs0_o _ hhd_mem, Bool.toNat_false, Nat.add_zero, hval]
  have hbo := basis_eq_of_regValue_eq out t.basis (run (addOopPad cout a b out) [] s0).basis hrv_eq
  have hag : ∀ w ∈ a ++ b ++ out, t.basis w = (run (addOopPad cout a b out) [] s0).basis w := fun w hw => by
    by_cases hmo : w ∈ out
    · exact hbo w hmo
    · rw [hfwd.2.1 w hmo]; simp [s0, hmo]
  have hrt := eraseOopPad_roundtrip cout a b out hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 s0 t m (fun u hu => hs0_o u (List.mem_of_mem_drop hu)) hag
  exact ⟨hrt.1, fun w hw => (hrt.2.1 w hw).trans (hs0_o w hw), hrt.2.2⟩

/-- Value-based `addNotOopRev` lemma: erases `out` cleanly to `false` whenever `regValue out = (~a + b) % 2^out.length`! -/
private theorem addNotOopRev_by_val (cout : Bool) (a b out : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ out).Nodup) (t : State) (m : List Bool)
    (hval : regValue out t.basis = (2 ^ a.length - 1 - regValue a t.basis + regValue b t.basis) % 2 ^ out.length) :
    let u := run (addNotOopRev cout a b out) m t
    u.phase = t.phase ∧ (∀ w ∈ out, u.basis w = false) ∧ (∀ w, w ∉ out → u.basis w = t.basis w) := by
  have hc := oop_conds_of_nodup hab hnd
  let s0 : State := ⟨t.phase, fun w => if w ∈ out then false else t.basis w⟩
  have hs0_o : ∀ u ∈ out, s0.basis u = false := fun u hu => by simp [s0, hu]
  have hs0_a : regValue a s0.basis = regValue a t.basis := regValue_congr _ _ _ (fun u hu => by simp [s0, hc.1 u hu])
  have hs0_b : regValue b s0.basis = regValue b t.basis := regValue_congr _ _ _ (fun u hu => by simp [s0, hc.2.1 u hu])
  have hfwd := addNotOopFwd_correct cout a b out hab ho hb hnd s0 [] hs0_o
  have hrv_eq : regValue out t.basis = regValue out (run (addNotOopFwd cout a b out) [] s0).basis := by
    rw [hfwd.2.2, hs0_a, hs0_b, hval]
  have hbo := basis_eq_of_regValue_eq out t.basis (run (addNotOopFwd cout a b out) [] s0).basis hrv_eq
  have hag : ∀ w ∈ a ++ b ++ out, t.basis w = (run (addNotOopFwd cout a b out) [] s0).basis w := fun w hw => by
    by_cases hmo : w ∈ out
    · exact hbo w hmo
    · rw [hfwd.2.1 w hmo]; simp [s0, hmo]
  exact addNotOopRev_roundtrip cout a b out hab ho hb hnd s0 t m hs0_o hag

/-- Generic list of subtractive `foldWindowedPad0` folds (`isAdd = false`, ZERO `2^221` extra units!). -/
def foldSubListPad0 (g : Nat) (view car : List Wire) : List (Nat × List Wire) → Program
  | [] => []
  | (off, src) :: rest =>
      foldWindowedPad0 false off src.length g src view (car.take (src.length + g - 1)) ++
      foldSubListPad0 g view car rest

def foldSubListTof (g : Nat) : List (Nat × List Wire) → Nat
  | [] => 0
  | (_, src) :: rest => (src.length + g - 1) + foldSubListTof g rest

def foldSubListSlots (g : Nat) : List (Nat × List Wire) → Nat
  | [] => 0
  | (_, src) :: rest => 14 * (src.length + g) + foldSubListSlots g rest

def foldSubListGood (g : Nat) : ECDSAAdd.Fp → List (Nat × Nat × Nat) → Prop
  | _, [] => True
  | v, (off, w, val) :: rest =>
      GoodFold false off w g val v.val ∧
      foldSubListGood g (v - ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp)) rest

def foldSubListDelta : List (Nat × Nat × Nat) → ECDSAAdd.Fp
  | [] => 0
  | (off, _, val) :: rest => ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp) + foldSubListDelta rest

theorem foldSubList_bad_card (g : Nat) :
    ∀ items : List (Nat × Nat × Nat), (∀ it ∈ items, it.2.2 < 2 ^ it.2.1 ∧ it.1 + it.2.1 + g ≤ 256) →
      (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldSubListGood g v items)).card ≤ items.length * 2 ^ (256 - g) := by
  intro items; induction items with
  | nil => intro _; simp [foldSubListGood]
  | cons it rest ih =>
    intro hok; rcases it with ⟨off, w, val⟩
    have h0 := hok (off, w, val) List.mem_cons_self
    set d0 : ECDSAAdd.Fp := ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp)
    let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold false off w g val v.val)
    let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldSubListGood g (v - d0) rest)
    have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldSubListGood g v ((off, w, val) :: rest)) ⊆ B1 ∪ B2 := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, foldSubListGood, not_and_or] at hv ⊢; exact hv
    have h1 : B1.card ≤ 2 ^ (256 - g) := by simpa using goodFold_bad_card false off w g val h0.1 h0.2
    have h2 : B2.card ≤ rest.length * 2 ^ (256 - g) := by
      have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v - d0) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ h => sub_left_inj.mp h
      have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v - d0) (B2 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ foldSubListGood g z rest) : Set ECDSAAdd.Fp) := fun x hx => by
        simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (ih (fun q hq => hok q (List.mem_cons_of_mem _ hq)))
    have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (Nat.add_le_add h1 h2))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

theorem foldSubListPad0_counts (g : Nat) (hg : 1 ≤ g) (view car : List Wire) (hv : view.length = 256) :
    ∀ items : List (Nat × List Wire),
      (∀ p ∈ items, 1 ≤ p.2.length ∧ p.1 + p.2.length + g ≤ 256 ∧ p.2.length + g - 1 ≤ car.length) →
      toffoliCount (foldSubListPad0 g view car items) = foldSubListTof g items ∧
      measurementCount (foldSubListPad0 g view car items) = foldSubListTof g items ∧
      gateSlots (foldSubListPad0 g view car items) ≤ foldSubListSlots g items := by
  intro items; induction items with
  | nil => intro _; simp [foldSubListPad0, foldSubListTof, foldSubListSlots, toffoliCount, measurementCount, gateSlots]
  | cons p rest ih =>
    intro hok; rcases p with ⟨off, src⟩
    have h0 := hok (off, src) List.mem_cons_self; dsimp only at h0
    have h1 := foldWindowedPad0_counts false off src.length g src view (car.take (src.length + g - 1)) h0.1 rfl hg hv h0.2.1 (by simp; omega)
    have h2 := ih (fun q hq => hok q (List.mem_cons_of_mem _ hq))
    simp only [foldSubListPad0, foldSubListTof, foldSubListSlots, toffoliCount_append, measurementCount_append, gateSlots_append,
      h1.1, h1.2.1, h2.1, h2.2.1]
    exact ⟨trivial, trivial, by have := h1.2.2; have := h2.2.2; omega⟩

theorem foldSubListPad0_props (g : Nat) (hg : 1 ≤ g) (view car : List Wire) (hv : view.length = 256)
    (U : Finset Wire) (hvU : view.toFinset ⊆ U) (hcU : car.toFinset ⊆ U) :
    ∀ items : List (Nat × List Wire),
      (∀ p ∈ items, 1 ≤ p.2.length ∧ p.1 + p.2.length + g ≤ 256 ∧ p.2.length + g - 1 ≤ car.length ∧
        (p.2 ++ view ++ car).Nodup ∧ p.2.toFinset ⊆ U) →
      ECDSAAdd.wires (foldSubListPad0 g view car items) ⊆ U ∧
      GatePhysical (foldSubListPad0 g view car items) := by
  intro items; induction items with
  | nil => intro _; exact ⟨by simp [foldSubListPad0, ECDSAAdd.wires], by intro i hi; cases hi⟩
  | cons p rest ih =>
    intro hok; rcases p with ⟨off, src⟩
    have h0 := hok (off, src) List.mem_cons_self; dsimp only at h0
    have hnd_sub : (src ++ view ++ car.take (src.length + g - 1)).Nodup := by
      have hcnt := List.nodup_iff_count.mp h0.2.2.2.1
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      have hle : (car.take (src.length + g - 1)).count u ≤ car.count u := by
        conv_rhs => rw [← List.take_append_drop (src.length + g - 1) car, List.count_append]
        omega
      simp only [List.count_append] at hu ⊢; omega
    have h1 := foldWindowedPad0_props false off src.length g src view (car.take (src.length + g - 1)) h0.1 rfl hg hv h0.2.1 (by simp; omega) hnd_sub
    have h2 := ih (fun q hq => hok q (List.mem_cons_of_mem _ hq))
    simp only [foldSubListPad0, wires_append, gatePhysical_append]
    refine ⟨Finset.union_subset (fun u hu => ?_) h2.1, ⟨h1.2, h2.2⟩⟩
    have hm := List.mem_toFinset.mp (h1.1 hu); simp only [List.mem_append] at hm
    rcases hm with (h' | h') | h'
    · exact h0.2.2.2.2 (List.mem_toFinset.mpr h')
    · exact hvU (List.mem_toFinset.mpr h')
    · exact hcU (List.mem_toFinset.mpr (List.mem_of_mem_take h'))

theorem foldSubListPad0_correct (g : Nat) (hg : 1 ≤ g) (view car : List Wire) (hv : view.length = 256) :
    ∀ (items : List (Nat × List Wire)),
      (∀ p ∈ items, 1 ≤ p.2.length ∧ p.1 + p.2.length + g ≤ 256 ∧ p.2.length + g - 1 ≤ car.length ∧ (p.2 ++ view ++ car).Nodup) →
      ∀ (s : State) (m : List Bool),
        (∀ u ∈ car, s.basis u = false) → regValue view s.basis < ECDSAAdd.p →
        foldSubListGood g ((regValue view s.basis : Nat) : ECDSAAdd.Fp) (items.map (fun p => (p.1, p.2.length, regValue p.2 s.basis))) →
        let out := run (foldSubListPad0 g view car items) m s
        out.phase = s.phase ∧
        (∀ u, u ∉ view → out.basis u = s.basis u) ∧
        regValue view out.basis < ECDSAAdd.p ∧
        ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
          ((regValue view s.basis : Nat) : ECDSAAdd.Fp) - foldSubListDelta (items.map (fun p => (p.1, p.2.length, regValue p.2 s.basis))) := by
  intro items; induction items with
  | nil => intro _ s _ _ hlt _; exact ⟨rfl, fun _ _ => rfl, hlt, by simp [foldSubListPad0, run, foldSubListDelta]⟩
  | cons p rest ih =>
    intro hok s m hcar hlt hgood; rcases p with ⟨off, src⟩
    have h0 := hok (off, src) List.mem_cons_self; dsimp only at h0
    have hnd_sub : (src ++ view ++ car.take (src.length + g - 1)).Nodup := by
      have hcnt := List.nodup_iff_count.mp h0.2.2.2
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      have hle : (car.take (src.length + g - 1)).count u ≤ car.count u := by
        conv_rhs => rw [← List.take_append_drop (src.length + g - 1) car, List.count_append]
        omega
      simp only [List.count_append] at hu ⊢; omega
    dsimp only [foldSubListPad0]
    obtain ⟨m1, m2, hm_eq⟩ := run_append2 (foldWindowedPad0 false off src.length g src view (car.take (src.length + g - 1))) (foldSubListPad0 g view car rest) m s
    rw [hm_eq]
    have h1 := foldWindowedPad0_correct false off src.length g src view (car.take (src.length + g - 1)) h0.1 rfl hg hv h0.2.1 (by simp; omega) hnd_sub s m1
      (fun u hu => hcar u (List.mem_of_mem_take hu)) hlt (by have hg1 := hgood.1; rwa [ZMod.val_natCast_of_lt hlt] at hg1)
    set s1 := run (foldWindowedPad0 false off src.length g src view (car.take (src.length + g - 1))) m1 s
    have hcar1 : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
      have := List.nodup_iff_count.mp h0.2.2.2 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega)).trans (hcar u hu)
    have hmap_eq : rest.map (fun q => (q.1, q.2.length, regValue q.2 s1.basis)) = rest.map (fun q => (q.1, q.2.length, regValue q.2 s.basis)) := by
      refine List.map_congr_left fun q hq => ?_
      have hqok := hok q (List.mem_cons_of_mem _ hq)
      have hrv : regValue q.2 s1.basis = regValue q.2 s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
        have := List.nodup_iff_count.mp hqok.2.2.2 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega))
      rw [hrv]
    have h1_sub : ((regValue view s1.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s.basis : Nat) : ECDSAAdd.Fp) - ((2 ^ off : Nat) : ECDSAAdd.Fp) * ((regValue src s.basis : Nat) : ECDSAAdd.Fp) := by
      rw [h1.2.2.2]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have h2 := ih (fun q hq => hok q (List.mem_cons_of_mem _ hq)) s1 m2 hcar1 h1.2.2.1 (by rw [hmap_eq, h1_sub]; exact hgood.2)
    refine ⟨h2.1.trans h1.1, fun u hu => (h2.2.1 u hu).trans (h1.2.1 u hu), h2.2.2.1, ?_⟩
    rw [h2.2.2.2, hmap_eq, h1_sub]; simp only [List.map_cons, foldSubListDelta]; ring

attribute [local irreducible] foldSubListPad0

private theorem addOopPad_step (cout : Bool) (a b o : List Wire)
    (hab : a.length ≤ b.length) (ho : o.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ o).Nodup) (st : State) (m : List Bool) (va vb : Nat)
    (ho0 : ∀ u ∈ o, st.basis u = false) (hva : regValue a st.basis = va) (hvb : regValue b st.basis = vb)
    (hlt : va + vb < 2 ^ o.length) :
    let st' := run (addOopPad cout a b o) m st
    st'.phase = st.phase ∧ (∀ u, u ∉ o → st'.basis u = st.basis u) ∧ regValue o st'.basis = va + vb := by
  have hc := oop_conds_of_nodup hab hnd
  have h := addOopPad_correct cout a b o hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 st m (fun u hu => ho0 u (List.mem_of_mem_drop hu))
  have hhd : st.basis (o.headD 0) = false := ho0 _ (by cases o with | nil => cases cout <;> (simp at ho hb; try omega) | cons x xs => simp)
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, hva, hvb, hhd, Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hlt]

private theorem addNotOopFwd_step (a b o : List Wire)
    (ha32 : a.length = 32) (hab : a.length ≤ b.length) (ho : o.length = b.length) (hb : 1 ≤ b.length)
    (hnd : (a ++ b ++ o).Nodup) (st : State) (m : List Bool) (va vb : Nat)
    (ho0 : ∀ u ∈ o, st.basis u = false) (hva : regValue a st.basis = va) (hvb : regValue b st.basis = vb)
    (hlt : 2 ^ 32 - 1 - va + vb < 2 ^ o.length) :
    let st' := run (addNotOopFwd false a b o) m st
    st'.phase = st.phase ∧ (∀ u, u ∉ o → st'.basis u = st.basis u) ∧ regValue o st'.basis = vb + (2 ^ 32 - 1 - va) := by
  have h := addNotOopFwd_correct false a b o hab (by simpa using ho) (Or.inl hb) hnd st m ho0
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2, ha32, hva, hvb, Nat.mod_eq_of_lt hlt]; omega

private theorem eraseOopPad_step (cout : Bool) (a b o : List Wire)
    (hab : a.length ≤ b.length) (ho : o.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (hnd : (a ++ b ++ o).Nodup) (st : State) (m : List Bool) (va vb : Nat)
    (hva : regValue a st.basis = va) (hvb : regValue b st.basis = vb) (hvo : regValue o st.basis = va + vb)
    (hlt : va + vb < 2 ^ o.length) :
    let st' := run (eraseOopPad cout a b o) m st
    st'.phase = st.phase ∧ (∀ u ∈ o, st'.basis u = false) ∧ (∀ u, u ∉ o → st'.basis u = st.basis u) :=
  eraseOopPad_by_val cout a b o hab ho hb hnd st m (by rw [hvo, hva, hvb, Nat.mod_eq_of_lt hlt])

private theorem addNotOopRev_step (a b o : List Wire)
    (ha32 : a.length = 32) (hab : a.length ≤ b.length) (ho : o.length = b.length) (hb : 1 ≤ b.length)
    (hnd : (a ++ b ++ o).Nodup) (st : State) (m : List Bool) (va vb : Nat)
    (hva : regValue a st.basis = va) (hvb : regValue b st.basis = vb) (hvo : regValue o st.basis = vb + (2 ^ 32 - 1 - va))
    (hlt : 2 ^ 32 - 1 - va + vb < 2 ^ o.length) :
    let st' := run (addNotOopRev false a b o) m st
    st'.phase = st.phase ∧ (∀ u ∈ o, st'.basis u = false) ∧ (∀ u, u ∉ o → st'.basis u = st.basis u) :=
  addNotOopRev_by_val false a b o hab (by simpa using ho) (Or.inl hb) hnd st m (by rw [hvo, ha32, hva, hvb, Nat.mod_eq_of_lt hlt]; omega)

-- ---- `yHalf1OptProg` (Frame 1 linear-Y fold consolidation: `498 + 6 * g` Tof, `badMult = 6`, ≤786w) ----

def yHalf1Items (y0 work : List Wire) : List (Nat × List Wire) :=
  let y0Copy := work.take 32
  let P2 := (work.drop 65).take 34
  let P4 := (work.drop 133).take 35
  let P6 := (work.drop 203).take 35
  let c4 := (work.drop 238).take 34
  let c6_sh := (work.drop 272).take 35
  let base224 := y0 ++ y0Copy ++ P2.take 32 ++ c4.take 32 ++ P4.take 32 ++ c6_sh.take 32 ++ P6.take 32
  [(0, base224), (96, P2.drop 32), (128, c4.drop 32), (160, P4.drop 32), (192, c6_sh.drop 32), (224, P6.drop 32)]

def yHalf1SpecItems (Yval : Nat) : List (Nat × Nat × Nat) :=
  let y : Nat → Nat := fun k => (Yval / 2 ^ (32 * k)) % 2 ^ 32
  let P1 := y 0 + y 1
  let P2 := P1 + y 2
  let P3 := P2 + y 3
  let P4 := P3 + y 4
  let P5 := P4 + y 5
  let P6 := P5 + y 6
  let c4 := P1 + y 3
  let c6_sh := P5 + (2 ^ 32 - 1 - y 3)
  let base224 := y 0 + 2 ^ 32 * (y 0 + 2 ^ 32 * (P2 % 2 ^ 32 + 2 ^ 32 * (c4 % 2 ^ 32 + 2 ^ 32 * (P4 % 2 ^ 32 + 2 ^ 32 * (c6_sh % 2 ^ 32 + 2 ^ 32 * (P6 % 2 ^ 32))))))
  [(0, 224, base224), (96, 2, P2 / 2 ^ 32), (128, 2, c4 / 2 ^ 32), (160, 3, P4 / 2 ^ 32), (192, 3, c6_sh / 2 ^ 32), (224, 3, P6 / 2 ^ 32)]

def GoodYHalf1Opt (g Yval : Nat) (v : ECDSAAdd.Fp) : Prop :=
  foldSubListGood g v (yHalf1SpecItems Yval)

theorem goodYHalf1Opt_bad_card (g Yval : Nat) (hg27 : g ≤ 27) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodYHalf1Opt g Yval v)).card ≤ 6 * 2 ^ (256 - g) := by
  have hlt : ∀ k, (Yval / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hy0 := hlt 0; have hy1 := hlt 1; have hy2 := hlt 2; have hy3 := hlt 3; have hy4 := hlt 4; have hy5 := hlt 5; have hy6 := hlt 6
  have h := foldSubList_bad_card g (yHalf1SpecItems Yval) (by
    intro it hit; simp only [yHalf1SpecItems, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; refine ⟨?_, by omega⟩)
    · have : ∀ a0 a1 a2 a3 a4 a5 a6 : Nat, a0 < 2 ^ 32 → a1 < 2 ^ 32 → a2 < 2 ^ 32 → a3 < 2 ^ 32 → a4 < 2 ^ 32 → a5 < 2 ^ 32 → a6 < 2 ^ 32 →
          a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 * (a5 + 2 ^ 32 * a6))))) < 2 ^ 224 := by
        intro a0 a1 a2 a3 a4 a5 a6 h0 h1 h2 h3 h4 h5 h6; omega
      exact this _ _ _ _ _ _ _ hy0 hy0 (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.mod_lt _ (Nat.two_pow_pos 32))
        (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.mod_lt _ (Nat.two_pow_pos 32))
    · omega
    · omega
    · omega
    · omega
    · omega)
  simpa [GoodYHalf1Opt, yHalf1SpecItems] using h

def yHalf1Compute (yReg work : List Wire) : Program :=
  let y0 := yLimb yReg 0; let y1 := yLimb yReg 1; let y2 := yLimb yReg 2; let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4; let y5 := yLimb yReg 5; let y6 := yLimb yReg 6
  let y0Copy := work.take 32
  let P1 := (work.drop 32).take 33
  let P2 := (work.drop 65).take 34
  let P3 := (work.drop 99).take 34
  let P4 := (work.drop 133).take 35
  let P5 := (work.drop 168).take 35
  let P6 := (work.drop 203).take 35
  let c4 := (work.drop 238).take 34
  let c6_sh := (work.drop 272).take 35
  copyRegister none y0 y0Copy ++
  addOopPad true y0 y1 P1 ++
  addOopPad true y2 P1 P2 ++
  addOopPad false y3 P2 P3 ++
  addOopPad true y3 P1 c4 ++
  addOopPad true y4 P3 P4 ++
  addOopPad false y5 P4 P5 ++
  addOopPad false y6 P5 P6 ++
  addNotOopFwd false y3 P5 c6_sh

def yHalf1Erase (yReg work : List Wire) : Program :=
  let y0 := yLimb yReg 0; let y1 := yLimb yReg 1; let y2 := yLimb yReg 2; let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4; let y5 := yLimb yReg 5; let y6 := yLimb yReg 6
  let y0Copy := work.take 32
  let P1 := (work.drop 32).take 33
  let P2 := (work.drop 65).take 34
  let P3 := (work.drop 99).take 34
  let P4 := (work.drop 133).take 35
  let P5 := (work.drop 168).take 35
  let P6 := (work.drop 203).take 35
  let c4 := (work.drop 238).take 34
  let c6_sh := (work.drop 272).take 35
  addNotOopRev false y3 P5 c6_sh ++
  eraseOopPad false y6 P5 P6 ++
  eraseOopPad false y5 P4 P5 ++
  eraseOopPad true y4 P3 P4 ++
  eraseOopPad true y3 P1 c4 ++
  eraseOopPad false y3 P2 P3 ++
  eraseOopPad true y2 P1 P2 ++
  eraseOopPad true y0 y1 P1 ++
  copyRegister none y0 y0Copy

def yHalf1OptProg (g : Nat) (yReg view work : List Wire) : Program :=
  yHalf1Compute yReg work ++
  foldSubListPad0 g view ((work.drop 307).take (223 + g)) (yHalf1Items (yLimb yReg 0) work) ++
  yHalf1Erase yReg work

theorem yHalf1OptProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 787 ≤ work.length) :
    toffoliCount (yHalf1OptProg g yReg view work) = 498 + 6 * g ∧
    measurementCount (yHalf1OptProg g yReg view work) = 498 + 6 * g := by
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hcp := copyRegister_counts none (yLimb yReg 0) (work.take 32) (by simp [hyl 0 (by decide)]; omega)
  have ha1 := addOopPad_counts true (yLimb yReg 0) (yLimb yReg 1) ((work.drop 32).take 33) (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [hyl 1 (by decide)]; omega) (Or.inr rfl)
  have ha2 := addOopPad_counts true (yLimb yReg 2) ((work.drop 32).take 33) ((work.drop 65).take 34) (by simp [hyl 2 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have ha3 := addOopPad_counts false (yLimb yReg 3) ((work.drop 65).take 34) ((work.drop 99).take 34) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have ha4 := addOopPad_counts true (yLimb yReg 3) ((work.drop 32).take 33) ((work.drop 238).take 34) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have ha5 := addOopPad_counts true (yLimb yReg 4) ((work.drop 99).take 34) ((work.drop 133).take 35) (by simp [hyl 4 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have ha6 := addOopPad_counts false (yLimb yReg 5) ((work.drop 133).take 35) ((work.drop 168).take 35) (by simp [hyl 5 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have ha7 := addOopPad_counts false (yLimb yReg 6) ((work.drop 168).take 35) ((work.drop 203).take 35) (by simp [hyl 6 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have ha8 := addNotOopFwd_counts false (yLimb yReg 3) ((work.drop 168).take 35) ((work.drop 272).take 35) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he1 := eraseOopPad_counts true (yLimb yReg 0) (yLimb yReg 1) ((work.drop 32).take 33) (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [hyl 1 (by decide)]; omega) (Or.inr rfl)
  have he2 := eraseOopPad_counts true (yLimb yReg 2) ((work.drop 32).take 33) ((work.drop 65).take 34) (by simp [hyl 2 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he3 := eraseOopPad_counts false (yLimb yReg 3) ((work.drop 65).take 34) ((work.drop 99).take 34) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he4 := eraseOopPad_counts true (yLimb yReg 3) ((work.drop 32).take 33) ((work.drop 238).take 34) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he5 := eraseOopPad_counts true (yLimb yReg 4) ((work.drop 99).take 34) ((work.drop 133).take 35) (by simp [hyl 4 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he6 := eraseOopPad_counts false (yLimb yReg 5) ((work.drop 133).take 35) ((work.drop 168).take 35) (by simp [hyl 5 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he7 := eraseOopPad_counts false (yLimb yReg 6) ((work.drop 168).take 35) ((work.drop 203).take 35) (by simp [hyl 6 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he8 := addNotOopRev_counts false (yLimb yReg 3) ((work.drop 168).take 35) ((work.drop 272).take 35) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hfl := foldSubListPad0_counts g (by omega) view ((work.drop 307).take (223 + g)) hv (yHalf1Items (yLimb yReg 0) work) (by
    intro p hp; simp only [yHalf1Items, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hyl 0 (by decide)] <;> omega)
  have hfl_tof : foldSubListTof g (yHalf1Items (yLimb yReg 0) work) = 231 + 6 * g := by
    simp only [yHalf1Items, foldSubListTof, List.length_append, List.length_take, List.length_drop, hyl 0 (by decide)]; omega
  unfold yHalf1OptProg yHalf1Compute yHalf1Erase; dsimp only
  simp only [toffoliCount_append, measurementCount_append, hcp.1, hcp.2, ha1.1, ha1.2.1, ha2.1, ha2.2.1, ha3.1, ha3.2.1,
    ha4.1, ha4.2.1, ha5.1, ha5.2.1, ha6.1, ha6.2.1, ha7.1, ha7.2.1, ha8.1, ha8.2.1,
    he1.1, he1.2.1, he2.1, he2.2.1, he3.1, he3.2.1, he4.1, he4.2.1, he5.1, he5.2.1, he6.1, he6.2.1, he7.1, he7.2.1, he8.1, he8.2.1,
    hfl.1, hfl.2.1, hfl_tof, hyl 1 (by decide), List.length_take, List.length_drop, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by omega, by omega⟩

private theorem yLimb_nodup (yReg : List Wire) (hy_nd : yReg.Nodup) (k : Nat) : (yLimb yReg k).Nodup :=
  slice_nodup hy_nd (32 * k) 32

private theorem nodup_y_w_w {yReg work : List Wire} (hy_nd : yReg.Nodup) (hw_nd : work.Nodup)
    (hdisj : ∀ u ∈ yReg, u ∉ work) (k a1 n1 a2 n2 : Nat) (hsep : a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1) :
    (yLimb yReg k ++ (work.drop a1).take n1 ++ (work.drop a2).take n2).Nodup :=
  nodup_append3 (yLimb_nodup yReg hy_nd k) (slice_nodup hw_nd a1 n1) (slice_nodup hw_nd a2 n2)
    (fun u hu hm => hdisj u (yLimb_sub_mem yReg k u hu) (slice_sub a1 n1 u hm))
    (fun u hu hm => hdisj u (yLimb_sub_mem yReg k u hu) (slice_sub a2 n2 u hm))
    (work_slice_disj hw_nd hsep)

private theorem nodup_y_y_w {yReg work : List Wire} (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hw_nd : work.Nodup)
    (hdisj : ∀ u ∈ yReg, u ∉ work) (k1 k2 a n : Nat) (h1 : k1 < 8) (h2 : k2 < 8) (hne : k1 ≠ k2) :
    (yLimb yReg k1 ++ yLimb yReg k2 ++ (work.drop a).take n).Nodup :=
  nodup_append3 (yLimb_nodup yReg hy_nd k1) (yLimb_nodup yReg hy_nd k2) (slice_nodup hw_nd a n)
    (yLimb_disj yReg hy hy_nd k1 k2 h1 h2 hne)
    (fun u hu hm => hdisj u (yLimb_sub_mem yReg k1 u hu) (slice_sub a n u hm))
    (fun u hu hm => hdisj u (yLimb_sub_mem yReg k2 u hu) (slice_sub a n u hm))

private theorem yHalf1_items_nodup (g : Nat) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hw : 787 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup) :
    ∀ p ∈ yHalf1Items (yLimb yReg 0) work,
      1 ≤ p.2.length ∧ p.1 + p.2.length + g ≤ 256 ∧ p.2.length + g - 1 ≤ ((work.drop 307).take (223 + g)).length ∧
      (p.2 ++ view ++ (work.drop 307).take (223 + g)).Nodup := by
  have hyv_nd := nodup_of_append_left hnd
  have hw_nd := nodup_of_append_right hnd
  have hdisj_yv_w := disj_of_append hnd
  have hy_nd := nodup_of_append_left hyv_nd
  have hv_nd := nodup_of_append_right hyv_nd
  have hdisj_yv := disj_of_append hyv_nd
  have hdisj_yw : ∀ u ∈ yReg, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_left _ hu)
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_right _ hu)
  have hyl0 : (yLimb yReg 0).length = 32 := yLimb_len yReg hy 0 (by decide)
  have hcar_nd : ((work.drop 307).take (223 + g)).Nodup := slice_nodup hw_nd 307 (223 + g)
  have hvc_nd : (view ++ (work.drop 307).take (223 + g)).Nodup :=
    nodup_append2 hv_nd hcar_nd (fun u hu hm => hdisj_vw u hu (slice_sub 307 (223 + g) u hm))
  have hdrop_nd : ∀ a n, a + n ≤ 307 →
      (((work.drop a).take n).drop 32 ++ view ++ (work.drop 307).take (223 + g)).Nodup := fun a n hsep =>
    nodup_append3 ((slice_nodup hw_nd a n).sublist (List.drop_sublist 32 _)) hv_nd hcar_nd
      (fun u hu hm => hdisj_vw u hm (slice_sub a n u (List.mem_of_mem_drop hu)))
      (fun u hu hm => work_slice_disj hw_nd (Or.inl hsep) u (List.mem_of_mem_drop hu) hm)
      (fun u hu hm => hdisj_vw u hu (slice_sub 307 (223 + g) u hm))
  intro p hp; simp only [yHalf1Items, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [hyl0]; omega, by simp [hyl0]; omega, by simp [hyl0]; omega, ?_⟩
    set s0 := work.take 32; set s1 := ((work.drop 65).take 34).take 32; set s2 := ((work.drop 238).take 34).take 32
    set s3 := ((work.drop 133).take 35).take 32; set s4 := ((work.drop 272).take 35).take 32; set s5 := ((work.drop 203).take 35).take 32
    have hnd_b : (yLimb yReg 0 ++ s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).Nodup := by
      have ha : (s0 ++ s1).Nodup := nodup_append2 (hw_nd.sublist (List.take_sublist 32 _)) ((slice_nodup hw_nd 65 34).sublist (List.take_sublist 32 _))
        (fun u hu hm => work_take_disj hw_nd (by decide) u hu (List.mem_of_mem_take hm))
      have hb : (s0 ++ s1 ++ s2).Nodup := nodup_append2 ha ((slice_nodup hw_nd 238 34).sublist (List.take_sublist 32 _)) (fun u hu hm => by
        rcases List.mem_append.mp hu with h' | h'
        · exact work_take_disj hw_nd (by decide) u h' (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
      have hc : (s0 ++ s1 ++ s2 ++ s3).Nodup := nodup_append2 hb ((slice_nodup hw_nd 133 35).sublist (List.take_sublist 32 _)) (fun u hu hm => by
        simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
        · exact work_take_disj hw_nd (by decide) u h' (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
      have hd : (s0 ++ s1 ++ s2 ++ s3 ++ s4).Nodup := nodup_append2 hc ((slice_nodup hw_nd 272 35).sublist (List.take_sublist 32 _)) (fun u hu hm => by
        simp only [List.mem_append] at hu; rcases hu with ((h' | h') | h') | h'
        · exact work_take_disj hw_nd (by decide) u h' (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
      have he : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).Nodup := nodup_append2 hd ((slice_nodup hw_nd 203 35).sublist (List.take_sublist 32 _)) (fun u hu hm => by
        simp only [List.mem_append] at hu; rcases hu with (((h' | h') | h') | h') | h'
        · exact work_take_disj hw_nd (by decide) u h' (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
        · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
      simpa only [List.append_assoc] using nodup_append2 (yLimb_nodup yReg hy_nd 0) he (fun u hu hm => by
        simp only [List.mem_append] at hm
        rcases hm with ((((h' | h') | h') | h') | h') | h'
        · exact hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (List.mem_of_mem_take h')
        · exact hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (slice_sub 65 34 u (List.mem_of_mem_take h'))
        · exact hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (slice_sub 238 34 u (List.mem_of_mem_take h'))
        · exact hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (slice_sub 133 35 u (List.mem_of_mem_take h'))
        · exact hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (slice_sub 272 35 u (List.mem_of_mem_take h'))
        · exact hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (slice_sub 203 35 u (List.mem_of_mem_take h')))
    refine nodup_append3 hnd_b hv_nd hcar_nd ?_ ?_ (fun u hu hm => hdisj_vw u hu (slice_sub 307 (223 + g) u hm))
    · intro u hu hm; simp only [List.mem_append] at hu
      rcases hu with (((((h' | h') | h') | h') | h') | h') | h'
      · exact hdisj_yv u (yLimb_sub_mem yReg 0 u h') hm
      · exact hdisj_vw u hm (List.mem_of_mem_take h')
      · exact hdisj_vw u hm (slice_sub 65 34 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 238 34 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 133 35 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 272 35 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 203 35 u (List.mem_of_mem_take h'))
    · intro u hu hm; simp only [List.mem_append] at hu
      rcases hu with (((((h' | h') | h') | h') | h') | h') | h'
      · exact hdisj_yw u (yLimb_sub_mem yReg 0 u h') (slice_sub 307 (223 + g) u hm)
      · exact work_take_disj hw_nd (by decide) u h' hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 65 34 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 238 34 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 133 35 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 272 35 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 203 35 (by decide)⟩

theorem yHalf1OptProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup) :
    ECDSAAdd.wires (yHalf1OptProg g yReg view work) ⊆ (yReg ++ view ++ work).toFinset ∧
    GatePhysical (yHalf1OptProg g yReg view work) ∧
    gateSlots (yHalf1OptProg g yReg view work) ≤ 12000 + 90 * g := by
  have hyv_nd := nodup_of_append_left hnd
  have hw_nd := nodup_of_append_right hnd
  have hdisj_yv_w := disj_of_append hnd
  have hy_nd := nodup_of_append_left hyv_nd
  have hdisj_yw : ∀ u ∈ yReg, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_left _ hu)
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set y0 := yLimb yReg 0; set y1 := yLimb yReg 1; set y2 := yLimb yReg 2; set y3 := yLimb yReg 3
  set y4 := yLimb yReg 4; set y5 := yLimb yReg 5; set y6 := yLimb yReg 6
  set y0Copy := work.take 32; set P1 := (work.drop 32).take 33; set P2 := (work.drop 65).take 34
  set P3 := (work.drop 99).take 34; set P4 := (work.drop 133).take 35; set P5 := (work.drop 168).take 35
  set P6 := (work.drop 203).take 35; set c4 := (work.drop 238).take 34; set c6_sh := (work.drop 272).take 35
  set car := (work.drop 307).take (223 + g)
  have hnd_cp : (y0 ++ y0Copy).Nodup := nodup_append2 (yLimb_nodup yReg hy_nd 0) (hw_nd.sublist (List.take_sublist 32 _)) (fun u hu hm => hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (List.mem_of_mem_take hm))
  have hc1 := oop_conds_of_nodup (by simp [y0, y1, hyl 0 (by decide), hyl 1 (by decide)]) (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 0 1 32 33 (by decide) (by decide) (by decide))
  have hc2 := oop_conds_of_nodup (by simp [y2, P1, hyl 2 (by decide)]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 2 32 33 65 34 (Or.inl (by decide)))
  have hc3 := oop_conds_of_nodup (by simp [y3, P2, hyl 3 (by decide)]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 65 34 99 34 (Or.inl (by decide)))
  have hc4 := oop_conds_of_nodup (by simp [y3, P1, hyl 3 (by decide)]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 32 33 238 34 (Or.inl (by decide)))
  have hc5 := oop_conds_of_nodup (by simp [y4, P3, hyl 4 (by decide)]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 4 99 34 133 35 (Or.inl (by decide)))
  have hc6 := oop_conds_of_nodup (by simp [y5, P4, hyl 5 (by decide)]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 5 133 35 168 35 (Or.inl (by decide)))
  have hc7 := oop_conds_of_nodup (by simp [y6, P5, hyl 6 (by decide)]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 168 35 203 35 (Or.inl (by decide)))
  have hnd8 := nodup_y_w_w hy_nd hw_nd hdisj_yw 3 168 35 272 35 (Or.inl (by decide))
  have ha1 := addOopPad_props true y0 y1 P1 (by simp [y0, y1, hyl 0 (by decide), hyl 1 (by decide)]) (by simp [P1, y1, hyl 1 (by decide)]; omega) (Or.inr rfl) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
  have ha2 := addOopPad_props true y2 P1 P2 (by simp [y2, P1, hyl 2 (by decide)]; omega) (by simp [P1, P2]; omega) (Or.inr rfl) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have ha3 := addOopPad_props false y3 P2 P3 (by simp [y3, P2, hyl 3 (by decide)]; omega) (by simp [P2, P3]; omega) (Or.inl (by simp [P2]; omega)) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have ha4 := addOopPad_props true y3 P1 c4 (by simp [y3, P1, hyl 3 (by decide)]; omega) (by simp [P1, c4]; omega) (Or.inr rfl) hc4.1 hc4.2.1 hc4.2.2.1 hc4.2.2.2
  have ha5 := addOopPad_props true y4 P3 P4 (by simp [y4, P3, hyl 4 (by decide)]; omega) (by simp [P3, P4]; omega) (Or.inr rfl) hc5.1 hc5.2.1 hc5.2.2.1 hc5.2.2.2
  have ha6 := addOopPad_props false y5 P4 P5 (by simp [y5, P4, hyl 5 (by decide)]; omega) (by simp [P4, P5]; omega) (Or.inl (by simp [P4]; omega)) hc6.1 hc6.2.1 hc6.2.2.1 hc6.2.2.2
  have ha7 := addOopPad_props false y6 P5 P6 (by simp [y6, P5, hyl 6 (by decide)]; omega) (by simp [P5, P6]; omega) (Or.inl (by simp [P5]; omega)) hc7.1 hc7.2.1 hc7.2.2.1 hc7.2.2.2
  have ha8 := addNotOopFwd_props false y3 P5 c6_sh (by simp [y3, P5, hyl 3 (by decide)]; omega) (by simp [P5, c6_sh]; omega) (Or.inl (by simp [P5]; omega)) hnd8
  have he1 := eraseOopPad_props true y0 y1 P1 (by simp [y0, y1, hyl 0 (by decide), hyl 1 (by decide)]) (by simp [P1, y1, hyl 1 (by decide)]; omega) (Or.inr rfl) hc1.1 hc1.2.1 hc1.2.2.1 hc1.2.2.2
  have he2 := eraseOopPad_props true y2 P1 P2 (by simp [y2, P1, hyl 2 (by decide)]; omega) (by simp [P1, P2]; omega) (Or.inr rfl) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have he3 := eraseOopPad_props false y3 P2 P3 (by simp [y3, P2, hyl 3 (by decide)]; omega) (by simp [P2, P3]; omega) (Or.inl (by simp [P2]; omega)) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have he4 := eraseOopPad_props true y3 P1 c4 (by simp [y3, P1, hyl 3 (by decide)]; omega) (by simp [P1, c4]; omega) (Or.inr rfl) hc4.1 hc4.2.1 hc4.2.2.1 hc4.2.2.2
  have he5 := eraseOopPad_props true y4 P3 P4 (by simp [y4, P3, hyl 4 (by decide)]; omega) (by simp [P3, P4]; omega) (Or.inr rfl) hc5.1 hc5.2.1 hc5.2.2.1 hc5.2.2.2
  have he6 := eraseOopPad_props false y5 P4 P5 (by simp [y5, P4, hyl 5 (by decide)]; omega) (by simp [P4, P5]; omega) (Or.inl (by simp [P4]; omega)) hc6.1 hc6.2.1 hc6.2.2.1 hc6.2.2.2
  have he7 := eraseOopPad_props false y6 P5 P6 (by simp [y6, P5, hyl 6 (by decide)]; omega) (by simp [P5, P6]; omega) (Or.inl (by simp [P5]; omega)) hc7.1 hc7.2.1 hc7.2.2.1 hc7.2.2.2
  have he8 := addNotOopRev_props false y3 P5 c6_sh (by simp [y3, P5, hyl 3 (by decide)]; omega) (by simp [P5, c6_sh]; omega) (Or.inl (by simp [P5]; omega)) hnd8
  have hU : ∀ (r : List Wire), (∀ u ∈ r, u ∈ yReg ∨ u ∈ work) → r.toFinset ⊆ (yReg ++ view ++ work).toFinset := fun r hr u hu => by
    have hm := hr u (List.mem_toFinset.mp hu); simp only [List.mem_toFinset, List.mem_append]; tauto
  have hit := yHalf1_items_nodup g hg27 yReg view work hy hw hnd
  have hfl := foldSubListPad0_props g (by omega) view car hv (yReg ++ view ++ work).toFinset
    (fun u hu => by simp only [List.mem_toFinset, List.mem_append] at hu ⊢; exact Or.inl (Or.inr hu))
    (fun u hu => by simp only [List.mem_toFinset, List.mem_append] at hu ⊢; exact Or.inr (slice_sub 307 (223 + g) u hu))
    (yHalf1Items y0 work) (fun p hp => by
      have hi := hit p hp
      refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hU p.2 (fun u hu => ?_)⟩
      simp only [yHalf1Items, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.mem_append] at hu
        rcases hu with (((((h' | h') | h') | h') | h') | h') | h'
        · exact Or.inl (yLimb_sub_mem yReg 0 u h')
        · exact Or.inr (List.mem_of_mem_take h')
        · exact Or.inr (slice_sub 65 34 u (List.mem_of_mem_take h'))
        · exact Or.inr (slice_sub 238 34 u (List.mem_of_mem_take h'))
        · exact Or.inr (slice_sub 133 35 u (List.mem_of_mem_take h'))
        · exact Or.inr (slice_sub 272 35 u (List.mem_of_mem_take h'))
        · exact Or.inr (slice_sub 203 35 u (List.mem_of_mem_take h'))
      · exact Or.inr (slice_sub 65 34 u (List.mem_of_mem_drop hu))
      · exact Or.inr (slice_sub 238 34 u (List.mem_of_mem_drop hu))
      · exact Or.inr (slice_sub 133 35 u (List.mem_of_mem_drop hu))
      · exact Or.inr (slice_sub 272 35 u (List.mem_of_mem_drop hu))
      · exact Or.inr (slice_sub 203 35 u (List.mem_of_mem_drop hu)))
  have hflc := foldSubListPad0_counts g (by omega) view car hv (yHalf1Items y0 work) (fun p hp => by have hi := hit p hp; exact ⟨hi.1, hi.2.1, hi.2.2.1⟩)
  have hfls : foldSubListSlots g (yHalf1Items y0 work) ≤ 3400 + 84 * g := by
    simp only [yHalf1Items, foldSubListSlots, List.length_append, List.length_take, List.length_drop, y0, hyl 0 (by decide)]; omega
  have hcp_w := copyRegister_wires_subset none y0 y0Copy
  have hcp_p := copyRegister_physical none y0 y0Copy hnd_cp (by simp)
  have hsubW : ∀ {a b o : List Wire} {p : Program}, ECDSAAdd.wires p ⊆ (a ++ b ++ o).toFinset →
      (∀ u ∈ a, u ∈ yReg ∨ u ∈ work) → (∀ u ∈ b, u ∈ yReg ∨ u ∈ work) → (∀ u ∈ o, u ∈ yReg ∨ u ∈ work) →
      ECDSAAdd.wires p ⊆ (yReg ++ view ++ work).toFinset := fun hw' ha hb ho u hu => by
    have hm := List.mem_toFinset.mp (hw' hu); simp only [List.mem_append] at hm
    simp only [List.mem_toFinset, List.mem_append]
    rcases hm with (h' | h') | h'
    · rcases ha u h' with h'' | h'' <;> tauto
    · rcases hb u h' with h'' | h'' <;> tauto
    · rcases ho u h' with h'' | h'' <;> tauto
  have hmY : ∀ k, ∀ u ∈ yLimb yReg k, u ∈ yReg ∨ u ∈ work := fun k u hu => Or.inl (yLimb_sub_mem yReg k u hu)
  have hmS : ∀ d k, ∀ u ∈ (work.drop d).take k, u ∈ yReg ∨ u ∈ work := fun d k u hu => Or.inr (slice_sub d k u hu)
  have hc1s := (addOopPad_counts true y0 y1 P1 (by simp [y0, y1, hyl 0 (by decide), hyl 1 (by decide)]) (by simp [P1, y1, hyl 1 (by decide)]; omega) (Or.inr rfl)).2.2
  have hc2s := (addOopPad_counts true y2 P1 P2 (by simp [y2, P1, hyl 2 (by decide)]; omega) (by simp [P1, P2]; omega) (Or.inr rfl)).2.2
  have hc3s := (addOopPad_counts false y3 P2 P3 (by simp [y3, P2, hyl 3 (by decide)]; omega) (by simp [P2, P3]; omega) (Or.inl (by simp [P2]; omega))).2.2
  have hc4s := (addOopPad_counts true y3 P1 c4 (by simp [y3, P1, hyl 3 (by decide)]; omega) (by simp [P1, c4]; omega) (Or.inr rfl)).2.2
  have hc5s := (addOopPad_counts true y4 P3 P4 (by simp [y4, P3, hyl 4 (by decide)]; omega) (by simp [P3, P4]; omega) (Or.inr rfl)).2.2
  have hc6s := (addOopPad_counts false y5 P4 P5 (by simp [y5, P4, hyl 5 (by decide)]; omega) (by simp [P4, P5]; omega) (Or.inl (by simp [P4]; omega))).2.2
  have hc7s := (addOopPad_counts false y6 P5 P6 (by simp [y6, P5, hyl 6 (by decide)]; omega) (by simp [P5, P6]; omega) (Or.inl (by simp [P5]; omega))).2.2
  have hc8s := (addNotOopFwd_counts false y3 P5 c6_sh (by simp [y3, P5, hyl 3 (by decide)]; omega) (by simp [P5, c6_sh]; omega) (Or.inl (by simp [P5]; omega))).2.2
  have he1s := (eraseOopPad_counts true y0 y1 P1 (by simp [y0, y1, hyl 0 (by decide), hyl 1 (by decide)]) (by simp [P1, y1, hyl 1 (by decide)]; omega) (Or.inr rfl)).2.2
  have he2s := (eraseOopPad_counts true y2 P1 P2 (by simp [y2, P1, hyl 2 (by decide)]; omega) (by simp [P1, P2]; omega) (Or.inr rfl)).2.2
  have he3s := (eraseOopPad_counts false y3 P2 P3 (by simp [y3, P2, hyl 3 (by decide)]; omega) (by simp [P2, P3]; omega) (Or.inl (by simp [P2]; omega))).2.2
  have he4s := (eraseOopPad_counts true y3 P1 c4 (by simp [y3, P1, hyl 3 (by decide)]; omega) (by simp [P1, c4]; omega) (Or.inr rfl)).2.2
  have he5s := (eraseOopPad_counts true y4 P3 P4 (by simp [y4, P3, hyl 4 (by decide)]; omega) (by simp [P3, P4]; omega) (Or.inr rfl)).2.2
  have he6s := (eraseOopPad_counts false y5 P4 P5 (by simp [y5, P4, hyl 5 (by decide)]; omega) (by simp [P4, P5]; omega) (Or.inl (by simp [P4]; omega))).2.2
  have he7s := (eraseOopPad_counts false y6 P5 P6 (by simp [y6, P5, hyl 6 (by decide)]; omega) (by simp [P5, P6]; omega) (Or.inl (by simp [P5]; omega))).2.2
  have he8s := (addNotOopRev_counts false y3 P5 c6_sh (by simp [y3, P5, hyl 3 (by decide)]; omega) (by simp [P5, c6_sh]; omega) (Or.inl (by simp [P5]; omega))).2.2
  unfold yHalf1OptProg yHalf1Compute yHalf1Erase; dsimp only
  simp only [wires_append, gatePhysical_append, gateSlots_append, copyRegister_gateSlots]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcp_p, ha1.2⟩, ha2.2⟩, ha3.2⟩, ha4.2⟩, ha5.2⟩, ha6.2⟩, ha7.2⟩, ha8.2⟩, hfl.2⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨he8.2, he7.2⟩, he6.2⟩, he5.2⟩, he4.2⟩, he3.2⟩, he2.2⟩, he1.2⟩, hcp_p⟩⟩, ?_⟩
  · have hcw : ECDSAAdd.wires (copyRegister none y0 y0Copy) ⊆ (yReg ++ view ++ work).toFinset := fun u hu => by
      have hm := List.mem_toFinset.mp (hcp_w hu); simp only [Option.toList, List.nil_append, List.mem_append] at hm
      simp only [List.mem_toFinset, List.mem_append]
      rcases hm with h' | h'; exact Or.inl (Or.inl (yLimb_sub_mem yReg 0 u h')); exact Or.inr (List.mem_of_mem_take h')
    refine Finset.union_subset (Finset.union_subset ?_ hfl.1) ?_
    · refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset hcw
          (hsubW ha1.1 (hmY 0) (hmY 1) (hmS 32 33))) (hsubW ha2.1 (hmY 2) (hmS 32 33) (hmS 65 34)))
          (hsubW ha3.1 (hmY 3) (hmS 65 34) (hmS 99 34))) (hsubW ha4.1 (hmY 3) (hmS 32 33) (hmS 238 34)))
          (hsubW ha5.1 (hmY 4) (hmS 99 34) (hmS 133 35))) (hsubW ha6.1 (hmY 5) (hmS 133 35) (hmS 168 35)))
          (hsubW ha7.1 (hmY 6) (hmS 168 35) (hmS 203 35))) (hsubW ha8.1 (hmY 3) (hmS 168 35) (hmS 272 35))
    · refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset
          (hsubW he8.1 (hmY 3) (hmS 168 35) (hmS 272 35)) (hsubW he7.1 (hmY 6) (hmS 168 35) (hmS 203 35)))
          (hsubW he6.1 (hmY 5) (hmS 133 35) (hmS 168 35))) (hsubW he5.1 (hmY 4) (hmS 99 34) (hmS 133 35)))
          (hsubW he4.1 (hmY 3) (hmS 32 33) (hmS 238 34))) (hsubW he3.1 (hmY 3) (hmS 65 34) (hmS 99 34)))
          (hsubW he2.1 (hmY 2) (hmS 32 33) (hmS 65 34))) (hsubW he1.1 (hmY 0) (hmY 1) (hmS 32 33))) hcw
  · have hfl22 := hflc.2.2
    dsimp only [y0, y1, y2, y3, y4, y5, y6, y0Copy, P1, P2, P3, P4, P5, P6, c4, c6_sh, car] at hc1s hc2s hc3s hc4s hc5s hc6s hc7s hc8s he1s he2s he3s he4s he5s he6s he7s he8s hfl22 hfls
    simp only [List.length_take, List.length_drop, hyl 0 (by decide), hyl 1 (by decide)] at hc1s hc2s hc3s hc4s hc5s hc6s hc7s hc8s he1s he2s he3s he4s he5s he6s he7s he8s ⊢
    omega

private theorem yHalf1Compute_correct (yReg work : List Wire) (hy : yReg.length = 256) (hw : 307 ≤ work.length)
    (hnd : (yReg ++ work).Nodup) (s : State) (mC : List Bool) (hw0 : ∀ u ∈ work.take 307, s.basis u = false) :
    let sC := run (yHalf1Compute yReg work) mC s
    let vy : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
    sC.phase = s.phase ∧
    (∀ u, u ∉ work.take 307 → sC.basis u = s.basis u) ∧
    regValue (work.take 32) sC.basis = vy 0 ∧
    regValue ((work.drop 32).take 33) sC.basis = vy 0 + vy 1 ∧
    regValue ((work.drop 65).take 34) sC.basis = vy 0 + vy 1 + vy 2 ∧
    regValue ((work.drop 99).take 34) sC.basis = vy 0 + vy 1 + vy 2 + vy 3 ∧
    regValue ((work.drop 238).take 34) sC.basis = vy 0 + vy 1 + vy 3 ∧
    regValue ((work.drop 133).take 35) sC.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 ∧
    regValue ((work.drop 168).take 35) sC.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 ∧
    regValue ((work.drop 203).take 35) sC.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + vy 6 ∧
    regValue ((work.drop 272).take 35) sC.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + (2 ^ 32 - 1 - vy 3) := by
  have hy_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yw := disj_of_append hnd
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set vy : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
  have hvy : ∀ k, vy k < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hv0 := hvy 0; have hv1 := hvy 1; have hv2 := hvy 2; have hv3 := hvy 3; have hv4 := hvy 4; have hv5 := hvy 5; have hv6 := hvy 6
  set y0Copy := work.take 32; set P1 := (work.drop 32).take 33; set P2 := (work.drop 65).take 34
  set P3 := (work.drop 99).take 34; set P4 := (work.drop 133).take 35; set P5 := (work.drop 168).take 35
  set P6 := (work.drop 203).take 35; set c4 := (work.drop 238).take 34; set c6_sh := (work.drop 272).take 35
  have hsub307 : ∀ a n, a + n ≤ 307 → ∀ u ∈ (work.drop a).take n, u ∈ work.take 307 := fun a n hle u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_drop]
    exact List.mem_iff_getElem.mpr ⟨a + i, by simp; omega, by simp⟩
  have hnot_sub : ∀ a n, a + n ≤ 307 → ∀ u, u ∉ work.take 307 → u ∉ (work.drop a).take n := fun a n hle u hu hm => hu (hsub307 a n hle u hm)
  dsimp only [yHalf1Compute]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hmC⟩ := run_append9
    (copyRegister none (yLimb yReg 0) y0Copy) (addOopPad true (yLimb yReg 0) (yLimb yReg 1) P1)
    (addOopPad true (yLimb yReg 2) P1 P2) (addOopPad false (yLimb yReg 3) P2 P3)
    (addOopPad true (yLimb yReg 3) P1 c4) (addOopPad true (yLimb yReg 4) P3 P4)
    (addOopPad false (yLimb yReg 5) P4 P5) (addOopPad false (yLimb yReg 6) P5 P6)
    (addNotOopFwd false (yLimb yReg 3) P5 c6_sh) mC s
  rw [hmC]
  have hy_pres : ∀ (st : State), (∀ u, u ∉ work.take 307 → st.basis u = s.basis u) → ∀ k < 8, regValue (yLimb yReg k) st.basis = vy k := fun st hst k hk =>
    (regValue_congr _ _ _ (fun u hu => hst u (fun hm => hdisj_yw u (yLimb_sub_mem yReg k u hu) (List.mem_of_mem_take hm)))).trans (yLimb_val yReg hy k hk s.basis)
  have hnd_cp : (yLimb yReg 0 ++ y0Copy).Nodup := nodup_append2 (yLimb_nodup yReg hy_nd 0) (hw_nd.sublist (List.take_sublist 32 _)) (fun u hu hm => hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (List.mem_of_mem_take hm))
  set t1 := run (copyRegister none (yLimb yReg 0) y0Copy) m1 s
  have h1 := copyRegister_none_zero (yLimb yReg 0) y0Copy (by simp [y0Copy, hyl 0 (by decide)]; omega) hnd_cp s m1 (fun u hu => hw0 u (hsub307 0 32 (by decide) u (by simpa using hu)))
  have hp1 : ∀ u, u ∉ work.take 307 → t1.basis u = s.basis u := fun u hu => h1.2.1 u (fun hm => hnot_sub 0 32 (by decide) u hu (by simpa using hm))
  have ht1_y0c : regValue y0Copy t1.basis = vy 0 := h1.2.2.trans (yLimb_val yReg hy 0 (by decide) s.basis)
  set t2 := run (addOopPad true (yLimb yReg 0) (yLimb yReg 1) P1) m2 t1
  have h2 := addOopPad_step true (yLimb yReg 0) (yLimb yReg 1) P1 (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [P1, hyl 1 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 0 1 32 33 (by decide) (by decide) (by decide)) t1 m2 (vy 0) (vy 1)
    (fun u hu => (h1.2.1 u (fun hm => work_take_disj hw_nd (by decide) u hm hu)).trans (hw0 u (hsub307 32 33 (by decide) u hu)))
    (hy_pres t1 hp1 0 (by decide)) (hy_pres t1 hp1 1 (by decide)) (by have : P1.length = 33 := (by simp [P1]; omega); rw [this]; omega)
  have hp2 : ∀ u, u ∉ work.take 307 → t2.basis u = s.basis u := fun u hu => (h2.2.1 u (hnot_sub 32 33 (by decide) u hu)).trans (hp1 u hu)
  have h0_2 : ∀ u ∈ work.drop 65, u ∈ work.take 307 → t2.basis u = false := fun u hu h307 => by
    rw [h2.2.1 u (fun hm => slice_disj_drop hw_nd (by decide) u hm hu), h1.2.1 u (fun hm => slice_disj_drop hw_nd (a1 := 0) (n1 := 32) (a2 := 65) (by decide) u (by simpa using hm) hu), hw0 u h307]
  set t3 := run (addOopPad true (yLimb yReg 2) P1 P2) m3 t2
  have h3 := addOopPad_step true (yLimb yReg 2) P1 P2 (by simp [hyl 2 (by decide), P1]; omega) (by simp [P1, P2]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 2 32 33 65 34 (Or.inl (by decide))) t2 m3 (vy 2) (vy 0 + vy 1)
    (fun u hu => h0_2 u (List.mem_of_mem_take hu) (hsub307 65 34 (by decide) u hu))
    (hy_pres t2 hp2 2 (by decide)) h2.2.2 (by have : P2.length = 34 := (by simp [P2]; omega); rw [this]; omega)
  have hp3 : ∀ u, u ∉ work.take 307 → t3.basis u = s.basis u := fun u hu => (h3.2.1 u (hnot_sub 65 34 (by decide) u hu)).trans (hp2 u hu)
  have h0_3 : ∀ u ∈ work.drop 99, u ∈ work.take 307 → t3.basis u = false := fun u hu h307 => by
    have h65 : u ∈ work.drop 65 := by rw [show (99 : Nat) = 65 + 34 from rfl, ← List.drop_drop] at hu; exact List.mem_of_mem_drop hu
    rw [h3.2.1 u (fun hm => slice_disj_drop hw_nd (by decide) u hm hu), h0_2 u h65 h307]
  set t4 := run (addOopPad false (yLimb yReg 3) P2 P3) m4 t3
  have h4 := addOopPad_step false (yLimb yReg 3) P2 P3 (by simp [hyl 3 (by decide), P2]; omega) (by simp [P2, P3]; omega) (Or.inl (by simp [P2]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 65 34 99 34 (Or.inl (by decide))) t3 m4 (vy 3) (vy 2 + (vy 0 + vy 1))
    (fun u hu => h0_3 u (List.mem_of_mem_take hu) (hsub307 99 34 (by decide) u hu))
    (hy_pres t3 hp3 3 (by decide)) h3.2.2 (by have : P3.length = 34 := (by simp [P3]; omega); rw [this]; omega)
  have hp4 : ∀ u, u ∉ work.take 307 → t4.basis u = s.basis u := fun u hu => (h4.2.1 u (hnot_sub 99 34 (by decide) u hu)).trans (hp3 u hu)
  have h0_4 : ∀ u ∈ work.drop 133, u ∈ work.take 307 → t4.basis u = false := fun u hu h307 => by
    have h99 : u ∈ work.drop 99 := by rw [show (133 : Nat) = 99 + 34 from rfl, ← List.drop_drop] at hu; exact List.mem_of_mem_drop hu
    rw [h4.2.1 u (fun hm => slice_disj_drop hw_nd (by decide) u hm hu), h0_3 u h99 h307]
  have ht4_P1 : regValue P1 t4.basis = vy 0 + vy 1 :=
    (regValue_congr _ _ _ (fun u hu => (h4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans h2.2.2
  set t5 := run (addOopPad true (yLimb yReg 3) P1 c4) m5 t4
  have h5 := addOopPad_step true (yLimb yReg 3) P1 c4 (by simp [hyl 3 (by decide), P1]; omega) (by simp [P1, c4]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 32 33 238 34 (Or.inl (by decide))) t4 m5 (vy 3) (vy 0 + vy 1)
    (fun u hu => h0_4 u (by have h' := List.mem_of_mem_take hu; rw [show (238 : Nat) = 133 + 105 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h') (hsub307 238 34 (by decide) u hu))
    (hy_pres t4 hp4 3 (by decide)) ht4_P1 (by have : c4.length = 34 := (by simp [c4]; omega); rw [this]; omega)
  have hp5 : ∀ u, u ∉ work.take 307 → t5.basis u = s.basis u := fun u hu => (h5.2.1 u (hnot_sub 238 34 (by decide) u hu)).trans (hp4 u hu)
  have ht5_P3 : regValue P3 t5.basis = vy 3 + (vy 2 + (vy 0 + vy 1)) :=
    (regValue_congr _ _ _ (fun u hu => h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans h4.2.2
  set t6 := run (addOopPad true (yLimb yReg 4) P3 P4) m6 t5
  have h6 := addOopPad_step true (yLimb yReg 4) P3 P4 (by simp [hyl 4 (by decide), P3]; omega) (by simp [P3, P4]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 4 99 34 133 35 (Or.inl (by decide))) t5 m6 (vy 4) (vy 3 + (vy 2 + (vy 0 + vy 1)))
    (fun u hu => (h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h0_4 u (List.mem_of_mem_take hu) (hsub307 133 35 (by decide) u hu)))
    (hy_pres t5 hp5 4 (by decide)) ht5_P3 (by have : P4.length = 35 := (by simp [P4]; omega); rw [this]; omega)
  have hp6 : ∀ u, u ∉ work.take 307 → t6.basis u = s.basis u := fun u hu => (h6.2.1 u (hnot_sub 133 35 (by decide) u hu)).trans (hp5 u hu)
  set t7 := run (addOopPad false (yLimb yReg 5) P4 P5) m7 t6
  have h7 := addOopPad_step false (yLimb yReg 5) P4 P5 (by simp [hyl 5 (by decide), P4]; omega) (by simp [P4, P5]; omega) (Or.inl (by simp [P4]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 5 133 35 168 35 (Or.inl (by decide))) t6 m7 (vy 5) (vy 4 + (vy 3 + (vy 2 + (vy 0 + vy 1))))
    (fun u hu => by
      have h133 : u ∈ work.drop 133 := by have h' := List.mem_of_mem_take hu; rw [show (168 : Nat) = 133 + 35 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h'
      rw [h6.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h0_4 u h133 (hsub307 168 35 (by decide) u hu)])
    (hy_pres t6 hp6 5 (by decide)) h6.2.2 (by have : P5.length = 35 := (by simp [P5]; omega); rw [this]; omega)
  have hp7 : ∀ u, u ∉ work.take 307 → t7.basis u = s.basis u := fun u hu => (h7.2.1 u (hnot_sub 168 35 (by decide) u hu)).trans (hp6 u hu)
  set t8 := run (addOopPad false (yLimb yReg 6) P5 P6) m8 t7
  have h8 := addOopPad_step false (yLimb yReg 6) P5 P6 (by simp [hyl 6 (by decide), P5]; omega) (by simp [P5, P6]; omega) (Or.inl (by simp [P5]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 168 35 203 35 (Or.inl (by decide))) t7 m8 (vy 6) (vy 5 + (vy 4 + (vy 3 + (vy 2 + (vy 0 + vy 1)))))
    (fun u hu => by
      have h133 : u ∈ work.drop 133 := by have h' := List.mem_of_mem_take hu; rw [show (203 : Nat) = 133 + 70 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h'
      rw [h7.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h6.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu),
          h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h0_4 u h133 (hsub307 203 35 (by decide) u hu)])
    (hy_pres t7 hp7 6 (by decide)) h7.2.2 (by have : P6.length = 35 := (by simp [P6]; omega); rw [this]; omega)
  have hp8 : ∀ u, u ∉ work.take 307 → t8.basis u = s.basis u := fun u hu => (h8.2.1 u (hnot_sub 203 35 (by decide) u hu)).trans (hp7 u hu)
  have ht8_P5 : regValue P5 t8.basis = vy 5 + (vy 4 + (vy 3 + (vy 2 + (vy 0 + vy 1)))) :=
    (regValue_congr _ _ _ (fun u hu => h8.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans h7.2.2
  set t9 := run (addNotOopFwd false (yLimb yReg 3) P5 c6_sh) m9 t8
  have h9 := addNotOopFwd_step (yLimb yReg 3) P5 c6_sh (hyl 3 (by decide)) (by simp [hyl 3 (by decide), P5]; omega) (by simp [P5, c6_sh]; omega) (by simp [P5]; omega)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 168 35 272 35 (Or.inl (by decide))) t8 m9 (vy 3) (vy 5 + (vy 4 + (vy 3 + (vy 2 + (vy 0 + vy 1)))))
    (fun u hu => by
      have h133 : u ∈ work.drop 133 := by have h' := List.mem_of_mem_take hu; rw [show (272 : Nat) = 133 + 139 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h'
      rw [h8.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h7.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu),
          h6.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h0_4 u h133 (hsub307 272 35 (by decide) u hu)])
    (hy_pres t8 hp8 3 (by decide)) ht8_P5 (by have : c6_sh.length = 35 := (by simp [c6_sh]; omega); rw [this]; omega)
  have hp9 : ∀ u, u ∉ work.take 307 → t9.basis u = s.basis u := fun u hu => (h9.2.1 u (hnot_sub 272 35 (by decide) u hu)).trans (hp8 u hu)
  refine ⟨h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))))))), hp9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h9.2.2]; omega⟩
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [h9.2.1 u (work_take_disj hw_nd (by decide) u hu), h8.2.1 u (work_take_disj hw_nd (by decide) u hu), h7.2.1 u (work_take_disj hw_nd (by decide) u hu),
          h6.2.1 u (work_take_disj hw_nd (by decide) u hu), h5.2.1 u (work_take_disj hw_nd (by decide) u hu), h4.2.1 u (work_take_disj hw_nd (by decide) u hu),
          h3.2.1 u (work_take_disj hw_nd (by decide) u hu), h2.2.1 u (work_take_disj hw_nd (by decide) u hu)])).trans ht1_y0c
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h8.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h7.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans ht4_P1
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h8.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h7.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h3.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h8.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h7.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [ht5_P3]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h8.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h7.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu),
          h6.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)])).trans (by rw [h5.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h8.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h7.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h6.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans (by rw [ht8_P5]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => h9.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans (by rw [h8.2.2]; omega)

private theorem yHalf1Erase_correct (yReg work : List Wire) (hy : yReg.length = 256) (hw : 307 ≤ work.length)
    (hnd : (yReg ++ work).Nodup) (s : State) (mE : List Bool)
    (h_y0c : regValue (work.take 32) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32)
    (h_P1 : regValue ((work.drop 32).take 33) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32)
    (h_P2 : regValue ((work.drop 65).take 34) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32)
    (h_P3 : regValue ((work.drop 99).take 34) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32)
    (h_c4 : regValue ((work.drop 238).take 34) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32)
    (h_P4 : regValue ((work.drop 133).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32)
    (h_P5 : regValue ((work.drop 168).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32)
    (h_P6 : regValue ((work.drop 203).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32)
    (h_c6 : regValue ((work.drop 272).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (2 ^ 32 - 1 - (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32)) :
    let sE := run (yHalf1Erase yReg work) mE s
    sE.phase = s.phase ∧ (∀ u ∈ work.take 307, sE.basis u = false) ∧ (∀ u, u ∉ work.take 307 → sE.basis u = s.basis u) := by
  have hy_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yw := disj_of_append hnd
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hvy0 : ∀ k, (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hyl_val0 : ∀ k < 8, regValue (yLimb yReg k) s.basis = (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 := fun k hk => yLimb_val yReg hy k hk s.basis
  obtain ⟨vy, hvy_eq⟩ : ∃ f : Nat → Nat, (fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32) = f := ⟨_, rfl⟩
  have hvy : ∀ k, vy k < 2 ^ 32 := fun k => hvy_eq ▸ hvy0 k
  have hyl_val : ∀ k < 8, regValue (yLimb yReg k) s.basis = vy k := fun k hk => (hyl_val0 k hk).trans (congrFun hvy_eq k)
  have hvy_k : ∀ k, (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 = vy k := fun k => congrFun hvy_eq k
  simp only [hvy_k] at h_y0c h_P1 h_P2 h_P3 h_c4 h_P4 h_P5 h_P6 h_c6
  clear hvy0 hyl_val0 hvy_eq hvy_k
  have hv0 := hvy 0; have hv1 := hvy 1; have hv2 := hvy 2; have hv3 := hvy 3; have hv4 := hvy 4; have hv5 := hvy 5; have hv6 := hvy 6
  set y0Copy := work.take 32; set P1 := (work.drop 32).take 33; set P2 := (work.drop 65).take 34
  set P3 := (work.drop 99).take 34; set P4 := (work.drop 133).take 35; set P5 := (work.drop 168).take 35
  set P6 := (work.drop 203).take 35; set c4 := (work.drop 238).take 34; set c6_sh := (work.drop 272).take 35
  have hsub307 : ∀ a n, a + n ≤ 307 → ∀ u ∈ (work.drop a).take n, u ∈ work.take 307 := fun a n hle u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]
    exact List.mem_iff_getElem.mpr ⟨a + i, by simp; omega, by simp⟩
  have hnot_sub : ∀ a n, a + n ≤ 307 → ∀ u, u ∉ work.take 307 → u ∉ (work.drop a).take n := fun a n hle u hu hm => hu (hsub307 a n hle u hm)
  have hy_pres : ∀ (st : State), (∀ u, u ∉ work.take 307 → st.basis u = s.basis u) → ∀ k < 8, regValue (yLimb yReg k) st.basis = vy k := fun st hst k hk =>
    (regValue_congr _ _ _ (fun u hu => hst u (fun hm => hdisj_yw u (yLimb_sub_mem yReg k u hu) (List.mem_of_mem_take hm)))).trans (hyl_val k hk)
  dsimp only [yHalf1Erase]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, hmE⟩ := run_append9
    (addNotOopRev false (yLimb yReg 3) P5 c6_sh) (eraseOopPad false (yLimb yReg 6) P5 P6)
    (eraseOopPad false (yLimb yReg 5) P4 P5) (eraseOopPad true (yLimb yReg 4) P3 P4)
    (eraseOopPad true (yLimb yReg 3) P1 c4) (eraseOopPad false (yLimb yReg 3) P2 P3)
    (eraseOopPad true (yLimb yReg 2) P1 P2) (eraseOopPad true (yLimb yReg 0) (yLimb yReg 1) P1)
    (copyRegister none (yLimb yReg 0) y0Copy) mE s
  rw [hmE]; clear hmE
  have h1 := addNotOopRev_step (yLimb yReg 3) P5 c6_sh (hyl 3 (by decide)) (by simp [hyl 3 (by decide), P5]; omega) (by simp [P5, c6_sh]; omega) (by simp [P5]; omega)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 168 35 272 35 (Or.inl (by decide))) s e1 (vy 3) (vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5)
    (hyl_val 3 (by decide)) h_P5 h_c6 (by have : c6_sh.length = 35 := (by simp [c6_sh]; omega); rw [this]; omega)
  obtain ⟨u1, hu1⟩ : ∃ u : State, run (addNotOopRev false (yLimb yReg 3) P5 c6_sh) e1 s = u := ⟨_, rfl⟩
  rw [hu1] at h1 ⊢; clear hu1
  have hp1 : ∀ u, u ∉ work.take 307 → u1.basis u = s.basis u := fun u hu => h1.2.2 u (hnot_sub 272 35 (by decide) u hu)
  have h2 := eraseOopPad_step false (yLimb yReg 6) P5 P6 (by simp [hyl 6 (by decide), P5]; omega) (by simp [P5, P6]; omega) (Or.inl (by simp [P5]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 168 35 203 35 (Or.inl (by decide))) u1 e2 (vy 6) (vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5)
    (hy_pres u1 hp1 6 (by decide)) ((regValue_congr _ _ _ (fun u hu => h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans h_P5)
    ((regValue_congr _ _ _ (fun u hu => h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans (by rw [h_P6]; omega))
    (by have : P6.length = 35 := (by simp [P6]; omega); rw [this]; omega)
  obtain ⟨u2, hu2⟩ : ∃ u : State, run (eraseOopPad false (yLimb yReg 6) P5 P6) e2 u1 = u := ⟨_, rfl⟩
  rw [hu2] at h2 ⊢; clear hu2
  have hp2 : ∀ u, u ∉ work.take 307 → u2.basis u = s.basis u := fun u hu => (h2.2.2 u (hnot_sub 203 35 (by decide) u hu)).trans (hp1 u hu)
  have h3 := eraseOopPad_step false (yLimb yReg 5) P4 P5 (by simp [hyl 5 (by decide), P4]; omega) (by simp [P4, P5]; omega) (Or.inl (by simp [P4]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 5 133 35 168 35 (Or.inl (by decide))) u2 e3 (vy 5) (vy 0 + vy 1 + vy 2 + vy 3 + vy 4)
    (hy_pres u2 hp2 5 (by decide))
    ((regValue_congr _ _ _ (fun u hu => (h2.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans h_P4)
    ((regValue_congr _ _ _ (fun u hu => (h2.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans (by rw [h_P5]; omega))
    (by have : P5.length = 35 := (by simp [P5]; omega); rw [this]; omega)
  obtain ⟨u3, hu3⟩ : ∃ u : State, run (eraseOopPad false (yLimb yReg 5) P4 P5) e3 u2 = u := ⟨_, rfl⟩
  rw [hu3] at h3 ⊢; clear hu3
  have hp3 : ∀ u, u ∉ work.take 307 → u3.basis u = s.basis u := fun u hu => (h3.2.2 u (hnot_sub 168 35 (by decide) u hu)).trans (hp2 u hu)
  have hu3_lt168 : ∀ u ∈ work.take 168, u3.basis u = s.basis u := fun u hu => by
    rw [h3.2.2 u (work_take_disj hw_nd (by decide) u hu), h2.2.2 u (work_take_disj hw_nd (by decide) u hu), h1.2.2 u (work_take_disj hw_nd (by decide) u hu)]
  have h4 := eraseOopPad_step true (yLimb yReg 4) P3 P4 (by simp [hyl 4 (by decide), P3]; omega) (by simp [P3, P4]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 4 99 34 133 35 (Or.inl (by decide))) u3 e4 (vy 4) (vy 0 + vy 1 + vy 2 + vy 3)
    (hy_pres u3 hp3 4 (by decide))
    ((regValue_congr _ _ _ (fun u hu => hu3_lt168 u (by dsimp only [P3] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨99 + i, by simp; omega, by simp⟩))).trans h_P3)
    ((regValue_congr _ _ _ (fun u hu => hu3_lt168 u (by dsimp only [P4] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨133 + i, by simp; omega, by simp⟩))).trans (by rw [h_P4]; omega))
    (by have : P4.length = 35 := (by simp [P4]; omega); rw [this]; omega)
  obtain ⟨u4, hu4⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 4) P3 P4) e4 u3 = u := ⟨_, rfl⟩
  rw [hu4] at h4 ⊢; clear hu4
  have hp4 : ∀ u, u ∉ work.take 307 → u4.basis u = s.basis u := fun u hu => (h4.2.2 u (hnot_sub 133 35 (by decide) u hu)).trans (hp3 u hu)
  have h5 := eraseOopPad_step true (yLimb yReg 3) P1 c4 (by simp [hyl 3 (by decide), P1]; omega) (by simp [P1, c4]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 32 33 238 34 (Or.inl (by decide))) u4 e5 (vy 3) (vy 0 + vy 1)
    (hy_pres u4 hp4 3 (by decide))
    ((regValue_congr _ _ _ (fun u hu => (h4.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (hu3_lt168 u (by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨32 + i, by simp; omega, by simp⟩)))).trans h_P1)
    ((regValue_congr _ _ _ (fun u hu => by rw [h4.2.2 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h3.2.2 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h2.2.2 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h_c4]; omega))
    (by have : c4.length = 34 := (by simp [c4]; omega); rw [this]; omega)
  obtain ⟨u5, hu5⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 3) P1 c4) e5 u4 = u := ⟨_, rfl⟩
  rw [hu5] at h5 ⊢; clear hu5
  have hp5 : ∀ u, u ∉ work.take 307 → u5.basis u = s.basis u := fun u hu => (h5.2.2 u (hnot_sub 238 34 (by decide) u hu)).trans (hp4 u hu)
  have hu5_lt133 : ∀ u ∈ work.take 133, u5.basis u = s.basis u := fun u hu => by
    have h168 : u ∈ work.take 168 := by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, Nat.lt_min] at hi; rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
    rw [h5.2.2 u (work_take_disj hw_nd (by decide) u hu), h4.2.2 u (work_take_disj hw_nd (by decide) u hu), hu3_lt168 u h168]
  have h6 := eraseOopPad_step false (yLimb yReg 3) P2 P3 (by simp [hyl 3 (by decide), P2]; omega) (by simp [P2, P3]; omega) (Or.inl (by simp [P2]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 65 34 99 34 (Or.inl (by decide))) u5 e6 (vy 3) (vy 0 + vy 1 + vy 2)
    (hy_pres u5 hp5 3 (by decide))
    ((regValue_congr _ _ _ (fun u hu => hu5_lt133 u (by dsimp only [P2] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨65 + i, by simp; omega, by simp⟩))).trans h_P2)
    ((regValue_congr _ _ _ (fun u hu => hu5_lt133 u (by dsimp only [P3] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨99 + i, by simp; omega, by simp⟩))).trans (by rw [h_P3]; omega))
    (by have : P3.length = 34 := (by simp [P3]; omega); rw [this]; omega)
  obtain ⟨u6, hu6⟩ : ∃ u : State, run (eraseOopPad false (yLimb yReg 3) P2 P3) e6 u5 = u := ⟨_, rfl⟩
  rw [hu6] at h6 ⊢; clear hu6
  have hp6 : ∀ u, u ∉ work.take 307 → u6.basis u = s.basis u := fun u hu => (h6.2.2 u (hnot_sub 99 34 (by decide) u hu)).trans (hp5 u hu)
  have hu6_lt99 : ∀ u ∈ work.take 99, u6.basis u = s.basis u := fun u hu => by
    have h133 : u ∈ work.take 133 := by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, Nat.lt_min] at hi; rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
    rw [h6.2.2 u (work_take_disj hw_nd (by decide) u hu), hu5_lt133 u h133]
  have h7 := eraseOopPad_step true (yLimb yReg 2) P1 P2 (by simp [hyl 2 (by decide), P1]; omega) (by simp [P1, P2]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 2 32 33 65 34 (Or.inl (by decide))) u6 e7 (vy 2) (vy 0 + vy 1)
    (hy_pres u6 hp6 2 (by decide))
    ((regValue_congr _ _ _ (fun u hu => hu6_lt99 u (by dsimp only [P1] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨32 + i, by simp; omega, by simp⟩))).trans h_P1)
    ((regValue_congr _ _ _ (fun u hu => hu6_lt99 u (by dsimp only [P2] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨65 + i, by simp; omega, by simp⟩))).trans (by rw [h_P2]; omega))
    (by have : P2.length = 34 := (by simp [P2]; omega); rw [this]; omega)
  obtain ⟨u7, hu7⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 2) P1 P2) e7 u6 = u := ⟨_, rfl⟩
  rw [hu7] at h7 ⊢; clear hu7
  have hp7 : ∀ u, u ∉ work.take 307 → u7.basis u = s.basis u := fun u hu => (h7.2.2 u (hnot_sub 65 34 (by decide) u hu)).trans (hp6 u hu)
  have hu7_lt65 : ∀ u ∈ work.take 65, u7.basis u = s.basis u := fun u hu => by
    have h99 : u ∈ work.take 99 := by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, Nat.lt_min] at hi; rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
    rw [h7.2.2 u (work_take_disj hw_nd (by decide) u hu), hu6_lt99 u h99]
  have h8 := eraseOopPad_step true (yLimb yReg 0) (yLimb yReg 1) P1 (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [P1, hyl 1 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 0 1 32 33 (by decide) (by decide) (by decide)) u7 e8 (vy 0) (vy 1)
    (hy_pres u7 hp7 0 (by decide)) (hy_pres u7 hp7 1 (by decide))
    ((regValue_congr _ _ _ (fun u hu => hu7_lt65 u (by dsimp only [P1] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨32 + i, by simp; omega, by simp⟩))).trans h_P1)
    (by have : P1.length = 33 := (by simp [P1]; omega); rw [this]; omega)
  obtain ⟨u8, hu8⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 0) (yLimb yReg 1) P1) e8 u7 = u := ⟨_, rfl⟩
  rw [hu8] at h8 ⊢; clear hu8
  have hp8 : ∀ u, u ∉ work.take 307 → u8.basis u = s.basis u := fun u hu => (h8.2.2 u (hnot_sub 32 33 (by decide) u hu)).trans (hp7 u hu)
  have hnd_cp : (yLimb yReg 0 ++ y0Copy).Nodup := nodup_append2 (yLimb_nodup yReg hy_nd 0) (hw_nd.sublist (List.take_sublist 32 _)) (fun u hu hm => hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (List.mem_of_mem_take hm))
  have h9 := copyRegister_none_uncompute (yLimb yReg 0) y0Copy (by simp [y0Copy, hyl 0 (by decide)]; omega) hnd_cp u8 e9 (by
    rw [regValue_congr y0Copy _ _ (fun u hu => (h8.2.2 u (work_take_disj hw_nd (by decide) u hu)).trans (hu7_lt65 u (by dsimp only [y0Copy] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, Nat.lt_min] at hi; rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))),
        h_y0c, hy_pres u8 hp8 0 (by decide)])
  obtain ⟨u9, hu9⟩ : ∃ u : State, run (copyRegister none (yLimb yReg 0) y0Copy) e9 u8 = u := ⟨_, rfl⟩
  rw [hu9] at h9 ⊢; clear hu9
  have hp9 : ∀ u, u ∉ work.take 307 → u9.basis u = s.basis u := fun u hu => (h9.2.1 u (fun hm => hnot_sub 0 32 (by decide) u hu (by simpa using hm))).trans (hp8 u hu)
  refine ⟨h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))))))), fun u hu => ?_, hp9⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  simp only [List.length_take, Nat.lt_min] at hk
  rw [List.getElem_take]
  have hmem_sl : ∀ a n, a ≤ k → k < a + n → work[k]'(by omega) ∈ (work.drop a).take n := fun a n h1' h2' =>
    List.mem_iff_getElem.mpr ⟨k - a, by simp; omega, by simp [show a + (k - a) = k by omega]⟩
  have hnmem_sl : ∀ a n, k < a ∨ a + n ≤ k → work[k]'(by omega) ∉ (work.drop a).take n := fun a n hout hm => by
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hj; simp only [List.getElem_take, List.getElem_drop] at he
    have := (List.Nodup.getElem_inj_iff hw_nd).mp he; omega
  have hnmem_tk : ∀ n, n ≤ k → work[k]'(by omega) ∉ work.take n := fun n hout hm => by
    have : work[k]'(by omega) ∈ (work.drop 0).take n := by simpa using hm
    exact hnmem_sl 0 n (Or.inr (by omega)) this
  by_cases h0 : k < 32
  · exact h9.2.2 _ (List.mem_iff_getElem.mpr ⟨k, by simp [y0Copy]; omega, by simp [y0Copy]⟩)
  · rw [h9.2.1 _ (hnmem_tk 32 (by omega))]
    by_cases h1' : k < 65
    · exact h8.2.1 _ (hmem_sl 32 33 (by omega) h1')
    · rw [h8.2.2 _ (hnmem_sl 32 33 (Or.inr (by omega)))]
      by_cases h2' : k < 99
      · exact h7.2.1 _ (hmem_sl 65 34 (by omega) h2')
      · rw [h7.2.2 _ (hnmem_sl 65 34 (Or.inr (by omega)))]
        by_cases h3' : k < 133
        · exact h6.2.1 _ (hmem_sl 99 34 (by omega) h3')
        · rw [h6.2.2 _ (hnmem_sl 99 34 (Or.inr (by omega)))]
          by_cases h4' : 238 ≤ k ∧ k < 272
          · exact h5.2.1 _ (hmem_sl 238 34 h4'.1 h4'.2)
          · rw [h5.2.2 _ (hnmem_sl 238 34 (by omega))]
            by_cases h5' : k < 168
            · exact h4.2.1 _ (hmem_sl 133 35 (by omega) h5')
            · rw [h4.2.2 _ (hnmem_sl 133 35 (Or.inr (by omega)))]
              by_cases h6' : k < 203
              · exact h3.2.1 _ (hmem_sl 168 35 (by omega) h6')
              · rw [h3.2.2 _ (hnmem_sl 168 35 (Or.inr (by omega)))]
                by_cases h7' : k < 238
                · exact h2.2.1 _ (hmem_sl 203 35 (by omega) h7')
                · rw [h2.2.2 _ (hnmem_sl 203 35 (Or.inr (by omega)))]
                  exact h1.2.1 _ (hmem_sl 272 35 (by omega) (by omega))

theorem yHalf1OptProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodYHalf1Opt g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (yHalf1OptProg g yReg view work) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    let y : Nat → ECDSAAdd.Fp := fun k => (((regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 : Nat) : ECDSAAdd.Fp)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) -
        (y 0 + B * y 0 + B ^ 2 * (y 0 + y 1 + y 2) + B ^ 3 * (y 0 + y 1 + y 3) +
         B ^ 4 * (y 0 + y 1 + y 2 + y 3 + y 4) +
         B ^ 5 * (y 0 + y 1 + y 2 + y 4 + y 5 + (B - 1)) +
         B ^ 6 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6)) := by
  have hyv_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yv_w := disj_of_append hnd
  have hy_nd := nodup_of_append_left hyv_nd
  have hdisj_yw : ∀ u ∈ yReg, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_left _ hu)
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_right _ hu)
  have hnd_yw : (yReg ++ work).Nodup := nodup_append2 hy_nd hw_nd hdisj_yw
  have hyl0 : (yLimb yReg 0).length = 32 := yLimb_len yReg hy 0 (by decide)
  set vy : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
  have hvy3 : vy 3 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  set y0Copy := work.take 32; set P2 := (work.drop 65).take 34; set P4 := (work.drop 133).take 35
  set P6 := (work.drop 203).take 35; set c4 := (work.drop 238).take 34; set c6_sh := (work.drop 272).take 35
  set car := (work.drop 307).take (223 + g)
  dsimp only [yHalf1OptProg]
  obtain ⟨mC, mF, mE, hm_top⟩ := run_append3 (yHalf1Compute yReg work) (foldSubListPad0 g view car (yHalf1Items (yLimb yReg 0) work)) (yHalf1Erase yReg work) mBits s
  rw [hm_top]
  set sC := run (yHalf1Compute yReg work) mC s
  have hC := yHalf1Compute_correct yReg work hy (by omega) hnd_yw s mC (fun u hu => hw0 u (List.mem_of_mem_take hu))
  have hsC_v : regValue view sC.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => hC.2.1 u (fun hm => hdisj_vw u hu (List.mem_of_mem_take hm)))
  have hsC_car : ∀ u ∈ car, sC.basis u = false := fun u hu => (hC.2.1 u (fun hm => work_take_disj hw_nd (by decide) u hm hu)).trans (hw0 u (slice_sub 307 (223 + g) u hu))
  have hsC_y0 : regValue (yLimb yReg 0) sC.basis = vy 0 :=
    (regValue_congr _ _ _ (fun u hu => hC.2.1 u (fun hm => hdisj_yw u (yLimb_sub_mem yReg 0 u hu) (List.mem_of_mem_take hm)))).trans (yLimb_val yReg hy 0 (by decide) s.basis)
  have hitems_eq : (yHalf1Items (yLimb yReg 0) work).map (fun p => (p.1, p.2.length, regValue p.2 sC.basis)) = yHalf1SpecItems (regValue yReg s.basis) := by
    have hl_y0c : y0Copy.length = 32 := by simp [y0Copy]; omega
    have hl_P2t : (P2.take 32).length = 32 := by simp [P2]; omega
    have hl_c4t : (c4.take 32).length = 32 := by simp [c4]; omega
    have hl_P4t : (P4.take 32).length = 32 := by simp [P4]; omega
    have hl_c6t : (c6_sh.take 32).length = 32 := by simp [c6_sh]; omega
    have hl_P6t : (P6.take 32).length = 32 := by simp [P6]; omega
    have hbase_v : regValue (yLimb yReg 0 ++ y0Copy ++ P2.take 32 ++ c4.take 32 ++ P4.take 32 ++ c6_sh.take 32 ++ P6.take 32) sC.basis =
        vy 0 + 2 ^ 32 * (vy 0 + 2 ^ 32 * ((vy 0 + vy 1 + vy 2) % 2 ^ 32 + 2 ^ 32 * ((vy 0 + vy 1 + vy 3) % 2 ^ 32 +
        2 ^ 32 * ((vy 0 + vy 1 + vy 2 + vy 3 + vy 4) % 2 ^ 32 + 2 ^ 32 * ((vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + (2 ^ 32 - 1 - vy 3)) % 2 ^ 32 +
        2 ^ 32 * ((vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + vy 6) % 2 ^ 32)))))) := by
      simp only [regValue_append, List.length_append, hyl0, hl_y0c, hl_P2t, hl_c4t, hl_P4t, hl_c6t, hl_P6t]
      rw [hsC_y0, hC.2.2.1, regValue_take_eq P2 32 (by simp [P2]; omega), regValue_take_eq c4 32 (by simp [c4]; omega),
          regValue_take_eq P4 32 (by simp [P4]; omega), regValue_take_eq c6_sh 32 (by simp [c6_sh]; omega), regValue_take_eq P6 32 (by simp [P6]; omega),
          hC.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2, hC.2.2.2.2.2.2.2.2.2.1]
      ring
    have hd_P2 : regValue (P2.drop 32) sC.basis = (vy 0 + vy 1 + vy 2) / 2 ^ 32 := by rw [regValue_drop_eq P2 32 (by simp [P2]; omega), hC.2.2.2.2.1]
    have hd_c4 : regValue (c4.drop 32) sC.basis = (vy 0 + vy 1 + vy 3) / 2 ^ 32 := by rw [regValue_drop_eq c4 32 (by simp [c4]; omega), hC.2.2.2.2.2.2.1]
    have hd_P4 : regValue (P4.drop 32) sC.basis = (vy 0 + vy 1 + vy 2 + vy 3 + vy 4) / 2 ^ 32 := by rw [regValue_drop_eq P4 32 (by simp [P4]; omega), hC.2.2.2.2.2.2.2.1]
    have hd_c6 : regValue (c6_sh.drop 32) sC.basis = (vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + (2 ^ 32 - 1 - vy 3)) / 2 ^ 32 := by rw [regValue_drop_eq c6_sh 32 (by simp [c6_sh]; omega), hC.2.2.2.2.2.2.2.2.2.2]
    have hd_P6 : regValue (P6.drop 32) sC.basis = (vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + vy 6) / 2 ^ 32 := by rw [regValue_drop_eq P6 32 (by simp [P6]; omega), hC.2.2.2.2.2.2.2.2.2.1]
    simp only [yHalf1Items, yHalf1SpecItems, List.map_cons, List.map_nil]
    have hl_base : (yLimb yReg 0 ++ y0Copy ++ P2.take 32 ++ c4.take 32 ++ P4.take 32 ++ c6_sh.take 32 ++ P6.take 32).length = 224 := by
      simp only [List.length_append, hyl0, hl_y0c, hl_P2t, hl_c4t, hl_P4t, hl_c6t, hl_P6t]
    have hP2d : (P2.drop 32).length = 2 := by simp [P2]; omega
    have hc4d : (c4.drop 32).length = 2 := by simp [c4]; omega
    have hP4d : (P4.drop 32).length = 3 := by simp [P4]; omega
    have hc6d : (c6_sh.drop 32).length = 3 := by simp [c6_sh]; omega
    have hP6d : (P6.drop 32).length = 3 := by simp [P6]; omega
    dsimp only [vy] at hbase_v hd_P2 hd_c4 hd_P4 hd_c6 hd_P6
    rw [hl_base, hbase_v, hP2d, hd_P2, hc4d, hd_c4, hP4d, hd_P4, hc6d, hd_c6, hP6d, hd_P6]
  set sF := run (foldSubListPad0 g view car (yHalf1Items (yLimb yReg 0) work)) mF sC
  have hF := foldSubListPad0_correct g (by omega) view car hv (yHalf1Items (yLimb yReg 0) work) (yHalf1_items_nodup g hg27 yReg view work hy hw hnd)
    sC mF hsC_car (by rw [hsC_v]; exact hv_lt) (by rw [hitems_eq, hsC_v]; exact hgood)
  have hsf_y : regValue yReg sF.basis = regValue yReg s.basis :=
    regValue_congr _ _ _ (fun u hu => (hF.2.1 u (disj_of_append hyv_nd u hu)).trans (hC.2.1 u (fun hm => hdisj_yw u hu (List.mem_of_mem_take hm))))
  have hsf_w : ∀ (R : List Wire), (∀ u ∈ R, u ∈ work) → regValue R sF.basis = regValue R sC.basis := fun R hR =>
    regValue_congr _ _ _ (fun u hu => hF.2.1 u (fun hm => hdisj_vw u hm (hR u hu)))
  set sE := run (yHalf1Erase yReg work) mE sF
  have hE := yHalf1Erase_correct yReg work hy (by omega) hnd_yw sF mE
    (by rw [hsf_w _ (fun _ h => List.mem_of_mem_take h), hsf_y]; exact hC.2.2.1)
    (by rw [hsf_w _ (slice_sub 32 33), hsf_y]; exact hC.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 65 34), hsf_y]; exact hC.2.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 99 34), hsf_y]; exact hC.2.2.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 238 34), hsf_y]; exact hC.2.2.2.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 133 35), hsf_y]; exact hC.2.2.2.2.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 168 35), hsf_y]; exact hC.2.2.2.2.2.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 203 35), hsf_y]; exact hC.2.2.2.2.2.2.2.2.2.1)
    (by rw [hsf_w _ (slice_sub 272 35), hsf_y]; exact hC.2.2.2.2.2.2.2.2.2.2)
  have hsE_v : regValue view sE.basis = regValue view sF.basis := regValue_congr _ _ _ (fun u hu => hE.2.2 u (fun hm => hdisj_vw u hu (List.mem_of_mem_take hm)))
  refine ⟨hE.1.trans (hF.1.trans hC.1), fun u hu => ?_, by rw [hsE_v]; exact hF.2.2.1, ?_⟩
  · by_cases hm : u ∈ work.take 307
    · rw [hE.2.1 u hm, hw0 u (List.mem_of_mem_take hm)]
    · rw [hE.2.2 u hm, hF.2.1 u hu, hC.2.1 u hm]
  · rw [hsE_v, hF.2.2.2, hitems_eq, hsC_v]
    set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    have hsplit : ∀ n : Nat, ((n % 2 ^ 32 : Nat) : ECDSAAdd.Fp) + B * ((n / 2 ^ 32 : Nat) : ECDSAAdd.Fp) = (n : ECDSAAdd.Fp) := fun n => by
      have := Nat.div_add_mod n (2 ^ 32); have h := congrArg (fun k : Nat => (k : ECDSAAdd.Fp)) this
      simp only [Nat.cast_add, Nat.cast_mul] at h; rw [show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl] at h; linear_combination h
    have h96 : ((2 ^ 96 : Nat) : ECDSAAdd.Fp) = B ^ 3 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h128 : ((2 ^ 128 : Nat) : ECDSAAdd.Fp) = B ^ 4 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h160 : ((2 ^ 160 : Nat) : ECDSAAdd.Fp) = B ^ 5 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h192 : ((2 ^ 192 : Nat) : ECDSAAdd.Fp) = B ^ 6 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h224 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have hc6_sub : ((2 ^ 32 - 1 - vy 3 : Nat) : ECDSAAdd.Fp) = B - 1 - (vy 3 : ECDSAAdd.Fp) := by
      have h1 : (2 ^ 32 - 1 - vy 3) + 1 + vy 3 = 2 ^ 32 := by omega
      have h2 := congrArg (fun k : Nat => (k : ECDSAAdd.Fp)) h1
      simp only [Nat.cast_add, Nat.cast_one] at h2; rw [show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl] at h2; linear_combination h2
    simp only [yHalf1SpecItems, foldSubListDelta, pow_zero, Nat.cast_one, one_mul, add_zero, h96, h128, h160, h192, h224,
      Nat.cast_add, Nat.cast_mul, show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl]
    dsimp only [vy] at hc6_sub ⊢
    have hsp2 := hsplit ((regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32)
    have hsp3 := hsplit ((regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32)
    have hsp4 := hsplit ((regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32)
    have hsp5 := hsplit ((regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (2 ^ 32 - 1 - (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32))
    have hsp6 := hsplit ((regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32)
    simp only [Nat.cast_add] at hsp2 hsp3 hsp4 hsp5 hsp6
    linear_combination -B ^ 2 * hsp2 - B ^ 3 * hsp3 - B ^ 4 * hsp4 - B ^ 5 * hsp5 - B ^ 6 * hsp6 - B ^ 5 * hc6_sub

attribute [local irreducible] yHalf1Compute yHalf1Erase yHalf1OptProg

-- ---- `yHalf2LeafSeq35OptProg` (Frame 7 linear-Y + `leafSeq35` + `B*y7`: `1394 + 8 * g` Tof, `badMult = 8`, ≤786w) ----

def yHalf2Items (work : List Wire) : List (Nat × List Wire) :=
  let S1 := (work.drop 35).take 35
  let c12 := (work.drop 103).take 34
  let c13 := (work.drop 137).take 34
  let S3 := (work.drop 205).take 35
  let c10_sh := (work.drop 275).take 35
  let c8_full := (work.drop 345).take 36
  let base192 := c8_full.take 32 ++ S1.take 32 ++ c10_sh.take 32 ++ S3.take 32 ++ c12.take 32 ++ c13.take 32
  [(32, base192), (64, c8_full.drop 32), (96, S1.drop 32), (128, c10_sh.drop 32), (160, S3.drop 32), (192, c12.drop 32), (224, c13.drop 32)]

def yHalf2SpecItems (Yval : Nat) : List (Nat × Nat × Nat) :=
  let y : Nat → Nat := fun k => (Yval / 2 ^ (32 * k)) % 2 ^ 32
  let s57 := y 5 + y 7
  let c12 := s57 + y 4
  let c13 := s57 + y 6
  let S4 := c12 + y 6
  let S3 := S4 + y 3
  let S2 := S3 + y 2
  let S1 := S2 + y 1
  let P7 := S1 + y 0
  let c10_sh := S2 + (2 ^ 32 - 1 - y 5)
  let c8_full := P7 + (2 ^ 32 - 1 - y 4) + y 7
  let base192 := c8_full % 2 ^ 32 + 2 ^ 32 * (S1 % 2 ^ 32 + 2 ^ 32 * (c10_sh % 2 ^ 32 + 2 ^ 32 * (S3 % 2 ^ 32 + 2 ^ 32 * (c12 % 2 ^ 32 + 2 ^ 32 * (c13 % 2 ^ 32)))))
  [(32, 192, base192), (64, 4, c8_full / 2 ^ 32), (96, 3, S1 / 2 ^ 32), (128, 3, c10_sh / 2 ^ 32), (160, 3, S3 / 2 ^ 32), (192, 2, c12 / 2 ^ 32), (224, 2, c13 / 2 ^ 32)]

def GoodYHalf2LeafSeq35Opt (g Yval : Nat) (v : ECDSAAdd.Fp) : Prop :=
  let y : Nat → Nat := fun k => (Yval / 2 ^ (32 * k)) % 2 ^ 32
  let P7 : Nat := y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7
  let pa35 : Nat := (ptriVal 35 (P7 : Int)).toNat / 2
  let v1 := v - foldSubListDelta (yHalf2SpecItems Yval)
  foldSubListGood g v (yHalf2SpecItems Yval) ∧
  GoodFold false 1 68 g pa35 v1.val

theorem goodYHalf2LeafSeq35Opt_bad_card (g Yval : Nat) (hg27 : g ≤ 27) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodYHalf2LeafSeq35Opt g Yval v)).card ≤ 8 * 2 ^ (256 - g) := by
  set y : Nat → Nat := fun k => (Yval / 2 ^ (32 * k)) % 2 ^ 32
  have hlt : ∀ k, y k < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hy0 := hlt 0; have hy1 := hlt 1; have hy2 := hlt 2; have hy3 := hlt 3
  have hy4 := hlt 4; have hy5 := hlt 5; have hy6 := hlt 6; have hy7 := hlt 7
  set P7 : Nat := y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7
  have hP7 : P7 < 2 ^ 35 := by omega
  have hpb := ptri_bounds (m := 35) (by decide) (Int.natCast_nonneg P7) (by exact_mod_cast hP7)
  set pa35 : Nat := (ptriVal 35 (P7 : Int)).toNat / 2
  have hpa35 : pa35 < 2 ^ 68 := by omega
  set d0 : ECDSAAdd.Fp := foldSubListDelta (yHalf2SpecItems Yval)
  let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldSubListGood g v (yHalf2SpecItems Yval))
  let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold false 1 68 g pa35 (v - d0).val)
  have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodYHalf2LeafSeq35Opt g Yval v) ⊆ B1 ∪ B2 := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, GoodYHalf2LeafSeq35Opt, not_and_or] at hv ⊢; exact hv
  have h1 : B1.card ≤ 7 * 2 ^ (256 - g) := by
    dsimp only [y] at hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7
    have h := foldSubList_bad_card g (yHalf2SpecItems Yval) (by
      intro it hit; simp only [yHalf2SpecItems, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; refine ⟨?_, by omega⟩)
      · have : ∀ a0 a1 a2 a3 a4 a5 : Nat, a0 < 2 ^ 32 → a1 < 2 ^ 32 → a2 < 2 ^ 32 → a3 < 2 ^ 32 → a4 < 2 ^ 32 → a5 < 2 ^ 32 →
            a0 + 2 ^ 32 * (a1 + 2 ^ 32 * (a2 + 2 ^ 32 * (a3 + 2 ^ 32 * (a4 + 2 ^ 32 * a5)))) < 2 ^ 192 := by
          intro a0 a1 a2 a3 a4 a5 h0 h1 h2 h3 h4 h5; omega
        exact this _ _ _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.mod_lt _ (Nat.two_pow_pos 32))
          (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.mod_lt _ (Nat.two_pow_pos 32))
          (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Nat.mod_lt _ (Nat.two_pow_pos 32))
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega)
    simpa [B1, yHalf2SpecItems] using h
  have h2 : B2.card ≤ 2 ^ (256 - g) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v - d0) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ h => sub_left_inj.mp h
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v - d0) (B2 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodFold false 1 68 g pa35 z.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by simpa using goodFold_bad_card false 1 68 g pa35 hpa35 (by omega))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (Nat.add_le_add h1 h2))
  omega

def yHalf2P1Compute (yReg work : List Wire) : Program :=
  let y0 := yLimb yReg 0; let y1 := yLimb yReg 1; let y2 := yLimb yReg 2; let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4; let y5 := yLimb yReg 5; let y6 := yLimb yReg 6; let y7 := yLimb yReg 7
  let xBuf := work.take 35
  let S1 := (work.drop 35).take 35
  let s57 := (work.drop 70).take 33
  let c12 := (work.drop 103).take 34
  let c13 := (work.drop 137).take 34
  let S4 := (work.drop 171).take 34
  let S3 := (work.drop 205).take 35
  let S2 := (work.drop 240).take 35
  let c10_sh := (work.drop 275).take 35
  let c8_sh := (work.drop 310).take 35
  let c8_full := (work.drop 345).take 36
  addOopPad true y5 y7 s57 ++
  addOopPad true y4 s57 c12 ++
  addOopPad true y6 s57 c13 ++
  addOopPad false y6 c12 S4 ++
  addOopPad true y3 S4 S3 ++
  addOopPad false y2 S3 S2 ++
  addOopPad false y1 S2 S1 ++
  addOopPad false y0 S1 xBuf ++
  addNotOopFwd false y5 S2 c10_sh ++
  addNotOopFwd false y4 xBuf c8_sh ++
  addOopPad true y7 c8_sh c8_full

def yHalf2P1EraseAll (yReg work : List Wire) : Program :=
  let y1 := yLimb yReg 1; let y2 := yLimb yReg 2; let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4; let y5 := yLimb yReg 5; let y6 := yLimb yReg 6; let y7 := yLimb yReg 7
  let xBuf := work.take 35
  let S1 := (work.drop 35).take 35
  let s57 := (work.drop 70).take 33
  let c12 := (work.drop 103).take 34
  let c13 := (work.drop 137).take 34
  let S4 := (work.drop 171).take 34
  let S3 := (work.drop 205).take 35
  let S2 := (work.drop 240).take 35
  let c10_sh := (work.drop 275).take 35
  let c8_sh := (work.drop 310).take 35
  let c8_full := (work.drop 345).take 36
  eraseOopPad true y7 c8_sh c8_full ++
  addNotOopRev false y4 xBuf c8_sh ++
  addNotOopRev false y5 S2 c10_sh ++
  eraseOopPad false y1 S2 S1 ++
  eraseOopPad false y2 S3 S2 ++
  eraseOopPad true y3 S4 S3 ++
  eraseOopPad false y6 c12 S4 ++
  eraseOopPad true y6 s57 c13 ++
  eraseOopPad true y4 s57 c12 ++
  eraseOopPad true y5 y7 s57

def yHalf2Phase2Prog (g : Nat) (view work : List Wire) : Program :=
  let xBuf := work.take 35
  let prodAct := (work.drop 35).take 68
  let leafHold := (work.drop 103).take 561
  let scratch2 := work.drop 664
  let z0 := scratch2.getD 0 0
  ptriLeafFwd z0 xBuf prodAct leafHold ++
  foldWindowedPad0 false 1 68 g prodAct view (scratch2.take (67 + g)) ++
  ptriLeafRev z0 xBuf prodAct leafHold

def yHalf2Phase3Fwd (yReg work : List Wire) : Program :=
  let y0 := yLimb yReg 0; let y1 := yLimb yReg 1; let y2 := yLimb yReg 2; let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4; let y5 := yLimb yReg 5; let y6 := yLimb yReg 6; let y7 := yLimb yReg 7
  let t01 := (work.drop 35).take 33
  let t23 := (work.drop 68).take 33
  let t45 := (work.drop 101).take 33
  let t67 := (work.drop 134).take 33
  let t03 := (work.drop 167).take 34
  let t47 := (work.drop 201).take 34
  addOopPad true y0 y1 t01 ++
  addOopPad true y2 y3 t23 ++
  addOopPad true y4 y5 t45 ++
  addOopPad true y6 y7 t67 ++
  addOopPad true t01 t23 t03 ++
  addOopPad true t45 t67 t47

def yHalf2Phase3Rev (yReg work : List Wire) : Program :=
  let y0 := yLimb yReg 0; let y1 := yLimb yReg 1; let y2 := yLimb yReg 2; let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4; let y5 := yLimb yReg 5; let y6 := yLimb yReg 6; let y7 := yLimb yReg 7
  let xBuf := work.take 35
  let t01 := (work.drop 35).take 33
  let t23 := (work.drop 68).take 33
  let t45 := (work.drop 101).take 33
  let t67 := (work.drop 134).take 33
  let t03 := (work.drop 167).take 34
  let t47 := (work.drop 201).take 34
  eraseOopPad true t03 t47 xBuf ++
  eraseOopPad true t45 t67 t47 ++
  eraseOopPad true t01 t23 t03 ++
  eraseOopPad true y6 y7 t67 ++
  eraseOopPad true y4 y5 t45 ++
  eraseOopPad true y2 y3 t23 ++
  eraseOopPad true y0 y1 t01

def yHalf2Phase3Prog (yReg work : List Wire) : Program :=
  yHalf2Phase3Fwd yReg work ++ yHalf2Phase3Rev yReg work

def yHalf2LeafSeq35OptProg (g : Nat) (yReg view work : List Wire) : Program :=
  yHalf2P1Compute yReg work ++
  foldSubListPad0 g view ((work.drop 381).take (191 + g)) (yHalf2Items work) ++
  yHalf2P1EraseAll yReg work ++
  yHalf2Phase2Prog g view work ++
  yHalf2Phase3Prog yReg work

theorem yHalf2LeafSeq35OptProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 787 ≤ work.length) :
    toffoliCount (yHalf2LeafSeq35OptProg g yReg view work) = 1394 + 8 * g ∧
    measurementCount (yHalf2LeafSeq35OptProg g yReg view work) = 1394 + 8 * g := by
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hc1 := addOopPad_counts true (yLimb yReg 5) (yLimb yReg 7) ((work.drop 70).take 33) (by simp [hyl 5 (by decide), hyl 7 (by decide)]) (by simp [hyl 7 (by decide)]; omega) (Or.inr rfl)
  have hc2 := addOopPad_counts true (yLimb yReg 4) ((work.drop 70).take 33) ((work.drop 103).take 34) (by simp [hyl 4 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have hc3 := addOopPad_counts true (yLimb yReg 6) ((work.drop 70).take 33) ((work.drop 137).take 34) (by simp [hyl 6 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have hc4 := addOopPad_counts false (yLimb yReg 6) ((work.drop 103).take 34) ((work.drop 171).take 34) (by simp [hyl 6 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hc5 := addOopPad_counts true (yLimb yReg 3) ((work.drop 171).take 34) ((work.drop 205).take 35) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have hc6 := addOopPad_counts false (yLimb yReg 2) ((work.drop 205).take 35) ((work.drop 240).take 35) (by simp [hyl 2 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hc7 := addOopPad_counts false (yLimb yReg 1) ((work.drop 240).take 35) ((work.drop 35).take 35) (by simp [hyl 1 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hc8 := addOopPad_counts false (yLimb yReg 0) ((work.drop 35).take 35) (work.take 35) (by simp [hyl 0 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hc9 := addNotOopFwd_counts false (yLimb yReg 5) ((work.drop 240).take 35) ((work.drop 275).take 35) (by simp [hyl 5 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hc10 := addNotOopFwd_counts false (yLimb yReg 4) (work.take 35) ((work.drop 310).take 35) (by simp [hyl 4 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have hc11 := addOopPad_counts true (yLimb yReg 7) ((work.drop 310).take 35) ((work.drop 345).take 36) (by simp [hyl 7 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have hfl := foldSubListPad0_counts g (by omega) view ((work.drop 381).take (191 + g)) hv (yHalf2Items work) (by
    intro p hp; simp only [yHalf2Items, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
  have hfl_tof : foldSubListTof g (yHalf2Items work) = 202 + 7 * g := by
    simp only [yHalf2Items, foldSubListTof, List.length_append, List.length_take, List.length_drop]; omega
  have he1 := eraseOopPad_counts true (yLimb yReg 7) ((work.drop 310).take 35) ((work.drop 345).take 36) (by simp [hyl 7 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he2 := addNotOopRev_counts false (yLimb yReg 4) (work.take 35) ((work.drop 310).take 35) (by simp [hyl 4 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he3 := addNotOopRev_counts false (yLimb yReg 5) ((work.drop 240).take 35) ((work.drop 275).take 35) (by simp [hyl 5 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he4 := eraseOopPad_counts false (yLimb yReg 1) ((work.drop 240).take 35) ((work.drop 35).take 35) (by simp [hyl 1 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he5 := eraseOopPad_counts false (yLimb yReg 2) ((work.drop 205).take 35) ((work.drop 240).take 35) (by simp [hyl 2 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he6 := eraseOopPad_counts true (yLimb yReg 3) ((work.drop 171).take 34) ((work.drop 205).take 35) (by simp [hyl 3 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he7 := eraseOopPad_counts false (yLimb yReg 6) ((work.drop 103).take 34) ((work.drop 171).take 34) (by simp [hyl 6 (by decide)]; omega) (by simp; omega) (Or.inl (by simp; omega))
  have he8 := eraseOopPad_counts true (yLimb yReg 6) ((work.drop 70).take 33) ((work.drop 137).take 34) (by simp [hyl 6 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he9 := eraseOopPad_counts true (yLimb yReg 4) ((work.drop 70).take 33) ((work.drop 103).take 34) (by simp [hyl 4 (by decide)]; omega) (by simp; omega) (Or.inr rfl)
  have he10 := eraseOopPad_counts true (yLimb yReg 5) (yLimb yReg 7) ((work.drop 70).take 33) (by simp [hyl 5 (by decide), hyl 7 (by decide)]) (by simp [hyl 7 (by decide)]; omega) (Or.inr rfl)
  have h35 : min 35 work.length = 35 := Nat.min_eq_left (by omega)
  have hp1 := ptriLeafFwd_counts ((work.drop 664).getD 0 0) (work.take 35) ((work.drop 35).take 68) ((work.drop 103).take 561) (by simp [h35]) (by simp [h35]; omega) (by simp [h35]; omega)
  have hp2 := foldWindowedPad0_counts false 1 68 g ((work.drop 35).take 68) view ((work.drop 664).take (67 + g)) (by decide) (by simp; omega) (by omega) hv (by omega) (by simp; omega)
  have hp3 := ptriLeafRev_counts ((work.drop 664).getD 0 0) (work.take 35) ((work.drop 35).take 68) ((work.drop 103).take 561) (by simp [h35]) (by simp [h35]; omega) (by simp [h35]; omega)
  have hf1 := addOopPad_counts true (yLimb yReg 0) (yLimb yReg 1) ((work.drop 35).take 33) (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [hyl 1 (by decide)]; omega) (Or.inr rfl)
  have hf2 := addOopPad_counts true (yLimb yReg 2) (yLimb yReg 3) ((work.drop 68).take 33) (by simp [hyl 2 (by decide), hyl 3 (by decide)]) (by simp [hyl 3 (by decide)]; omega) (Or.inr rfl)
  have hf3 := addOopPad_counts true (yLimb yReg 4) (yLimb yReg 5) ((work.drop 101).take 33) (by simp [hyl 4 (by decide), hyl 5 (by decide)]) (by simp [hyl 5 (by decide)]; omega) (Or.inr rfl)
  have hf4 := addOopPad_counts true (yLimb yReg 6) (yLimb yReg 7) ((work.drop 134).take 33) (by simp [hyl 6 (by decide), hyl 7 (by decide)]) (by simp [hyl 7 (by decide)]; omega) (Or.inr rfl)
  have hf5 := addOopPad_counts true ((work.drop 35).take 33) ((work.drop 68).take 33) ((work.drop 167).take 34) (by simp; omega) (by simp; omega) (Or.inr rfl)
  have hf6 := addOopPad_counts true ((work.drop 101).take 33) ((work.drop 134).take 33) ((work.drop 201).take 34) (by simp; omega) (by simp; omega) (Or.inr rfl)
  have hr0 := eraseOopPad_counts true ((work.drop 167).take 34) ((work.drop 201).take 34) (work.take 35) (by simp; omega) (by simp; omega) (Or.inr rfl)
  have hr1 := eraseOopPad_counts true ((work.drop 101).take 33) ((work.drop 134).take 33) ((work.drop 201).take 34) (by simp; omega) (by simp; omega) (Or.inr rfl)
  have hr2 := eraseOopPad_counts true ((work.drop 35).take 33) ((work.drop 68).take 33) ((work.drop 167).take 34) (by simp; omega) (by simp; omega) (Or.inr rfl)
  have hr3 := eraseOopPad_counts true (yLimb yReg 6) (yLimb yReg 7) ((work.drop 134).take 33) (by simp [hyl 6 (by decide), hyl 7 (by decide)]) (by simp [hyl 7 (by decide)]; omega) (Or.inr rfl)
  have hr4 := eraseOopPad_counts true (yLimb yReg 4) (yLimb yReg 5) ((work.drop 101).take 33) (by simp [hyl 4 (by decide), hyl 5 (by decide)]) (by simp [hyl 5 (by decide)]; omega) (Or.inr rfl)
  have hr5 := eraseOopPad_counts true (yLimb yReg 2) (yLimb yReg 3) ((work.drop 68).take 33) (by simp [hyl 2 (by decide), hyl 3 (by decide)]) (by simp [hyl 3 (by decide)]; omega) (Or.inr rfl)
  have hr6 := eraseOopPad_counts true (yLimb yReg 0) (yLimb yReg 1) ((work.drop 35).take 33) (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [hyl 1 (by decide)]; omega) (Or.inr rfl)
  have hP1c : toffoliCount (yHalf2P1Compute yReg work) = 370 ∧ measurementCount (yHalf2P1Compute yReg work) = 0 := by
    unfold yHalf2P1Compute; dsimp only
    simp only [toffoliCount_append, measurementCount_append, hc1.1, hc1.2.1, hc2.1, hc2.2.1, hc3.1, hc3.2.1, hc4.1, hc4.2.1,
      hc5.1, hc5.2.1, hc6.1, hc6.2.1, hc7.1, hc7.2.1, hc8.1, hc8.2.1, hc9.1, hc9.2.1, hc10.1, hc10.2.1, hc11.1, hc11.2.1,
      hyl 7 (by decide), List.length_take, List.length_drop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, trivial⟩
  have hE1c : toffoliCount (yHalf2P1EraseAll yReg work) = 0 ∧ measurementCount (yHalf2P1EraseAll yReg work) = 336 := by
    unfold yHalf2P1EraseAll; dsimp only
    simp only [toffoliCount_append, measurementCount_append, he1.1, he1.2.1, he2.1, he2.2.1, he3.1, he3.2.1, he4.1, he4.2.1,
      he5.1, he5.2.1, he6.1, he6.2.1, he7.1, he7.2.1, he8.1, he8.2.1, he9.1, he9.2.1, he10.1, he10.2.1,
      hyl 7 (by decide), List.length_take, List.length_drop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  have hP2c : toffoliCount (yHalf2Phase2Prog g view work) = 628 + g ∧ measurementCount (yHalf2Phase2Prog g view work) = 628 + g := by
    unfold yHalf2Phase2Prog; dsimp only
    simp only [toffoliCount_append, measurementCount_append, hp1.1, hp1.2, hp2.1, hp2.2.1, hp3.1, hp3.2,
      List.length_take, List.length_drop, Bool.false_eq_true, ↓reduceIte, h35]
    exact ⟨by omega, by omega⟩
  have hP3c : toffoliCount (yHalf2Phase3Prog yReg work) = 194 ∧ measurementCount (yHalf2Phase3Prog yReg work) = 228 := by
    unfold yHalf2Phase3Prog yHalf2Phase3Fwd yHalf2Phase3Rev; dsimp only
    simp only [toffoliCount_append, measurementCount_append, hf1.1, hf1.2.1, hf2.1, hf2.2.1, hf3.1, hf3.2.1, hf4.1, hf4.2.1,
      hf5.1, hf5.2.1, hf6.1, hf6.2.1, hr0.1, hr0.2.1, hr1.1, hr1.2.1, hr2.1, hr2.2.1, hr3.1, hr3.2.1, hr4.1, hr4.2.1,
      hr5.1, hr5.2.1, hr6.1, hr6.2.1, hyl 1 (by decide), hyl 3 (by decide), hyl 5 (by decide), hyl 7 (by decide),
      List.length_take, List.length_drop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  unfold yHalf2LeafSeq35OptProg
  simp only [toffoliCount_append, measurementCount_append, hP1c.1, hP1c.2, hfl.1, hfl.2.1, hfl_tof,
    hE1c.1, hE1c.2, hP2c.1, hP2c.2, hP3c.1, hP3c.2]
  exact ⟨by omega, by omega⟩

private theorem yHalf2_items_nodup (g : Nat) (hg27 : g ≤ 27)
    (view work : List Wire) (hw : 787 ≤ work.length) (hnd : (view ++ work).Nodup) :
    ∀ p ∈ yHalf2Items work,
      1 ≤ p.2.length ∧ p.1 + p.2.length + g ≤ 256 ∧ p.2.length + g - 1 ≤ ((work.drop 381).take (191 + g)).length ∧
      (p.2 ++ view ++ (work.drop 381).take (191 + g)).Nodup := by
  have hv_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_vw := disj_of_append hnd
  have hcar_nd : ((work.drop 381).take (191 + g)).Nodup := slice_nodup hw_nd 381 (191 + g)
  have hdrop_nd : ∀ a n, a + n ≤ 381 →
      (((work.drop a).take n).drop 32 ++ view ++ (work.drop 381).take (191 + g)).Nodup := fun a n hsep =>
    nodup_append3 ((slice_nodup hw_nd a n).sublist (List.drop_sublist 32 _)) hv_nd hcar_nd
      (fun u hu hm => hdisj_vw u hm (slice_sub a n u (List.mem_of_mem_drop hu)))
      (fun u hu hm => work_slice_disj hw_nd (Or.inl hsep) u (List.mem_of_mem_drop hu) hm)
      (fun u hu hm => hdisj_vw u hu (slice_sub 381 (191 + g) u hm))
  intro p hp; simp only [yHalf2Items, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_⟩
    set s0 := ((work.drop 345).take 36).take 32; set s1 := ((work.drop 35).take 35).take 32
    set s2 := ((work.drop 275).take 35).take 32; set s3 := ((work.drop 205).take 35).take 32
    set s4 := ((work.drop 103).take 34).take 32; set s5 := ((work.drop 137).take 34).take 32
    have ha : (s0 ++ s1).Nodup := nodup_append2 ((slice_nodup hw_nd 345 36).sublist (List.take_sublist 32 _)) ((slice_nodup hw_nd 35 35).sublist (List.take_sublist 32 _))
      (fun u hu hm => work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take hu) (List.mem_of_mem_take hm))
    have hb : (s0 ++ s1 ++ s2).Nodup := nodup_append2 ha ((slice_nodup hw_nd 275 35).sublist (List.take_sublist 32 _)) (fun u hu hm => by
      rcases List.mem_append.mp hu with h' | h'
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
    have hc : (s0 ++ s1 ++ s2 ++ s3).Nodup := nodup_append2 hb ((slice_nodup hw_nd 205 35).sublist (List.take_sublist 32 _)) (fun u hu hm => by
      simp only [List.mem_append] at hu; rcases hu with (h' | h') | h'
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
    have hd : (s0 ++ s1 ++ s2 ++ s3 ++ s4).Nodup := nodup_append2 hc ((slice_nodup hw_nd 103 34).sublist (List.take_sublist 32 _)) (fun u hu hm => by
      simp only [List.mem_append] at hu; rcases hu with ((h' | h') | h') | h'
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
    have hbase_nd : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5).Nodup := nodup_append2 hd ((slice_nodup hw_nd 137 34).sublist (List.take_sublist 32 _)) (fun u hu hm => by
      simp only [List.mem_append] at hu; rcases hu with (((h' | h') | h') | h') | h'
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inr (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm)
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') (List.mem_of_mem_take hm))
    refine nodup_append3 hbase_nd hv_nd hcar_nd ?_ ?_ (fun u hu hm => hdisj_vw u hu (slice_sub 381 (191 + g) u hm))
    · intro u hu hm; simp only [List.mem_append] at hu
      rcases hu with ((((h' | h') | h') | h') | h') | h'
      · exact hdisj_vw u hm (slice_sub 345 36 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 35 35 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 275 35 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 205 35 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 103 34 u (List.mem_of_mem_take h'))
      · exact hdisj_vw u hm (slice_sub 137 34 u (List.mem_of_mem_take h'))
    · intro u hu hm; simp only [List.mem_append] at hu
      rcases hu with ((((h' | h') | h') | h') | h') | h'
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
      · exact work_slice_disj hw_nd (Or.inl (by decide)) u (List.mem_of_mem_take h') hm
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 345 36 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 35 35 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 275 35 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 205 35 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 103 34 (by decide)⟩
  · exact ⟨by simp; omega, by simp; omega, by simp; omega, hdrop_nd 137 34 (by decide)⟩

theorem yHalf2LeafSeq35OptProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup) :
    ECDSAAdd.wires (yHalf2LeafSeq35OptProg g yReg view work) ⊆ (yReg ++ view ++ work).toFinset ∧
    GatePhysical (yHalf2LeafSeq35OptProg g yReg view work) ∧
    gateSlots (yHalf2LeafSeq35OptProg g yReg view work) ≤ 62000 + 120 * g := by
  have hyv_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yv_w := disj_of_append hnd
  have hy_nd := nodup_of_append_left hyv_nd; have hv_nd := nodup_of_append_right hyv_nd
  have hdisj_yw : ∀ u ∈ yReg, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_left _ hu)
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_right _ hu)
  have hvw_nd : (view ++ work).Nodup := nodup_append2 hv_nd hw_nd hdisj_vw
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set xBuf := work.take 35; set S1 := (work.drop 35).take 35
  set s57 := (work.drop 70).take 33; set c12 := (work.drop 103).take 34; set c13 := (work.drop 137).take 34
  set S4 := (work.drop 171).take 34; set S3 := (work.drop 205).take 35; set S2 := (work.drop 240).take 35
  set c10_sh := (work.drop 275).take 35; set c8_sh := (work.drop 310).take 35; set c8_full := (work.drop 345).take 36
  set car := (work.drop 381).take (191 + g)
  set prodAct := (work.drop 35).take 68; set leafHold := (work.drop 103).take 561; set scratch2 := work.drop 664; set z0 := scratch2.getD 0 0
  set t01 := (work.drop 35).take 33; set t23 := (work.drop 68).take 33; set t45 := (work.drop 101).take 33
  set t67 := (work.drop 134).take 33; set t03 := (work.drop 167).take 34; set t47 := (work.drop 201).take 34
  have hsc2_nd : scratch2.Nodup := hw_nd.sublist (List.drop_sublist 664 _)
  have hz0_eq : z0 = scratch2[0]'(by simp [scratch2]; omega) := List.getD_eq_getElem _ _ (by simp [scratch2]; omega)
  have hz0_m : z0 ∈ scratch2 := hz0_eq ▸ List.getElem_mem _
  have hnd_www : ∀ a1 n1 a2 n2 a3 n3, (a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1) → (a1 + n1 ≤ a3 ∨ a3 + n3 ≤ a1) → (a2 + n2 ≤ a3 ∨ a3 + n3 ≤ a2) →
      ((work.drop a1).take n1 ++ (work.drop a2).take n2 ++ (work.drop a3).take n3).Nodup := fun a1 n1 a2 n2 a3 n3 h12 h13 h23 =>
    nodup_append3 (slice_nodup hw_nd a1 n1) (slice_nodup hw_nd a2 n2) (slice_nodup hw_nd a3 n3)
      (work_slice_disj hw_nd h12) (work_slice_disj hw_nd h13) (work_slice_disj hw_nd h23)
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := List.nodup_cons.mpr ⟨fun hm => by
    simp only [List.mem_append] at hm; rcases hm with (h | h) | h
    · exact slice_disj_drop hw_nd (a1 := 0) (n1 := 35) (a2 := 664) (by decide) z0 (by simpa using h) hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m,
    nodup_append3 (hw_nd.sublist (List.take_sublist 35 _)) (slice_nodup hw_nd 35 68) (slice_nodup hw_nd 103 561)
      (work_take_disj hw_nd (by decide)) (work_take_disj hw_nd (by decide)) (work_slice_disj hw_nd (Or.inl (by decide)))⟩
  have hnd_f : (prodAct ++ view ++ scratch2.take (67 + g)).Nodup :=
    nodup_append3 (slice_nodup hw_nd 35 68) hv_nd (hsc2_nd.sublist (List.take_sublist _ _))
      (fun u hu hm => hdisj_vw u hm (slice_sub 35 68 u hu))
      (fun u hu hm => slice_disj_drop hw_nd (by decide) u hu (List.mem_of_mem_take hm))
      (fun u hu hm => hdisj_vw u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
  have hA : ∀ (cout : Bool) (a b o : List Wire), a.length ≤ b.length → o.length = b.length + cout.toNat → (1 ≤ b.length ∨ cout = true) →
      (a ++ b ++ o).Nodup → (∀ u ∈ a, u ∈ yReg ∨ u ∈ work) → (∀ u ∈ b, u ∈ yReg ∨ u ∈ work) → (∀ u ∈ o, u ∈ yReg ∨ u ∈ work) →
      (ECDSAAdd.wires (addOopPad cout a b o) ⊆ (yReg ++ view ++ work).toFinset ∧ GatePhysical (addOopPad cout a b o) ∧ gateSlots (addOopPad cout a b o) ≤ 12 * (b.length + 1)) ∧
      (ECDSAAdd.wires (eraseOopPad cout a b o) ⊆ (yReg ++ view ++ work).toFinset ∧ GatePhysical (eraseOopPad cout a b o) ∧ gateSlots (eraseOopPad cout a b o) ≤ 12 * (b.length + 1)) := by
    intro cout a b o hab ho hb hnd' ha hb' ho'
    have hc := oop_conds_of_nodup hab hnd'
    have hp := addOopPad_props cout a b o hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    have hpc := addOopPad_counts cout a b o hab ho hb
    have he := eraseOopPad_props cout a b o hab ho hb hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    have hec := eraseOopPad_counts cout a b o hab ho hb
    have hsub : ∀ {p : Program}, ECDSAAdd.wires p ⊆ (a ++ b ++ o).toFinset → ECDSAAdd.wires p ⊆ (yReg ++ view ++ work).toFinset := fun h u hu => by
      have hm := List.mem_toFinset.mp (h hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · rcases ha u h' with h'' | h'' <;> tauto
      · rcases hb' u h' with h'' | h'' <;> tauto
      · rcases ho' u h' with h'' | h'' <;> tauto
    exact ⟨⟨hsub hp.1, hp.2, by have := hpc.2.2; omega⟩, ⟨hsub he.1, he.2, by have := hec.2.2; omega⟩⟩
  have hAN : ∀ (a b o : List Wire), a.length ≤ b.length → o.length = b.length → 1 ≤ b.length → (a ++ b ++ o).Nodup →
      (∀ u ∈ a, u ∈ yReg ∨ u ∈ work) → (∀ u ∈ b, u ∈ yReg ∨ u ∈ work) → (∀ u ∈ o, u ∈ yReg ∨ u ∈ work) →
      (ECDSAAdd.wires (addNotOopFwd false a b o) ⊆ (yReg ++ view ++ work).toFinset ∧ GatePhysical (addNotOopFwd false a b o) ∧ gateSlots (addNotOopFwd false a b o) ≤ 12 * (b.length + 1) + 2 * a.length) ∧
      (ECDSAAdd.wires (addNotOopRev false a b o) ⊆ (yReg ++ view ++ work).toFinset ∧ GatePhysical (addNotOopRev false a b o) ∧ gateSlots (addNotOopRev false a b o) ≤ 12 * (b.length + 1) + 2 * a.length) := by
    intro a b o hab ho hb hnd' ha hb' ho'
    have hp := addNotOopFwd_props false a b o hab (by simpa using ho) (Or.inl hb) hnd'
    have hpc := addNotOopFwd_counts false a b o hab (by simpa using ho) (Or.inl hb)
    have he := addNotOopRev_props false a b o hab (by simpa using ho) (Or.inl hb) hnd'
    have hec := addNotOopRev_counts false a b o hab (by simpa using ho) (Or.inl hb)
    have hsub : ∀ {p : Program}, ECDSAAdd.wires p ⊆ (a ++ b ++ o).toFinset → ECDSAAdd.wires p ⊆ (yReg ++ view ++ work).toFinset := fun h u hu => by
      have hm := List.mem_toFinset.mp (h hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · rcases ha u h' with h'' | h'' <;> tauto
      · rcases hb' u h' with h'' | h'' <;> tauto
      · rcases ho' u h' with h'' | h'' <;> tauto
    exact ⟨⟨hsub hp.1, hp.2, by have := hpc.2.2; omega⟩, ⟨hsub he.1, he.2, by have := hec.2.2; omega⟩⟩
  have hmY : ∀ k, ∀ u ∈ yLimb yReg k, u ∈ yReg ∨ u ∈ work := fun k u hu => Or.inl (yLimb_sub_mem yReg k u hu)
  have hmT : ∀ k, ∀ u ∈ work.take k, u ∈ yReg ∨ u ∈ work := fun _ u hu => Or.inr (List.mem_of_mem_take hu)
  have hmS : ∀ d k, ∀ u ∈ (work.drop d).take k, u ∈ yReg ∨ u ∈ work := fun d k u hu => Or.inr (slice_sub d k u hu)
  have hA1 := hA true (yLimb yReg 5) (yLimb yReg 7) s57 (by simp [hyl 5 (by decide), hyl 7 (by decide)]) (by simp [s57, hyl 7 (by decide)]; omega) (Or.inr rfl) (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 5 7 70 33 (by decide) (by decide) (by decide)) (hmY 5) (hmY 7) (hmS 70 33)
  have hA2 := hA true (yLimb yReg 4) s57 c12 (by simp [hyl 4 (by decide), s57]; omega) (by simp [s57, c12]; omega) (Or.inr rfl) (nodup_y_w_w hy_nd hw_nd hdisj_yw 4 70 33 103 34 (Or.inl (by decide))) (hmY 4) (hmS 70 33) (hmS 103 34)
  have hA3 := hA true (yLimb yReg 6) s57 c13 (by simp [hyl 6 (by decide), s57]; omega) (by simp [s57, c13]; omega) (Or.inr rfl) (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 70 33 137 34 (Or.inl (by decide))) (hmY 6) (hmS 70 33) (hmS 137 34)
  have hA4 := hA false (yLimb yReg 6) c12 S4 (by simp [hyl 6 (by decide), c12]; omega) (by simp [c12, S4]; omega) (Or.inl (by simp [c12]; omega)) (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 103 34 171 34 (Or.inl (by decide))) (hmY 6) (hmS 103 34) (hmS 171 34)
  have hA5 := hA true (yLimb yReg 3) S4 S3 (by simp [hyl 3 (by decide), S4]; omega) (by simp [S4, S3]; omega) (Or.inr rfl) (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 171 34 205 35 (Or.inl (by decide))) (hmY 3) (hmS 171 34) (hmS 205 35)
  have hA6 := hA false (yLimb yReg 2) S3 S2 (by simp [hyl 2 (by decide), S3]; omega) (by simp [S3, S2]; omega) (Or.inl (by simp [S3]; omega)) (nodup_y_w_w hy_nd hw_nd hdisj_yw 2 205 35 240 35 (Or.inl (by decide))) (hmY 2) (hmS 205 35) (hmS 240 35)
  have hA7 := hA false (yLimb yReg 1) S2 S1 (by simp [hyl 1 (by decide), S2]; omega) (by simp [S2, S1]; omega) (Or.inl (by simp [S2]; omega)) (nodup_y_w_w hy_nd hw_nd hdisj_yw 1 240 35 35 35 (Or.inr (by decide))) (hmY 1) (hmS 240 35) (hmS 35 35)
  have hA8 := hA false (yLimb yReg 0) S1 xBuf (by simp [hyl 0 (by decide), S1]; omega) (by simp [S1, xBuf]; omega) (Or.inl (by simp [S1]; omega)) (by simpa [xBuf] using nodup_y_w_w hy_nd hw_nd hdisj_yw 0 35 35 0 35 (Or.inr (by decide))) (hmY 0) (hmS 35 35) (hmT 35)
  have hA9 := hAN (yLimb yReg 5) S2 c10_sh (by simp [hyl 5 (by decide), S2]; omega) (by simp [S2, c10_sh]; omega) (by simp [S2]; omega) (nodup_y_w_w hy_nd hw_nd hdisj_yw 5 240 35 275 35 (Or.inl (by decide))) (hmY 5) (hmS 240 35) (hmS 275 35)
  have hA10 := hAN (yLimb yReg 4) xBuf c8_sh (by simp [hyl 4 (by decide), xBuf]; omega) (by simp [xBuf, c8_sh]; omega) (by simp [xBuf]; omega) (by simpa [xBuf] using nodup_y_w_w hy_nd hw_nd hdisj_yw 4 0 35 310 35 (Or.inl (by decide))) (hmY 4) (hmT 35) (hmS 310 35)
  have hA11 := hA true (yLimb yReg 7) c8_sh c8_full (by simp [hyl 7 (by decide), c8_sh]; omega) (by simp [c8_sh, c8_full]; omega) (Or.inr rfl) (nodup_y_w_w hy_nd hw_nd hdisj_yw 7 310 35 345 36 (Or.inl (by decide))) (hmY 7) (hmS 310 35) (hmS 345 36)
  have hB1 := hA true (yLimb yReg 0) (yLimb yReg 1) t01 (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [t01, hyl 1 (by decide)]; omega) (Or.inr rfl) (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 0 1 35 33 (by decide) (by decide) (by decide)) (hmY 0) (hmY 1) (hmS 35 33)
  have hB2 := hA true (yLimb yReg 2) (yLimb yReg 3) t23 (by simp [hyl 2 (by decide), hyl 3 (by decide)]) (by simp [t23, hyl 3 (by decide)]; omega) (Or.inr rfl) (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 2 3 68 33 (by decide) (by decide) (by decide)) (hmY 2) (hmY 3) (hmS 68 33)
  have hB3 := hA true (yLimb yReg 4) (yLimb yReg 5) t45 (by simp [hyl 4 (by decide), hyl 5 (by decide)]) (by simp [t45, hyl 5 (by decide)]; omega) (Or.inr rfl) (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 4 5 101 33 (by decide) (by decide) (by decide)) (hmY 4) (hmY 5) (hmS 101 33)
  have hB4 := hA true (yLimb yReg 6) (yLimb yReg 7) t67 (by simp [hyl 6 (by decide), hyl 7 (by decide)]) (by simp [t67, hyl 7 (by decide)]; omega) (Or.inr rfl) (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 6 7 134 33 (by decide) (by decide) (by decide)) (hmY 6) (hmY 7) (hmS 134 33)
  have hB5 := hA true t01 t23 t03 (by simp [t01, t23]; omega) (by simp [t23, t03]; omega) (Or.inr rfl) (hnd_www 35 33 68 33 167 34 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) (hmS 35 33) (hmS 68 33) (hmS 167 34)
  have hB6 := hA true t45 t67 t47 (by simp [t45, t67]; omega) (by simp [t67, t47]; omega) (Or.inr rfl) (hnd_www 101 33 134 33 201 34 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) (hmS 101 33) (hmS 134 33) (hmS 201 34)
  have hB7 := hA true t03 t47 xBuf (by simp [t03, t47]; omega) (by simp [t47, xBuf]; omega) (Or.inr rfl) (by simpa [xBuf] using hnd_www 167 34 201 34 0 35 (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))) (hmS 167 34) (hmS 201 34) (hmT 35)
  have hit := yHalf2_items_nodup g hg27 view work hw hvw_nd
  have hfl := foldSubListPad0_props g (by omega) view car hv (yReg ++ view ++ work).toFinset
    (fun u hu => by simp only [List.mem_toFinset, List.mem_append] at hu ⊢; exact Or.inl (Or.inr hu))
    (fun u hu => by simp only [List.mem_toFinset, List.mem_append] at hu ⊢; exact Or.inr (slice_sub 381 (191 + g) u hu))
    (yHalf2Items work) (fun p hp => by
      have hi := hit p hp
      refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, fun u hu => ?_⟩
      simp only [List.mem_toFinset, List.mem_append] at hu ⊢; apply Or.inr
      simp only [yHalf2Items, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [List.mem_append] at hu
        rcases hu with ((((h' | h') | h') | h') | h') | h'
        · exact slice_sub 345 36 u (List.mem_of_mem_take h')
        · exact slice_sub 35 35 u (List.mem_of_mem_take h')
        · exact slice_sub 275 35 u (List.mem_of_mem_take h')
        · exact slice_sub 205 35 u (List.mem_of_mem_take h')
        · exact slice_sub 103 34 u (List.mem_of_mem_take h')
        · exact slice_sub 137 34 u (List.mem_of_mem_take h')
      · exact slice_sub 345 36 u (List.mem_of_mem_drop hu)
      · exact slice_sub 35 35 u (List.mem_of_mem_drop hu)
      · exact slice_sub 275 35 u (List.mem_of_mem_drop hu)
      · exact slice_sub 205 35 u (List.mem_of_mem_drop hu)
      · exact slice_sub 103 34 u (List.mem_of_mem_drop hu)
      · exact slice_sub 137 34 u (List.mem_of_mem_drop hu))
  have hflc := foldSubListPad0_counts g (by omega) view car hv (yHalf2Items work) (fun p hp => by have hi := hit p hp; exact ⟨hi.1, hi.2.1, hi.2.2.1⟩)
  have hfls : foldSubListSlots g (yHalf2Items work) ≤ 3000 + 98 * g := by
    simp only [yHalf2Items, foldSubListSlots, List.length_append, List.length_take, List.length_drop]; omega
  have hx35 : xBuf.length = 35 := by simp [xBuf]; omega
  have hp1 := ptriLeafFwd_props z0 xBuf prodAct leafHold (by rw [hx35]; decide) (by rw [hx35]; simp [prodAct]; omega) (by rw [hx35]; simp [leafHold]; omega) hnd_ptri
  have hp2 := foldWindowedPad0_props false 1 68 g prodAct view (scratch2.take (67 + g)) (by decide) (by simp [prodAct]; omega) (by omega) hv (by omega) (by simp [scratch2]; omega) hnd_f
  have hp2c := foldWindowedPad0_counts false 1 68 g prodAct view (scratch2.take (67 + g)) (by decide) (by simp [prodAct]; omega) (by omega) hv (by omega) (by simp [scratch2]; omega)
  have hp3 := ptriLeafRev_props z0 xBuf prodAct leafHold (by rw [hx35]; decide) (by rw [hx35]; simp [prodAct]; omega) (by rw [hx35]; simp [leafHold]; omega) hnd_ptri
  have hpw_sub : ∀ {p : Program}, ECDSAAdd.wires p ⊆ (z0 :: (xBuf ++ prodAct ++ leafHold)).toFinset → ECDSAAdd.wires p ⊆ (yReg ++ view ++ work).toFinset := fun h u hu => by
    have hm := List.mem_toFinset.mp (h hu); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; apply Or.inr
    rcases hm with rfl | ((h' | h') | h')
    · exact List.mem_of_mem_drop hz0_m
    · exact List.mem_of_mem_take h'
    · exact slice_sub 35 68 u h'
    · exact slice_sub 103 561 u h'
  have hpf_sub : ECDSAAdd.wires (foldWindowedPad0 false 1 68 g prodAct view (scratch2.take (67 + g))) ⊆ (yReg ++ view ++ work).toFinset := fun u hu => by
    have hm := List.mem_toFinset.mp (hp2.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h' | h') | h'
    · exact Or.inr (slice_sub 35 68 u h')
    · exact Or.inl (Or.inr h')
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
  unfold yHalf2LeafSeq35OptProg yHalf2P1Compute yHalf2P1EraseAll yHalf2Phase2Prog yHalf2Phase3Prog yHalf2Phase3Fwd yHalf2Phase3Rev; dsimp only
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1.1.2.1, hA2.1.2.1⟩, hA3.1.2.1⟩, hA4.1.2.1⟩, hA5.1.2.1⟩, hA6.1.2.1⟩, hA7.1.2.1⟩, hA8.1.2.1⟩, hA9.1.2.1⟩, hA10.1.2.1⟩, hA11.1.2.1⟩, hfl.2⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA11.2.2.1, hA10.2.2.1⟩, hA9.2.2.1⟩, hA7.2.2.1⟩, hA6.2.2.1⟩, hA5.2.2.1⟩, hA4.2.2.1⟩, hA3.2.2.1⟩, hA2.2.2.1⟩, hA1.2.2.1⟩⟩,
      ⟨⟨hp1.2.1, hp2.2⟩, hp3.2.1⟩⟩, ⟨⟨⟨⟨⟨⟨hB1.1.2.1, hB2.1.2.1⟩, hB3.1.2.1⟩, hB4.1.2.1⟩, hB5.1.2.1⟩, hB6.1.2.1⟩,
      ⟨⟨⟨⟨⟨⟨hB7.2.2.1, hB6.2.2.1⟩, hB5.2.2.1⟩, hB4.2.2.1⟩, hB3.2.2.1⟩, hB2.2.2.1⟩, hB1.2.2.1⟩⟩⟩, ?_⟩
  · refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ hfl.1) ?_) ?_) ?_
    · refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
          hA1.1.1 hA2.1.1) hA3.1.1) hA4.1.1) hA5.1.1) hA6.1.1) hA7.1.1) hA8.1.1) hA9.1.1) hA10.1.1) hA11.1.1
    · refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
          hA11.2.1 hA10.2.1) hA9.2.1) hA7.2.1) hA6.2.1) hA5.2.1) hA4.2.1) hA3.2.1) hA2.2.1) hA1.2.1
    · exact Finset.union_subset (Finset.union_subset (hpw_sub hp1.1) hpf_sub) (hpw_sub hp3.1)
    · exact Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hB1.1.1 hB2.1.1) hB3.1.1) hB4.1.1) hB5.1.1) hB6.1.1)
        (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hB7.2.1 hB6.2.1) hB5.2.1) hB4.2.1) hB3.2.1) hB2.2.1) hB1.2.1)
  · have hP1s : gateSlots (yHalf2P1Compute yReg work) ≤ 5200 := by
      unfold yHalf2P1Compute; dsimp only; simp only [gateSlots_append]
      have s1 := hA1.1.2.2; have s2 := hA2.1.2.2; have s3 := hA3.1.2.2; have s4 := hA4.1.2.2; have s5 := hA5.1.2.2
      have s6 := hA6.1.2.2; have s7 := hA7.1.2.2; have s8 := hA8.1.2.2; have s9 := hA9.1.2.2; have s10 := hA10.1.2.2; have s11 := hA11.1.2.2
      dsimp only [xBuf, S1, s57, c12, c13, S4, S3, S2, c10_sh, c8_sh, c8_full] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      simp only [hyl 4 (by decide), hyl 5 (by decide), hyl 7 (by decide), List.length_take, List.length_drop] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11; omega
    have hE1s : gateSlots (yHalf2P1EraseAll yReg work) ≤ 4800 := by
      unfold yHalf2P1EraseAll; dsimp only; simp only [gateSlots_append]
      have e1 := hA11.2.2.2; have e2 := hA10.2.2.2; have e3 := hA9.2.2.2; have e4 := hA7.2.2.2; have e5 := hA6.2.2.2
      have e6 := hA5.2.2.2; have e7 := hA4.2.2.2; have e8 := hA3.2.2.2; have e9 := hA2.2.2.2; have e10 := hA1.2.2.2
      dsimp only [xBuf, S1, s57, c12, c13, S4, S3, S2, c10_sh, c8_sh, c8_full] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      simp only [hyl 4 (by decide), hyl 5 (by decide), hyl 7 (by decide), List.length_take, List.length_drop] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10; omega
    have hP2s : gateSlots (yHalf2Phase2Prog g view work) ≤ 41000 + 16 * g := by
      unfold yHalf2Phase2Prog; dsimp only; simp only [gateSlots_append]
      have g1 := hp1.2.2; have g2 := hp2c.2.2; have g3 := hp3.2.2
      rw [hx35] at g1 g3
      dsimp only [xBuf, prodAct, leafHold, scratch2, z0] at g1 g2 g3; omega
    have hP3s : gateSlots (yHalf2Phase3Prog yReg work) ≤ 6000 := by
      unfold yHalf2Phase3Prog yHalf2Phase3Fwd yHalf2Phase3Rev; dsimp only; simp only [gateSlots_append]
      have f1 := hB1.1.2.2; have f2 := hB2.1.2.2; have f3 := hB3.1.2.2; have f4 := hB4.1.2.2; have f5 := hB5.1.2.2; have f6 := hB6.1.2.2
      have r0 := hB7.2.2.2; have r1 := hB6.2.2.2; have r2 := hB5.2.2.2; have r3 := hB4.2.2.2; have r4 := hB3.2.2.2; have r5 := hB2.2.2.2; have r6 := hB1.2.2.2
      dsimp only [xBuf, t01, t23, t45, t67, t03, t47] at f1 f2 f3 f4 f5 f6 r0 r1 r2 r3 r4 r5 r6
      simp only [hyl 1 (by decide), hyl 3 (by decide), hyl 5 (by decide), hyl 7 (by decide), List.length_take, List.length_drop] at f1 f2 f3 f4 f5 f6 r0 r1 r2 r3 r4 r5 r6; omega
    have hfl22 := hflc.2.2
    dsimp only [car] at hfl22
    unfold yHalf2P1Compute at hP1s
    unfold yHalf2P1EraseAll at hE1s
    unfold yHalf2Phase2Prog at hP2s
    unfold yHalf2Phase3Prog yHalf2Phase3Fwd yHalf2Phase3Rev at hP3s
    dsimp only at hP1s hE1s hP2s hP3s
    simp only [gateSlots_append] at hP1s hE1s hP2s hP3s
    omega

private theorem yHalf2P1Compute_correct (yReg work : List Wire) (hy : yReg.length = 256) (hw : 381 ≤ work.length)
    (hnd : (yReg ++ work).Nodup) (s : State) (m1 : List Bool) (hw0 : ∀ u ∈ work.take 381, s.basis u = false) :
    let s1 := run (yHalf2P1Compute yReg work) m1 s
    let vy : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
    s1.phase = s.phase ∧
    (∀ u, u ∉ work.take 381 → s1.basis u = s.basis u) ∧
    regValue ((work.drop 70).take 33) s1.basis = vy 5 + vy 7 ∧
    regValue ((work.drop 103).take 34) s1.basis = vy 5 + vy 7 + vy 4 ∧
    regValue ((work.drop 137).take 34) s1.basis = vy 5 + vy 7 + vy 6 ∧
    regValue ((work.drop 171).take 34) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 ∧
    regValue ((work.drop 205).take 35) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 ∧
    regValue ((work.drop 240).take 35) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 ∧
    regValue ((work.drop 35).take 35) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 ∧
    regValue (work.take 35) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0 ∧
    regValue ((work.drop 275).take 35) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + (2 ^ 32 - 1 - vy 5) ∧
    regValue ((work.drop 310).take 35) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0 + (2 ^ 32 - 1 - vy 4) ∧
    regValue ((work.drop 345).take 36) s1.basis = vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0 + (2 ^ 32 - 1 - vy 4) + vy 7 := by
  have hy_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yw := disj_of_append hnd
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set vy : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
  have hvy : ∀ k, vy k < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hv0 := hvy 0; have hv1 := hvy 1; have hv2 := hvy 2; have hv3 := hvy 3
  have hv4 := hvy 4; have hv5 := hvy 5; have hv6 := hvy 6; have hv7 := hvy 7
  set xBuf := work.take 35; set S1 := (work.drop 35).take 35
  set s57 := (work.drop 70).take 33; set c12 := (work.drop 103).take 34; set c13 := (work.drop 137).take 34
  set S4 := (work.drop 171).take 34; set S3 := (work.drop 205).take 35; set S2 := (work.drop 240).take 35
  set c10_sh := (work.drop 275).take 35; set c8_sh := (work.drop 310).take 35; set c8_full := (work.drop 345).take 36
  have hsub381 : ∀ a n, a + n ≤ 381 → ∀ u ∈ (work.drop a).take n, u ∈ work.take 381 := fun a n hle u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]
    exact List.mem_iff_getElem.mpr ⟨a + i, by simp; omega, by simp⟩
  have hnot_sub : ∀ a n, a + n ≤ 381 → ∀ u, u ∉ work.take 381 → u ∉ (work.drop a).take n := fun a n hle u hu hm => hu (hsub381 a n hle u hm)
  have hy_pres : ∀ (st : State), (∀ u, u ∉ work.take 381 → st.basis u = s.basis u) → ∀ k < 8, regValue (yLimb yReg k) st.basis = vy k := fun st hst k hk =>
    (regValue_congr _ _ _ (fun u hu => hst u (fun hm => hdisj_yw u (yLimb_sub_mem yReg k u hu) (List.mem_of_mem_take hm)))).trans (yLimb_val yReg hy k hk s.basis)
  dsimp only [yHalf2P1Compute]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hmC⟩ := run_append11
    (addOopPad true (yLimb yReg 5) (yLimb yReg 7) s57) (addOopPad true (yLimb yReg 4) s57 c12)
    (addOopPad true (yLimb yReg 6) s57 c13) (addOopPad false (yLimb yReg 6) c12 S4)
    (addOopPad true (yLimb yReg 3) S4 S3) (addOopPad false (yLimb yReg 2) S3 S2)
    (addOopPad false (yLimb yReg 1) S2 S1) (addOopPad false (yLimb yReg 0) S1 xBuf)
    (addNotOopFwd false (yLimb yReg 5) S2 c10_sh) (addNotOopFwd false (yLimb yReg 4) xBuf c8_sh)
    (addOopPad true (yLimb yReg 7) c8_sh c8_full) m1 s
  rw [hmC]
  set t1 := run (addOopPad true (yLimb yReg 5) (yLimb yReg 7) s57) a1 s
  have h1 := addOopPad_step true (yLimb yReg 5) (yLimb yReg 7) s57 (by simp [hyl 5 (by decide), hyl 7 (by decide)]) (by simp [s57, hyl 7 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 5 7 70 33 (by decide) (by decide) (by decide)) s a1 (vy 5) (vy 7)
    (fun u hu => hw0 u (hsub381 70 33 (by decide) u hu)) (yLimb_val yReg hy 5 (by decide) s.basis) (yLimb_val yReg hy 7 (by decide) s.basis)
    (by have : s57.length = 33 := (by simp [s57]; omega); rw [this]; omega)
  have hp1 : ∀ u, u ∉ work.take 381 → t1.basis u = s.basis u := fun u hu => h1.2.1 u (hnot_sub 70 33 (by decide) u hu)
  have h0_1 : ∀ u ∈ work.take 70, t1.basis u = false := fun u hu => (h1.2.1 u (work_take_disj hw_nd (by decide) u hu)).trans (hw0 u (hsub381 0 70 (by decide) u (by simpa using hu)))
  have h0_1r : ∀ u ∈ (work.drop 103).take 278, t1.basis u = false := fun u hu => (h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (hw0 u (hsub381 103 278 (by decide) u hu))
  set t2 := run (addOopPad true (yLimb yReg 4) s57 c12) a2 t1
  have h2 := addOopPad_step true (yLimb yReg 4) s57 c12 (by simp [hyl 4 (by decide), s57]; omega) (by simp [s57, c12]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 4 70 33 103 34 (Or.inl (by decide))) t1 a2 (vy 4) (vy 5 + vy 7)
    (fun u hu => (h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (hw0 u (hsub381 103 34 (by decide) u hu)))
    (hy_pres t1 hp1 4 (by decide)) h1.2.2 (by have : c12.length = 34 := (by simp [c12]; omega); rw [this]; omega)
  have hp2 : ∀ u, u ∉ work.take 381 → t2.basis u = s.basis u := fun u hu => (h2.2.1 u (hnot_sub 103 34 (by decide) u hu)).trans (hp1 u hu)
  have h0_2r : ∀ u ∈ (work.drop 137).take 244, t2.basis u = false := fun u hu => by
    rw [h2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hw0 u (hsub381 137 244 (by decide) u hu)]
  set t3 := run (addOopPad true (yLimb yReg 6) s57 c13) a3 t2
  have h3 := addOopPad_step true (yLimb yReg 6) s57 c13 (by simp [hyl 6 (by decide), s57]; omega) (by simp [s57, c13]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 70 33 137 34 (Or.inl (by decide))) t2 a3 (vy 6) (vy 5 + vy 7)
    (fun u hu => (h2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans ((h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (hw0 u (hsub381 137 34 (by decide) u hu))))
    (hy_pres t2 hp2 6 (by decide)) ((regValue_congr _ _ _ (fun u hu => h2.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans h1.2.2)
    (by have : c13.length = 34 := (by simp [c13]; omega); rw [this]; omega)
  have hp3 : ∀ u, u ∉ work.take 381 → t3.basis u = s.basis u := fun u hu => (h3.2.1 u (hnot_sub 137 34 (by decide) u hu)).trans (hp2 u hu)
  set t4 := run (addOopPad false (yLimb yReg 6) c12 S4) a4 t3
  have h4 := addOopPad_step false (yLimb yReg 6) c12 S4 (by simp [hyl 6 (by decide), c12]; omega) (by simp [c12, S4]; omega) (Or.inl (by simp [c12]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 103 34 171 34 (Or.inl (by decide))) t3 a4 (vy 6) (vy 4 + (vy 5 + vy 7))
    (fun u hu => by rw [h3.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hw0 u (hsub381 171 34 (by decide) u hu)])
    (hy_pres t3 hp3 6 (by decide)) ((regValue_congr _ _ _ (fun u hu => h3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans h2.2.2)
    (by have : S4.length = 34 := (by simp [S4]; omega); rw [this]; omega)
  have hp4 : ∀ u, u ∉ work.take 381 → t4.basis u = s.basis u := fun u hu => (h4.2.1 u (hnot_sub 171 34 (by decide) u hu)).trans (hp3 u hu)
  set t5 := run (addOopPad true (yLimb yReg 3) S4 S3) a5 t4
  have h5 := addOopPad_step true (yLimb yReg 3) S4 S3 (by simp [hyl 3 (by decide), S4]; omega) (by simp [S4, S3]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 171 34 205 35 (Or.inl (by decide))) t4 a5 (vy 3) (vy 6 + (vy 4 + (vy 5 + vy 7)))
    (fun u hu => by rw [h4.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h3.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hw0 u (hsub381 205 35 (by decide) u hu)])
    (hy_pres t4 hp4 3 (by decide)) h4.2.2 (by have : S3.length = 35 := (by simp [S3]; omega); rw [this]; omega)
  have hp5 : ∀ u, u ∉ work.take 381 → t5.basis u = s.basis u := fun u hu => (h5.2.1 u (hnot_sub 205 35 (by decide) u hu)).trans (hp4 u hu)
  set t6 := run (addOopPad false (yLimb yReg 2) S3 S2) a6 t5
  have h6 := addOopPad_step false (yLimb yReg 2) S3 S2 (by simp [hyl 2 (by decide), S3]; omega) (by simp [S3, S2]; omega) (Or.inl (by simp [S3]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 2 205 35 240 35 (Or.inl (by decide))) t5 a6 (vy 2) (vy 3 + (vy 6 + (vy 4 + (vy 5 + vy 7))))
    (fun u hu => by rw [h5.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h4.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h3.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hw0 u (hsub381 240 35 (by decide) u hu)])
    (hy_pres t5 hp5 2 (by decide)) h5.2.2 (by have : S2.length = 35 := (by simp [S2]; omega); rw [this]; omega)
  have hp6 : ∀ u, u ∉ work.take 381 → t6.basis u = s.basis u := fun u hu => (h6.2.1 u (hnot_sub 240 35 (by decide) u hu)).trans (hp5 u hu)
  have ht6_lt70 : ∀ u ∈ work.take 70, t6.basis u = false := fun u hu => by
    rw [h6.2.1 u (work_take_disj hw_nd (by decide) u hu), h5.2.1 u (work_take_disj hw_nd (by decide) u hu),
        h4.2.1 u (work_take_disj hw_nd (by decide) u hu), h3.2.1 u (work_take_disj hw_nd (by decide) u hu),
        h2.2.1 u (work_take_disj hw_nd (by decide) u hu), h0_1 u hu]
  have ht6_ge275 : ∀ u ∈ (work.drop 275).take 106, t6.basis u = false := fun u hu => by
    rw [h6.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu),
        h4.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h3.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu),
        h2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), h1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu),
        hw0 u (hsub381 275 106 (by decide) u hu)]
  set t7 := run (addOopPad false (yLimb yReg 1) S2 S1) a7 t6
  have h7 := addOopPad_step false (yLimb yReg 1) S2 S1 (by simp [hyl 1 (by decide), S2]; omega) (by simp [S2, S1]; omega) (Or.inl (by simp [S2]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 1 240 35 35 35 (Or.inr (by decide))) t6 a7 (vy 1) (vy 2 + (vy 3 + (vy 6 + (vy 4 + (vy 5 + vy 7)))))
    (fun u hu => ht6_lt70 u (by dsimp only [S1] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨35 + i, by simp; omega, by simp⟩))
    (hy_pres t6 hp6 1 (by decide)) h6.2.2 (by have : S1.length = 35 := (by simp [S1]; omega); rw [this]; omega)
  have hp7 : ∀ u, u ∉ work.take 381 → t7.basis u = s.basis u := fun u hu => (h7.2.1 u (hnot_sub 35 35 (by decide) u hu)).trans (hp6 u hu)
  set t8 := run (addOopPad false (yLimb yReg 0) S1 xBuf) a8 t7
  have h8 := addOopPad_step false (yLimb yReg 0) S1 xBuf (by simp [hyl 0 (by decide), S1]; omega) (by simp [S1, xBuf]; omega) (Or.inl (by simp [S1]; omega))
    (by simpa [xBuf] using nodup_y_w_w hy_nd hw_nd hdisj_yw 0 35 35 0 35 (Or.inr (by decide))) t7 a8 (vy 0) (vy 1 + (vy 2 + (vy 3 + (vy 6 + (vy 4 + (vy 5 + vy 7))))))
    (fun u hu => (h7.2.1 u (work_take_disj hw_nd (by decide) u hu)).trans (ht6_lt70 u (by dsimp only [xBuf] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, Nat.lt_min] at hi; rw [List.getElem_take]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)))
    (hy_pres t7 hp7 0 (by decide)) h7.2.2 (by have : xBuf.length = 35 := (by simp [xBuf]; omega); rw [this]; omega)
  have hp8 : ∀ u, u ∉ work.take 381 → t8.basis u = s.basis u := fun u hu => (h8.2.1 u (fun hm => hnot_sub 0 35 (by decide) u hu (by simpa using hm))).trans (hp7 u hu)
  have ht8_ge275 : ∀ u ∈ (work.drop 275).take 106, t8.basis u = false := fun u hu => by
    rw [h8.2.1 u (fun hm => work_take_disj hw_nd (by decide) u hm hu), h7.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), ht6_ge275 u hu]
  set t9 := run (addNotOopFwd false (yLimb yReg 5) S2 c10_sh) a9 t8
  have h9 := addNotOopFwd_step (yLimb yReg 5) S2 c10_sh (hyl 5 (by decide)) (by simp [hyl 5 (by decide), S2]; omega) (by simp [S2, c10_sh]; omega) (by simp [S2]; omega)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 5 240 35 275 35 (Or.inl (by decide))) t8 a9 (vy 5) (vy 2 + (vy 3 + (vy 6 + (vy 4 + (vy 5 + vy 7)))))
    (fun u hu => ht8_ge275 u (by dsimp only [c10_sh] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))
    (hy_pres t8 hp8 5 (by decide))
    ((regValue_congr _ _ _ (fun u hu => (h8.2.1 u (fun hm => work_take_disj hw_nd (by decide) u hm hu)).trans (h7.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)))).trans h6.2.2)
    (by have : c10_sh.length = 35 := (by simp [c10_sh]; omega); rw [this]; omega)
  have hp9 : ∀ u, u ∉ work.take 381 → t9.basis u = s.basis u := fun u hu => (h9.2.1 u (hnot_sub 275 35 (by decide) u hu)).trans (hp8 u hu)
  set t10 := run (addNotOopFwd false (yLimb yReg 4) xBuf c8_sh) a10 t9
  have h10 := addNotOopFwd_step (yLimb yReg 4) xBuf c8_sh (hyl 4 (by decide)) (by simp [hyl 4 (by decide), xBuf]; omega) (by simp [xBuf, c8_sh]; omega) (by simp [xBuf]; omega)
    (by simpa [xBuf] using nodup_y_w_w hy_nd hw_nd hdisj_yw 4 0 35 310 35 (Or.inl (by decide))) t9 a10 (vy 4) (vy 0 + (vy 1 + (vy 2 + (vy 3 + (vy 6 + (vy 4 + (vy 5 + vy 7)))))))
    (fun u hu => (h9.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (ht8_ge275 u (by dsimp only [c8_sh] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨35 + i, by simp; omega, by simp [show 275 + (35 + i) = 310 + i by omega]⟩)))
    (hy_pres t9 hp9 4 (by decide)) ((regValue_congr _ _ _ (fun u hu => h9.2.1 u (work_take_disj hw_nd (by decide) u hu))).trans h8.2.2)
    (by have : c8_sh.length = 35 := (by simp [c8_sh]; omega); rw [this]; omega)
  have hp10 : ∀ u, u ∉ work.take 381 → t10.basis u = s.basis u := fun u hu => (h10.2.1 u (hnot_sub 310 35 (by decide) u hu)).trans (hp9 u hu)
  set t11 := run (addOopPad true (yLimb yReg 7) c8_sh c8_full) a11 t10
  have h11 := addOopPad_step true (yLimb yReg 7) c8_sh c8_full (by simp [hyl 7 (by decide), c8_sh]; omega) (by simp [c8_sh, c8_full]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 7 310 35 345 36 (Or.inl (by decide))) t10 a11 (vy 7) (vy 0 + (vy 1 + (vy 2 + (vy 3 + (vy 6 + (vy 4 + (vy 5 + vy 7)))))) + (2 ^ 32 - 1 - vy 4))
    (fun u hu => (h10.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans ((h9.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (ht8_ge275 u (by dsimp only [c8_full] at hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi; rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨70 + i, by simp; omega, by simp [show 275 + (70 + i) = 345 + i by omega]⟩))))
    (hy_pres t10 hp10 7 (by decide)) h10.2.2 (by have : c8_full.length = 36 := (by simp [c8_full]; omega); rw [this]; omega)
  have hp11 : ∀ u, u ∉ work.take 381 → t11.basis u = s.basis u := fun u hu => (h11.2.1 u (hnot_sub 345 36 (by decide) u hu)).trans (hp10 u hu)
  have htail9 : ∀ u ∈ work.take 275, t11.basis u = t8.basis u := fun u hu => by
    rw [h11.2.1 u (work_take_disj hw_nd (by decide) u hu), h10.2.1 u (work_take_disj hw_nd (by decide) u hu), h9.2.1 u (work_take_disj hw_nd (by decide) u hu)]
  have hsl275 : ∀ a n, a + n ≤ 275 → ∀ u ∈ (work.drop a).take n, u ∈ work.take 275 := fun a n hle u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨a + i, by simp; omega, by simp⟩
  have ht8_6 : ∀ a n, 70 ≤ a → a + n ≤ 275 → ∀ u ∈ (work.drop a).take n, t8.basis u = t6.basis u := fun a n hlo hhi u hu => by
    rw [h8.2.1 u (fun hm => work_take_disj hw_nd (by omega) u hm hu), h7.2.1 u (work_slice_disj hw_nd (Or.inr (by omega)) u hu)]
  refine ⟨h11.1.trans (h10.1.trans (h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))))))))),
    hp11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h11.2.2]; omega⟩
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [htail9 u (hsl275 70 33 (by decide) u hu), ht8_6 70 33 (by decide) (by decide) u hu,
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h2.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans h1.2.2
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [htail9 u (hsl275 103 34 (by decide) u hu), ht8_6 103 34 (by decide) (by decide) u hu,
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h2.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [htail9 u (hsl275 137 34 (by decide) u hu), ht8_6 137 34 (by decide) (by decide) u hu,
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu),
          h4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h3.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [htail9 u (hsl275 171 34 (by decide) u hu), ht8_6 171 34 (by decide) (by decide) u hu,
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), h5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h4.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by
      rw [htail9 u (hsl275 205 35 (by decide) u hu), ht8_6 205 35 (by decide) (by decide) u hu,
          h6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans (by rw [h5.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by rw [htail9 u (hsl275 240 35 (by decide) u hu), ht8_6 240 35 (by decide) (by decide) u hu])).trans (by rw [h6.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => by rw [htail9 u (hsl275 35 35 (by decide) u hu), h8.2.1 u (fun hm => work_take_disj hw_nd (by decide) u hm hu)])).trans (by rw [h7.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => htail9 u (hsl275 0 35 (by decide) u (by simpa using hu)))).trans (by rw [h8.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => (h11.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h10.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans (by rw [h9.2.2]; omega)
  · exact (regValue_congr _ _ _ (fun u hu => h11.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans (by rw [h10.2.2]; omega)

private theorem yHalf2P1EraseAll_correct (yReg work : List Wire) (hy : yReg.length = 256) (hw : 381 ≤ work.length)
    (hnd : (yReg ++ work).Nodup) (s : State) (m3 : List Bool)
    (h_s57 : regValue ((work.drop 70).take 33) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32)
    (h_c12 : regValue ((work.drop 103).take 34) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32)
    (h_c13 : regValue ((work.drop 137).take 34) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32)
    (h_S4 : regValue ((work.drop 171).take 34) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32)
    (h_S3 : regValue ((work.drop 205).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32)
    (h_S2 : regValue ((work.drop 240).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32)
    (h_S1 : regValue ((work.drop 35).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32)
    (h_x : regValue (work.take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32)
    (h_c10 : regValue ((work.drop 275).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (2 ^ 32 - 1 - (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32))
    (h_c8s : regValue ((work.drop 310).take 35) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (2 ^ 32 - 1 - (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32))
    (h_c8f : regValue ((work.drop 345).take 36) s.basis = (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (2 ^ 32 - 1 - (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32) + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32) :
    let s3 := run (yHalf2P1EraseAll yReg work) m3 s
    s3.phase = s.phase ∧
    (∀ u ∈ (work.drop 35).take 346, s3.basis u = false) ∧
    (∀ u, u ∉ (work.drop 35).take 346 → s3.basis u = s.basis u) := by
  have hy_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yw := disj_of_append hnd
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hvy0 : ∀ k, (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hyl_val0 : ∀ k < 8, regValue (yLimb yReg k) s.basis = (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 := fun k hk => yLimb_val yReg hy k hk s.basis
  obtain ⟨vy, hvy_eq⟩ : ∃ f : Nat → Nat, (fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32) = f := ⟨_, rfl⟩
  have hvy : ∀ k, vy k < 2 ^ 32 := fun k => hvy_eq ▸ hvy0 k
  have hyl_val : ∀ k < 8, regValue (yLimb yReg k) s.basis = vy k := fun k hk => (hyl_val0 k hk).trans (congrFun hvy_eq k)
  have hvy_k : ∀ k, (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 = vy k := fun k => congrFun hvy_eq k
  simp only [hvy_k] at h_s57 h_c12 h_c13 h_S4 h_S3 h_S2 h_S1 h_x h_c10 h_c8s h_c8f
  clear hvy0 hyl_val0 hvy_eq hvy_k
  have hv0 := hvy 0; have hv1 := hvy 1; have hv2 := hvy 2; have hv3 := hvy 3
  have hv4 := hvy 4; have hv5 := hvy 5; have hv6 := hvy 6; have hv7 := hvy 7
  set xBuf := work.take 35; set S1 := (work.drop 35).take 35
  set s57 := (work.drop 70).take 33; set c12 := (work.drop 103).take 34; set c13 := (work.drop 137).take 34
  set S4 := (work.drop 171).take 34; set S3 := (work.drop 205).take 35; set S2 := (work.drop 240).take 35
  set c10_sh := (work.drop 275).take 35; set c8_sh := (work.drop 310).take 35; set c8_full := (work.drop 345).take 36
  have hsub346 : ∀ a n, 35 ≤ a → a + n ≤ 381 → ∀ u ∈ (work.drop a).take n, u ∈ (work.drop 35).take 346 := fun a n hlo hhi u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨a - 35 + i, by simp; omega, by simp [show 35 + (a - 35 + i) = a + i by omega]⟩
  have hnot_sub : ∀ a n, 35 ≤ a → a + n ≤ 381 → ∀ u, u ∉ (work.drop 35).take 346 → u ∉ (work.drop a).take n := fun a n hlo hhi u hu hm => hu (hsub346 a n hlo hhi u hm)
  have hy_pres : ∀ (st : State), (∀ u, u ∉ (work.drop 35).take 346 → st.basis u = s.basis u) → ∀ k < 8, regValue (yLimb yReg k) st.basis = vy k := fun st hst k hk =>
    (regValue_congr _ _ _ (fun u hu => hst u (fun hm => hdisj_yw u (yLimb_sub_mem yReg k u hu) (slice_sub 35 346 u hm)))).trans (hyl_val k hk)
  dsimp only [yHalf2P1EraseAll]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hmE⟩ := run_append10
    (eraseOopPad true (yLimb yReg 7) c8_sh c8_full) (addNotOopRev false (yLimb yReg 4) xBuf c8_sh)
    (addNotOopRev false (yLimb yReg 5) S2 c10_sh) (eraseOopPad false (yLimb yReg 1) S2 S1)
    (eraseOopPad false (yLimb yReg 2) S3 S2) (eraseOopPad true (yLimb yReg 3) S4 S3)
    (eraseOopPad false (yLimb yReg 6) c12 S4) (eraseOopPad true (yLimb yReg 6) s57 c13)
    (eraseOopPad true (yLimb yReg 4) s57 c12) (eraseOopPad true (yLimb yReg 5) (yLimb yReg 7) s57) m3 s
  rw [hmE]; clear hmE
  have h1 := eraseOopPad_step true (yLimb yReg 7) c8_sh c8_full (by simp [hyl 7 (by decide), c8_sh]; omega) (by simp [c8_sh, c8_full]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 7 310 35 345 36 (Or.inl (by decide))) s e1 (vy 7) (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0 + (2 ^ 32 - 1 - vy 4))
    (hyl_val 7 (by decide)) h_c8s (by rw [h_c8f]; omega) (by have : c8_full.length = 36 := (by simp [c8_full]; omega); rw [this]; omega)
  obtain ⟨u1, hu1⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 7) c8_sh c8_full) e1 s = u := ⟨_, rfl⟩
  rw [hu1] at h1 ⊢; clear hu1
  have hp1 : ∀ u, u ∉ (work.drop 35).take 346 → u1.basis u = s.basis u := fun u hu => h1.2.2 u (hnot_sub 345 36 (by decide) (by decide) u hu)
  have h2 := addNotOopRev_step (yLimb yReg 4) xBuf c8_sh (hyl 4 (by decide)) (by simp [hyl 4 (by decide), xBuf]; omega) (by simp [xBuf, c8_sh]; omega) (by simp [xBuf]; omega)
    (by simpa [xBuf] using nodup_y_w_w hy_nd hw_nd hdisj_yw 4 0 35 310 35 (Or.inl (by decide))) u1 e2 (vy 4) (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0)
    (hy_pres u1 hp1 4 (by decide)) ((regValue_congr _ _ _ (fun u hu => h1.2.2 u (work_take_disj hw_nd (by decide) u hu))).trans h_x)
    ((regValue_congr _ _ _ (fun u hu => h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans h_c8s)
    (by have : c8_sh.length = 35 := (by simp [c8_sh]; omega); rw [this]; omega)
  obtain ⟨u2, hu2⟩ : ∃ u : State, run (addNotOopRev false (yLimb yReg 4) xBuf c8_sh) e2 u1 = u := ⟨_, rfl⟩
  rw [hu2] at h2 ⊢; clear hu2
  have hp2 : ∀ u, u ∉ (work.drop 35).take 346 → u2.basis u = s.basis u := fun u hu => (h2.2.2 u (hnot_sub 310 35 (by decide) (by decide) u hu)).trans (hp1 u hu)
  have h3 := addNotOopRev_step (yLimb yReg 5) S2 c10_sh (hyl 5 (by decide)) (by simp [hyl 5 (by decide), S2]; omega) (by simp [S2, c10_sh]; omega) (by simp [S2]; omega)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 5 240 35 275 35 (Or.inl (by decide))) u2 e3 (vy 5) (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2)
    (hy_pres u2 hp2 5 (by decide))
    ((regValue_congr _ _ _ (fun u hu => (h2.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans h_S2)
    ((regValue_congr _ _ _ (fun u hu => (h2.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (h1.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans h_c10)
    (by have : c10_sh.length = 35 := (by simp [c10_sh]; omega); rw [this]; omega)
  obtain ⟨u3, hu3⟩ : ∃ u : State, run (addNotOopRev false (yLimb yReg 5) S2 c10_sh) e3 u2 = u := ⟨_, rfl⟩
  rw [hu3] at h3 ⊢; clear hu3
  have hp3 : ∀ u, u ∉ (work.drop 35).take 346 → u3.basis u = s.basis u := fun u hu => (h3.2.2 u (hnot_sub 275 35 (by decide) (by decide) u hu)).trans (hp2 u hu)
  have hu3_lt275 : ∀ a n, a + n ≤ 275 → ∀ u ∈ (work.drop a).take n, u3.basis u = s.basis u := fun a n hle u hu => by
    rw [h3.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu), h2.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu), h1.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)]
  have h4 := eraseOopPad_step false (yLimb yReg 1) S2 S1 (by simp [hyl 1 (by decide), S2]; omega) (by simp [S2, S1]; omega) (Or.inl (by simp [S2]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 1 240 35 35 35 (Or.inr (by decide))) u3 e4 (vy 1) (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2)
    (hy_pres u3 hp3 1 (by decide))
    ((regValue_congr _ _ _ (hu3_lt275 240 35 (by decide))).trans h_S2)
    ((regValue_congr _ _ _ (hu3_lt275 35 35 (by decide))).trans (by rw [h_S1]; omega))
    (by have : S1.length = 35 := (by simp [S1]; omega); rw [this]; omega)
  obtain ⟨u4, hu4⟩ : ∃ u : State, run (eraseOopPad false (yLimb yReg 1) S2 S1) e4 u3 = u := ⟨_, rfl⟩
  rw [hu4] at h4 ⊢; clear hu4
  have hp4 : ∀ u, u ∉ (work.drop 35).take 346 → u4.basis u = s.basis u := fun u hu => (h4.2.2 u (hnot_sub 35 35 (by decide) (by decide) u hu)).trans (hp3 u hu)
  have hu4_70_275 : ∀ a n, 70 ≤ a → a + n ≤ 275 → ∀ u ∈ (work.drop a).take n, u4.basis u = s.basis u := fun a n hlo hhi u hu =>
    (h4.2.2 u (work_slice_disj hw_nd (Or.inr (by omega)) u hu)).trans (hu3_lt275 a n hhi u hu)
  have h5 := eraseOopPad_step false (yLimb yReg 2) S3 S2 (by simp [hyl 2 (by decide), S3]; omega) (by simp [S3, S2]; omega) (Or.inl (by simp [S3]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 2 205 35 240 35 (Or.inl (by decide))) u4 e5 (vy 2) (vy 5 + vy 7 + vy 4 + vy 6 + vy 3)
    (hy_pres u4 hp4 2 (by decide)) ((regValue_congr _ _ _ (hu4_70_275 205 35 (by decide) (by decide))).trans h_S3)
    ((regValue_congr _ _ _ (hu4_70_275 240 35 (by decide) (by decide))).trans (by rw [h_S2]; omega))
    (by have : S2.length = 35 := (by simp [S2]; omega); rw [this]; omega)
  obtain ⟨u5, hu5⟩ : ∃ u : State, run (eraseOopPad false (yLimb yReg 2) S3 S2) e5 u4 = u := ⟨_, rfl⟩
  rw [hu5] at h5 ⊢; clear hu5
  have hp5 : ∀ u, u ∉ (work.drop 35).take 346 → u5.basis u = s.basis u := fun u hu => (h5.2.2 u (hnot_sub 240 35 (by decide) (by decide) u hu)).trans (hp4 u hu)
  have hu5_70_240 : ∀ a n, 70 ≤ a → a + n ≤ 240 → ∀ u ∈ (work.drop a).take n, u5.basis u = s.basis u := fun a n hlo hhi u hu =>
    (h5.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hu4_70_275 a n hlo (by omega) u hu)
  have h6 := eraseOopPad_step true (yLimb yReg 3) S4 S3 (by simp [hyl 3 (by decide), S4]; omega) (by simp [S4, S3]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 3 171 34 205 35 (Or.inl (by decide))) u5 e6 (vy 3) (vy 5 + vy 7 + vy 4 + vy 6)
    (hy_pres u5 hp5 3 (by decide)) ((regValue_congr _ _ _ (hu5_70_240 171 34 (by decide) (by decide))).trans h_S4)
    ((regValue_congr _ _ _ (hu5_70_240 205 35 (by decide) (by decide))).trans (by rw [h_S3]; omega))
    (by have : S3.length = 35 := (by simp [S3]; omega); rw [this]; omega)
  obtain ⟨u6, hu6⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 3) S4 S3) e6 u5 = u := ⟨_, rfl⟩
  rw [hu6] at h6 ⊢; clear hu6
  have hp6 : ∀ u, u ∉ (work.drop 35).take 346 → u6.basis u = s.basis u := fun u hu => (h6.2.2 u (hnot_sub 205 35 (by decide) (by decide) u hu)).trans (hp5 u hu)
  have hu6_70_205 : ∀ a n, 70 ≤ a → a + n ≤ 205 → ∀ u ∈ (work.drop a).take n, u6.basis u = s.basis u := fun a n hlo hhi u hu =>
    (h6.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hu5_70_240 a n hlo (by omega) u hu)
  have h7 := eraseOopPad_step false (yLimb yReg 6) c12 S4 (by simp [hyl 6 (by decide), c12]; omega) (by simp [c12, S4]; omega) (Or.inl (by simp [c12]; omega))
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 103 34 171 34 (Or.inl (by decide))) u6 e7 (vy 6) (vy 5 + vy 7 + vy 4)
    (hy_pres u6 hp6 6 (by decide)) ((regValue_congr _ _ _ (hu6_70_205 103 34 (by decide) (by decide))).trans h_c12)
    ((regValue_congr _ _ _ (hu6_70_205 171 34 (by decide) (by decide))).trans (by rw [h_S4]; omega))
    (by have : S4.length = 34 := (by simp [S4]; omega); rw [this]; omega)
  obtain ⟨u7, hu7⟩ : ∃ u : State, run (eraseOopPad false (yLimb yReg 6) c12 S4) e7 u6 = u := ⟨_, rfl⟩
  rw [hu7] at h7 ⊢; clear hu7
  have hp7 : ∀ u, u ∉ (work.drop 35).take 346 → u7.basis u = s.basis u := fun u hu => (h7.2.2 u (hnot_sub 171 34 (by decide) (by decide) u hu)).trans (hp6 u hu)
  have hu7_70_171 : ∀ a n, 70 ≤ a → a + n ≤ 171 → ∀ u ∈ (work.drop a).take n, u7.basis u = s.basis u := fun a n hlo hhi u hu =>
    (h7.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hu6_70_205 a n hlo (by omega) u hu)
  have h8 := eraseOopPad_step true (yLimb yReg 6) s57 c13 (by simp [hyl 6 (by decide), s57]; omega) (by simp [s57, c13]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 6 70 33 137 34 (Or.inl (by decide))) u7 e8 (vy 6) (vy 5 + vy 7)
    (hy_pres u7 hp7 6 (by decide)) ((regValue_congr _ _ _ (hu7_70_171 70 33 (by decide) (by decide))).trans h_s57)
    ((regValue_congr _ _ _ (hu7_70_171 137 34 (by decide) (by decide))).trans (by rw [h_c13]; omega))
    (by have : c13.length = 34 := (by simp [c13]; omega); rw [this]; omega)
  obtain ⟨u8, hu8⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 6) s57 c13) e8 u7 = u := ⟨_, rfl⟩
  rw [hu8] at h8 ⊢; clear hu8
  have hp8 : ∀ u, u ∉ (work.drop 35).take 346 → u8.basis u = s.basis u := fun u hu => (h8.2.2 u (hnot_sub 137 34 (by decide) (by decide) u hu)).trans (hp7 u hu)
  have hu8_70_137 : ∀ a n, 70 ≤ a → a + n ≤ 137 → ∀ u ∈ (work.drop a).take n, u8.basis u = s.basis u := fun a n hlo hhi u hu =>
    (h8.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hu7_70_171 a n hlo (by omega) u hu)
  have h9 := eraseOopPad_step true (yLimb yReg 4) s57 c12 (by simp [hyl 4 (by decide), s57]; omega) (by simp [s57, c12]; omega) (Or.inr rfl)
    (nodup_y_w_w hy_nd hw_nd hdisj_yw 4 70 33 103 34 (Or.inl (by decide))) u8 e9 (vy 4) (vy 5 + vy 7)
    (hy_pres u8 hp8 4 (by decide)) ((regValue_congr _ _ _ (hu8_70_137 70 33 (by decide) (by decide))).trans h_s57)
    ((regValue_congr _ _ _ (hu8_70_137 103 34 (by decide) (by decide))).trans (by rw [h_c12]; omega))
    (by have : c12.length = 34 := (by simp [c12]; omega); rw [this]; omega)
  obtain ⟨u9, hu9⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 4) s57 c12) e9 u8 = u := ⟨_, rfl⟩
  rw [hu9] at h9 ⊢; clear hu9
  have hp9 : ∀ u, u ∉ (work.drop 35).take 346 → u9.basis u = s.basis u := fun u hu => (h9.2.2 u (hnot_sub 103 34 (by decide) (by decide) u hu)).trans (hp8 u hu)
  have h10 := eraseOopPad_step true (yLimb yReg 5) (yLimb yReg 7) s57 (by simp [hyl 5 (by decide), hyl 7 (by decide)]) (by simp [s57, hyl 7 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 5 7 70 33 (by decide) (by decide) (by decide)) u9 e10 (vy 5) (vy 7)
    (hy_pres u9 hp9 5 (by decide)) (hy_pres u9 hp9 7 (by decide))
    ((regValue_congr _ _ _ (fun u hu => (h9.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (hu8_70_137 70 33 (by decide) (by decide) u hu))).trans h_s57)
    (by have : s57.length = 33 := (by simp [s57]; omega); rw [this]; omega)
  obtain ⟨u10, hu10⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 5) (yLimb yReg 7) s57) e10 u9 = u := ⟨_, rfl⟩
  rw [hu10] at h10 ⊢; clear hu10
  have hp10 : ∀ u, u ∉ (work.drop 35).take 346 → u10.basis u = s.basis u := fun u hu => (h10.2.2 u (hnot_sub 70 33 (by decide) (by decide) u hu)).trans (hp9 u hu)
  refine ⟨h10.1.trans (h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))))))), fun u hu => ?_, hp10⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hj
  rw [List.getElem_take, List.getElem_drop]
  set k := 35 + j
  have hmem_sl : ∀ a n, a ≤ k → k < a + n → work[k]'(by omega) ∈ (work.drop a).take n := fun a n h1' h2' =>
    List.mem_iff_getElem.mpr ⟨k - a, by simp; omega, by simp [show a + (k - a) = k by omega]⟩
  have hnmem_sl : ∀ a n, k < a ∨ a + n ≤ k → work[k]'(by omega) ∉ (work.drop a).take n := fun a n hout hm => by
    obtain ⟨m, hm', he⟩ := List.getElem_of_mem hm
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hm'; simp only [List.getElem_take, List.getElem_drop] at he
    have := (List.Nodup.getElem_inj_iff hw_nd).mp he; omega
  by_cases h0 : k < 70
  · rw [h10.2.2 _ (hnmem_sl 70 33 (by omega)), h9.2.2 _ (hnmem_sl 103 34 (by omega)), h8.2.2 _ (hnmem_sl 137 34 (by omega)),
        h7.2.2 _ (hnmem_sl 171 34 (by omega)), h6.2.2 _ (hnmem_sl 205 35 (by omega)), h5.2.2 _ (hnmem_sl 240 35 (by omega))]
    exact h4.2.1 _ (hmem_sl 35 35 (by omega) h0)
  · by_cases h1' : k < 103
    · exact h10.2.1 _ (hmem_sl 70 33 (by omega) h1')
    · rw [h10.2.2 _ (hnmem_sl 70 33 (by omega))]
      by_cases h2' : k < 137
      · exact h9.2.1 _ (hmem_sl 103 34 (by omega) h2')
      · rw [h9.2.2 _ (hnmem_sl 103 34 (by omega))]
        by_cases h3' : k < 171
        · exact h8.2.1 _ (hmem_sl 137 34 (by omega) h3')
        · rw [h8.2.2 _ (hnmem_sl 137 34 (by omega))]
          by_cases h4' : k < 205
          · exact h7.2.1 _ (hmem_sl 171 34 (by omega) h4')
          · rw [h7.2.2 _ (hnmem_sl 171 34 (by omega))]
            by_cases h5' : k < 240
            · exact h6.2.1 _ (hmem_sl 205 35 (by omega) h5')
            · rw [h6.2.2 _ (hnmem_sl 205 35 (by omega))]
              by_cases h6' : k < 275
              · exact h5.2.1 _ (hmem_sl 240 35 (by omega) h6')
              · rw [h5.2.2 _ (hnmem_sl 240 35 (by omega)), h4.2.2 _ (hnmem_sl 35 35 (by omega))]
                by_cases h7' : k < 310
                · exact h3.2.1 _ (hmem_sl 275 35 (by omega) h7')
                · rw [h3.2.2 _ (hnmem_sl 275 35 (by omega))]
                  by_cases h8' : k < 345
                  · exact h2.2.1 _ (hmem_sl 310 35 (by omega) h8')
                  · rw [h2.2.2 _ (hnmem_sl 310 35 (by omega))]
                    exact h1.2.1 _ (hmem_sl 345 36 (by omega) (by omega))

private theorem yHalf2Phase2Prog_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (view work : List Wire) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (view ++ work).Nodup) (s : State) (m4 : List Bool)
    (hd35 : ∀ u ∈ work.drop 35, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold false 1 68 g ((ptriVal 35 (regValue (work.take 35) s.basis : Int)).toNat / 2) (regValue view s.basis)) :
    let out := run (yHalf2Phase2Prog g view work) m4 s
    out.phase = s.phase ∧ (∀ u, u ∉ view → out.basis u = s.basis u) ∧ regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) = ((regValue view s.basis : Nat) : ECDSAAdd.Fp) -
      (ptriVal 35 (regValue (work.take 35) s.basis : Int) : ECDSAAdd.Fp) := by
  have hv_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_vw := disj_of_append hnd
  set xBuf := work.take 35; set prodAct := (work.drop 35).take 68; set leafHold := (work.drop 103).take 561
  set scratch2 := work.drop 664; set z0 := scratch2.getD 0 0
  have hsc2_nd : scratch2.Nodup := hw_nd.sublist (List.drop_sublist 664 _)
  have hz0_eq : z0 = scratch2[0]'(by simp [scratch2]; omega) := List.getD_eq_getElem _ _ (by simp [scratch2]; omega)
  have hz0_m : z0 ∈ scratch2 := hz0_eq ▸ List.getElem_mem _
  have hpa_d35 : ∀ u ∈ prodAct, u ∈ work.drop 35 := fun _ hu => List.mem_of_mem_take hu
  have hho_d35 : ∀ u ∈ leafHold, u ∈ work.drop 35 := fun u hu => by have h' := List.mem_of_mem_take hu; rw [show (103 : Nat) = 35 + 68 from rfl, ← List.drop_drop] at h'; exact List.mem_of_mem_drop h'
  have hsc_d35 : ∀ u ∈ scratch2, u ∈ work.drop 35 := fun u hu => by dsimp only [scratch2] at hu; rw [show (664 : Nat) = 35 + 629 from rfl, ← List.drop_drop] at hu; exact List.mem_of_mem_drop hu
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := List.nodup_cons.mpr ⟨fun hm => by
    simp only [List.mem_append] at hm; rcases hm with (h | h) | h
    · exact slice_disj_drop hw_nd (a1 := 0) (n1 := 35) (a2 := 664) (by decide) z0 (by simpa using h) hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m
    · exact slice_disj_drop hw_nd (by decide) z0 h hz0_m,
    nodup_append3 (hw_nd.sublist (List.take_sublist 35 _)) (slice_nodup hw_nd 35 68) (slice_nodup hw_nd 103 561)
      (work_take_disj hw_nd (by decide)) (work_take_disj hw_nd (by decide)) (work_slice_disj hw_nd (Or.inl (by decide)))⟩
  have hnd_f : (prodAct ++ view ++ scratch2.take (67 + g)).Nodup :=
    nodup_append3 (slice_nodup hw_nd 35 68) hv_nd (hsc2_nd.sublist (List.take_sublist _ _))
      (fun u hu hm => hdisj_vw u hm (slice_sub 35 68 u hu))
      (fun u hu hm => slice_disj_drop hw_nd (by decide) u hu (List.mem_of_mem_take hm))
      (fun u hu hm => hdisj_vw u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
  dsimp only [yHalf2Phase2Prog]
  obtain ⟨p1, p2, p3, hmP⟩ := run_append3 (ptriLeafFwd z0 xBuf prodAct leafHold) (foldWindowedPad0 false 1 68 g prodAct view (scratch2.take (67 + g))) (ptriLeafRev z0 xBuf prodAct leafHold) m4 s
  rw [hmP]
  have hx35 : xBuf.length = 35 := by simp [xBuf]; omega
  set q1 := run (ptriLeafFwd z0 xBuf prodAct leafHold) p1 s
  have hq1 := ptriLeafFwd_correct z0 xBuf prodAct leafHold (by rw [hx35]; decide) (by rw [hx35]; simp [prodAct]; omega) (by rw [hx35]; simp [leafHold]; omega) hnd_ptri s p1
    (hd35 _ (hsc_d35 _ hz0_m)) (fun u hu => hd35 u (hpa_d35 u hu)) (fun u hu => hd35 u (hho_d35 u hu))
  have hq1_eq0 : q1 = run (ptriLeafFwd z0 xBuf prodAct leafHold) [] s := run_meas_zero_irrel _ s p1 [] (ptriLeafFwd_counts z0 xBuf prodAct leafHold (by rw [hx35]; decide) (by rw [hx35]; simp [prodAct]; omega) (by rw [hx35]; simp [leafHold]; omega)).2
  have hq1_v : regValue view q1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => hq1.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'; exact hdisj_vw u hu (slice_sub 35 68 u h'); exact hdisj_vw u hu (slice_sub 103 561 u h')))
  have hq1_sc : ∀ u ∈ scratch2, q1.basis u = false := fun u hu => (hq1.2.1 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'; exact slice_disj_drop hw_nd (by decide) u h' hu; exact slice_disj_drop hw_nd (by decide) u h' hu)).trans (hd35 u (hsc_d35 u hu))
  have hpa_val : regValue prodAct q1.basis = (ptriVal 35 (regValue xBuf s.basis : Int)).toNat / 2 := by
    have hxlt : regValue xBuf s.basis < 2 ^ 35 := hx35 ▸ regValue_lt xBuf s.basis
    have hpb := ptri_bounds (m := 35) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hxlt)
    have h2e := hq1.2.2; rw [hx35] at h2e
    have h2n : 2 * regValue prodAct q1.basis = (ptriVal 35 (regValue xBuf s.basis : Int)).toNat := by
      have hcast : ((2 * regValue prodAct q1.basis : Nat) : Int) = ((ptriVal 35 (regValue xBuf s.basis : Int)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
      exact Int.ofNat.inj hcast
    omega
  set q2 := run (foldWindowedPad0 false 1 68 g prodAct view (scratch2.take (67 + g))) p2 q1
  have hq2 := foldWindowedPad0_correct false 1 68 g prodAct view (scratch2.take (67 + g)) (by decide) (by simp [prodAct]; omega) (by omega) hv (by omega) (by simp [scratch2]; omega) hnd_f q1 p2
    (fun u hu => hq1_sc u (List.mem_of_mem_take hu)) (by rw [hq1_v]; exact hv_lt) (by rw [hpa_val, hq1_v]; exact hgood)
  set q3 := run (ptriLeafRev z0 xBuf prodAct leafHold) p3 q2
  have hq3 := ptriLeafRev_roundtrip z0 xBuf prodAct leafHold (by rw [hx35]; decide) (by rw [hx35]; simp [prodAct]; omega) (by rw [hx35]; simp [leafHold]; omega) hnd_ptri s q2 p3
    (fun u hu => hd35 u (hpa_d35 u hu)) (fun u hu => hd35 u (hho_d35 u hu))
    (by rw [← hq1_eq0]; intro u hu; apply hq2.2.1; intro hmv
        simp only [List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | ((h' | h') | h')
        · exact hdisj_vw _ hmv (List.mem_of_mem_drop hz0_m)
        · exact hdisj_vw _ hmv (List.mem_of_mem_take h')
        · exact hdisj_vw _ hmv (slice_sub 35 68 _ h')
        · exact hdisj_vw _ hmv (slice_sub 103 561 _ h'))
  have hq3_v : regValue view q3.basis = regValue view q2.basis := regValue_congr _ _ _ (fun u hu => hq3.2.2.2 u (fun hm => by
    rcases List.mem_append.mp hm with h' | h'; exact hdisj_vw u hu (slice_sub 35 68 u h'); exact hdisj_vw u hu (slice_sub 103 561 u h')))
  refine ⟨hq3.1.trans (hq2.1.trans hq1.1), fun u hu => ?_, by rw [hq3_v]; exact hq2.2.2.1, ?_⟩
  · by_cases hmpa : u ∈ prodAct
    · rw [hq3.2.1 u hmpa, hd35 u (hpa_d35 u hmpa)]
    · by_cases hmho : u ∈ leafHold
      · rw [hq3.2.2.1 u hmho, hd35 u (hho_d35 u hmho)]
      · have hnp : u ∉ prodAct ++ leafHold := by simp [hmpa, hmho]
        rw [hq3.2.2.2 u hnp, hq2.2.1 u hu, hq1.2.1 u hnp]
  · rw [hq3_v, hq2.2.2.2, hq1_v]
    have h2pa : ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((regValue prodAct q1.basis : Nat) : ECDSAAdd.Fp) = (ptriVal 35 (regValue xBuf s.basis : Int) : ECDSAAdd.Fp) := by
      have h2e := hq1.2.2; rw [hx35] at h2e
      have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h2e
      simpa only [pow_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat] using hcast
    simp only [Bool.false_eq_true, ↓reduceIte]; linear_combination -h2pa

private theorem yHalf2Phase3Prog_correct (yReg work : List Wire) (hy : yReg.length = 256) (hw : 235 ≤ work.length)
    (hnd : (yReg ++ work).Nodup) (s : State) (m5 : List Bool)
    (hd35 : ∀ u ∈ (work.drop 35).take 200, s.basis u = false)
    (hx : regValue (work.take 35) s.basis =
      (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32 +
      (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32 +
      (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32 +
      (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32) :
    let out := run (yHalf2Phase3Prog yReg work) m5 s
    out.phase = s.phase ∧ (∀ u ∈ work.take 235, out.basis u = false) ∧ (∀ u, u ∉ work.take 235 → out.basis u = s.basis u) := by
  have hy_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yw := disj_of_append hnd
  have hyl : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hvy0 : ∀ k, (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hyl_val0 : ∀ k < 8, regValue (yLimb yReg k) s.basis = (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 := fun k hk => yLimb_val yReg hy k hk s.basis
  obtain ⟨vy, hvy_eq⟩ : ∃ f : Nat → Nat, (fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32) = f := ⟨_, rfl⟩
  have hvy : ∀ k, vy k < 2 ^ 32 := fun k => hvy_eq ▸ hvy0 k
  have hyl_val : ∀ k < 8, regValue (yLimb yReg k) s.basis = vy k := fun k hk => (hyl_val0 k hk).trans (congrFun hvy_eq k)
  have hvy_k : ∀ k, (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 = vy k := fun k => congrFun hvy_eq k
  simp only [hvy_k] at hx
  clear hvy0 hyl_val0 hvy_eq hvy_k
  have hv0 := hvy 0; have hv1 := hvy 1; have hv2 := hvy 2; have hv3 := hvy 3
  have hv4 := hvy 4; have hv5 := hvy 5; have hv6 := hvy 6; have hv7 := hvy 7
  set xBuf := work.take 35
  set t01 := (work.drop 35).take 33; set t23 := (work.drop 68).take 33; set t45 := (work.drop 101).take 33
  set t67 := (work.drop 134).take 33; set t03 := (work.drop 167).take 34; set t47 := (work.drop 201).take 34
  have hsub200 : ∀ a n, 35 ≤ a → a + n ≤ 235 → ∀ u ∈ (work.drop a).take n, u ∈ (work.drop 35).take 200 := fun a n hlo hhi u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨a - 35 + i, by simp; omega, by simp [show 35 + (a - 35 + i) = a + i by omega]⟩
  have hsub235 : ∀ a n, a + n ≤ 235 → ∀ u ∈ (work.drop a).take n, u ∈ work.take 235 := fun a n hhi u hu => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_drop]; exact List.mem_iff_getElem.mpr ⟨a + i, by simp; omega, by simp⟩
  have hnot235 : ∀ a n, a + n ≤ 235 → ∀ u, u ∉ work.take 235 → u ∉ (work.drop a).take n := fun a n hhi u hu hm => hu (hsub235 a n hhi u hm)
  have hy_pres : ∀ (st : State), (∀ u, u ∉ work.take 235 → st.basis u = s.basis u) → ∀ k < 8, regValue (yLimb yReg k) st.basis = vy k := fun st hst k hk =>
    (regValue_congr _ _ _ (fun u hu => hst u (fun hm => hdisj_yw u (yLimb_sub_mem yReg k u hu) (List.mem_of_mem_take hm)))).trans (hyl_val k hk)
  have hnd_www : ∀ a1 n1 a2 n2 a3 n3, (a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1) → (a1 + n1 ≤ a3 ∨ a3 + n3 ≤ a1) → (a2 + n2 ≤ a3 ∨ a3 + n3 ≤ a2) →
      ((work.drop a1).take n1 ++ (work.drop a2).take n2 ++ (work.drop a3).take n3).Nodup := fun a1 n1 a2 n2 a3 n3 h12 h13 h23 =>
    nodup_append3 (slice_nodup hw_nd a1 n1) (slice_nodup hw_nd a2 n2) (slice_nodup hw_nd a3 n3)
      (work_slice_disj hw_nd h12) (work_slice_disj hw_nd h13) (work_slice_disj hw_nd h23)
  dsimp only [yHalf2Phase3Prog]
  obtain ⟨mF, mR, hmFR⟩ := run_append2 (yHalf2Phase3Fwd yReg work) (yHalf2Phase3Rev yReg work) m5 s
  rw [hmFR]
  set sF := run (yHalf2Phase3Fwd yReg work) mF s
  have hF : sF.phase = s.phase ∧ (∀ u, u ∉ (work.drop 35).take 200 → sF.basis u = s.basis u) ∧
      regValue t01 sF.basis = vy 0 + vy 1 ∧ regValue t23 sF.basis = vy 2 + vy 3 ∧
      regValue t45 sF.basis = vy 4 + vy 5 ∧ regValue t67 sF.basis = vy 6 + vy 7 ∧
      regValue t03 sF.basis = vy 0 + vy 1 + vy 2 + vy 3 ∧ regValue t47 sF.basis = vy 4 + vy 5 + vy 6 + vy 7 := by
    dsimp only [sF, yHalf2Phase3Fwd]
    obtain ⟨f1, f2, f3, f4, f5, f6, hmF⟩ := run_append6
      (addOopPad true (yLimb yReg 0) (yLimb yReg 1) t01) (addOopPad true (yLimb yReg 2) (yLimb yReg 3) t23)
      (addOopPad true (yLimb yReg 4) (yLimb yReg 5) t45) (addOopPad true (yLimb yReg 6) (yLimb yReg 7) t67)
      (addOopPad true t01 t23 t03) (addOopPad true t45 t67 t47) mF s
    rw [hmF]
    have hnot200 : ∀ a n, 35 ≤ a → a + n ≤ 235 → ∀ u, u ∉ (work.drop 35).take 200 → u ∉ (work.drop a).take n := fun a n hlo hhi u hu hm => hu (hsub200 a n hlo hhi u hm)
    set w1 := run (addOopPad true (yLimb yReg 0) (yLimb yReg 1) t01) f1 s
    have hw1 := addOopPad_step true (yLimb yReg 0) (yLimb yReg 1) t01 (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [t01, hyl 1 (by decide)]; omega) (Or.inr rfl)
      (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 0 1 35 33 (by decide) (by decide) (by decide)) s f1 (vy 0) (vy 1)
      (fun u hu => hd35 u (hsub200 35 33 (by decide) (by decide) u hu)) (hyl_val 0 (by decide)) (hyl_val 1 (by decide)) (by have : t01.length = 33 := (by simp [t01]; omega); rw [this]; omega)
    have hp1 : ∀ u, u ∉ (work.drop 35).take 200 → w1.basis u = s.basis u := fun u hu => hw1.2.1 u (hnot200 35 33 (by decide) (by decide) u hu)
    set w2 := run (addOopPad true (yLimb yReg 2) (yLimb yReg 3) t23) f2 w1
    have hw2 := addOopPad_step true (yLimb yReg 2) (yLimb yReg 3) t23 (by simp [hyl 2 (by decide), hyl 3 (by decide)]) (by simp [t23, hyl 3 (by decide)]; omega) (Or.inr rfl)
      (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 2 3 68 33 (by decide) (by decide) (by decide)) w1 f2 (vy 2) (vy 3)
      (fun u hu => (hw1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (hd35 u (hsub200 68 33 (by decide) (by decide) u hu)))
      (hy_pres w1 (fun u hu => hp1 u (fun hm => hu (hsub235 35 200 (by decide) u hm))) 2 (by decide))
      (hy_pres w1 (fun u hu => hp1 u (fun hm => hu (hsub235 35 200 (by decide) u hm))) 3 (by decide)) (by have : t23.length = 33 := (by simp [t23]; omega); rw [this]; omega)
    have hp2 : ∀ u, u ∉ (work.drop 35).take 200 → w2.basis u = s.basis u := fun u hu => (hw2.2.1 u (hnot200 68 33 (by decide) (by decide) u hu)).trans (hp1 u hu)
    set w3 := run (addOopPad true (yLimb yReg 4) (yLimb yReg 5) t45) f3 w2
    have hw3 := addOopPad_step true (yLimb yReg 4) (yLimb yReg 5) t45 (by simp [hyl 4 (by decide), hyl 5 (by decide)]) (by simp [t45, hyl 5 (by decide)]; omega) (Or.inr rfl)
      (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 4 5 101 33 (by decide) (by decide) (by decide)) w2 f3 (vy 4) (vy 5)
      (fun u hu => (hw2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans ((hw1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (hd35 u (hsub200 101 33 (by decide) (by decide) u hu))))
      (hy_pres w2 (fun u hu => hp2 u (fun hm => hu (hsub235 35 200 (by decide) u hm))) 4 (by decide))
      (hy_pres w2 (fun u hu => hp2 u (fun hm => hu (hsub235 35 200 (by decide) u hm))) 5 (by decide)) (by have : t45.length = 33 := (by simp [t45]; omega); rw [this]; omega)
    have hp3 : ∀ u, u ∉ (work.drop 35).take 200 → w3.basis u = s.basis u := fun u hu => (hw3.2.1 u (hnot200 101 33 (by decide) (by decide) u hu)).trans (hp2 u hu)
    set w4 := run (addOopPad true (yLimb yReg 6) (yLimb yReg 7) t67) f4 w3
    have hw4 := addOopPad_step true (yLimb yReg 6) (yLimb yReg 7) t67 (by simp [hyl 6 (by decide), hyl 7 (by decide)]) (by simp [t67, hyl 7 (by decide)]; omega) (Or.inr rfl)
      (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 6 7 134 33 (by decide) (by decide) (by decide)) w3 f4 (vy 6) (vy 7)
      (fun u hu => by rw [hw3.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hw2.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hw1.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu), hd35 u (hsub200 134 33 (by decide) (by decide) u hu)])
      (hy_pres w3 (fun u hu => hp3 u (fun hm => hu (hsub235 35 200 (by decide) u hm))) 6 (by decide))
      (hy_pres w3 (fun u hu => hp3 u (fun hm => hu (hsub235 35 200 (by decide) u hm))) 7 (by decide)) (by have : t67.length = 33 := (by simp [t67]; omega); rw [this]; omega)
    have hp4 : ∀ u, u ∉ (work.drop 35).take 200 → w4.basis u = s.basis u := fun u hu => (hw4.2.1 u (hnot200 134 33 (by decide) (by decide) u hu)).trans (hp3 u hu)
    have hw4_ge167 : ∀ a n, 167 ≤ a → a + n ≤ 235 → ∀ u ∈ (work.drop a).take n, w4.basis u = false := fun a n hlo hhi u hu => by
      rw [hw4.2.1 u (work_slice_disj hw_nd (Or.inr (by omega)) u hu), hw3.2.1 u (work_slice_disj hw_nd (Or.inr (by omega)) u hu),
          hw2.2.1 u (work_slice_disj hw_nd (Or.inr (by omega)) u hu), hw1.2.1 u (work_slice_disj hw_nd (Or.inr (by omega)) u hu), hd35 u (hsub200 a n (by omega) hhi u hu)]
    set w5 := run (addOopPad true t01 t23 t03) f5 w4
    have hw5 := addOopPad_step true t01 t23 t03 (by simp [t01, t23]; omega) (by simp [t23, t03]; omega) (Or.inr rfl)
      (hnd_www 35 33 68 33 167 34 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) w4 f5 (vy 0 + vy 1) (vy 2 + vy 3)
      (hw4_ge167 167 34 (by decide) (by decide))
      ((regValue_congr _ _ _ (fun u hu => by rw [hw4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw2.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans hw1.2.2)
      ((regValue_congr _ _ _ (fun u hu => by rw [hw4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans hw2.2.2)
      (by have : t03.length = 34 := (by simp [t03]; omega); rw [this]; omega)
    have hp5 : ∀ u, u ∉ (work.drop 35).take 200 → w5.basis u = s.basis u := fun u hu => (hw5.2.1 u (hnot200 167 34 (by decide) (by decide) u hu)).trans (hp4 u hu)
    set w6 := run (addOopPad true t45 t67 t47) f6 w5
    have hw6 := addOopPad_step true t45 t67 t47 (by simp [t45, t67]; omega) (by simp [t67, t47]; omega) (Or.inr rfl)
      (hnd_www 101 33 134 33 201 34 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) w5 f6 (vy 4 + vy 5) (vy 6 + vy 7)
      (fun u hu => (hw5.2.1 u (work_slice_disj hw_nd (Or.inr (by decide)) u hu)).trans (hw4_ge167 201 34 (by decide) (by decide) u hu))
      ((regValue_congr _ _ _ (fun u hu => (hw5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (hw4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)))).trans hw3.2.2)
      ((regValue_congr _ _ _ (fun u hu => hw5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans hw4.2.2)
      (by have : t47.length = 34 := (by simp [t47]; omega); rw [this]; omega)
    have hp6 : ∀ u, u ∉ (work.drop 35).take 200 → w6.basis u = s.basis u := fun u hu => (hw6.2.1 u (hnot200 201 34 (by decide) (by decide) u hu)).trans (hp5 u hu)
    refine ⟨hw6.1.trans (hw5.1.trans (hw4.1.trans (hw3.1.trans (hw2.1.trans hw1.1)))), hp6, ?_, ?_, ?_, ?_, ?_, by rw [hw6.2.2]; omega⟩
    · exact (regValue_congr _ _ _ (fun u hu => by rw [hw6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw2.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans hw1.2.2
    · exact (regValue_congr _ _ _ (fun u hu => by rw [hw6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw3.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans hw2.2.2
    · exact (regValue_congr _ _ _ (fun u hu => by rw [hw6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw4.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans hw3.2.2
    · exact (regValue_congr _ _ _ (fun u hu => by rw [hw6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu), hw5.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)])).trans hw4.2.2
    · exact (regValue_congr _ _ _ (fun u hu => hw6.2.1 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu))).trans (by rw [hw5.2.2]; omega)
  set sR := run (yHalf2Phase3Rev yReg work) mR sF
  dsimp only [sR, yHalf2Phase3Rev]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, hmR⟩ := run_append7
    (eraseOopPad true t03 t47 xBuf) (eraseOopPad true t45 t67 t47) (eraseOopPad true t01 t23 t03)
    (eraseOopPad true (yLimb yReg 6) (yLimb yReg 7) t67) (eraseOopPad true (yLimb yReg 4) (yLimb yReg 5) t45)
    (eraseOopPad true (yLimb yReg 2) (yLimb yReg 3) t23) (eraseOopPad true (yLimb yReg 0) (yLimb yReg 1) t01) mR sF
  rw [hmR]; clear hmR
  have hsF_x : regValue xBuf sF.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + vy 6 + vy 7 :=
    (regValue_congr _ _ _ (fun u hu => hF.2.1 u (work_take_disj hw_nd (by decide) u hu))).trans hx
  have hv1' := eraseOopPad_step true t03 t47 xBuf (by simp [t03, t47]; omega) (by simp [t47, xBuf]; omega) (Or.inr rfl)
    (by simpa [xBuf] using hnd_www 167 34 201 34 0 35 (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide))) sF r1 (vy 0 + vy 1 + vy 2 + vy 3) (vy 4 + vy 5 + vy 6 + vy 7)
    hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2 (by rw [hsF_x]; omega) (by have : xBuf.length = 35 := (by simp [xBuf]; omega); rw [this]; omega)
  obtain ⟨v1, hv1_eq⟩ : ∃ u : State, run (eraseOopPad true t03 t47 xBuf) r1 sF = u := ⟨_, rfl⟩
  rw [hv1_eq] at hv1' ⊢; clear hv1_eq
  have hp1 : ∀ u, u ∉ work.take 235 → v1.basis u = s.basis u := fun u hu => (hv1'.2.2 u (fun hm => hnot235 0 35 (by decide) u hu (by simpa using hm))).trans (hF.2.1 u (hnot235 35 200 (by decide) u hu))
  have hv1_ge35 : ∀ a n, 35 ≤ a → a + n ≤ 235 → ∀ u ∈ (work.drop a).take n, v1.basis u = sF.basis u := fun a n hlo _ u hu =>
    hv1'.2.2 u (fun hm => work_take_disj hw_nd (by omega) u hm hu)
  have hv2' := eraseOopPad_step true t45 t67 t47 (by simp [t45, t67]; omega) (by simp [t67, t47]; omega) (Or.inr rfl)
    (hnd_www 101 33 134 33 201 34 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) v1 r2 (vy 4 + vy 5) (vy 6 + vy 7)
    ((regValue_congr _ _ _ (hv1_ge35 101 33 (by decide) (by decide))).trans hF.2.2.2.2.1)
    ((regValue_congr _ _ _ (hv1_ge35 134 33 (by decide) (by decide))).trans hF.2.2.2.2.2.1)
    ((regValue_congr _ _ _ (hv1_ge35 201 34 (by decide) (by decide))).trans (by rw [hF.2.2.2.2.2.2.2]; omega))
    (by have : t47.length = 34 := (by simp [t47]; omega); rw [this]; omega)
  obtain ⟨v2, hv2_eq⟩ : ∃ u : State, run (eraseOopPad true t45 t67 t47) r2 v1 = u := ⟨_, rfl⟩
  rw [hv2_eq] at hv2' ⊢; clear hv2_eq
  have hp2 : ∀ u, u ∉ work.take 235 → v2.basis u = s.basis u := fun u hu => (hv2'.2.2 u (hnot235 201 34 (by decide) u hu)).trans (hp1 u hu)
  have hv2_35_201 : ∀ a n, 35 ≤ a → a + n ≤ 201 → ∀ u ∈ (work.drop a).take n, v2.basis u = sF.basis u := fun a n hlo hhi u hu =>
    (hv2'.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hv1_ge35 a n hlo (by omega) u hu)
  have hv3' := eraseOopPad_step true t01 t23 t03 (by simp [t01, t23]; omega) (by simp [t23, t03]; omega) (Or.inr rfl)
    (hnd_www 35 33 68 33 167 34 (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))) v2 r3 (vy 0 + vy 1) (vy 2 + vy 3)
    ((regValue_congr _ _ _ (hv2_35_201 35 33 (by decide) (by decide))).trans hF.2.2.1)
    ((regValue_congr _ _ _ (hv2_35_201 68 33 (by decide) (by decide))).trans hF.2.2.2.1)
    ((regValue_congr _ _ _ (hv2_35_201 167 34 (by decide) (by decide))).trans (by rw [hF.2.2.2.2.2.2.1]; omega))
    (by have : t03.length = 34 := (by simp [t03]; omega); rw [this]; omega)
  obtain ⟨v3, hv3_eq⟩ : ∃ u : State, run (eraseOopPad true t01 t23 t03) r3 v2 = u := ⟨_, rfl⟩
  rw [hv3_eq] at hv3' ⊢; clear hv3_eq
  have hp3 : ∀ u, u ∉ work.take 235 → v3.basis u = s.basis u := fun u hu => (hv3'.2.2 u (hnot235 167 34 (by decide) u hu)).trans (hp2 u hu)
  have hv3_35_167 : ∀ a n, 35 ≤ a → a + n ≤ 167 → ∀ u ∈ (work.drop a).take n, v3.basis u = sF.basis u := fun a n hlo hhi u hu =>
    (hv3'.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hv2_35_201 a n hlo (by omega) u hu)
  have hv4' := eraseOopPad_step true (yLimb yReg 6) (yLimb yReg 7) t67 (by simp [hyl 6 (by decide), hyl 7 (by decide)]) (by simp [t67, hyl 7 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 6 7 134 33 (by decide) (by decide) (by decide)) v3 r4 (vy 6) (vy 7)
    (hy_pres v3 hp3 6 (by decide)) (hy_pres v3 hp3 7 (by decide))
    ((regValue_congr _ _ _ (hv3_35_167 134 33 (by decide) (by decide))).trans hF.2.2.2.2.2.1) (by have : t67.length = 33 := (by simp [t67]; omega); rw [this]; omega)
  obtain ⟨v4, hv4_eq⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 6) (yLimb yReg 7) t67) r4 v3 = u := ⟨_, rfl⟩
  rw [hv4_eq] at hv4' ⊢; clear hv4_eq
  have hp4 : ∀ u, u ∉ work.take 235 → v4.basis u = s.basis u := fun u hu => (hv4'.2.2 u (hnot235 134 33 (by decide) u hu)).trans (hp3 u hu)
  have hv4_35_134 : ∀ a n, 35 ≤ a → a + n ≤ 134 → ∀ u ∈ (work.drop a).take n, v4.basis u = sF.basis u := fun a n hlo hhi u hu =>
    (hv4'.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hv3_35_167 a n hlo (by omega) u hu)
  have hv5' := eraseOopPad_step true (yLimb yReg 4) (yLimb yReg 5) t45 (by simp [hyl 4 (by decide), hyl 5 (by decide)]) (by simp [t45, hyl 5 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 4 5 101 33 (by decide) (by decide) (by decide)) v4 r5 (vy 4) (vy 5)
    (hy_pres v4 hp4 4 (by decide)) (hy_pres v4 hp4 5 (by decide))
    ((regValue_congr _ _ _ (hv4_35_134 101 33 (by decide) (by decide))).trans hF.2.2.2.2.1) (by have : t45.length = 33 := (by simp [t45]; omega); rw [this]; omega)
  obtain ⟨v5, hv5_eq⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 4) (yLimb yReg 5) t45) r5 v4 = u := ⟨_, rfl⟩
  rw [hv5_eq] at hv5' ⊢; clear hv5_eq
  have hp5 : ∀ u, u ∉ work.take 235 → v5.basis u = s.basis u := fun u hu => (hv5'.2.2 u (hnot235 101 33 (by decide) u hu)).trans (hp4 u hu)
  have hv5_35_101 : ∀ a n, 35 ≤ a → a + n ≤ 101 → ∀ u ∈ (work.drop a).take n, v5.basis u = sF.basis u := fun a n hlo hhi u hu =>
    (hv5'.2.2 u (work_slice_disj hw_nd (Or.inl (by omega)) u hu)).trans (hv4_35_134 a n hlo (by omega) u hu)
  have hv6' := eraseOopPad_step true (yLimb yReg 2) (yLimb yReg 3) t23 (by simp [hyl 2 (by decide), hyl 3 (by decide)]) (by simp [t23, hyl 3 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 2 3 68 33 (by decide) (by decide) (by decide)) v5 r6 (vy 2) (vy 3)
    (hy_pres v5 hp5 2 (by decide)) (hy_pres v5 hp5 3 (by decide))
    ((regValue_congr _ _ _ (hv5_35_101 68 33 (by decide) (by decide))).trans hF.2.2.2.1) (by have : t23.length = 33 := (by simp [t23]; omega); rw [this]; omega)
  obtain ⟨v6, hv6_eq⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 2) (yLimb yReg 3) t23) r6 v5 = u := ⟨_, rfl⟩
  rw [hv6_eq] at hv6' ⊢; clear hv6_eq
  have hp6 : ∀ u, u ∉ work.take 235 → v6.basis u = s.basis u := fun u hu => (hv6'.2.2 u (hnot235 68 33 (by decide) u hu)).trans (hp5 u hu)
  have hv7' := eraseOopPad_step true (yLimb yReg 0) (yLimb yReg 1) t01 (by simp [hyl 0 (by decide), hyl 1 (by decide)]) (by simp [t01, hyl 1 (by decide)]; omega) (Or.inr rfl)
    (nodup_y_y_w hy hy_nd hw_nd hdisj_yw 0 1 35 33 (by decide) (by decide) (by decide)) v6 r7 (vy 0) (vy 1)
    (hy_pres v6 hp6 0 (by decide)) (hy_pres v6 hp6 1 (by decide))
    ((regValue_congr _ _ _ (fun u hu => (hv6'.2.2 u (work_slice_disj hw_nd (Or.inl (by decide)) u hu)).trans (hv5_35_101 35 33 (by decide) (by decide) u hu))).trans hF.2.2.1)
    (by have : t01.length = 33 := (by simp [t01]; omega); rw [this]; omega)
  obtain ⟨v7, hv7_eq⟩ : ∃ u : State, run (eraseOopPad true (yLimb yReg 0) (yLimb yReg 1) t01) r7 v6 = u := ⟨_, rfl⟩
  rw [hv7_eq] at hv7' ⊢; clear hv7_eq
  have hp7 : ∀ u, u ∉ work.take 235 → v7.basis u = s.basis u := fun u hu => (hv7'.2.2 u (hnot235 35 33 (by decide) u hu)).trans (hp6 u hu)
  refine ⟨hv7'.1.trans (hv6'.1.trans (hv5'.1.trans (hv4'.1.trans (hv3'.1.trans (hv2'.1.trans (hv1'.1.trans hF.1)))))), fun u hu => ?_, hp7⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  simp only [List.length_take, Nat.lt_min] at hk; rw [List.getElem_take]
  have hmem_sl : ∀ a n, a ≤ k → k < a + n → work[k]'(by omega) ∈ (work.drop a).take n := fun a n h1' h2' =>
    List.mem_iff_getElem.mpr ⟨k - a, by simp; omega, by simp [show a + (k - a) = k by omega]⟩
  have hnmem_sl : ∀ a n, k < a ∨ a + n ≤ k → work[k]'(by omega) ∉ (work.drop a).take n := fun a n hout hm => by
    obtain ⟨m, hm', he⟩ := List.getElem_of_mem hm
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hm'; simp only [List.getElem_take, List.getElem_drop] at he
    have := (List.Nodup.getElem_inj_iff hw_nd).mp he; omega
  by_cases h0 : k < 35
  · rw [hv7'.2.2 _ (hnmem_sl 35 33 (by omega)), hv6'.2.2 _ (hnmem_sl 68 33 (by omega)), hv5'.2.2 _ (hnmem_sl 101 33 (by omega)),
        hv4'.2.2 _ (hnmem_sl 134 33 (by omega)), hv3'.2.2 _ (hnmem_sl 167 34 (by omega)), hv2'.2.2 _ (hnmem_sl 201 34 (by omega))]
    exact hv1'.2.1 _ (List.mem_iff_getElem.mpr ⟨k, by simp [xBuf]; omega, by simp [xBuf]⟩)
  · by_cases h1' : k < 68
    · exact hv7'.2.1 _ (hmem_sl 35 33 (by omega) h1')
    · rw [hv7'.2.2 _ (hnmem_sl 35 33 (by omega))]
      by_cases h2' : k < 101
      · exact hv6'.2.1 _ (hmem_sl 68 33 (by omega) h2')
      · rw [hv6'.2.2 _ (hnmem_sl 68 33 (by omega))]
        by_cases h3' : k < 134
        · exact hv5'.2.1 _ (hmem_sl 101 33 (by omega) h3')
        · rw [hv5'.2.2 _ (hnmem_sl 101 33 (by omega))]
          by_cases h4' : k < 167
          · exact hv4'.2.1 _ (hmem_sl 134 33 (by omega) h4')
          · rw [hv4'.2.2 _ (hnmem_sl 134 33 (by omega))]
            by_cases h5' : k < 201
            · exact hv3'.2.1 _ (hmem_sl 167 34 (by omega) h5')
            · rw [hv3'.2.2 _ (hnmem_sl 167 34 (by omega))]
              exact hv2'.2.1 _ (hmem_sl 201 34 (by omega) (by omega))

theorem yHalf2LeafSeq35OptProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 787 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodYHalf2LeafSeq35Opt g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (yHalf2LeafSeq35OptProg g yReg view work) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    let y : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
    let yf : Nat → ECDSAAdd.Fp := fun k => (y k : ECDSAAdd.Fp)
    let P7 : Nat := y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) -
        (ptriVal 35 (P7 : Int) : ECDSAAdd.Fp) -
        (B * (yf 0 + yf 1 + yf 2 + yf 3 + yf 5 + yf 6 + yf 7 + (B - 1) + yf 7) +
         B ^ 2 * (yf 1 + yf 2 + yf 3 + yf 4 + yf 5 + yf 6 + yf 7) +
         B ^ 3 * (yf 2 + yf 3 + yf 4 + yf 6 + yf 7 + (B - 1)) +
         B ^ 4 * (yf 3 + yf 4 + yf 5 + yf 6 + yf 7) +
         B ^ 5 * (yf 4 + yf 5 + yf 7) +
         B ^ 6 * (yf 5 + yf 6 + yf 7)) := by
  have hyv_nd := nodup_of_append_left hnd; have hw_nd := nodup_of_append_right hnd; have hdisj_yv_w := disj_of_append hnd
  have hy_nd := nodup_of_append_left hyv_nd; have hv_nd := nodup_of_append_right hyv_nd
  have hdisj_yw : ∀ u ∈ yReg, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_left _ hu)
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu => hdisj_yv_w u (List.mem_append_right _ hu)
  have hnd_yw : (yReg ++ work).Nodup := nodup_append2 hy_nd hw_nd hdisj_yw
  have hnd_vw : (view ++ work).Nodup := nodup_append2 hv_nd hw_nd hdisj_vw
  set vy : Nat → Nat := fun k => (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
  have hv4 : vy 4 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hv5 : vy 5 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  set xBuf := work.take 35; set S1 := (work.drop 35).take 35; set c12 := (work.drop 103).take 34
  set c13 := (work.drop 137).take 34; set S3 := (work.drop 205).take 35
  set c10_sh := (work.drop 275).take 35; set c8_full := (work.drop 345).take 36
  set car := (work.drop 381).take (191 + g)
  dsimp only [yHalf2LeafSeq35OptProg]
  obtain ⟨m1, m2, m3, m4, m5, hm_top⟩ := run_append5
    (yHalf2P1Compute yReg work) (foldSubListPad0 g view car (yHalf2Items work))
    (yHalf2P1EraseAll yReg work) (yHalf2Phase2Prog g view work) (yHalf2Phase3Prog yReg work) mBits s
  rw [hm_top]
  set s1 := run (yHalf2P1Compute yReg work) m1 s
  have hs1 := yHalf2P1Compute_correct yReg work hy (by omega) hnd_yw s m1 (fun u hu => hw0 u (List.mem_of_mem_take hu))
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => hs1.2.1 u (fun hm => hdisj_vw u hu (List.mem_of_mem_take hm)))
  have hs1_car : ∀ u ∈ car, s1.basis u = false := fun u hu => (hs1.2.1 u (fun hm => work_take_disj hw_nd (by decide) u hm hu)).trans (hw0 u (slice_sub 381 (191 + g) u hu))
  have hitems_eq : (yHalf2Items work).map (fun p => (p.1, p.2.length, regValue p.2 s1.basis)) = yHalf2SpecItems (regValue yReg s.basis) := by
    have hl1 : (c8_full.take 32).length = 32 := by simp [c8_full]; omega
    have hl2 : (S1.take 32).length = 32 := by simp [S1]; omega
    have hl3 : (c10_sh.take 32).length = 32 := by simp [c10_sh]; omega
    have hl4 : (S3.take 32).length = 32 := by simp [S3]; omega
    have hl5 : (c12.take 32).length = 32 := by simp [c12]; omega
    have hl6 : (c13.take 32).length = 32 := by simp [c13]; omega
    have hbase_v : regValue (c8_full.take 32 ++ S1.take 32 ++ c10_sh.take 32 ++ S3.take 32 ++ c12.take 32 ++ c13.take 32) s1.basis =
        (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0 + (2 ^ 32 - 1 - vy 4) + vy 7) % 2 ^ 32 +
        2 ^ 32 * ((vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1) % 2 ^ 32 +
        2 ^ 32 * ((vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + (2 ^ 32 - 1 - vy 5)) % 2 ^ 32 +
        2 ^ 32 * ((vy 5 + vy 7 + vy 4 + vy 6 + vy 3) % 2 ^ 32 +
        2 ^ 32 * ((vy 5 + vy 7 + vy 4) % 2 ^ 32 + 2 ^ 32 * ((vy 5 + vy 7 + vy 6) % 2 ^ 32))))) := by
      simp only [regValue_append, List.length_append, hl1, hl2, hl3, hl4, hl5, hl6]
      rw [regValue_take_eq c8_full 32 (by simp [c8_full]; omega), regValue_take_eq S1 32 (by simp [S1]; omega),
          regValue_take_eq c10_sh 32 (by simp [c10_sh]; omega), regValue_take_eq S3 32 (by simp [S3]; omega),
          regValue_take_eq c12 32 (by simp [c12]; omega), regValue_take_eq c13 32 (by simp [c13]; omega),
          hs1.2.2.2.2.2.2.2.2.2.2.2.2, hs1.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1]
      ring
    simp only [yHalf2Items, yHalf2SpecItems, List.map_cons, List.map_nil]
    have hlb : (c8_full.take 32 ++ S1.take 32 ++ c10_sh.take 32 ++ S3.take 32 ++ c12.take 32 ++ c13.take 32).length = 192 := by
      simp only [List.length_append, hl1, hl2, hl3, hl4, hl5, hl6]
    have hd1 : regValue (c8_full.drop 32) s1.basis = (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1 + vy 0 + (2 ^ 32 - 1 - vy 4) + vy 7) / 2 ^ 32 := by rw [regValue_drop_eq c8_full 32 (by simp [c8_full]; omega), hs1.2.2.2.2.2.2.2.2.2.2.2.2]
    have hd2 : regValue (S1.drop 32) s1.basis = (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + vy 1) / 2 ^ 32 := by rw [regValue_drop_eq S1 32 (by simp [S1]; omega), hs1.2.2.2.2.2.2.2.2.1]
    have hd3 : regValue (c10_sh.drop 32) s1.basis = (vy 5 + vy 7 + vy 4 + vy 6 + vy 3 + vy 2 + (2 ^ 32 - 1 - vy 5)) / 2 ^ 32 := by rw [regValue_drop_eq c10_sh 32 (by simp [c10_sh]; omega), hs1.2.2.2.2.2.2.2.2.2.2.1]
    have hd4 : regValue (S3.drop 32) s1.basis = (vy 5 + vy 7 + vy 4 + vy 6 + vy 3) / 2 ^ 32 := by rw [regValue_drop_eq S3 32 (by simp [S3]; omega), hs1.2.2.2.2.2.2.1]
    have hd5 : regValue (c12.drop 32) s1.basis = (vy 5 + vy 7 + vy 4) / 2 ^ 32 := by rw [regValue_drop_eq c12 32 (by simp [c12]; omega), hs1.2.2.2.1]
    have hd6 : regValue (c13.drop 32) s1.basis = (vy 5 + vy 7 + vy 6) / 2 ^ 32 := by rw [regValue_drop_eq c13 32 (by simp [c13]; omega), hs1.2.2.2.2.1]
    have hl_d1 : (c8_full.drop 32).length = 4 := by simp [c8_full]; omega
    have hl_d2 : (S1.drop 32).length = 3 := by simp [S1]; omega
    have hl_d3 : (c10_sh.drop 32).length = 3 := by simp [c10_sh]; omega
    have hl_d4 : (S3.drop 32).length = 3 := by simp [S3]; omega
    have hl_d5 : (c12.drop 32).length = 2 := by simp [c12]; omega
    have hl_d6 : (c13.drop 32).length = 2 := by simp [c13]; omega
    dsimp only [vy] at hbase_v hd1 hd2 hd3 hd4 hd5 hd6
    rw [hlb, hbase_v, hl_d1, hd1, hl_d2, hd2, hl_d3, hd3, hl_d4, hd4, hl_d5, hd5, hl_d6, hd6]
  set s2 := run (foldSubListPad0 g view car (yHalf2Items work)) m2 s1
  have h2 := foldSubListPad0_correct g (by omega) view car hv (yHalf2Items work) (yHalf2_items_nodup g hg27 view work hw hnd_vw)
    s1 m2 hs1_car (by rw [hs1_v]; exact hv_lt) (by rw [hitems_eq, hs1_v]; exact hgood.1)
  have hs2_y : regValue yReg s2.basis = regValue yReg s.basis :=
    regValue_congr _ _ _ (fun u hu => (h2.2.1 u (disj_of_append hyv_nd u hu)).trans (hs1.2.1 u (fun hm => hdisj_yw u hu (List.mem_of_mem_take hm))))
  have hs2_w : ∀ (R : List Wire), (∀ u ∈ R, u ∈ work) → regValue R s2.basis = regValue R s1.basis := fun R hR =>
    regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => hdisj_vw u hm (hR u hu)))
  set s3 := run (yHalf2P1EraseAll yReg work) m3 s2
  have hs3 := yHalf2P1EraseAll_correct yReg work hy (by omega) hnd_yw s2 m3
    (by rw [hs2_w _ (slice_sub 70 33), hs2_y]; exact hs1.2.2.1)
    (by rw [hs2_w _ (slice_sub 103 34), hs2_y]; exact hs1.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 137 34), hs2_y]; exact hs1.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 171 34), hs2_y]; exact hs1.2.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 205 35), hs2_y]; exact hs1.2.2.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 240 35), hs2_y]; exact hs1.2.2.2.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 35 35), hs2_y]; exact hs1.2.2.2.2.2.2.2.2.1)
    (by rw [hs2_w _ (fun _ h => List.mem_of_mem_take h), hs2_y]; exact hs1.2.2.2.2.2.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 275 35), hs2_y]; exact hs1.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 310 35), hs2_y]; exact hs1.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hs2_w _ (slice_sub 345 36), hs2_y]; exact hs1.2.2.2.2.2.2.2.2.2.2.2.2)
  have hs3_v : regValue view s3.basis = regValue view s2.basis := regValue_congr _ _ _ (fun u hu => hs3.2.2 u (fun hm => hdisj_vw u hu (slice_sub 35 346 u hm)))
  have hs3_x : regValue xBuf s3.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + vy 6 + vy 7 := by
    rw [regValue_congr xBuf _ _ (fun u hu => (hs3.2.2 u (work_take_disj hw_nd (by decide) u hu)).trans (h2.2.1 u (fun hm => hdisj_vw u hm (List.mem_of_mem_take hu)))), hs1.2.2.2.2.2.2.2.2.2.1]; dsimp only [vy]; ac_rfl
  have hs3_d35 : ∀ u ∈ work.drop 35, s3.basis u = false := fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu; simp only [List.length_drop] at hj; rw [List.getElem_drop]
    by_cases hlt : j < 346
    · exact hs3.2.1 _ (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)
    · have hnm346 : work[35 + j]'(by omega) ∉ (work.drop 35).take 346 := fun hm => by
        obtain ⟨m, hm', he⟩ := List.getElem_of_mem hm; simp only [List.length_take, List.length_drop, Nat.lt_min] at hm'; simp only [List.getElem_take, List.getElem_drop] at he
        have := (List.Nodup.getElem_inj_iff hw_nd).mp he; omega
      have hnm381 : work[35 + j]'(by omega) ∉ work.take 381 := fun hm => by
        obtain ⟨m, hm', he⟩ := List.getElem_of_mem hm; simp only [List.length_take, Nat.lt_min] at hm'; simp only [List.getElem_take] at he
        have := (List.Nodup.getElem_inj_iff hw_nd).mp he; omega
      have hmw : work[35 + j]'(by omega) ∈ work := List.getElem_mem _
      rw [hs3.2.2 _ hnm346, h2.2.1 _ (fun hm => hdisj_vw _ hm hmw), hs1.2.1 _ hnm381, hw0 _ hmw]
  set s4 := run (yHalf2Phase2Prog g view work) m4 s3
  have hs4 := yHalf2Phase2Prog_correct g hg hg27 view work hv hw hnd_vw s3 m4 hs3_d35 (by rw [hs3_v]; exact h2.2.2.1)
    (by rw [hs3_x, hs3_v]; have := hgood.2; rw [← hitems_eq, ← hs1_v, ← h2.2.2.2, ZMod.val_natCast_of_lt h2.2.2.1] at this; exact this)
  have hs4_y : regValue yReg s4.basis = regValue yReg s.basis :=
    (regValue_congr _ _ _ (fun u hu => (hs4.2.1 u (disj_of_append hyv_nd u hu)).trans (hs3.2.2 u (fun hm => hdisj_yw u hu (slice_sub 35 346 u hm))))).trans hs2_y
  have hs4_x : regValue xBuf s4.basis = vy 0 + vy 1 + vy 2 + vy 3 + vy 4 + vy 5 + vy 6 + vy 7 :=
    (regValue_congr _ _ _ (fun u hu => hs4.2.1 u (fun hm => hdisj_vw u hm (List.mem_of_mem_take hu)))).trans hs3_x
  have hs4_d35 : ∀ u ∈ (work.drop 35).take 200, s4.basis u = false := fun u hu =>
    (hs4.2.1 u (fun hm => hdisj_vw u hm (slice_sub 35 200 u hu))).trans (hs3_d35 u (List.mem_of_mem_take hu))
  set s5 := run (yHalf2Phase3Prog yReg work) m5 s4
  have hs5 := yHalf2Phase3Prog_correct yReg work hy (by omega) hnd_yw s4 m5 hs4_d35 (by rw [hs4_x, hs4_y])
  have hs5_v : regValue view s5.basis = regValue view s4.basis := regValue_congr _ _ _ (fun u hu => hs5.2.2 u (fun hm => hdisj_vw u hu (List.mem_of_mem_take hm)))
  refine ⟨hs5.1.trans (hs4.1.trans (hs3.1.trans (h2.1.trans hs1.1))), fun u hu => ?_, by rw [hs5_v]; exact hs4.2.2.1, ?_⟩
  · by_cases h235 : u ∈ work.take 235
    · rw [hs5.2.1 u h235, hw0 u (List.mem_of_mem_take h235)]
    · rw [hs5.2.2 u h235, hs4.2.1 u hu]
      by_cases h346 : u ∈ (work.drop 35).take 346
      · rw [hs3.2.1 u h346, hw0 u (slice_sub 35 346 u h346)]
      · have hnm381 : u ∉ work.take 381 := fun hm => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm; simp only [List.length_take, Nat.lt_min] at hk; rw [List.getElem_take] at h235 h346
          by_cases hk35 : k < 35
          · exact h235 (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
          · exact h346 (List.mem_iff_getElem.mpr ⟨k - 35, by simp; omega, by simp [show 35 + (k - 35) = k by omega]⟩)
        rw [hs3.2.2 u h346, h2.2.1 u hu, hs1.2.1 u hnm381]
  · rw [hs5_v, hs4.2.2.2, hs3_x, hs3_v, h2.2.2.2, hitems_eq, hs1_v]
    set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    have hsplit : ∀ n : Nat, ((n % 2 ^ 32 : Nat) : ECDSAAdd.Fp) + B * ((n / 2 ^ 32 : Nat) : ECDSAAdd.Fp) = (n : ECDSAAdd.Fp) := fun n => by
      have := Nat.div_add_mod n (2 ^ 32); have h := congrArg (fun k : Nat => (k : ECDSAAdd.Fp)) this
      simp only [Nat.cast_add, Nat.cast_mul] at h; rw [show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl] at h; linear_combination h
    have h64 : ((2 ^ 64 : Nat) : ECDSAAdd.Fp) = B ^ 2 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h96 : ((2 ^ 96 : Nat) : ECDSAAdd.Fp) = B ^ 3 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h128 : ((2 ^ 128 : Nat) : ECDSAAdd.Fp) = B ^ 4 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h160 : ((2 ^ 160 : Nat) : ECDSAAdd.Fp) = B ^ 5 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h192 : ((2 ^ 192 : Nat) : ECDSAAdd.Fp) = B ^ 6 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have h224 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    have hsub4 : ((2 ^ 32 - 1 - vy 4 : Nat) : ECDSAAdd.Fp) = B - 1 - (vy 4 : ECDSAAdd.Fp) := by
      have h1 : (2 ^ 32 - 1 - vy 4) + 1 + vy 4 = 2 ^ 32 := by omega
      have h2 := congrArg (fun k : Nat => (k : ECDSAAdd.Fp)) h1
      simp only [Nat.cast_add, Nat.cast_one] at h2; rw [show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl] at h2; linear_combination h2
    have hsub5 : ((2 ^ 32 - 1 - vy 5 : Nat) : ECDSAAdd.Fp) = B - 1 - (vy 5 : ECDSAAdd.Fp) := by
      have h1 : (2 ^ 32 - 1 - vy 5) + 1 + vy 5 = 2 ^ 32 := by omega
      have h2 := congrArg (fun k : Nat => (k : ECDSAAdd.Fp)) h1
      simp only [Nat.cast_add, Nat.cast_one] at h2; rw [show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl] at h2; linear_combination h2
    simp only [yHalf2SpecItems, foldSubListDelta, add_zero, h64, h96, h128, h160, h192, h224,
      Nat.cast_add, Nat.cast_mul, show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl]
    dsimp only [vy] at hsub4 hsub5 ⊢
    set y0' := (regValue yReg s.basis / 2 ^ (32 * 0)) % 2 ^ 32; set y1' := (regValue yReg s.basis / 2 ^ (32 * 1)) % 2 ^ 32
    set y2' := (regValue yReg s.basis / 2 ^ (32 * 2)) % 2 ^ 32; set y3' := (regValue yReg s.basis / 2 ^ (32 * 3)) % 2 ^ 32
    set y4' := (regValue yReg s.basis / 2 ^ (32 * 4)) % 2 ^ 32; set y5' := (regValue yReg s.basis / 2 ^ (32 * 5)) % 2 ^ 32
    set y6' := (regValue yReg s.basis / 2 ^ (32 * 6)) % 2 ^ 32; set y7' := (regValue yReg s.basis / 2 ^ (32 * 7)) % 2 ^ 32
    have hsp1 := hsplit (y5' + y7' + y4' + y6' + y3' + y2' + y1' + y0' + (2 ^ 32 - 1 - y4') + y7')
    have hsp2 := hsplit (y5' + y7' + y4' + y6' + y3' + y2' + y1')
    have hsp3 := hsplit (y5' + y7' + y4' + y6' + y3' + y2' + (2 ^ 32 - 1 - y5'))
    have hsp4 := hsplit (y5' + y7' + y4' + y6' + y3')
    have hsp5 := hsplit (y5' + y7' + y4')
    have hsp6 := hsplit (y5' + y7' + y6')
    simp only [Nat.cast_add] at hsp1 hsp2 hsp3 hsp4 hsp5 hsp6
    linear_combination -B * hsp1 - B ^ 2 * hsp2 - B ^ 3 * hsp3 - B ^ 4 * hsp4 - B ^ 5 * hsp5 - B ^ 6 * hsp6
      - B * hsub4 - B ^ 3 * hsub5

attribute [local irreducible] yHalf2P1Compute yHalf2P1EraseAll yHalf2Phase2Prog yHalf2Phase3Fwd yHalf2Phase3Rev yHalf2Phase3Prog yHalf2LeafSeq35OptProg

-- ============================================================================
-- SECTION 5: `SqcActionOpt`, `secpSqcScheduleOpt`, AND `sqcStrkCoreSubOpt`
-- ============================================================================

inductive SqcActionOpt where
  | base (a : SqcAction)
  | leaf1WrapD (i0 : Nat) (wrapPos : Bool)
  | leaf2D (i0 i1 : Nat) (folds : List (Nat × Bool))
  | leaf2WrapE (i0 i1 : Nat) (wrapPos : Bool)
  | leafSeq34 (i0 i1 i2 i3 : Nat) (folds : List (Nat × Bool))
  | yHalf1Opt
  | yHalf2LeafSeq35Opt

def actionValidOpt (g : Nat) : SqcActionOpt → Prop
  | .base a => actionValid g a
  | .leaf1WrapD i0 _ => i0 < 8
  | .leaf2D i0 i1 folds => i0 < 8 ∧ i1 < 8 ∧ i0 ≠ i1 ∧ (∀ p ∈ folds, p.1 + 97 + g ≤ 256)
  | .leaf2WrapE i0 i1 _ => i0 < 8 ∧ i1 < 8 ∧ i0 ≠ i1
  | .leafSeq34 i0 i1 i2 i3 folds =>
      i0 < 8 ∧ i1 < 8 ∧ i2 < 8 ∧ i3 < 8 ∧
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      (∀ p ∈ folds, p.1 + 67 + g ≤ 256)
  | .yHalf1Opt => True
  | .yHalf2LeafSeq35Opt => True

def actionProgOpt (g : Nat) (yReg view pool : List Wire) : SqcActionOpt → Program
  | .base a => actionProg g yReg view pool a
  | .leaf1WrapD i0 wrapPos => leaf1WrapDProg g (yLimb yReg i0) view pool wrapPos
  | .leaf2D i0 i1 folds => leaf2DProg g (yLimb yReg i0) (yLimb yReg i1) view pool folds
  | .leaf2WrapE i0 i1 wrapPos => leaf2WrapEProg g (yLimb yReg i0) (yLimb yReg i1) view pool wrapPos
  | .leafSeq34 i0 i1 i2 i3 folds =>
      leafSeq34TreeProg g (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
  | .yHalf1Opt => yHalf1OptProg g yReg view pool
  | .yHalf2LeafSeq35Opt => yHalf2LeafSeq35OptProg g yReg view pool

def actionVPOpt (vp : List Wire × List Wire) : SqcActionOpt → List Wire × List Wire
  | .base a => actionVP vp a
  | _ => vp

def actionFpOpt (Yval : Nat) (v : ECDSAAdd.Fp) : SqcActionOpt → ECDSAAdd.Fp
  | .base a => actionFp Yval v a
  | .leaf1WrapD i0 wrapPos =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
      v + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) *
        (((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp) + (B - 1) * (pv : ECDSAAdd.Fp))
  | .leaf2D i0 i1 folds =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      v + foldManyDeltaInt (2 * (2 ^ 64 - 1) + (2 ^ 32 - 1) * pv) folds
  | .leaf2WrapE i0 i1 wrapPos =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      v + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * (pv : ECDSAAdd.Fp) +
        (if wrapPos then (-1 : ECDSAAdd.Fp) else 1) * (1 - B ^ 4) * ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp)
  | .leafSeq34 i0 i1 i2 i3 folds =>
      let s4 : Nat := (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 +
        ((Yval / 2 ^ (32 * i2)) % 2 ^ 32 + (Yval / 2 ^ (32 * i3)) % 2 ^ 32)
      v + foldManyDeltaInt (ptriVal 34 (s4 : Int)) folds
  | .yHalf1Opt =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let y : Nat → ECDSAAdd.Fp := fun k => (((Yval / 2 ^ (32 * k)) % 2 ^ 32 : Nat) : ECDSAAdd.Fp)
      v - (y 0 + B * y 0 + B ^ 2 * (y 0 + y 1 + y 2) + B ^ 3 * (y 0 + y 1 + y 3) +
           B ^ 4 * (y 0 + y 1 + y 2 + y 3 + y 4) +
           B ^ 5 * (y 0 + y 1 + y 2 + y 4 + y 5 + (B - 1)) +
           B ^ 6 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6))
  | .yHalf2LeafSeq35Opt =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let y : Nat → Nat := fun k => (Yval / 2 ^ (32 * k)) % 2 ^ 32
      let yf : Nat → ECDSAAdd.Fp := fun k => (y k : ECDSAAdd.Fp)
      let P7 : Nat := y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7
      v - (ptriVal 35 (P7 : Int) : ECDSAAdd.Fp) -
        (B * (yf 0 + yf 1 + yf 2 + yf 3 + yf 5 + yf 6 + yf 7 + (B - 1) + yf 7) +
         B ^ 2 * (yf 1 + yf 2 + yf 3 + yf 4 + yf 5 + yf 6 + yf 7) +
         B ^ 3 * (yf 2 + yf 3 + yf 4 + yf 6 + yf 7 + (B - 1)) +
         B ^ 4 * (yf 3 + yf 4 + yf 5 + yf 6 + yf 7) +
         B ^ 5 * (yf 4 + yf 5 + yf 7) +
         B ^ 6 * (yf 5 + yf 6 + yf 7))

def actionGoodOpt (g Yval : Nat) (v : ECDSAAdd.Fp) : SqcActionOpt → Prop
  | .base a => actionGood g Yval v a
  | .leaf1WrapD i0 wrapPos =>
      let pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
      let dVal := (2 ^ 62 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
      let folds := [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)]
      foldManyGood 94 g dVal v folds ∧ GoodLeaf1ExtraD wrapPos g dVal (v + foldManyDelta dVal folds)
  | .leaf2D i0 i1 folds =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      let dVal := (2 ^ 64 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
      foldManyGood 96 g dVal v (folds.map (fun p => (p.1 + 1, p.2)))
  | .leaf2WrapE i0 i1 wrapPos =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      let eVal := (2 ^ 64 - 1) + (2 ^ 64 - 1) * (pv.toNat / 2)
      GoodLeaf2WrapE wrapPos g eVal v
  | .leafSeq34 i0 i1 i2 i3 folds =>
      let s4 : Nat := (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 +
        ((Yval / 2 ^ (32 * i2)) % 2 ^ 32 + (Yval / 2 ^ (32 * i3)) % 2 ^ 32)
      foldManyGood 66 g ((ptriVal 34 (s4 : Int)).toNat / 2) v (folds.map (fun p => (p.1 + 1, p.2)))
  | .yHalf1Opt => GoodYHalf1Opt g Yval v
  | .yHalf2LeafSeq35Opt => GoodYHalf2LeafSeq35Opt g Yval v

def actionTofOpt (g : Nat) : SqcActionOpt → Nat
  | .base a => actionTof g a
  | .leaf1WrapD _ _ => 1096 + 7 * g
  | .leaf2D _ _ folds => 591 + folds.length * (95 + g)
  | .leaf2WrapE _ _ _ => 846 + 4 * g
  | .leafSeq34 _ _ _ _ folds => 625 + folds.length * (65 + g)
  | .yHalf1Opt => 498 + 6 * g
  | .yHalf2LeafSeq35Opt => 1394 + 8 * g

def actionSlotsOpt (g : Nat) : SqcActionOpt → Nat
  | .base a => actionSlots g a
  | .leaf1WrapD _ _ => 46000 + 130 * g
  | .leaf2D _ _ folds => 37000 + folds.length * (14 * (96 + g))
  | .leaf2WrapE _ _ _ => 43000 + 100 * g
  | .leafSeq34 _ _ _ _ folds => 39000 + folds.length * (14 * (66 + g))
  | .yHalf1Opt => 12000 + 90 * g
  | .yHalf2LeafSeq35Opt => 62000 + 120 * g

def actionBadMultOpt : SqcActionOpt → Nat
  | .base a => actionBadMult a
  | .leaf1WrapD _ _ => 7
  | .leaf2D _ _ folds => foldManyBadMult folds
  | .leaf2WrapE _ _ _ => 4
  | .leafSeq34 _ _ _ _ folds => foldManyBadMult folds
  | .yHalf1Opt => 6
  | .yHalf2LeafSeq35Opt => 8

def actionB2UnitsOpt : SqcActionOpt → Nat
  | .base a => actionB2Units a
  | .leaf1WrapD _ wrapPos =>
      foldManyB2Units 94 [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] + (if wrapPos then 10 else 0)
  | .leaf2D _ _ folds => foldManyB2Units 96 (folds.map (fun p => (p.1 + 1, p.2)))
  | .leaf2WrapE _ _ wrapPos => if wrapPos then 8 else 2
  | .leafSeq34 _ _ _ _ folds => foldManyB2Units 66 (folds.map (fun p => (p.1 + 1, p.2)))
  | .yHalf1Opt => 0
  | .yHalf2LeafSeq35Opt => 0

theorem actionFpOpt_inj (Yval : Nat) (a : SqcActionOpt) : Function.Injective (fun v => actionFpOpt Yval v a) := by
  intro u v heq
  cases a with
  | base b => exact actionFp_inj Yval b heq
  | leaf1WrapD _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel heq
  | leaf2D _ _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel heq
  | leaf2WrapE _ _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel (add_right_cancel heq)
  | leafSeq34 _ _ _ _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel heq
  | yHalf1Opt => simp only [actionFpOpt] at heq; exact sub_left_inj.mp heq
  | yHalf2LeafSeq35Opt => simp only [actionFpOpt] at heq; exact sub_left_inj.mp (sub_left_inj.mp heq)

theorem actionOpt_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (a : SqcActionOpt) (hval : actionValidOpt g a) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGoodOpt g Yval v a)).card ≤
      actionBadMultOpt a * 2 ^ (256 - g) + actionB2UnitsOpt a * 2 ^ 221 := by
  cases a with
  | base b => exact action_bad_card g Yval hg (by omega) b hval
  | leaf1WrapD i0 wrapPos =>
    have hx_lt : (Yval / 2 ^ (32 * i0)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 32) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hx_lt)
    set pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
    set dVal := (2 ^ 62 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
    have hd_lt : dVal < 2 ^ 94 := by omega
    set folds := [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)]
    let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldManyGood 94 g dVal v folds)
    let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf1ExtraD wrapPos g dVal (v + foldManyDelta dVal folds))
    have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGoodOpt g Yval v (.leaf1WrapD i0 wrapPos)) ⊆ B1 ∪ B2 := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, actionGoodOpt, not_and_or] at hv ⊢; exact hv
    have h1 := foldMany_bad_card 94 g dVal hd_lt folds (by intro p hp; simp only [folds, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
    have h2 : B2.card ≤ 4 * 2 ^ (256 - g) + (if wrapPos then 10 else 0) * 2 ^ 221 := by
      have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + foldManyDelta dVal folds) (B2 : Set ECDSAAdd.Fp) := fun x _ y _ heq => add_right_cancel heq
      have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + foldManyDelta dVal folds) (B2 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodLeaf1ExtraD wrapPos g dVal z) : Set ECDSAAdd.Fp) := fun x hx => by
        simp only [B2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodLeaf1ExtraD_bad_card wrapPos g dVal hg hg27 hd_lt)
    have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (Nat.add_le_add h1 h2))
    have hbm : foldManyBadMult folds = 3 := by rfl
    rw [hbm] at hu
    dsimp only [folds] at hu
    simp only [actionBadMultOpt, actionB2UnitsOpt, Nat.add_mul]
    omega
  | leaf2D i0 i1 folds =>
    have ha_lt : (Yval / 2 ^ (32 * i0)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hb_lt : (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _)
      (by exact_mod_cast (show (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 33 by omega))
    set pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
    set dVal := (2 ^ 64 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
    have hd_lt : dVal < 2 ^ 96 := by omega
    have h1 := foldMany_bad_card 96 g dVal hd_lt (folds.map (fun p => (p.1 + 1, p.2)))
      (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hval.2.2.2 p hp; omega)
    rw [foldManyBadMult_map_shift1] at h1
    exact h1
  | leaf2WrapE i0 i1 wrapPos =>
    have ha_lt : (Yval / 2 ^ (32 * i0)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hb_lt : (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _)
      (by exact_mod_cast (show (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 33 by omega))
    set pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
    set eVal := (2 ^ 64 - 1) + (2 ^ 64 - 1) * (pv.toNat / 2)
    have he_lt : eVal < 2 ^ 128 := by omega
    exact goodLeaf2WrapE_bad_card wrapPos g eVal hg hg27 he_lt
  | leafSeq34 i0 i1 i2 i3 folds =>
    have ha0 : (Yval / 2 ^ (32 * i0)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have ha1 : (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have ha2 : (Yval / 2 ^ (32 * i2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have ha3 : (Yval / 2 ^ (32 * i3)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 34) (by decide) (Int.natCast_nonneg _)
      (by exact_mod_cast (show (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 +
        ((Yval / 2 ^ (32 * i2)) % 2 ^ 32 + (Yval / 2 ^ (32 * i3)) % 2 ^ 32) < 2 ^ 34 by omega))
    have hpa_lt : (ptriVal 34 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 +
        ((Yval / 2 ^ (32 * i2)) % 2 ^ 32 + (Yval / 2 ^ (32 * i3)) % 2 ^ 32) : Nat) : Int)).toNat / 2 < 2 ^ 66 := by omega
    have h1 := foldMany_bad_card 66 g _ hpa_lt (folds.map (fun p => (p.1 + 1, p.2)))
      (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hval.2.2.2.2.2.2.2.2.2.2 p hp; omega)
    rw [foldManyBadMult_map_shift1] at h1
    exact h1
  | yHalf1Opt => simpa [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt] using goodYHalf1Opt_bad_card g Yval hg27
  | yHalf2LeafSeq35Opt => simpa [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt] using goodYHalf2LeafSeq35Opt_bad_card g Yval hg27

theorem actionProgOpt_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (a : SqcActionOpt) (hval : actionValidOpt g a) :
    toffoliCount (actionProgOpt g yReg view pool a) = actionTofOpt g a ∧
    measurementCount (actionProgOpt g yReg view pool a) = actionTofOpt g a := by
  cases a with
  | base b => exact actionProg_counts g hg (by omega) yReg view pool hy hv (by omega) b hval
  | leaf1WrapD i0 wrapPos =>
    exact leaf1WrapDProg_counts g hg hg27 (yLimb yReg i0) view pool wrapPos (yLimb_len yReg hy i0 hval) hv hp
  | leaf2D i0 i1 folds =>
    exact leaf2DProg_counts g (by omega) hg27 (yLimb yReg i0) (yLimb yReg i1) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega) hval.2.2.2
  | leaf2WrapE i0 i1 wrapPos =>
    exact leaf2WrapEProg_counts g hg hg27 (yLimb yReg i0) (yLimb yReg i1) view pool wrapPos
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv hp
  | leafSeq34 i0 i1 i2 i3 folds =>
    exact leafSeq34TreeProg_counts g (by omega) hg27 (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) (yLimb_len yReg hy i2 hval.2.2.1) (yLimb_len yReg hy i3 hval.2.2.2.1)
      hv (by omega) hval.2.2.2.2.2.2.2.2.2.2
  | yHalf1Opt => exact yHalf1OptProg_counts g hg hg27 yReg view pool hy hv hp
  | yHalf2LeafSeq35Opt => exact yHalf2LeafSeq35OptProg_counts g hg hg27 yReg view pool hy hv hp

private theorem nodup_yLimb1 (yReg view pool : List Wire) (hnd : (yReg ++ view ++ pool).Nodup) (i0 : Nat) :
    (yLimb yReg i0 ++ view ++ pool).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
  have hle : (yLimb yReg i0).count u ≤ yReg.count u := by
    have a1 := (List.take_append_drop (32 * i0) yReg).symm
    have a2 := (List.take_append_drop 32 (yReg.drop (32 * i0))).symm
    conv_rhs => rw [a1, List.count_append, a2, List.count_append]
    simp only [yLimb]; omega
  simp only [List.count_append] at hu ⊢; omega

private theorem nodup_yLimb2 (yReg view pool : List Wire) (hy : yReg.length = 256) (hnd : (yReg ++ view ++ pool).Nodup)
    (i0 i1 : Nat) (h0 : i0 < 8) (h1 : i1 < 8) (hne : i0 ≠ i1) :
    (yLimb yReg i0 ++ yLimb yReg i1 ++ view ++ pool).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hle : ∀ k u, (yLimb yReg k).count u ≤ yReg.count u := fun k u => by
    have a1 := (List.take_append_drop (32 * k) yReg).symm
    have a2 := (List.take_append_drop 32 (yReg.drop (32 * k))).symm
    conv_rhs => rw [a1, List.count_append, a2, List.count_append]
    simp only [yLimb]; omega
  apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
  have h01 : (yLimb yReg i0).count u + (yLimb yReg i1).count u ≤ yReg.count u := by
    by_cases hm0 : u ∈ yLimb yReg i0
    · have hm1 : u ∉ yLimb yReg i1 := yLimb_disj yReg hy hy_nd i0 i1 h0 h1 hne u hm0
      rw [List.count_eq_zero.mpr hm1]; have := hle i0 u; omega
    · rw [List.count_eq_zero.mpr hm0]; have := hle i1 u; omega
  simp only [List.count_append] at hu ⊢; omega

private theorem nodup_yLimb4 (yReg view pool : List Wire) (hy : yReg.length = 256) (hnd : (yReg ++ view ++ pool).Nodup)
    (i0 i1 i2 i3 : Nat) (h0 : i0 < 8) (h1 : i1 < 8) (h2 : i2 < 8) (h3 : i3 < 8)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) :
    (yLimb yReg i0 ++ yLimb yReg i1 ++ yLimb yReg i2 ++ yLimb yReg i3 ++ view ++ pool).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hle : ∀ k u, (yLimb yReg k).count u ≤ yReg.count u := fun k u => by
    have a1 := (List.take_append_drop (32 * k) yReg).symm
    have a2 := (List.take_append_drop 32 (yReg.drop (32 * k))).symm
    conv_rhs => rw [a1, List.count_append, a2, List.count_append]
    simp only [yLimb]; omega
  apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
  have hsum : (yLimb yReg i0).count u + (yLimb yReg i1).count u + (yLimb yReg i2).count u + (yLimb yReg i3).count u ≤ yReg.count u := by
    by_cases m0 : u ∈ yLimb yReg i0
    · rw [List.count_eq_zero.mpr (yLimb_disj yReg hy hy_nd i0 i1 h0 h1 h01 u m0),
          List.count_eq_zero.mpr (yLimb_disj yReg hy hy_nd i0 i2 h0 h2 h02 u m0),
          List.count_eq_zero.mpr (yLimb_disj yReg hy hy_nd i0 i3 h0 h3 h03 u m0)]
      have := hle i0 u; omega
    · rw [List.count_eq_zero.mpr m0]
      by_cases m1 : u ∈ yLimb yReg i1
      · rw [List.count_eq_zero.mpr (yLimb_disj yReg hy hy_nd i1 i2 h1 h2 h12 u m1),
            List.count_eq_zero.mpr (yLimb_disj yReg hy hy_nd i1 i3 h1 h3 h13 u m1)]
        have := hle i1 u; omega
      · rw [List.count_eq_zero.mpr m1]
        by_cases m2 : u ∈ yLimb yReg i2
        · rw [List.count_eq_zero.mpr (yLimb_disj yReg hy hy_nd i2 i3 h2 h3 h23 u m2)]
          have := hle i2 u; omega
        · rw [List.count_eq_zero.mpr m2]; have := hle i3 u; omega
  simp only [List.count_append] at hu ⊢; omega

theorem actionProgOpt_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcActionOpt) (hval : actionValidOpt g a) :
    ECDSAAdd.wires (actionProgOpt g yReg view pool a) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (actionProgOpt g yReg view pool a) ∧
    gateSlots (actionProgOpt g yReg view pool a) ≤ actionSlotsOpt g a := by
  cases a with
  | base b => exact actionProg_props g hg (by omega) yReg view pool hy hv (by omega) hnd b hval
  | leaf1WrapD i0 wrapPos =>
    have h := leaf1WrapDProg_props g hg hg27 (yLimb yReg i0) view pool wrapPos (yLimb_len yReg hy i0 hval) hv hp (nodup_yLimb1 yReg view pool hnd i0)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h' | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i0 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | leaf2D i0 i1 folds =>
    have h := leaf2DProg_props g (by omega) hg27 (yLimb yReg i0) (yLimb yReg i1) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega) hval.2.2.2
      (nodup_yLimb2 yReg view pool hy hnd i0 i1 hval.1 hval.2.1 hval.2.2.1)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with ((h' | h') | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i0 u h'))
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i1 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | leaf2WrapE i0 i1 wrapPos =>
    have h := leaf2WrapEProg_props g hg hg27 (yLimb yReg i0) (yLimb yReg i1) view pool wrapPos
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv hp
      (nodup_yLimb2 yReg view pool hy hnd i0 i1 hval.1 hval.2.1 hval.2.2)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with ((h' | h') | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i0 u h'))
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i1 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | leafSeq34 i0 i1 i2 i3 folds =>
    rcases hval with ⟨h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, hof⟩
    have h := leafSeq34TreeProg_props g (by omega) hg27 (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (yLimb_len yReg hy i2 h2) (yLimb_len yReg hy i3 h3)
      hv (by omega) hof (nodup_yLimb4 yReg view pool hy hnd i0 i1 i2 i3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with ((((h' | h') | h') | h') | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i0 u h'))
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i1 u h'))
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i2 u h'))
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i3 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | yHalf1Opt => exact yHalf1OptProg_props g hg hg27 yReg view pool hy hv hp hnd
  | yHalf2LeafSeq35Opt => exact yHalf2LeafSeq35OptProg_props g hg hg27 yReg view pool hy hv hp hnd

theorem actionProgOpt_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcActionOpt) (hval : actionValidOpt g a)
    (s : State) (mBits : List Bool)
    (hp0 : ∀ u ∈ pool, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : actionGoodOpt g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) a) :
    let out := run (actionProgOpt g yReg view pool a) mBits s
    let vp1 := actionVPOpt (view, pool) a
    out.phase = s.phase ∧
    (∀ u, u ∉ view ++ pool → out.basis u = s.basis u) ∧
    (∀ u ∈ vp1.2, out.basis u = false) ∧
    regValue vp1.1 out.basis < ECDSAAdd.p ∧
    ((regValue vp1.1 out.basis : Nat) : ECDSAAdd.Fp) =
      actionFpOpt (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) a := by
  have hdisj_vp : ∀ u ∈ pool, u ∉ view := fun u hu hmv => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmv
    simp only [List.count_append] at this; omega
  cases a with
  | base b => exact actionProg_correct g hg (by omega) yReg view pool hy hv (by omega) hnd b hval s mBits hp0 hv_lt hgood
  | leaf1WrapD i0 wrapPos =>
    have hyl := yLimb_val yReg hy i0 hval s.basis
    have h := leaf1WrapDProg_correct g hg hg27 (yLimb yReg i0) view pool wrapPos (yLimb_len yReg hy i0 hval) hv hp
      (nodup_yLimb1 yReg view pool hnd i0) s mBits hp0 hv_lt (by simpa [actionGoodOpt, hyl] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hyl] using h.2.2.2
  | leaf2D i0 i1 folds =>
    have hy0 := yLimb_val yReg hy i0 hval.1 s.basis
    have hy1 := yLimb_val yReg hy i1 hval.2.1 s.basis
    have h := leaf2DProg_correct g (by omega) hg27 (yLimb yReg i0) (yLimb yReg i1) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega) hval.2.2.2
      (nodup_yLimb2 yReg view pool hy hnd i0 i1 hval.1 hval.2.1 hval.2.2.1) s mBits hp0 hv_lt
      (by simpa [actionGoodOpt, hy0, hy1] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hy0, hy1] using h.2.2.2
  | leaf2WrapE i0 i1 wrapPos =>
    have hy0 := yLimb_val yReg hy i0 hval.1 s.basis
    have hy1 := yLimb_val yReg hy i1 hval.2.1 s.basis
    have h := leaf2WrapEProg_correct g hg hg27 (yLimb yReg i0) (yLimb yReg i1) view pool wrapPos
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv hp
      (nodup_yLimb2 yReg view pool hy hnd i0 i1 hval.1 hval.2.1 hval.2.2) s mBits hp0 hv_lt
      (by simpa [actionGoodOpt, hy0, hy1] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hy0, hy1] using h.2.2.2
  | leafSeq34 i0 i1 i2 i3 folds =>
    rcases hval with ⟨h0, h1, h2, h3, h01, h02, h03, h12, h13, h23, hof⟩
    have hy0 := yLimb_val yReg hy i0 h0 s.basis
    have hy1 := yLimb_val yReg hy i1 h1 s.basis
    have hy2 := yLimb_val yReg hy i2 h2 s.basis
    have hy3 := yLimb_val yReg hy i3 h3 s.basis
    have h := leafSeq34TreeProg_correct g (by omega) hg27 (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (yLimb_len yReg hy i2 h2) (yLimb_len yReg hy i3 h3)
      hv (by omega) hof (nodup_yLimb4 yReg view pool hy hnd i0 i1 i2 i3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23) s mBits hp0 hv_lt
      (by simpa [actionGoodOpt, hy0, hy1, hy2, hy3] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hy0, hy1, hy2, hy3] using h.2.2.2
  | yHalf1Opt =>
    have h := yHalf1OptProg_correct g hg hg27 yReg view pool hy hv hp hnd s mBits hp0 hv_lt hgood
    exact ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, h.2.2.2⟩
  | yHalf2LeafSeq35Opt =>
    have h := yHalf2LeafSeq35OptProg_correct g hg hg27 yReg view pool hy hv hp hnd s mBits hp0 hv_lt hgood
    exact ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, h.2.2.2⟩

theorem actionVPOpt_preserves (yReg view pool : List Wire) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcActionOpt) :
    let vp1 := actionVPOpt (view, pool) a
    vp1.1.length = 256 ∧ vp1.2.length = pool.length ∧ (yReg ++ vp1.1 ++ vp1.2).Nodup ∧
    (∀ u, u ∈ vp1.1 ++ vp1.2 ↔ u ∈ view ++ pool) := by
  cases a with
  | base b => exact actionVP_preserves yReg view pool hv (by omega) hnd b
  | _ => exact ⟨hv, rfl, hnd, fun _ => Iff.rfl⟩

def runActionsOptProg (g : Nat) (yReg : List Wire) : List Wire × List Wire → List SqcActionOpt → Program
  | _, [] => []
  | vp, a :: rest => actionProgOpt g yReg vp.1 vp.2 a ++ runActionsOptProg g yReg (actionVPOpt vp a) rest

def listActionVPOpt : List Wire × List Wire → List SqcActionOpt → List Wire × List Wire
  | vp, [] => vp
  | vp, a :: rest => listActionVPOpt (actionVPOpt vp a) rest

def listActionFpOpt (Yval : Nat) : ECDSAAdd.Fp → List SqcActionOpt → ECDSAAdd.Fp
  | v, [] => v
  | v, a :: rest => listActionFpOpt Yval (actionFpOpt Yval v a) rest

def listActionGoodOpt (g Yval : Nat) : ECDSAAdd.Fp → List SqcActionOpt → Prop
  | _, [] => True
  | v, a :: rest => actionGoodOpt g Yval v a ∧ listActionGoodOpt g Yval (actionFpOpt Yval v a) rest

def listActionTofOpt (g : Nat) : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionTofOpt g a + listActionTofOpt g rest

def listActionSlotsOpt (g : Nat) : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionSlotsOpt g a + listActionSlotsOpt g rest

def listActionBadMultOpt : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionBadMultOpt a + listActionBadMultOpt rest

def listActionB2UnitsOpt : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionB2UnitsOpt a + listActionB2UnitsOpt rest

theorem runActionsOpt_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcActionOpt) (vp : List Wire × List Wire),
      vp.1.length = 256 → 787 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValidOpt g a) →
      toffoliCount (runActionsOptProg g yReg vp acts) = listActionTofOpt g acts ∧
      measurementCount (runActionsOptProg g yReg vp acts) = listActionTofOpt g acts := by
  intro acts; induction acts with
  | nil => intro _ _ _ _ _; simp [runActionsOptProg, listActionTofOpt, toffoliCount, measurementCount]
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval
    have h1 := actionProgOpt_counts g hg hg27 yReg view pool hy hv hp a (hval a List.mem_cons_self)
    have hpr := actionVPOpt_preserves yReg view pool hv hp hnd a
    have h2 := ih (actionVPOpt (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
    simp only [runActionsOptProg, listActionTofOpt, toffoliCount_append, measurementCount_append, h1.1, h1.2, h2.1, h2.2]
    exact ⟨trivial, trivial⟩

theorem runActionsOpt_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcActionOpt) (vp : List Wire × List Wire),
      vp.1.length = 256 → 787 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValidOpt g a) →
      ECDSAAdd.wires (runActionsOptProg g yReg vp acts) ⊆ (yReg ++ vp.1 ++ vp.2).toFinset ∧
      GatePhysical (runActionsOptProg g yReg vp acts) ∧
      gateSlots (runActionsOptProg g yReg vp acts) ≤ listActionSlotsOpt g acts := by
  intro acts; induction acts with
  | nil =>
    intro _ _ _ _ _
    exact ⟨fun _ hw => by simp [runActionsOptProg, ECDSAAdd.wires] at hw,
      by simp [runActionsOptProg, GatePhysical], by simp [runActionsOptProg, listActionSlotsOpt, gateSlots]⟩
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval
    have h1 := actionProgOpt_props g hg hg27 yReg view pool hy hv hp hnd a (hval a List.mem_cons_self)
    have hpr := actionVPOpt_preserves yReg view pool hv hp hnd a
    have h2 := ih (actionVPOpt (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
    simp only [runActionsOptProg, listActionSlotsOpt, wires_append, gatePhysical_append, gateSlots_append]
    refine ⟨Finset.union_subset h1.1 (fun u hu => ?_), ⟨h1.2.1, h2.2.1⟩, by omega⟩
    have hm := List.mem_toFinset.mp (h2.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (hy' | hv') | hp'
    · exact Or.inl (Or.inl hy')
    · have := (hpr.2.2.2 u).mp (List.mem_append_left _ hv'); rcases List.mem_append.mp this with h' | h' <;> tauto
    · have := (hpr.2.2.2 u).mp (List.mem_append_right _ hp'); rcases List.mem_append.mp this with h' | h' <;> tauto

theorem runActionsOpt_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcActionOpt) (vp : List Wire × List Wire),
      vp.1.length = 256 → 787 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValidOpt g a) →
      ∀ (s : State) (mBits : List Bool),
        (∀ u ∈ vp.2, s.basis u = false) →
        regValue vp.1 s.basis < ECDSAAdd.p →
        listActionGoodOpt g (regValue yReg s.basis) ((regValue vp.1 s.basis : Nat) : ECDSAAdd.Fp) acts →
        let out := run (runActionsOptProg g yReg vp acts) mBits s
        let vpEnd := listActionVPOpt vp acts
        out.phase = s.phase ∧
        (∀ u, u ∉ vp.1 ++ vp.2 → out.basis u = s.basis u) ∧
        (∀ u ∈ vpEnd.2, out.basis u = false) ∧
        regValue vpEnd.1 out.basis < ECDSAAdd.p ∧
        ((regValue vpEnd.1 out.basis : Nat) : ECDSAAdd.Fp) =
          listActionFpOpt (regValue yReg s.basis) ((regValue vp.1 s.basis : Nat) : ECDSAAdd.Fp) acts := by
  intro acts; induction acts with
  | nil => intro ⟨view, pool⟩ _ _ _ _ s _ hp0 hlt _; exact ⟨rfl, fun _ _ => rfl, hp0, hlt, rfl⟩
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval s mBits hp0 hlt hgood
    simp only [runActionsOptProg, listActionVPOpt, listActionFpOpt, run_append]
    generalize mBits.take _ = m1; generalize mBits.drop _ = m2
    set s1 := run (actionProgOpt g yReg view pool a) m1 s
    have h1 := actionProgOpt_correct g hg hg27 yReg view pool hy hv hp hnd a (hval a List.mem_cons_self) s m1 hp0 hlt hgood.1
    have hpr := actionVPOpt_preserves yReg view pool hv hp hnd a
    have hcnt := List.nodup_iff_count.mp hnd
    have hs1_y : regValue yReg s1.basis = regValue yReg s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
    have h2 := ih (actionVPOpt (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
      s1 m2 h1.2.2.1 h1.2.2.2.1 (by rw [hs1_y, h1.2.2.2.2]; exact hgood.2)
    refine ⟨h2.1.trans h1.1, fun u hu => ?_, h2.2.2.1, h2.2.2.2.1, ?_⟩
    · have hu1 : u ∉ (actionVPOpt (view, pool) a).1 ++ (actionVPOpt (view, pool) a).2 := fun hm => hu ((hpr.2.2.2 u).mp hm)
      exact (h2.2.1 u hu1).trans (h1.2.1 u hu)
    · rw [h2.2.2.2.2, hs1_y, h1.2.2.2.2]

theorem runActionsOpt_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) :
    ∀ acts : List SqcActionOpt, (∀ a ∈ acts, actionValidOpt g a) →
      (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ listActionGoodOpt g Yval v acts)).card ≤
        listActionBadMultOpt acts * 2 ^ (256 - g) + listActionB2UnitsOpt acts * 2 ^ 221 := by
  intro acts; induction acts with
  | nil => intro _; simp [listActionGoodOpt, listActionBadMultOpt, listActionB2UnitsOpt]
  | cons a rest ih =>
    intro hval
    let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGoodOpt g Yval v a)
    let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ listActionGoodOpt g Yval (actionFpOpt Yval v a) rest)
    have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ listActionGoodOpt g Yval v (a :: rest)) ⊆ B1 ∪ B2 := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, listActionGoodOpt, not_and_or] at hv ⊢; exact hv
    have hB1 := actionOpt_bad_card g Yval hg hg27 a (hval a List.mem_cons_self)
    have hB2 : B2.card ≤ listActionBadMultOpt rest * 2 ^ (256 - g) + listActionB2UnitsOpt rest * 2 ^ 221 := by
      let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun v => actionFpOpt Yval v a
      have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun u _ v _ heq => actionFpOpt_inj Yval a heq
      have hmaps : Set.MapsTo f (B2 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun y : ECDSAAdd.Fp => ¬ listActionGoodOpt g Yval y rest) : Set ECDSAAdd.Fp) := fun x hx => by
        simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2, f] using hx
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (ih (fun b hb => hval b (List.mem_cons_of_mem _ hb)))
    have htot := ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add hB1 hB2)
    simp only [listActionBadMultOpt, listActionB2UnitsOpt, Nat.add_mul]; omega

theorem listActionFpOpt_append (Yval : Nat) (v : ECDSAAdd.Fp) (xs ys : List SqcActionOpt) :
    listActionFpOpt Yval v (xs ++ ys) = listActionFpOpt Yval (listActionFpOpt Yval v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons a rest ih => exact ih (actionFpOpt Yval v a)

-- ============================================================================
-- EXACT 8-FRAME `secp256k1` `SQC_STRK` INCREMENT 2.0 SCHEDULE (`28,757 + 135*g`)
-- ============================================================================

def extraDConstInt : Int :=
  let B : Int := 2 ^ 32
  (1 - B - B ^ 2 + B ^ 3 - B ^ 4 + B ^ 5 + B ^ 6 - B ^ 7) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * (2 * (2 ^ 62 - 1)) +
  (B ^ 2 - B ^ 3 - B ^ 6 + B ^ 7) * (1 - B ^ 4) * (2 * (2 ^ 64 - 1)) +
  (B ^ 4 - B ^ 5 - B ^ 6 + B ^ 7) * (1 - B ^ 2) * (2 * (2 ^ 64 - 1)) +
  (B - B ^ 3 - B ^ 5 + B ^ 7) * (1 - B ^ 4) * (2 * (2 ^ 64 - 1)) -
  (B - 1) * (B ^ 6 + B ^ 8 + B ^ 10)

def secpCPtriOpt : Nat :=
  ((k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) % (ECDSAAdd.p : Int)).toNat

theorem secpCPtriOpt_lt : secpCPtriOpt < ECDSAAdd.p := by
  unfold secpCPtriOpt
  have hp : (0 : Int) < (ECDSAAdd.p : Int) := by norm_num [ECDSAAdd.p]
  have hlt := Int.emod_lt_of_pos (k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) hp
  have hnn := Int.emod_nonneg (k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) (ne_of_gt hp)
  omega

theorem secpCPtriOpt_cast : ((secpCPtriOpt : Nat) : ECDSAAdd.Fp) =
    ((k2PtriGenConst (2 ^ 32) 3 32 : Int) : ECDSAAdd.Fp) - (extraDConstInt : ECDSAAdd.Fp) := by
  unfold secpCPtriOpt
  have hp : (0 : Int) < (ECDSAAdd.p : Int) := by norm_num [ECDSAAdd.p]
  have hnn := Int.emod_nonneg (k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) (ne_of_gt hp)
  have heq : ((((k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) % (ECDSAAdd.p : Int)).toNat : Nat) : Int) =
      (k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) % (ECDSAAdd.p : Int) := Int.toNat_of_nonneg hnn
  rw [← Int.cast_natCast, heq]
  have hdiv := Int.mul_ediv_add_emod (k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt) (ECDSAAdd.p : Int)
  have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hdiv
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast

def secpCPtriOptLo : Nat := secpCPtriOpt % 2 ^ 128
def secpCPtriOptHi : Nat := secpCPtriOpt / 2 ^ 128

theorem secpCPtriOptLo_lt : secpCPtriOptLo < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos 128)
theorem secpCPtriOptHi_lt : secpCPtriOptHi < 2 ^ 128 := by
  have hlt : secpCPtriOpt < 2 ^ 256 := secpCPtriOpt_lt.trans (by norm_num [ECDSAAdd.p])
  exact Nat.div_lt_of_lt_mul (by omega)
theorem secpCPtriOpt_split : secpCPtriOptLo + 2 ^ 128 * secpCPtriOptHi = secpCPtriOpt := by
  unfold secpCPtriOptLo secpCPtriOptHi; have := Nat.div_add_mod secpCPtriOpt (2 ^ 128); omega

def frame0Opt : List SqcActionOpt := [
  .leaf1WrapD 0 true,
  .base (.ySlice true 0 1 0),
  .base (.const secpCPtriOptLo 0)
]
def frame1Opt : List SqcActionOpt := [
  .leaf1WrapD 1 false,
  .leaf2WrapE 0 1 false,
  .yHalf1Opt
]
def frame2Opt : List SqcActionOpt := [
  .leaf1WrapD 2 false,
  .leaf2D 0 2 [(0, true), (128, false)]
]
def frame3Opt : List SqcActionOpt := [
  .leaf1WrapD 3 true,
  .leaf2WrapE 2 3 true,
  .leaf2D 1 3 [(0, false), (128, true)],
  .leafSeq34 0 2 1 3 [(0, false), (128, true)]
]
def frame4Opt : List SqcActionOpt := [
  .leaf1WrapD 4 false,
  .leaf2D 0 4 [(0, true), (64, false)],
  .base (.const secpCPtriOptHi 0)
]
def frame5Opt : List SqcActionOpt := [
  .leaf1WrapD 5 true,
  .leaf2WrapE 4 5 true,
  .leaf2D 1 5 [(0, false), (64, true)],
  .leafSeq34 0 4 1 5 [(0, false), (64, true)]
]
def frame6Opt : List SqcActionOpt := [
  .leaf1WrapD 6 true,
  .leaf2D 4 6 [(0, false), (128, true)],
  .leaf2D 2 6 [(0, false), (64, true)],
  .leafSeq34 0 4 2 6 [(0, false), (32, true)]
]
def frame7Opt : List SqcActionOpt := [
  .leaf1WrapD 7 false,
  .leaf2WrapE 6 7 false,
  .leaf2D 5 7 [(0, true), (128, false)],
  .leafSeq34 4 6 5 7 [(0, true), (128, false)],
  .leaf2D 3 7 [(0, true), (64, false)],
  .leafSeq34 2 6 3 7 [(0, true), (64, false)],
  .leafSeq34 1 5 3 7 [(0, true), (32, false)],
  .yHalf2LeafSeq35Opt,
  .base (.yWrapSub 6),
  .base (.yMul977Sub 7)
]

def secpSqcScheduleOpt : List SqcActionOpt :=
  frame0Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame1Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame2Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame3Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame4Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame5Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame6Opt ++ [.base .redcFwd, .base .redcFwd] ++
  frame7Opt ++ List.replicate 14 (.base .redcInv)

theorem secpSqcScheduleOpt_valid (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) :
    ∀ a ∈ secpSqcScheduleOpt, actionValidOpt g a := by
  have h128 : 0 + 128 + g ≤ 256 := by omega
  intro a ha
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [actionValidOpt, actionValid, List.mem_cons, List.not_mem_nil, or_false, List.length_cons, List.length_nil]
      try exact trivial
      try exact (by omega)
      try exact ⟨secpCPtriOptLo_lt, h128⟩
      try exact ⟨secpCPtriOptHi_lt, h128⟩
      try exact ⟨by omega, by omega⟩
      try exact ⟨by omega, by omega, by omega⟩
      try refine ⟨by omega, by omega, by omega, fun p hp => ?_⟩
      try refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun p hp => ?_⟩
      all_goals
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem secpSqcScheduleOpt_tof (g : Nat) (hg : 6 ≤ g) :
    listActionTofOpt g secpSqcScheduleOpt = 28593 + 147 * g := by
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionTofOpt, actionTofOpt, actionTof, List.length_cons, List.length_nil]
  omega

theorem secpSqcScheduleOpt_slots (g : Nat) (hg27 : g ≤ 27) :
    listActionSlotsOpt g secpSqcScheduleOpt ≤ 2600000 := by
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionSlotsOpt, actionSlotsOpt, actionSlots, List.length_cons, List.length_nil]
  omega

theorem secpSqcScheduleOpt_badMult : listActionBadMultOpt secpSqcScheduleOpt = 147 := by decide
theorem secpSqcScheduleOpt_b2Units : listActionB2UnitsOpt secpSqcScheduleOpt ≤ 256 := by decide

theorem secpSqcScheduleOpt_vp (view pool : List Wire) (hv : view.length = 256) (hp : 16 ≤ pool.length) :
    listActionVPOpt (view, pool) secpSqcScheduleOpt = (view, pool) := by
  have hstep : ∀ vp : List Wire × List Wire, vp.1.length = 256 → 16 ≤ vp.2.length →
      lifoInvState (lifoFwdState vp) = vp := fun ⟨v, p⟩ hv' hp' => lifoInv_lifoFwd v p hv' hp'
  have hflen : ∀ vp : List Wire × List Wire, vp.1.length = 256 → 16 ≤ vp.2.length →
      (lifoFwdState vp).1.length = 256 ∧ 16 ≤ (lifoFwdState vp).2.length := fun ⟨v, p⟩ hv' hp' => by
    have h := lifoFwd_lengths v p hv' hp'; exact ⟨h.1, by rw [h.2]; exact hp'⟩
  have hiter : ∀ k (vp : List Wire × List Wire), vp.1.length = 256 → 16 ≤ vp.2.length →
      lifoInvState^[k] (lifoFwdState^[k] vp) = vp := by
    intro k; induction k with
    | zero => intro vp _ _; rfl
    | succ k ih =>
      intro vp hv' hp'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      have h1 := hflen vp hv' hp'
      rw [ih (lifoFwdState vp) h1.1 h1.2, hstep vp hv' hp']
  have h14 : listActionVPOpt (view, pool) secpSqcScheduleOpt = lifoInvState^[14] (lifoFwdState^[14] (view, pool)) := by
    simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
      List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionVPOpt, actionVPOpt, actionVP,
      Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  rw [h14, hiter 14 (view, pool) hv hp]

private theorem secp_poly_identity_opt
    (B C62 C64 y0 y1 y2 y3 y4 y5 y6 y7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17
      p18 p19 p20 p21 p22 p23 p24 p25 p26 D0 D1 : ECDSAAdd.Fp) :
    let Ylo := y0 + B * y1 + B ^ 2 * y2 + B ^ 3 * y3
    let Yhi := y4 + B * y5 + B ^ 2 * y6 + B ^ 3 * y7
    let Y := Ylo + B ^ 4 * Yhi
    let M := 1 - B ^ 2 - B ^ 4 + B ^ 6
    let f0 := M * (C62 + (B - 1) * p0) + y0 + D0
    let f1 := (-M * (C62 + (B - 1) * p1)) + (-M * p2 + (1 - B ^ 4) * C64) -
      (y0 + B * y0 + B ^ 2 * (y0 + y1 + y2) + B ^ 3 * (y0 + y1 + y3) +
       B ^ 4 * (y0 + y1 + y2 + y3 + y4) + B ^ 5 * (y0 + y1 + y2 + y4 + y5 + (B - 1)) +
       B ^ 6 * (y0 + y1 + y2 + y3 + y4 + y5 + y6))
    let f2 := (-M * (C62 + (B - 1) * p3)) + ((1 - B ^ 4) * (C64 + (B - 1) * p6))
    let f3 := (M * (C62 + (B - 1) * p4)) + (M * p5 - (1 - B ^ 4) * C64) + (-(1 - B ^ 4) * (C64 + (B - 1) * p7)) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8)
    let f4 := (-M * (C62 + (B - 1) * p9)) + ((1 - B ^ 2) * (C64 + (B - 1) * p18)) + D1
    let f5 := (M * (C62 + (B - 1) * p10)) + (M * p11 - (1 - B ^ 4) * C64) + (-(1 - B ^ 2) * (C64 + (B - 1) * p19)) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20)
    let f6 := (M * (C62 + (B - 1) * p12)) + (-(1 - B ^ 4) * (C64 + (B - 1) * p15)) + (-(1 - B ^ 2) * (C64 + (B - 1) * p21)) + ((-1) * 1 * p24 + 1 * B * p24)
    let f7 := (-M * (C62 + (B - 1) * p13)) + (-M * p14 + (1 - B ^ 4) * C64) + ((1 - B ^ 4) * (C64 + (B - 1) * p16)) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) +
      ((1 - B ^ 2) * (C64 + (B - 1) * p22)) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) - p26 -
      (B * (y0 + y1 + y2 + y3 + y5 + y6 + y7 + (B - 1) + y7) +
       B ^ 2 * (y1 + y2 + y3 + y4 + y5 + y6 + y7) +
       B ^ 3 * (y2 + y3 + y4 + y6 + y7 + (B - 1)) +
       B ^ 4 * (y3 + y4 + y5 + y6 + y7) +
       B ^ 5 * (y4 + y5 + y7) +
       B ^ 6 * (y5 + y6 + y7)) - B ^ 7 * y6 - (B ^ 8 - B) * y7
    let kLo := (1 - B ^ 2) * ((1 - B) * p0 + (B * B - B) * p1 + B * p2) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p3 + (B * B - B) * p4 + B * p5) + B ^ 2 * ((1 - B) * p6 + (B * B - B) * p7 + B * p8)
    let kHi := (1 - B ^ 2) * ((1 - B) * p9 + (B * B - B) * p10 + B * p11) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p12 + (B * B - B) * p13 + B * p14) + B ^ 2 * ((1 - B) * p15 + (B * B - B) * p16 + B * p17)
    let kMd := (1 - B ^ 2) * ((1 - B) * p18 + (B * B - B) * p19 + B * p20) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p21 + (B * B - B) * p22 + B * p23) + B ^ 2 * ((1 - B) * p24 + (B * B - B) * p25 + B * p26)
    let k2 := (1 - B ^ 4) * kLo + (B ^ 4 * B ^ 4 - B ^ 4) * kHi + B ^ 4 * kMd
    let diag := y0 + B ^ 2 * (y1 + B ^ 2 * (y2 + B ^ 2 * (y3 + B ^ 2 * (y4 + B ^ 2 * (y5 + B ^ 2 * (y6 + B ^ 2 * y7))))))
    let geom := 1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B))))))
    let extra := (1 - B - B ^ 2 + B ^ 3 - B ^ 4 + B ^ 5 + B ^ 6 - B ^ 7) * M * C62 +
      (B ^ 2 - B ^ 3 - B ^ 6 + B ^ 7) * (1 - B ^ 4) * C64 +
      (B ^ 4 - B ^ 5 - B ^ 6 + B ^ 7) * (1 - B ^ 2) * C64 +
      (B - B ^ 3 - B ^ 5 + B ^ 7) * (1 - B ^ 4) * C64 -
      (B - 1) * (B ^ 6 + B ^ 8 + B ^ 10)
    f0 + B * f1 + B ^ 2 * f2 + B ^ 3 * f3 + B ^ 4 * f4 + B ^ 5 * f5 + B ^ 6 * f6 + B ^ 7 * f7 =
      -k2 + diag - B * geom * Y + (D0 + B ^ 4 * D1) + extra := by
  dsimp only; ring

theorem secpSqcScheduleOpt_fp (Yval : Nat) (hY : Yval < 2 ^ 256) (v0 : ECDSAAdd.Fp) :
    listActionFpOpt Yval v0 secpSqcScheduleOpt = v0 - (Yval : ECDSAAdd.Fp) * (Yval : ECDSAAdd.Fp) := by
  set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
  set invB : ECDSAAdd.Fp := inv2Pow16Fp * inv2Pow16Fp
  have hBinv : invB * B = 1 := by
    have h32 : B = (2 ^ 16 : ECDSAAdd.Fp) * (2 ^ 16 : ECDSAAdd.Fp) := by
      have hnat : (2 ^ 32 : Nat) = 2 ^ 16 * 2 ^ 16 := by rw [← pow_add]
      rw [show B = ((2 ^ 32 : Nat) : ECDSAAdd.Fp) from rfl, hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h32]
    calc invB * ((2 ^ 16 : ECDSAAdd.Fp) * (2 ^ 16 : ECDSAAdd.Fp))
        = (inv2Pow16Fp * (2 ^ 16 : ECDSAAdd.Fp)) * (inv2Pow16Fp * (2 ^ 16 : ECDSAAdd.Fp)) := by dsimp [invB]; ring
      _ = 1 := by rw [inv2Pow16Fp_mul, mul_one]
  have h16_pow : ∀ (e : Nat), ((2 ^ (32 * e) : Nat) : ECDSAAdd.Fp) = B ^ e := fun e => by rw [pow_mul, Nat.cast_pow]
  have h0_eq : ((2 ^ 0 : Nat) : ECDSAAdd.Fp) = 1 := by simp
  have h32_eq : ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B := rfl
  have h64_eq : ((2 ^ 64 : Nat) : ECDSAAdd.Fp) = B ^ 2 := h16_pow 2
  have h96_eq : ((2 ^ 96 : Nat) : ECDSAAdd.Fp) = B ^ 3 := h16_pow 3
  have h128_eq : ((2 ^ 128 : Nat) : ECDSAAdd.Fp) = B ^ 4 := h16_pow 4
  have h160_eq : ((2 ^ 160 : Nat) : ECDSAAdd.Fp) = B ^ 5 := h16_pow 5
  have h192_eq : ((2 ^ 192 : Nat) : ECDSAAdd.Fp) = B ^ 6 := h16_pow 6
  have h224_eq : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := h16_pow 7
  have hB8_eq : B + (977 : ECDSAAdd.Fp) = B ^ 8 := by
    have h1' : B ^ 8 = ((2 ^ 256 : Nat) : ECDSAAdd.Fp) := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
    rw [h1', secpC_fp_eq]; unfold secpC; simp only [Nat.cast_add, Nat.cast_ofNat, B]
  set C62 : ECDSAAdd.Fp := ((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp)
  set C64 : ECDSAAdd.Fp := ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp)
  have hC62_int : ((2 * (2 ^ 62 - 1) : Int) : ECDSAAdd.Fp) = C62 := by dsimp only [C62]; push_cast; ring
  have hC64_int : ((2 * (2 ^ 64 - 1) : Int) : ECDSAAdd.Fp) = C64 := by dsimp only [C64]; push_cast; ring
  have hB_cast : (2 ^ 32 : ECDSAAdd.Fp) = B := by simp [B]
  set y : Nat → Nat := fun k => (Yval / 2 ^ (32 * k)) % 2 ^ 32
  have hyslice2 : ∀ s : Nat, (((Yval / 2 ^ (32 * s)) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) =
      (y s : ECDSAAdd.Fp) + B * (y (s + 1) : ECDSAAdd.Fp) := fun s => by
    have hnat : (Yval / 2 ^ (32 * s)) % 2 ^ 64 = y s + 2 ^ 32 * y (s + 1) := by
      dsimp only [y]
      have hd1 := Nat.div_add_mod (Yval / 2 ^ (32 * s)) (2 ^ 32)
      have hd2 := Nat.div_add_mod (Yval / 2 ^ (32 * (s + 1))) (2 ^ 32)
      have hd3 := Nat.div_add_mod (Yval / 2 ^ (32 * s)) (2 ^ 64)
      have hdiv1 : (Yval / 2 ^ (32 * s)) / 2 ^ 32 = Yval / 2 ^ (32 * (s + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * s + 32 = 32 * (s + 1) by omega]
      have hdiv2 : (Yval / 2 ^ (32 * (s + 1))) / 2 ^ 32 = (Yval / 2 ^ (32 * s)) / 2 ^ 64 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show 32 * (s + 1) + 32 = 32 * s + 64 by omega]
      rw [hdiv1] at hd1; rw [hdiv2] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, h32_eq]
  have hyslice3 : ∀ s : Nat, (((Yval / 2 ^ (32 * s)) % 2 ^ 96 : Nat) : ECDSAAdd.Fp) =
      (y s : ECDSAAdd.Fp) + B * (y (s + 1) : ECDSAAdd.Fp) + B ^ 2 * (y (s + 2) : ECDSAAdd.Fp) := fun s => by
    have hnat : (Yval / 2 ^ (32 * s)) % 2 ^ 96 = (Yval / 2 ^ (32 * s)) % 2 ^ 64 + 2 ^ 64 * y (s + 2) := by
      dsimp only [y]
      have hd1 := Nat.div_add_mod (Yval / 2 ^ (32 * s)) (2 ^ 64)
      have hd2 := Nat.div_add_mod (Yval / 2 ^ (32 * (s + 2))) (2 ^ 32)
      have hd3 := Nat.div_add_mod (Yval / 2 ^ (32 * s)) (2 ^ 96)
      have hdiv1 : (Yval / 2 ^ (32 * s)) / 2 ^ 64 = Yval / 2 ^ (32 * (s + 2)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * s + 64 = 32 * (s + 2) by omega]
      have hdiv2 : (Yval / 2 ^ (32 * (s + 2))) / 2 ^ 32 = (Yval / 2 ^ (32 * s)) / 2 ^ 96 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show 32 * (s + 2) + 32 = 32 * s + 96 by omega]
      rw [hdiv1] at hd1; rw [hdiv2] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, hyslice2 s, h64_eq]
  have hyslice4 : ∀ s : Nat, (((Yval / 2 ^ (32 * s)) % 2 ^ 128 : Nat) : ECDSAAdd.Fp) =
      (y s : ECDSAAdd.Fp) + B * (y (s + 1) : ECDSAAdd.Fp) + B ^ 2 * (y (s + 2) : ECDSAAdd.Fp) + B ^ 3 * (y (s + 3) : ECDSAAdd.Fp) := fun s => by
    have hnat : (Yval / 2 ^ (32 * s)) % 2 ^ 128 = (Yval / 2 ^ (32 * s)) % 2 ^ 96 + 2 ^ 96 * y (s + 3) := by
      dsimp only [y]
      have hd1 := Nat.div_add_mod (Yval / 2 ^ (32 * s)) (2 ^ 96)
      have hd2 := Nat.div_add_mod (Yval / 2 ^ (32 * (s + 3))) (2 ^ 32)
      have hd3 := Nat.div_add_mod (Yval / 2 ^ (32 * s)) (2 ^ 128)
      have hdiv1 : (Yval / 2 ^ (32 * s)) / 2 ^ 96 = Yval / 2 ^ (32 * (s + 3)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 32 * s + 96 = 32 * (s + 3) by omega]
      have hdiv2 : (Yval / 2 ^ (32 * (s + 3))) / 2 ^ 32 = (Yval / 2 ^ (32 * s)) / 2 ^ 128 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show 32 * (s + 3) + 32 = 32 * s + 128 by omega]
      rw [hdiv1] at hd1; rw [hdiv2] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, hyslice3 s, h96_eq]
  have hYlo : ((Yval % 2 ^ 128 : Nat) : ECDSAAdd.Fp) =
      (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp) + B ^ 3 * (y 3 : ECDSAAdd.Fp) := by simpa using hyslice4 0
  have hYhi : (((Yval / 2 ^ 128) % 2 ^ 128 : Nat) : ECDSAAdd.Fp) =
      (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp) + B ^ 3 * (y 7 : ECDSAAdd.Fp) := by simpa using hyslice4 4
  have hY_full : (Yval : ECDSAAdd.Fp) =
      ((Yval % 2 ^ 128 : Nat) : ECDSAAdd.Fp) + B ^ 4 * (((Yval / 2 ^ 128) % 2 ^ 128 : Nat) : ECDSAAdd.Fp) := by
    have hnat : Yval = Yval % 2 ^ 128 + 2 ^ 128 * ((Yval / 2 ^ 128) % 2 ^ 128) := by
      have h1 := Nat.div_add_mod Yval (2 ^ 128)
      have hlt' : Yval / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by omega)
      rw [Nat.mod_eq_of_lt hlt']; omega
    conv_lhs => rw [hnat]; simp only [Nat.cast_add, Nat.cast_mul, h128_eq]
  have hY_eval : evalLimbs (2 ^ 32) [(y 0 : Int), (y 1 : Int), (y 2 : Int), (y 3 : Int), (y 4 : Int), (y 5 : Int), (y 6 : Int), (y 7 : Int)] = (Yval : Int) := by
    simp only [evalLimbs]
    have hnat : Yval = y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 5 + 2 ^ 32 * (y 6 + 2 ^ 32 * y 7)))))) := by
      dsimp only [y]
      have h0 := Nat.div_add_mod Yval (2 ^ 32); have h1 := Nat.div_add_mod (Yval / 2 ^ 32) (2 ^ 32)
      have h2 := Nat.div_add_mod (Yval / 2 ^ 64) (2 ^ 32); have h3 := Nat.div_add_mod (Yval / 2 ^ 96) (2 ^ 32)
      have h4 := Nat.div_add_mod (Yval / 2 ^ 128) (2 ^ 32); have h5 := Nat.div_add_mod (Yval / 2 ^ 160) (2 ^ 32)
      have h6 := Nat.div_add_mod (Yval / 2 ^ 192) (2 ^ 32); have h7 := Nat.div_add_mod (Yval / 2 ^ 224) (2 ^ 32)
      have hd1 : (Yval / 2 ^ 32) / 2 ^ 32 = Yval / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hd2 : (Yval / 2 ^ 64) / 2 ^ 32 = Yval / 2 ^ 96 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hd3 : (Yval / 2 ^ 96) / 2 ^ 32 = Yval / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hd4 : (Yval / 2 ^ 128) / 2 ^ 32 = Yval / 2 ^ 160 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hd5 : (Yval / 2 ^ 160) / 2 ^ 32 = Yval / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hd6 : (Yval / 2 ^ 192) / 2 ^ 32 = Yval / 2 ^ 224 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hd7 : (Yval / 2 ^ 224) / 2 ^ 32 = Yval / 2 ^ 256 := by rw [Nat.div_div_eq_div_mul]; rfl
      have htop : Yval / 2 ^ 256 = 0 := Nat.div_eq_of_lt hY
      simp only [Nat.mul_zero, pow_zero, Nat.div_one]
      rw [hd1] at h1; rw [hd2] at h2; rw [hd3] at h3; rw [hd4] at h4; rw [hd5] at h5; rw [hd6] at h6; rw [hd7, htop] at h7; omega
    exact_mod_cast hnat.symm
  have hkar := ptri_karatsuba_universal (2 ^ 32) 3 32
    [(y 0 : Int), (y 1 : Int), (y 2 : Int), (y 3 : Int), (y 4 : Int), (y 5 : Int), (y 6 : Int), (y 7 : Int)] rfl
  rw [hY_eval] at hkar
  have hkar_fp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hkar
  have hD_fp : ((secpCPtriOptLo : Nat) : ECDSAAdd.Fp) + B ^ 4 * ((secpCPtriOptHi : Nat) : ECDSAAdd.Fp) =
      ((k2PtriGenConst (2 ^ 32) 3 32 : Int) : ECDSAAdd.Fp) - (extraDConstInt : ECDSAAdd.Fp) := by
    rw [← secpCPtriOpt_cast, ← secpCPtriOpt_split, Nat.cast_add, Nat.cast_mul, h128_eq]
  have hextra_fp : (extraDConstInt : ECDSAAdd.Fp) =
      (1 - B - B ^ 2 + B ^ 3 - B ^ 4 + B ^ 5 + B ^ 6 - B ^ 7) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * C62 +
      (B ^ 2 - B ^ 3 - B ^ 6 + B ^ 7) * (1 - B ^ 4) * C64 +
      (B ^ 4 - B ^ 5 - B ^ 6 + B ^ 7) * (1 - B ^ 2) * C64 +
      (B - B ^ 3 - B ^ 5 + B ^ 7) * (1 - B ^ 4) * C64 -
      (B - 1) * (B ^ 6 + B ^ 8 + B ^ 10) := by
    unfold extraDConstInt
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast, C62, C64]
    push_cast; ring
  have h2_16_sq : (2 ^ 16 : ECDSAAdd.Fp) * (2 ^ 16 : ECDSAAdd.Fp) = B := by
    have hnat : (2 ^ 32 : Nat) = 2 ^ 16 * 2 ^ 16 := by rw [← pow_add]
    rw [show B = ((2 ^ 32 : Nat) : ECDSAAdd.Fp) from rfl, hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hredc2 : ∀ x : ECDSAAdd.Fp, listActionFpOpt Yval x [.base .redcFwd, .base .redcFwd] = invB * x := fun x => by
    simp only [listActionFpOpt, actionFpOpt, actionFp, invB, mul_assoc]
  have hredc14 : ∀ x : ECDSAAdd.Fp, listActionFpOpt Yval x (List.replicate 14 (.base .redcInv)) = B ^ 7 * x := fun x => by
    simp only [List.replicate, listActionFpOpt, actionFpOpt, actionFp]; rw [← h2_16_sq]; ring
  have hscale : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : ECDSAAdd.Fp),
      B ^ 7 * (invB * (invB * (invB * (invB * (invB * (invB * (invB * (v0 + a0)
        + a1) + a2) + a3) + a4) + a5) + a6) + a7) =
      v0 + (a0 + B * a1 + B ^ 2 * a2 + B ^ 3 * a3 + B ^ 4 * a4 + B ^ 5 * a5 + B ^ 6 * a6 + B ^ 7 * a7) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have hstep : ∀ k (x : ECDSAAdd.Fp), B ^ (k + 1) * (invB * x) = B ^ k * x := fun k x => by
      calc B ^ (k + 1) * (invB * x) = B ^ k * ((invB * B) * x) := by rw [pow_succ]; ring
        _ = B ^ k * x := by rw [hBinv, one_mul]
    simp only [mul_add, hstep, pow_zero, one_mul]; ring
  set p0 : ECDSAAdd.Fp := (ptriVal 32 (y 0 : Int) : ECDSAAdd.Fp)
  set p1 : ECDSAAdd.Fp := (ptriVal 32 (y 1 : Int) : ECDSAAdd.Fp)
  set p2 : ECDSAAdd.Fp := (ptriVal 33 ((y 0 : Int) + (y 1 : Int)) : ECDSAAdd.Fp)
  set p3 : ECDSAAdd.Fp := (ptriVal 32 (y 2 : Int) : ECDSAAdd.Fp)
  set p4 : ECDSAAdd.Fp := (ptriVal 32 (y 3 : Int) : ECDSAAdd.Fp)
  set p5 : ECDSAAdd.Fp := (ptriVal 33 ((y 2 : Int) + (y 3 : Int)) : ECDSAAdd.Fp)
  set p6 : ECDSAAdd.Fp := (ptriVal 33 ((y 0 : Int) + (y 2 : Int)) : ECDSAAdd.Fp)
  set p7 : ECDSAAdd.Fp := (ptriVal 33 ((y 1 : Int) + (y 3 : Int)) : ECDSAAdd.Fp)
  set p8 : ECDSAAdd.Fp := (ptriVal 34 ((y 0 : Int) + (y 2 : Int) + ((y 1 : Int) + (y 3 : Int))) : ECDSAAdd.Fp)
  set p9 : ECDSAAdd.Fp := (ptriVal 32 (y 4 : Int) : ECDSAAdd.Fp)
  set p10 : ECDSAAdd.Fp := (ptriVal 32 (y 5 : Int) : ECDSAAdd.Fp)
  set p11 : ECDSAAdd.Fp := (ptriVal 33 ((y 4 : Int) + (y 5 : Int)) : ECDSAAdd.Fp)
  set p12 : ECDSAAdd.Fp := (ptriVal 32 (y 6 : Int) : ECDSAAdd.Fp)
  set p13 : ECDSAAdd.Fp := (ptriVal 32 (y 7 : Int) : ECDSAAdd.Fp)
  set p14 : ECDSAAdd.Fp := (ptriVal 33 ((y 6 : Int) + (y 7 : Int)) : ECDSAAdd.Fp)
  set p15 : ECDSAAdd.Fp := (ptriVal 33 ((y 4 : Int) + (y 6 : Int)) : ECDSAAdd.Fp)
  set p16 : ECDSAAdd.Fp := (ptriVal 33 ((y 5 : Int) + (y 7 : Int)) : ECDSAAdd.Fp)
  set p17 : ECDSAAdd.Fp := (ptriVal 34 ((y 4 : Int) + (y 6 : Int) + ((y 5 : Int) + (y 7 : Int))) : ECDSAAdd.Fp)
  set p18 : ECDSAAdd.Fp := (ptriVal 33 ((y 0 : Int) + (y 4 : Int)) : ECDSAAdd.Fp)
  set p19 : ECDSAAdd.Fp := (ptriVal 33 ((y 1 : Int) + (y 5 : Int)) : ECDSAAdd.Fp)
  set p20 : ECDSAAdd.Fp := (ptriVal 34 ((y 0 : Int) + (y 4 : Int) + ((y 1 : Int) + (y 5 : Int))) : ECDSAAdd.Fp)
  set p21 : ECDSAAdd.Fp := (ptriVal 33 ((y 2 : Int) + (y 6 : Int)) : ECDSAAdd.Fp)
  set p22 : ECDSAAdd.Fp := (ptriVal 33 ((y 3 : Int) + (y 7 : Int)) : ECDSAAdd.Fp)
  set p23 : ECDSAAdd.Fp := (ptriVal 34 ((y 2 : Int) + (y 6 : Int) + ((y 3 : Int) + (y 7 : Int))) : ECDSAAdd.Fp)
  set p24 : ECDSAAdd.Fp := (ptriVal 34 ((y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int))) : ECDSAAdd.Fp)
  set p25 : ECDSAAdd.Fp := (ptriVal 34 ((y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int))) : ECDSAAdd.Fp)
  set p26 : ECDSAAdd.Fp := (ptriVal 35 ((y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) + ((y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int)))) : ECDSAAdd.Fp)
  set Ylo : ECDSAAdd.Fp := (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp) + B ^ 3 * (y 3 : ECDSAAdd.Fp)
  set Yhi : ECDSAAdd.Fp := (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp) + B ^ 3 * (y 7 : ECDSAAdd.Fp)
  set D0 : ECDSAAdd.Fp := ((secpCPtriOptLo : Nat) : ECDSAAdd.Fp)
  set D1 : ECDSAAdd.Fp := ((secpCPtriOptHi : Nat) : ECDSAAdd.Fp)
  set M : ECDSAAdd.Fp := 1 - B ^ 2 - B ^ 4 + B ^ 6
  have hsum8 : ((limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] : Int)) =
      (y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) + ((y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int))) := by
    simp only [limbSumVal, y]; push_cast; ring
  have hys01 : ((Yval % 2 ^ 32 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) := by simp [y]
  have hys02 : ((Yval % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) := by simpa using hyslice2 0
  have hys22 : (((Yval / 2 ^ 64) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp) := by simpa using hyslice2 2
  have hys03 : ((Yval % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp) := by simpa using hyslice3 0
  have hys53 : (((Yval / 2 ^ 160) % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 5 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp) + B ^ 2 * (y 7 : ECDSAAdd.Fp) := by simpa using hyslice3 5
  have hys62 : (((Yval / 2 ^ 192) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp) := by simpa using hyslice2 6
  have hys42 : (((Yval / 2 ^ 128) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) := by simpa using hyslice2 4
  have hys43 : (((Yval / 2 ^ 128) % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp) := by simpa using hyslice3 4
  have hys06 : ((Yval % 2 ^ 192 : Nat) : ECDSAAdd.Fp) = Ylo + B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) := by
    have hnat : Yval % 2 ^ 192 = Yval % 2 ^ 128 + 2 ^ 128 * ((Yval / 2 ^ 128) % 2 ^ 64) := by
      have hd1 := Nat.div_add_mod Yval (2 ^ 128); have hd2 := Nat.div_add_mod (Yval / 2 ^ 128) (2 ^ 64); have hd3 := Nat.div_add_mod Yval (2 ^ 192)
      have hdiv : (Yval / 2 ^ 128) / 2 ^ 64 = Yval / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hdiv] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, hYlo, hys42, h128_eq]
  have hys07 : ((Yval % 2 ^ 224 : Nat) : ECDSAAdd.Fp) = Ylo + B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp)) := by
    have hnat : Yval % 2 ^ 224 = Yval % 2 ^ 128 + 2 ^ 128 * ((Yval / 2 ^ 128) % 2 ^ 96) := by
      have hd1 := Nat.div_add_mod Yval (2 ^ 128); have hd2 := Nat.div_add_mod (Yval / 2 ^ 128) (2 ^ 96); have hd3 := Nat.div_add_mod Yval (2 ^ 224)
      have hdiv : (Yval / 2 ^ 128) / 2 ^ 96 = Yval / 2 ^ 224 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hdiv] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, hYlo, hys43, h128_eq]
  have hls_fp0 : ∀ x, listActionFpOpt Yval x frame0Opt = x + (M * (C62 + (B - 1) * p0) + (y 0 : ECDSAAdd.Fp) + D0) := fun x => by
    simp only [frame0Opt, listActionFpOpt, actionFpOpt, actionFp, Bool.false_eq_true, ↓reduceIte, h0_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys01]
    have hy0 : ((Yval % 2 ^ 32 : Nat) : Int) = (y 0 : Int) := by simp [y]
    rw [hy0]; change _ = _; ring
  have hls_fp1 : ∀ x, listActionFpOpt Yval x frame1Opt =
      x + ((-M * (C62 + (B - 1) * p1)) + (-M * p2 + (1 - B ^ 4) * C64) -
        ((y 0 : ECDSAAdd.Fp) + B * (y 0 : ECDSAAdd.Fp) + B ^ 2 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp)) +
         B ^ 3 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp)) +
         B ^ 4 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp)) +
         B ^ 5 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (B - 1)) +
         B ^ 6 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp)))) := fun x => by
    simp only [frame1Opt, listActionFpOpt, actionFpOpt, Bool.false_eq_true, ↓reduceIte]
    have hyk : ∀ k : Nat, (Yval / 2 ^ (32 * k)) % 2 ^ 32 = y k := fun _ => rfl
    have h2' : (((y 0 + y 1 : Nat) : Int)) = (y 0 : Int) + (y 1 : Int) := by push_cast; rfl
    simp only [hyk, h2', show ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B from rfl,
      show ((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp) = C62 from rfl,
      show ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp) = C64 from rfl]
    change _ = _
    dsimp only [M, p1, p2]
    ring
  have hls_fp2 : ∀ x, listActionFpOpt Yval x frame2Opt =
      x + ((-M * (C62 + (B - 1) * p3)) + ((1 - B ^ 4) * (C64 + (B - 1) * p6))) := fun x => by
    simp only [frame2Opt, listActionFpOpt, actionFpOpt, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h6' : (((Yval % 2 ^ 32 + (Yval / 2 ^ 64) % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 2 : Int) := by simp [y]
    rw [h6']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp3 : ∀ x, listActionFpOpt Yval x frame3Opt =
      x + ((M * (C62 + (B - 1) * p4)) + (M * p5 - (1 - B ^ 4) * C64) + (-(1 - B ^ 4) * (C64 + (B - 1) * p7)) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8)) := fun x => by
    simp only [frame3Opt, listActionFpOpt, actionFpOpt, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h5' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 : Nat) : Int)) = (y 2 : Int) + (y 3 : Int) := by simp [y]
    have h7' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 : Nat) : Int)) = (y 1 : Int) + (y 3 : Int) := by simp [y]
    have h8' : (((Yval % 2 ^ 32 + Yval / 2 ^ 64 % 2 ^ 32 + (Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32) : Nat) : Int)) = (y 0 : Int) + (y 2 : Int) + ((y 1 : Int) + (y 3 : Int)) := by simp [y]
    rw [h5', h7', h8']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp4 : ∀ x, listActionFpOpt Yval x frame4Opt =
      x + ((-M * (C62 + (B - 1) * p9)) + ((1 - B ^ 2) * (C64 + (B - 1) * p18)) + D1) := fun x => by
    simp only [frame4Opt, listActionFpOpt, actionFpOpt, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h64_eq, Nat.mul_zero, pow_zero, Nat.div_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h18' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) := by simp [y]
    rw [h18']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp5 : ∀ x, listActionFpOpt Yval x frame5Opt =
      x + ((M * (C62 + (B - 1) * p10)) + (M * p11 - (1 - B ^ 4) * C64) + (-(1 - B ^ 2) * (C64 + (B - 1) * p19)) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20)) := fun x => by
    simp only [frame5Opt, listActionFpOpt, actionFpOpt, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h64_eq, Nat.mul_zero, pow_zero, Nat.div_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h11' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 : Nat) : Int)) = (y 4 : Int) + (y 5 : Int) := by simp [y]
    have h19' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 : Nat) : Int)) = (y 1 : Int) + (y 5 : Int) := by simp [y]
    have h20' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 + (Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32) : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) + ((y 1 : Int) + (y 5 : Int)) := by simp [y]
    rw [h11', h19', h20']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp6 : ∀ x, listActionFpOpt Yval x frame6Opt =
      x + ((M * (C62 + (B - 1) * p12)) + (-(1 - B ^ 4) * (C64 + (B - 1) * p15)) + (-(1 - B ^ 2) * (C64 + (B - 1) * p21)) + ((-1) * 1 * p24 + 1 * B * p24)) := fun x => by
    simp only [frame6Opt, listActionFpOpt, actionFpOpt, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h15' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 : Nat) : Int)) = (y 4 : Int) + (y 6 : Int) := by simp [y]
    have h21' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 : Nat) : Int)) = (y 2 : Int) + (y 6 : Int) := by simp [y]
    have h24' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 + (Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32) : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) := by simp [y]
    rw [h15', h21', h24']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp7 : ∀ x, listActionFpOpt Yval x frame7Opt =
      x + ((-M * (C62 + (B - 1) * p13)) + (-M * p14 + (1 - B ^ 4) * C64) + ((1 - B ^ 4) * (C64 + (B - 1) * p16)) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) +
        ((1 - B ^ 2) * (C64 + (B - 1) * p22)) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) - p26 -
        (B * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp) + (B - 1) + (y 7 : ECDSAAdd.Fp)) +
         B ^ 2 * ((y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp)) +
         B ^ 3 * ((y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp) + (B - 1)) +
         B ^ 4 * ((y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp)) +
         B ^ 5 * ((y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp)) +
         B ^ 6 * ((y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp))) - B ^ 7 * (y 6 : ECDSAAdd.Fp) - (B ^ 8 - B) * (y 7 : ECDSAAdd.Fp)) := fun x => by
    simp only [frame7Opt, listActionFpOpt, actionFpOpt, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h128_eq, h224_eq, Nat.mul_zero, pow_zero, Nat.div_one, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h14' : (((Yval / 2 ^ 192 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 6 : Int) + (y 7 : Int) := by simp [y]
    have h16' : (((Yval / 2 ^ 160 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 5 : Int) + (y 7 : Int) := by simp [y]
    have h17' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 + (Yval / 2 ^ 160 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32) : Nat) : Int)) = (y 4 : Int) + (y 6 : Int) + ((y 5 : Int) + (y 7 : Int)) := by simp [y]
    have h22' : (((Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 3 : Int) + (y 7 : Int) := by simp [y]
    have h23' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 + (Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32) : Nat) : Int)) = (y 2 : Int) + (y 6 : Int) + ((y 3 : Int) + (y 7 : Int)) := by simp [y]
    have h25' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 + (Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32) : Nat) : Int)) = (y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int)) := by simp [y]
    have h26' : (((Yval % 2 ^ 32 + Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) =
        (y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) + ((y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int))) := by simp [y]; ring
    rw [h14', h16', h17', h22', h23', h25', h26', hys01]; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]
    linear_combination -(y 7 : ECDSAAdd.Fp) * hB8_eq
  have hsched : listActionFpOpt Yval v0 secpSqcScheduleOpt =
      v0 + (
        (M * (C62 + (B - 1) * p0) + (y 0 : ECDSAAdd.Fp) + D0) +
        B * ((-M * (C62 + (B - 1) * p1)) + (-M * p2 + (1 - B ^ 4) * C64) -
          ((y 0 : ECDSAAdd.Fp) + B * (y 0 : ECDSAAdd.Fp) + B ^ 2 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp)) +
           B ^ 3 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp)) +
           B ^ 4 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp)) +
           B ^ 5 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (B - 1)) +
           B ^ 6 * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp)))) +
        B ^ 2 * ((-M * (C62 + (B - 1) * p3)) + ((1 - B ^ 4) * (C64 + (B - 1) * p6))) +
        B ^ 3 * ((M * (C62 + (B - 1) * p4)) + (M * p5 - (1 - B ^ 4) * C64) + (-(1 - B ^ 4) * (C64 + (B - 1) * p7)) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8)) +
        B ^ 4 * ((-M * (C62 + (B - 1) * p9)) + ((1 - B ^ 2) * (C64 + (B - 1) * p18)) + D1) +
        B ^ 5 * ((M * (C62 + (B - 1) * p10)) + (M * p11 - (1 - B ^ 4) * C64) + (-(1 - B ^ 2) * (C64 + (B - 1) * p19)) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20)) +
        B ^ 6 * ((M * (C62 + (B - 1) * p12)) + (-(1 - B ^ 4) * (C64 + (B - 1) * p15)) + (-(1 - B ^ 2) * (C64 + (B - 1) * p21)) + ((-1) * 1 * p24 + 1 * B * p24)) +
        B ^ 7 * ((-M * (C62 + (B - 1) * p13)) + (-M * p14 + (1 - B ^ 4) * C64) + ((1 - B ^ 4) * (C64 + (B - 1) * p16)) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) +
          ((1 - B ^ 2) * (C64 + (B - 1) * p22)) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) - p26 -
          (B * ((y 0 : ECDSAAdd.Fp) + (y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp) + (B - 1) + (y 7 : ECDSAAdd.Fp)) +
           B ^ 2 * ((y 1 : ECDSAAdd.Fp) + (y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp)) +
           B ^ 3 * ((y 2 : ECDSAAdd.Fp) + (y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp) + (B - 1)) +
           B ^ 4 * ((y 3 : ECDSAAdd.Fp) + (y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp)) +
           B ^ 5 * ((y 4 : ECDSAAdd.Fp) + (y 5 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp)) +
           B ^ 6 * ((y 5 : ECDSAAdd.Fp) + (y 6 : ECDSAAdd.Fp) + (y 7 : ECDSAAdd.Fp))) - B ^ 7 * (y 6 : ECDSAAdd.Fp) - (B ^ 8 - B) * (y 7 : ECDSAAdd.Fp))) := by
    unfold secpSqcScheduleOpt
    simp only [listActionFpOpt_append, hls_fp0, hls_fp1, hls_fp2, hls_fp3, hls_fp4, hls_fp5, hls_fp6, hls_fp7, hredc2, hredc14]
    exact hscale _ _ _ _ _ _ _ _
  rw [hsched, secp_poly_identity_opt B C62 C64 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)
      p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 D0 D1]
  simp only [k2PtriGen, diagLimbs, geomSum0, List.take, List.drop, List.zipWith,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero, Int.cast_one] at hkar_fp
  have hY_eq : Ylo + B ^ 4 * Yhi = (Yval : ECDSAAdd.Fp) := by rw [hY_full, hYlo, hYhi]
  rw [hB_cast] at hkar_fp
  rw [hY_eq, hD_fp, hextra_fp]
  linear_combination -hkar_fp

/-- Top-level Increment 2.0 `SQC_STRK` squarer: computes `view ← (view - yReg^2) mod p` using `pool` (`≥ 786` clean wires)
    in `28,593 + 147 * g` Toffolis (`32,415` at `g = 26`, `-1,241` Tof/win vs `33,656`) with `badMult = 148` (`≤ 148 * 2^(256 - g)`). -/
def sqcStrkCoreSubOpt (g : Nat) (yReg view pool : List Wire) : Program :=
  runActionsOptProg g yReg (view, pool) secpSqcScheduleOpt

def GoodSqcStrkOpt (g Yval : Nat) (v : ECDSAAdd.Fp) : Prop :=
  listActionGoodOpt g Yval v secpSqcScheduleOpt

theorem sqcStrkCoreSubOpt_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    toffoliCount (sqcStrkCoreSubOpt g yReg view pool) = 28593 + 147 * g ∧
    measurementCount (sqcStrkCoreSubOpt g yReg view pool) = 28593 + 147 * g := by
  have h := runActionsOpt_counts g hg hg27 yReg hy secpSqcScheduleOpt (view, pool) hv hp hnd (secpSqcScheduleOpt_valid g hg hg27)
  rw [secpSqcScheduleOpt_tof g hg] at h; exact h

theorem sqcStrkCoreSubOpt_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (sqcStrkCoreSubOpt g yReg view pool) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (sqcStrkCoreSubOpt g yReg view pool) ∧
    gateSlots (sqcStrkCoreSubOpt g yReg view pool) ≤ 2600000 := by
  have h := runActionsOpt_props g hg hg27 yReg hy secpSqcScheduleOpt (view, pool) hv hp hnd (secpSqcScheduleOpt_valid g hg hg27)
  exact ⟨h.1, h.2.1, h.2.2.trans (secpSqcScheduleOpt_slots g hg27)⟩

theorem sqcStrkCoreSubOpt_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 787 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup)
    (s : State) (mBits : List Bool)
    (hp0 : ∀ u ∈ pool, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodSqcStrkOpt g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (sqcStrkCoreSubOpt g yReg view pool) mBits s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis =
      (((regValue view s.basis : Nat) : ECDSAAdd.Fp) - ((regValue yReg s.basis : Nat) : ECDSAAdd.Fp) * ((regValue yReg s.basis : Nat) : ECDSAAdd.Fp)).val := by
  have h := runActionsOpt_correct g hg hg27 yReg hy secpSqcScheduleOpt (view, pool) hv hp hnd (secpSqcScheduleOpt_valid g hg hg27) s mBits hp0 hv_lt hgood
  have hvp := secpSqcScheduleOpt_vp view pool hv (by omega)
  rw [hvp] at h
  have hfp := secpSqcScheduleOpt_fp (regValue yReg s.basis) (hy ▸ regValue_lt yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)
  refine ⟨h.1, fun u hu => ?_, ?_⟩
  · by_cases hp' : u ∈ pool
    · dsimp only [sqcStrkCoreSubOpt]
      rw [h.2.2.1 u hp', hp0 u hp']
    · exact h.2.1 u (by simp [hu, hp'])
  · have hval := congrArg ZMod.val (h.2.2.2.2.trans hfp)
    rwa [ZMod.val_natCast_of_lt h.2.2.2.1] at hval

theorem goodSqcStrkOpt_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodSqcStrkOpt g Yval v)).card ≤ 148 * 2 ^ (256 - g) := by
  unfold GoodSqcStrkOpt
  have h := runActionsOpt_bad_card g Yval hg hg27 secpSqcScheduleOpt (secpSqcScheduleOpt_valid g hg hg27)
  have hb := secpSqcScheduleOpt_b2Units
  have hpow : 256 * 2 ^ 221 ≤ 2 ^ (256 - g) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : listActionB2UnitsOpt secpSqcScheduleOpt * 2 ^ 221 ≤ 2 ^ (256 - g) :=
    (Nat.mul_le_mul_right _ hb).trans hpow
  rw [secpSqcScheduleOpt_badMult] at h
  omega

end
end ShorECDLP.Entrant.SQCSTRKOpt

