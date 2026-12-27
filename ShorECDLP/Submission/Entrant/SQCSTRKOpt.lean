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

private theorem run_append6 (p1 p2 p3 p4 p5 p6 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6) m s =
      run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, rfl⟩

private theorem run_append8 (p1 p2 p3 p4 p5 p6 p7 p8 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8) m s =
      run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, rfl⟩

private theorem run_append9 (p1 p2 p3 p4 p5 p6 p7 p8 p9 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9, run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9) m s =
      run p9 m9 (run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))))) := by
  simp only [run_append]; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩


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

/-- Unrolled zero-`cin` in-place ripple adder (`1 ≤ src.length < dst.length`, `car.length + 1 = dst.length`, `0` `cin` wire!). -/
def addInPlacePad0 : List Wire → List Wire → List Wire → Program
  | a :: as, b :: bs, c :: cs =>
      andFwd a b c ++ addInPlacePad as bs cs c ++ andRev a b c ++ [CX a b]
  | _, _, _ => []

def subInPlacePad0 (src dst car : List Wire) : Program :=
  notRegister dst ++ addInPlacePad0 src dst car ++ notRegister dst

theorem addInPlacePad0_counts (src dst car : List Wire)
    (hs1 : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (addInPlacePad0 src dst car) = dst.length - 1 ∧
    measurementCount (addInPlacePad0 src dst car) = dst.length - 1 ∧
    gateSlots (addInPlacePad0 src dst car) ≤ 12 * dst.length := by
  cases src with
  | nil => simp at hs1
  | cons a as =>
    cases dst with
    | nil => simp at hsd
    | cons b bs =>
      cases car with
      | nil => simp only [List.length_nil, List.length_cons] at hc hsd; omega
      | cons c cs =>
        have h := addInPlacePad_counts as bs cs c (by simp at hsd; omega) (by simpa using hc)
        have h22 := h.2.2
        have hcx : toffoliCount [CX a b] = 0 ∧ measurementCount [CX a b] = 0 ∧ gateSlots [CX a b] = 1 := ⟨rfl, rfl, rfl⟩
        simp only [addInPlacePad0, toffoliCount_append, measurementCount_append, gateSlots_append,
          (andFwd_counts a b c).1, (andFwd_counts a b c).2.1, (andFwd_counts a b c).2.2,
          (andRev_counts a b c).1, (andRev_counts a b c).2.1, (andRev_counts a b c).2.2,
          hcx.1, hcx.2.1, hcx.2.2, h.1, h.2.1, List.length_cons]
        exact ⟨by simp at hsd; omega, by simp at hsd; omega, by omega⟩

theorem addInPlacePad0_props (src dst car : List Wire)
    (hs1 : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (src ++ dst ++ car).Nodup) :
    ECDSAAdd.wires (addInPlacePad0 src dst car) ⊆ (src ++ dst ++ car).toFinset ∧
    GatePhysical (addInPlacePad0 src dst car) := by
  cases src with
  | nil => simp at hs1
  | cons a as =>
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
        have h := addInPlacePad_props as bs cs c (by simp at hsd; omega) (by simpa using hc) hnd_sub
        have hac : a ≠ c := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hbc : b ≠ c := by intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
        refine ⟨fun w hw => ?_, ?_⟩
        · simp only [addInPlacePad0, wires_append, Finset.mem_union] at hw
          rcases hw with ((hw | hw) | hw) | hw
          · rw [andFwd_wires] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
          · have hm := List.mem_toFinset.mp (h.1 hw)
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
          · rw [andRev_wires] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
          · simp [ECDSAAdd.wires, Instr.wires] at hw
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
        · simp only [addInPlacePad0, gatePhysical_append]
          refine ⟨⟨⟨andFwd_physical a b c hac hbc, h.2⟩, andRev_physical a b c⟩, fun i hi => ?_⟩
          simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, hab]

theorem addInPlacePad0_run_eq (src dst car : List Wire) (cin : Wire)
    (hs1 : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (src ++ dst ++ car)).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) (hcin0 : s.basis cin = false) :
    run (addInPlacePad0 src dst car) m s = run (addInPlacePad src dst car cin) m s := by
  cases src with
  | nil => simp at hs1
  | cons a as =>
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
        dsimp only [addInPlacePad0, addInPlacePad]
        simp only [run_append, measurementCount_append,
          (andFwd_counts a b c).2.1, (andRev_counts a b c).2.1,
          (show measurementCount (majority a b cin c) = 0 from rfl),
          (show measurementCount (eraseCarry a b cin c) = 1 from rfl),
          (show measurementCount [CX a b] = 0 from rfl),
          (show measurementCount [CX a b, CX cin b] = 0 from rfl)]
        have hs1_eq : ∀ m1a m1b, run (andFwd a b c) m1a s = run (majority a b cin c) m1b s := by
          intro m1a m1b
          rw [andFwd_correct, majority_correct a b cin c hmaj_nd, hcar0 c List.mem_cons_self, hcin0]
          congr 2
          cases s.basis a <;> cases s.basis b <;> rfl
        rw [hs1_eq]
        set mMid := (m.take (0 + measurementCount (addInPlacePad as bs cs c))).drop 0
        set s1 := run (majority a b cin c) ((m.take (0 + measurementCount (addInPlacePad as bs cs c) + 1)).take (0 + measurementCount (addInPlacePad as bs cs c)) |>.take 0) s
        have hs1_def : s1 = ⟨s.phase, writeBit s.basis c (carryBit (s.basis a) (s.basis b) false)⟩ := by
          dsimp only [s1]; rw [majority_correct a b cin c hmaj_nd, hcar0 c List.mem_cons_self, hcin0, Bool.false_xor]
        have hcs0 : ∀ u ∈ cs, s1.basis u = false := fun u hu => by
          rw [hs1_def]
          have huc : u ≠ c := fun e => by
            have := hcnt c; have p := List.count_pos_iff.mpr (e ▸ hu); simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
          simp [writeBit, Function.update, huc, hcar0 u (List.mem_cons_of_mem _ hu)]
        have hrec := addInPlacePad_correct as bs cs c (by simp at hsd; omega) (by simpa using hc) hnd_sub s1
          (((m.take (0 + measurementCount (addInPlacePad as bs cs c) + 1)).take (0 + measurementCount (addInPlacePad as bs cs c))).drop 0) hcs0
        set s2 := run (addInPlacePad as bs cs c) (((m.take (0 + measurementCount (addInPlacePad as bs cs c) + 1)).take (0 + measurementCount (addInPlacePad as bs cs c))).drop 0) s1
        have hs2_a : s2.basis a = s.basis a := by rw [hrec.2.1 a ha_n, hs1_def]; simp [writeBit, Function.update, hac]
        have hs2_b : s2.basis b = s.basis b := by rw [hrec.2.1 b hb_n, hs1_def]; simp [writeBit, Function.update, hbc]
        have hs2_cin : s2.basis cin = false := by rw [hrec.2.1 cin hcin_n, hs1_def]; simp [writeBit, Function.update, hcc, hcin0]
        have hs2_c_maj : s2.basis c = carryBit (s2.basis a) (s2.basis b) (s2.basis cin) := by
          rw [hrec.2.1 c hc_n, hs1_def, hs2_a, hs2_b, hs2_cin]; simp [writeBit]
        have hs2_c_and : s2.basis c = (s2.basis a && s2.basis b) := by
          rw [hs2_c_maj, hs2_cin]; cases s2.basis a <;> cases s2.basis b <;> rfl
        set m3 := ((m.take (0 + measurementCount (addInPlacePad as bs cs c) + 1)).drop (0 + measurementCount (addInPlacePad as bs cs c)))
        rw [andRev_correct a b c hac hbc s2 hs2_c_and m3, eraseCarry_correct a b cin c hac hbc hcc s2 hs2_c_maj m3]
        simp only [run, writeBit, Function.update_of_ne hcb]
        apply ECDSAAdd.State.extensionality; · rfl
        funext w
        by_cases hw : w = b
        · subst hw; simp [Function.update_self, Function.update_of_ne hcc, hs2_cin]
        · simp [Function.update_of_ne hw]

theorem subInPlacePad0_counts (src dst car : List Wire)
    (hs1 : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length) :
    toffoliCount (subInPlacePad0 src dst car) = dst.length - 1 ∧
    measurementCount (subInPlacePad0 src dst car) = dst.length - 1 ∧
    gateSlots (subInPlacePad0 src dst car) ≤ 14 * dst.length := by
  have ha := addInPlacePad0_counts src dst car hs1 hsd hc
  have hn := notRegister_counts dst
  have hns := notRegister_gateSlots dst
  have ha22 := ha.2.2
  simp only [subInPlacePad0, toffoliCount_append, measurementCount_append, gateSlots_append,
    ha.1, ha.2.1, hn.1, hn.2, hns]
  exact ⟨by omega, by omega, by omega⟩

theorem subInPlacePad0_props (src dst car : List Wire)
    (hs1 : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (src ++ dst ++ car).Nodup) :
    ECDSAAdd.wires (subInPlacePad0 src dst car) ⊆ (src ++ dst ++ car).toFinset ∧
    GatePhysical (subInPlacePad0 src dst car) := by
  have ha := addInPlacePad0_props src dst car hs1 hsd hc hnd
  have hnw : ECDSAAdd.wires (notRegister dst) ⊆ (src ++ dst ++ car).toFinset := fun w hw => by
    have hm : w ∈ dst := List.mem_toFinset.mp (notRegister_wires_sub dst hw)
    simp only [List.mem_toFinset, List.mem_append]; tauto
  have hnp : GatePhysical (notRegister dst) := notRegister_phys dst
  simp only [subInPlacePad0, wires_append, gatePhysical_append]
  exact ⟨Finset.union_subset (Finset.union_subset hnw ha.1) hnw, ⟨⟨hnp, ha.2⟩, hnp⟩⟩

theorem subInPlacePad0_run_eq (src dst car : List Wire) (cin : Wire)
    (hs1 : 1 ≤ src.length) (hsd : src.length < dst.length) (hc : car.length + 1 = dst.length)
    (hnd : (cin :: (src ++ dst ++ car)).Nodup) (s : State) (m : List Bool)
    (hcar0 : ∀ u ∈ car, s.basis u = false) (hcin0 : s.basis cin = false) :
    run (subInPlacePad0 src dst car) m s = run (subInPlacePad src dst car cin) m s := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_dst : dst.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this; omega
  have hmc : measurementCount (addInPlacePad0 src dst car) = measurementCount (addInPlacePad src dst car cin) := by
    rw [(addInPlacePad0_counts src dst car hs1 hsd hc).2.1, (addInPlacePad_counts src dst car cin hsd hc).2.1]
  simp only [subInPlacePad0, subInPlacePad, run_append, measurementCount_append, hmc]
  set m1a := ((m.take (measurementCount (notRegister dst) + measurementCount (addInPlacePad src dst car cin))).take (measurementCount (notRegister dst)))
  set m1b := ((m.take (measurementCount (notRegister dst) + measurementCount (addInPlacePad src dst car cin))).drop (measurementCount (notRegister dst)))
  set s1 := run (notRegister dst) m1a s
  have hnr := notRegister_val dst hnd_dst s m1a
  have hs1_out : ∀ w, w ∉ dst → s1.basis w = s.basis w := fun w hw => hnr.2.1 w hw
  have hs1_car : ∀ u ∈ car, s1.basis u = false := fun u hu => (hs1_out u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega)).trans (hcar0 u hu)
  have hs1_cin : s1.basis cin = false := (hs1_out cin (fun hm => by
    have := hcnt cin; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hcin0
  rw [addInPlacePad0_run_eq src dst car cin hs1 hsd hc hnd s1 m1b hs1_car hs1_cin]

attribute [local irreducible] incInPlace addInPlacePad subInPlacePad addInPlacePad0 subInPlacePad0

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

/-- Zero-`cin0` windowed fold (`w + g - 1` scratch wires in `car`, `0` `cin0` wire; requires `1 ≤ w`). -/
def foldWindowedPad0 (isAdd : Bool) (off w g : Nat) (src view car : List Wire) : Program :=
  if isAdd then addInPlacePad0 src ((view.drop off).take (w + g)) car
  else subInPlacePad0 src ((view.drop off).take (w + g)) car

theorem foldWindowedPad0_counts (isAdd : Bool) (off w g : Nat) (src view car : List Wire)
    (hs1 : 1 ≤ w) (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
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
    (hs1 : 1 ≤ w) (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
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

private def listBound : List Nat → Nat
  | [] => 0
  | x :: xs => x + listBound xs

private theorem list_bound_lt_succ (l : List Nat) : ∀ (u : Nat), u ∈ l → u < listBound l + 1 := by
  induction l with
  | nil => intro _ h; nomatch h
  | cons x xs ih =>
    intro u hu
    simp only [listBound]
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (ih _ hrest) (Nat.add_le_add_right (Nat.le_add_left _ _) 1)

theorem foldWindowedPad0_correct (isAdd : Bool) (off w g : Nat) (src view car : List Wire)
    (hs1 : 1 ≤ w) (hs : src.length = w) (hg : 1 ≤ g) (hv : view.length = 256) (hlim : off + w + g ≤ 256)
    (hc : car.length = w + g - 1) (hnd : (src ++ view ++ car).Nodup)
    (s : State) (m : List Bool)
    (hcar : ∀ u ∈ car, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold isAdd off w g (regValue src s.basis) (regValue view s.basis)) :
    let out := run (foldWindowedPad0 isAdd off w g src view car) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * ((regValue src s.basis : Nat) : ECDSAAdd.Fp) := by
  let allW := src ++ view ++ car
  let cin0 : Wire := listBound allW + 1
  have hcin_not : cin0 ∉ allW := fun hm => Nat.lt_irrefl _ (list_bound_lt_succ allW cin0 hm)
  have hnd_ext : (cin0 :: allW).Nodup := List.nodup_cons.mpr ⟨hcin_not, hnd⟩
  let s0 : State := ⟨s.phase, writeBit s.basis cin0 false⟩
  have hag_in : ∀ u ∈ allW.toFinset, s.basis u = s0.basis u := fun u hu => by
    have hne : u ≠ cin0 := fun e => hcin_not (e ▸ List.mem_toFinset.mp hu)
    dsimp only [s0]; simp [writeBit, Function.update, hne]
  have hp0 := foldWindowedPad0_props isAdd off w g src view car hs1 hs hg hv hlim hc hnd
  have hag_run := ECDSAAdd.Arithmetic.pool_run_agrees (foldWindowedPad0 isAdd off w g src view car)
    allW.toFinset hp0.1 m s s0 rfl hag_in
  have hdl : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (cin0 :: (src ++ (view.drop off).take (w + g) ++ car)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd_ext
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp1 := (List.take_append_drop off view).symm
    have hsp2 := (List.take_append_drop (w + g) (view.drop off)).symm
    have hle : ((view.drop off).take (w + g)).count u ≤ view.count u := by
      conv_rhs => rw [hsp1, List.count_append, hsp2, List.count_append]
      omega
    simp only [allW, List.count_cons, List.count_append] at hu ⊢; omega
  have hcar0 : ∀ u ∈ car, s0.basis u = false := fun u hu => by
    rw [← hag_in u (List.mem_toFinset.mpr (List.mem_append_right _ hu))]
    exact hcar u hu
  have hcin0 : s0.basis cin0 = false := by dsimp only [s0]; simp [writeBit]
  have hrun_eq : run (foldWindowedPad0 isAdd off w g src view car) m s0 =
      run (foldWindowedPad isAdd off w g src view car cin0) m s0 := by
    cases isAdd with
    | true =>
      exact addInPlacePad0_run_eq src ((view.drop off).take (w + g)) car cin0
        (by rw [hs]; exact hs1) (by rw [hs, hdl]; omega) (by rw [hc, hdl]; omega) hnd_sub s0 m hcar0 hcin0
    | false =>
      exact subInPlacePad0_run_eq src ((view.drop off).take (w + g)) car cin0
        (by rw [hs]; exact hs1) (by rw [hs, hdl]; omega) (by rw [hc, hdl]; omega) hnd_sub s0 m hcar0 hcin0
  have hsrc_eq : regValue src s0.basis = regValue src s.basis :=
    regValue_congr _ _ _ (fun u hu => (hag_in u (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ hu)))).symm)
  have hview_eq : regValue view s0.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu => (hag_in u (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ hu)))).symm)
  have hf := foldWindowedPad_correct isAdd off w g src view car cin0 hs hg hv hlim hc hnd_ext s0 m hcin0 hcar0
    (by rw [hview_eq]; exact hv_lt) (by rw [hsrc_eq, hview_eq]; exact hgood)
  dsimp only at hf ⊢
  have hout_v : regValue view (run (foldWindowedPad0 isAdd off w g src view car) m s).basis =
      regValue view (run (foldWindowedPad isAdd off w g src view car cin0) m s0).basis :=
    regValue_congr _ _ _ (fun u hu => by
      rw [hag_run.2 u (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ hu))), hrun_eq])
  refine ⟨hag_run.1.trans (by rw [hrun_eq]; exact hf.1), fun u hu => ?_, ?_, ?_⟩
  · by_cases hmem : u ∈ allW.toFinset
    · rw [hag_run.2 u hmem, hrun_eq, hf.2.1 u hu, ← hag_in u hmem]
    · exact ECDSAAdd.run_preserves_outside _ m s u (fun hw => hmem (hp0.1 hw))
  · rw [hout_v]; exact hf.2.2.1
  · rw [hout_v, hf.2.2.2, hview_eq, hsrc_eq]

attribute [local irreducible] foldWindowedPad foldManyPad foldWindowedPad0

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


-- ============================================================================
-- SECTION 4: `leaf1ExtraWrapD`, `leaf1WrapDProg`, `leaf2DProg`, `leafSeq34TreeProg`
-- ============================================================================

/-- Extra wrap tail on 94-bit `D` (`D = lo31 + 2^31 * mid32 + 2^63 * hi31`):
    folds `(if wrapPos then 1 else -1) * B^6 * (2 * D)` into `view` mod `p`!
    Requires `139 + g ≤ scratch.length` (`165` at `g = 26`, fits inside `197` wires!).
    Costs `291 + 4 * g` Toffolis and `291 + 4 * g` measurements; `badMult = 4`. -/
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

theorem goodLeaf1ExtraD_bad_card (wrapPos : Bool) (g dVal : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (hd : dVal < 2 ^ 94) :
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

theorem leaf1ExtraWrapD_counts (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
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

theorem leaf1ExtraWrapD_props (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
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

theorem leaf1ExtraWrapD_correct (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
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

theorem leaf1WrapDProg_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (x view work : List Wire) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length) :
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
  have hex := leaf1ExtraWrapD_counts wrapPos g hg hg26 dReg view scratch hd hv (by omega)
  have hdef : leaf1WrapDProg g x view work wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++ dHiFwd prodAct dHi ++ notRegister lo32 ++
      foldManyPad 94 g dReg view (scratch.take (93 + g)) (scratch.getD (93 + g) 0) [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] ++
      leaf1ExtraWrapD wrapPos g dReg view scratch ++ notRegister lo32 ++ dHiRev prodAct dHi ++ ptriLeafRev z0 x prodAct leafHold := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append, hp1.1, hp1.2, hp2.1, hp2.2,
    hdh1.1, hdh1.2.1, hdh2.1, hdh2.2.1, hn.1, hn.2, hfm.1, hfm.2.1, hex.1, hex.2, hx, List.length_cons, List.length_nil]
  exact ⟨by omega, by omega⟩

theorem leaf1WrapDProg_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (x view work : List Wire) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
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
  have hex := leaf1ExtraWrapD_props wrapPos g hg hg26 dReg view scratch hd hv (by omega) hnd_ex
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

theorem leaf1WrapDProg_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (x view work : List Wire) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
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
  have h5 := leaf1ExtraWrapD_correct wrapPos g hg hg26 dReg view scratch hd hv (by omega) hnd_ex s4 m5 hs4_sc h4.2.2.1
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

theorem leaf2DProg_counts (g : Nat) (hg : 1 ≤ g) (hg26 : g ≤ 26)
    (ya yb view work : List Wire) (folds : List (Nat × Bool))
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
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

theorem leaf2DProg_props (g : Nat) (hg : 1 ≤ g) (hg26 : g ≤ 26)
    (ya yb view work : List Wire) (folds : List (Nat × Bool))
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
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

theorem leaf2DProg_correct (g : Nat) (hg : 1 ≤ g) (hg26 : g ≤ 26)
    (ya yb view work : List Wire) (folds : List (Nat × Bool))
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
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

theorem leafSeq34TreeProg_counts (g : Nat) (hg : 1 ≤ g) (hg26 : g ≤ 26)
    (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool))
    (h0 : y0.length = 32) (h1 : y1.length = 32) (h2 : y2.length = 32) (h3 : y3.length = 32)
    (hv : view.length = 256) (hw : 786 ≤ work.length)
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

theorem leafSeq34TreeProg_props (g : Nat) (hg : 1 ≤ g) (hg26 : g ≤ 26)
    (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool))
    (h0 : y0.length = 32) (h1 : y1.length = 32) (h2 : y2.length = 32) (h3 : y3.length = 32)
    (hv : view.length = 256) (hw : 786 ≤ work.length)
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
  have hsc : 92 ≤ scratch.length := by simp [scratch]; omega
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

theorem leafSeq34TreeProg_correct (g : Nat) (hg : 1 ≤ g) (hg26 : g ≤ 26)
    (y0 y1 y2 y3 view work : List Wire) (folds : List (Nat × Bool))
    (h0 : y0.length = 32) (h1 : y1.length = 32) (h2 : y2.length = 32) (h3 : y3.length = 32)
    (hv : view.length = 256) (hw : 786 ≤ work.length)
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
  have hsc : 92 ≤ scratch.length := by simp [scratch]; omega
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
-- SECTION 4b: 16-bit & 32-bit mul977 variants
-- ============================================================================


-- ============================================================================
-- SECTION 4b-16: `mul977Oop16Fwd` / `mul977Oop16Rev`
-- ============================================================================

/-- Out-of-place `977 * x` for 16-bit `x` using `work53` (`53` clean wires = `a_hi (17) ++ b_hi (16) ++ c_hi (20)`).
    Output wire list is `mul977Out16 x work53 := x.take 4 ++ work53.take 2 ++ work53.drop 33` (length `26`).
    Costs `50` Toffolis forward, `0` reverse (`50` measurements). -/
def mul977Out16 (x work53 : List Wire) : List Wire :=
  x.take 4 ++ work53.take 2 ++ work53.drop 33

def mul977Oop16Fwd (x work53 : List Wire) : Program :=
  let a_hi := work53.take 17
  let b_hi := (work53.drop 17).take 16
  let c_hi := work53.drop 33
  let ab := (a_hi.drop 2).take 4 ++ b_hi
  addOopPad true (x.drop 4) x a_hi ++
  addOopPad false (a_hi.drop 6) x b_hi ++
  notRegister ab ++
  addOopPad false x ab c_hi ++
  notRegister ab ++
  notRegister c_hi

def mul977Oop16Rev (x work53 : List Wire) : Program :=
  let a_hi := work53.take 17
  let b_hi := (work53.drop 17).take 16
  let c_hi := work53.drop 33
  let ab := (a_hi.drop 2).take 4 ++ b_hi
  notRegister c_hi ++
  notRegister ab ++
  eraseOopPad false x ab c_hi ++
  notRegister ab ++
  eraseOopPad false (a_hi.drop 6) x b_hi ++
  eraseOopPad true (x.drop 4) x a_hi

theorem mul977Out16_len (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53) :
    (mul977Out16 x work53).length = 26 := by
  simp [mul977Out16, hx, hw]

theorem mul977Oop16Fwd_counts (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53) :
    toffoliCount (mul977Oop16Fwd x work53) = 50 ∧ measurementCount (mul977Oop16Fwd x work53) = 0 ∧
    gateSlots (mul977Oop16Fwd x work53) ≤ 1000 := by
  have h1 := addOopPad_counts true (x.drop 4) x (work53.take 17) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl)
  have h2 := addOopPad_counts false ((work53.take 17).drop 6) x ((work53.drop 17).take 16) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx]))
  have h3 := addOopPad_counts false x (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16) (work53.drop 33)
    (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw]))
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  simp only [List.length_append, List.length_take, List.length_drop, hx, hw, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s
  have hna := notRegister_counts (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16)
  have hnc := notRegister_counts (work53.drop 33)
  unfold mul977Oop16Fwd; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, hna.1, hna.2, hnc.1, hnc.2, notRegister_gateSlots,
    List.length_append, List.length_take, List.length_drop, hx, hw]
  exact ⟨by omega, trivial, by omega⟩

theorem mul977Oop16Rev_counts (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53) :
    toffoliCount (mul977Oop16Rev x work53) = 0 ∧ measurementCount (mul977Oop16Rev x work53) = 50 ∧
    gateSlots (mul977Oop16Rev x work53) ≤ 900 := by
  have h1 := eraseOopPad_counts true (x.drop 4) x (work53.take 17) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl)
  have h2 := eraseOopPad_counts false ((work53.take 17).drop 6) x ((work53.drop 17).take 16) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx]))
  have h3 := eraseOopPad_counts false x (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16) (work53.drop 33)
    (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw]))
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  simp only [List.length_append, List.length_take, List.length_drop, hx, hw, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s
  have hna := notRegister_counts (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16)
  have hnc := notRegister_counts (work53.drop 33)
  unfold mul977Oop16Rev; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, hna.1, hna.2, hnc.1, hnc.2, notRegister_gateSlots,
    List.length_append, List.length_take, List.length_drop, hx, hw]
  exact ⟨trivial, by omega, by omega⟩

private theorem mul977_16_conds (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53)
    (hnd : (x ++ work53).Nodup) :
    let a_hi := work53.take 17
    let b_hi := (work53.drop 17).take 16
    let c_hi := work53.drop 33
    let ab := (a_hi.drop 2).take 4 ++ b_hi
    ((∀ u ∈ x.drop 4, u ∉ a_hi) ∧ (∀ u ∈ x, u ∉ a_hi) ∧ a_hi.Nodup ∧
      ∀ i (hi : i < (x.drop 4).length), (x.drop 4)[i] ≠ x[i]'(by simp [hx] at hi ⊢; omega)) ∧
    ((a_hi.drop 6 ++ x ++ b_hi).Nodup) ∧
    ((x ++ ab ++ c_hi).Nodup) ∧
    ab.Nodup ∧ c_hi.Nodup ∧ (mul977Out16 x work53).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hw_sp : work53 = work53.take 17 ++ (work53.drop 17).take 16 ++ work53.drop 33 := by
    have h1 := (List.take_append_drop 17 work53).symm
    have h2 : work53.drop 17 = (work53.drop 17).take 16 ++ work53.drop 33 := by
      simpa [List.drop_drop] using (List.take_append_drop 16 (work53.drop 17)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hx_nd : x.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have ha_sp : work53.take 17 = (work53.take 17).take 2 ++ ((work53.take 17).drop 2).take 4 ++ (work53.take 17).drop 6 := by
    have h1 := (List.take_append_drop 2 (work53.take 17)).symm
    have h2 : (work53.take 17).drop 2 = ((work53.take 17).drop 2).take 4 ++ (work53.take 17).drop 6 := by
      simpa [List.drop_drop] using (List.take_append_drop 4 ((work53.take 17).drop 2)).symm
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
    have ht2 : work53.take 2 = (work53.take 17).take 2 := by simp [List.take_take]
    simp only [mul977Out16, ht2, List.count_append] at this ⊢; omega

theorem mul977Oop16Fwd_props (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53)
    (hnd : (x ++ work53).Nodup) :
    ECDSAAdd.wires (mul977Oop16Fwd x work53) ⊆ (x ++ work53).toFinset ∧ GatePhysical (mul977Oop16Fwd x work53) := by
  have hm := mul977_16_conds x work53 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  have hp1 := addOopPad_props true (x.drop 4) x (work53.take 17) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2
  have hp2 := addOopPad_props false ((work53.take 17).drop 6) x ((work53.drop 17).take 16) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hp3 := addOopPad_props false x (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16) (work53.drop 33) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hnw_ab : ECDSAAdd.wires (notRegister (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16)) ⊆ (x ++ work53).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hnw_c : ECDSAAdd.wires (notRegister (work53.drop 33)) ⊆ (x ++ work53).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    exact Or.inr (List.mem_of_mem_drop hu)
  unfold mul977Oop16Fwd; dsimp only; simp only [wires_append, gatePhysical_append]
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

theorem mul977Oop16Rev_props (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53)
    (hnd : (x ++ work53).Nodup) :
    ECDSAAdd.wires (mul977Oop16Rev x work53) ⊆ (x ++ work53).toFinset ∧ GatePhysical (mul977Oop16Rev x work53) := by
  have hm := mul977_16_conds x work53 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  have hp1 := eraseOopPad_props true (x.drop 4) x (work53.take 17) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2
  have hp2 := eraseOopPad_props false ((work53.take 17).drop 6) x ((work53.drop 17).take 16) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hp3 := eraseOopPad_props false x (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16) (work53.drop 33) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hnw_ab : ECDSAAdd.wires (notRegister (((work53.take 17).drop 2).take 4 ++ (work53.drop 17).take 16)) ⊆ (x ++ work53).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hnw_c : ECDSAAdd.wires (notRegister (work53.drop 33)) ⊆ (x ++ work53).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    exact Or.inr (List.mem_of_mem_drop hu)
  unfold mul977Oop16Rev; dsimp only; simp only [wires_append, gatePhysical_append]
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

theorem mul977Oop16Fwd_correct (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53)
    (hnd : (x ++ work53).Nodup) (s : State) (m : List Bool) (hw0 : ∀ u ∈ work53, s.basis u = false) :
    let t := run (mul977Oop16Fwd x work53) m s
    t.phase = s.phase ∧
    (∀ u, u ∉ work53 → t.basis u = s.basis u) ∧
    regValue (mul977Out16 x work53) t.basis = 977 * regValue x s.basis := by
  have hm := mul977_16_conds x work53 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  set a_hi := work53.take 17
  set b_hi := (work53.drop 17).take 16
  set c_hi := work53.drop 33
  set ab := (a_hi.drop 2).take 4 ++ b_hi
  have hw_sp : work53 = a_hi ++ b_hi ++ c_hi := by
    have h1 := (List.take_append_drop 17 work53).symm
    have h2 : work53.drop 17 = b_hi ++ c_hi := by simpa [b_hi, c_hi, List.drop_drop] using (List.take_append_drop 16 (work53.drop 17)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have ha_sp : a_hi = a_hi.take 2 ++ (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by
    have h1 := (List.take_append_drop 2 a_hi).symm
    have h2 : a_hi.drop 2 = (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by simpa [List.drop_drop] using (List.take_append_drop 4 (a_hi.drop 2)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_a := List.nodup_iff_count.mp (ha_sp ▸ hw_sp ▸ hnd)
  have hdisj_x_w : ∀ u ∈ x, u ∉ work53 := fun u hu hmw => by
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
  unfold mul977Oop16Fwd; dsimp only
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
      have hlen : a_hi.length = 17 := by simp [a_hi, hw]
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
      have hlen : b_hi.length = 16 := by simp [b_hi, hw]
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
      have hlen : c_hi.length = 20 := by simp [c_hi, hw]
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
    have hX_lt : regValue x s.basis < 2 ^ 16 := by have := regValue_lt x s.basis; rwa [hx] at this
    set X := regValue x s.basis
    have hA_val : regValue a_hi s1.basis = X / 2 ^ 4 + X := by
      have hr := h1.2.2
      rw [regValue_drop_eq x 4 (by omega), ha_hd0, Bool.toNat_false, Nat.add_zero, show a_hi.length = 17 by simp [a_hi, hw]] at hr
      rwa [Nat.mod_eq_of_lt (by omega)] at hr
    have hB_val : regValue b_hi s2.basis = (regValue a_hi s1.basis / 2 ^ 6 + X) % 2 ^ 16 := by
      have hr := h2.2.2
      rw [regValue_drop_eq a_hi 6 (by simp [a_hi, hw]), hs1_x, hb_hd0, Bool.toNat_false, Nat.add_zero, show b_hi.length = 16 by simp [b_hi, hw]] at hr
      exact hr
    have hAB_val : regValue ab s2.basis = (regValue a_hi s1.basis / 2 ^ 2) % 2 ^ 4 + 2 ^ 4 * regValue b_hi s2.basis := by
      simp only [ab, regValue_append, show ((a_hi.drop 2).take 4).length = 4 by simp [a_hi, hw]]
      have hsame : regValue ((a_hi.drop 2).take 4) s2.basis = regValue ((a_hi.drop 2).take 4) s1.basis :=
        regValue_congr _ _ _ (fun u hu => hs2_a u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [hsame, regValue_slice_eq a_hi 2 4 (by simp [a_hi, hw])]
    have hC_val : regValue c_hi s6.basis = (regValue ab s2.basis + 2 ^ 20 - X) % 2 ^ 20 := by
      have hc5 : regValue c_hi s5.basis = regValue c_hi s4.basis :=
        regValue_congr _ _ _ (fun u hu => h5.2.1 u (hdisj_c_ab u hu))
      rw [h6.2.2, hc5, h4.2.2, hs3_x, h3.2.2, hc_hd0, Bool.toNat_false, Nat.add_zero,
          show c_hi.length = 20 by simp [c_hi, hw], show ab.length = 20 by simp [ab, a_hi, b_hi, hw]]
      have hab_lt : regValue ab s2.basis < 2 ^ 20 := by have := regValue_lt ab s2.basis; rwa [show ab.length = 20 by simp [ab, a_hi, b_hi, hw]] at this
      by_cases hle : X ≤ regValue ab s2.basis
      · have hlt' : X + (2 ^ 20 - 1 - regValue ab s2.basis) < 2 ^ 20 := by omega
        rw [Nat.mod_eq_of_lt hlt']
        have h1' : regValue ab s2.basis + 2 ^ 20 - X = (regValue ab s2.basis - X) + 2 ^ 20 := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have h1' : X + (2 ^ 20 - 1 - regValue ab s2.basis) = (X - 1 - regValue ab s2.basis) + 2 ^ 20 := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- Now combine: `mul977Out16 x work53 = x.take 4 ++ a_hi.take 2 ++ c_hi`
    have hout_eq : regValue (mul977Out16 x work53) s6.basis =
        X % 2 ^ 4 + 2 ^ 4 * (regValue a_hi s1.basis % 2 ^ 2) + 2 ^ 6 * regValue c_hi s6.basis := by
      simp only [mul977Out16, regValue_append, List.length_append, show (x.take 4).length = 4 by simp [hx],
        show (work53.take 2).length = 2 by simp [hw]]
      have ha2_alias : work53.take 2 = a_hi.take 2 := by simp [a_hi, List.take_take]
      rw [hx4_eq, ha2_alias, ha2_eq]
    rw [hout_eq, hC_val, hAB_val, hB_val, hA_val]
    -- Pure Nat arithmetic: `X < 2^16`, `977 * X = X % 16 + 16 * ((X/16 + X) % 4) + 64 * (((X/16 + X)/4 % 16 + 16 * (((X/16 + X)/64 + X) % 2^16) + 2^20 - X) % 2^20)`!
    have h17 : X % 16 + 16 * (X / 16 + X) = 17 * X := by omega
    have hA_split : (X / 16 + X) = (X / 16 + X) % 4 + 4 * (((X / 16 + X) / 4) % 16 + 16 * ((X / 16 + X) / 64)) := by omega
    have hmod_mul : (16 * (((X / 16 + X) / 64 + X) % 2 ^ 16)) % 2 ^ 20 = (16 * ((X / 16 + X) / 64 + X)) % 2 ^ 20 := by
      have hdiv := Nat.div_add_mod ((X / 16 + X) / 64 + X) (2 ^ 16)
      have hmul : 16 * ((X / 16 + X) / 64 + X) = 16 * (((X / 16 + X) / 64 + X) % 2 ^ 16) + 2 ^ 20 * (((X / 16 + X) / 64 + X) / 2 ^ 16) := by
        have : 16 * 2 ^ 16 = 2 ^ 20 := by decide
        omega
      rw [hmul, Nat.add_mul_mod_self_left]
    have htop_val : ((X / 16 + X) / 4 % 16 + 16 * (((X / 16 + X) / 64 + X) % 2 ^ 16) + 2 ^ 20 - X) % 2 ^ 20 =
        ((X / 16 + X) / 4 + 15 * X) := by
      have htarget_lt : (X / 16 + X) / 4 + 15 * X < 2 ^ 20 := by omega
      have hsum_eq : (X / 16 + X) / 4 % 16 + 16 * ((X / 16 + X) / 64 + X) = (X / 16 + X) / 4 + 16 * X := by omega
      have hq : ((X / 16 + X) / 64 + X) / 2 ^ 16 ≤ 1 := by omega
      have hdiv := Nat.div_add_mod ((X / 16 + X) / 64 + X) (2 ^ 16)
      have hmod_lt := Nat.mod_lt ((X / 16 + X) / 64 + X) (Nat.two_pow_pos 16)
      have hkey : ((X / 16 + X) / 4 % 16 + 16 * (((X / 16 + X) / 64 + X) % 2 ^ 16) + 2 ^ 20 - X) =
          ((X / 16 + X) / 4 + 15 * X) + (1 - ((X / 16 + X) / 64 + X) / 2 ^ 16) * 2 ^ 20 := by omega
      rw [hkey, Nat.mul_comm (1 - _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htarget_lt]
    simp only [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ 4 = 16 by decide, show (2 : Nat) ^ 6 = 64 by decide]
    rw [htop_val]; omega

theorem mul977Oop16Rev_roundtrip (x work53 : List Wire) (hx : x.length = 16) (hw : work53.length = 53)
    (hnd : (x ++ work53).Nodup) (s t : State) (m : List Bool) (hw0 : ∀ u ∈ work53, s.basis u = false)
    (hagree : ∀ u ∈ x ++ work53, t.basis u = (run (mul977Oop16Fwd x work53) [] s).basis u) :
    let u := run (mul977Oop16Rev x work53) m t
    u.phase = t.phase ∧
    (∀ q ∈ work53, u.basis q = false) ∧
    (∀ q, q ∉ work53 → u.basis q = t.basis q) := by
  have hm := mul977_16_conds x work53 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  set a_hi := work53.take 17
  set b_hi := (work53.drop 17).take 16
  set c_hi := work53.drop 33
  set ab := (a_hi.drop 2).take 4 ++ b_hi
  have hw_sp : work53 = a_hi ++ b_hi ++ c_hi := by
    have h1 := (List.take_append_drop 17 work53).symm
    have h2 : work53.drop 17 = b_hi ++ c_hi := by simpa [b_hi, c_hi, List.drop_drop] using (List.take_append_drop 16 (work53.drop 17)).symm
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
  have hdisj_x_w : ∀ u ∈ x, u ∉ work53 := fun u hu hmw => by have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw; simp only [List.count_append] at this; omega
  have hdisj_ab_x : ∀ u ∈ x, u ∉ ab := fun u hu hma => hdisj_x_w u hu (by simp only [ab, List.mem_append] at hma; rcases hma with h | h; exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)); exact List.mem_of_mem_drop (List.mem_of_mem_take h))
  -- Step states of mul977Oop16Fwd on s:
  set s1 := run (addOopPad true (x.drop 4) x a_hi) [] s
  set s2 := run (addOopPad false (a_hi.drop 6) x b_hi) [] s1
  set s3 := run (notRegister ab) [] s2
  set s4 := run (addOopPad false x ab c_hi) [] s3
  set s5 := run (notRegister ab) [] s4
  set s6 := run (notRegister c_hi) [] s5
  have hs6_eq : s6 = run (mul977Oop16Fwd x work53) [] s := by
    dsimp only [s6, s5, s4, s3, s2, s1, mul977Oop16Fwd, a_hi, b_hi, c_hi, ab]; simp only [run_append, List.take_nil, List.drop_nil]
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
  -- Step states of mul977Oop16Rev on t:
  unfold mul977Oop16Rev; dsimp only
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
  have ht2_ag : ∀ u ∈ x ++ work53, t2.basis u = s4.basis u := fun u hu => by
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
  have ht4_ag : ∀ u ∈ x ++ work53, t4.basis u = s2.basis u := fun u hu => by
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
  have ht5_ag : ∀ u ∈ x ++ work53, t5.basis u = s1.basis u := fun u hu => by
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

attribute [local irreducible] mul977Oop16Fwd mul977Oop16Rev



-- ============================================================================
-- SECTION 4b-32: `mul977Oop32Fwd` / `mul977Oop32Rev`
-- ============================================================================

/-- Out-of-place `977 * x` for 33-bit `x` using `work101` (`101` clean wires = `a_hi (33) ++ b_hi (32) ++ c_hi (36)`).
    Output wire list is `mul977Out32 x work101 := x.take 4 ++ work101.take 2 ++ work101.drop 65` (length `42`).
    Costs `98` Toffolis forward, `0` reverse (`98` measurements). -/
def mul977Out32 (x work101 : List Wire) : List Wire :=
  x.take 4 ++ work101.take 2 ++ work101.drop 65

def mul977Oop32Fwd (x work101 : List Wire) : Program :=
  let a_hi := work101.take 33
  let b_hi := (work101.drop 33).take 32
  let c_hi := work101.drop 65
  let ab := (a_hi.drop 2).take 4 ++ b_hi
  addOopPad true (x.drop 4) x a_hi ++
  addOopPad false (a_hi.drop 6) x b_hi ++
  notRegister ab ++
  addOopPad false x ab c_hi ++
  notRegister ab ++
  notRegister c_hi

def mul977Oop32Rev (x work101 : List Wire) : Program :=
  let a_hi := work101.take 33
  let b_hi := (work101.drop 33).take 32
  let c_hi := work101.drop 65
  let ab := (a_hi.drop 2).take 4 ++ b_hi
  notRegister c_hi ++
  notRegister ab ++
  eraseOopPad false x ab c_hi ++
  notRegister ab ++
  eraseOopPad false (a_hi.drop 6) x b_hi ++
  eraseOopPad true (x.drop 4) x a_hi

theorem mul977Out32_len (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101) :
    (mul977Out32 x work101).length = 42 := by
  simp [mul977Out32, hx, hw]

theorem mul977Oop32Fwd_counts (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101) :
    toffoliCount (mul977Oop32Fwd x work101) = 98 ∧ measurementCount (mul977Oop32Fwd x work101) = 0 ∧
    gateSlots (mul977Oop32Fwd x work101) ≤ 1000 := by
  have h1 := addOopPad_counts true (x.drop 4) x (work101.take 33) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl)
  have h2 := addOopPad_counts false ((work101.take 33).drop 6) x ((work101.drop 33).take 32) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx]))
  have h3 := addOopPad_counts false x (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32) (work101.drop 65)
    (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw]))
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  simp only [List.length_append, List.length_take, List.length_drop, hx, hw, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s
  have hna := notRegister_counts (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32)
  have hnc := notRegister_counts (work101.drop 65)
  unfold mul977Oop32Fwd; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, hna.1, hna.2, hnc.1, hnc.2, notRegister_gateSlots,
    List.length_append, List.length_take, List.length_drop, hx, hw]
  exact ⟨by omega, trivial, by omega⟩

theorem mul977Oop32Rev_counts (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101) :
    toffoliCount (mul977Oop32Rev x work101) = 0 ∧ measurementCount (mul977Oop32Rev x work101) = 98 ∧
    gateSlots (mul977Oop32Rev x work101) ≤ 900 := by
  have h1 := eraseOopPad_counts true (x.drop 4) x (work101.take 33) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl)
  have h2 := eraseOopPad_counts false ((work101.take 33).drop 6) x ((work101.drop 33).take 32) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx]))
  have h3 := eraseOopPad_counts false x (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32) (work101.drop 65)
    (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw]))
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  simp only [List.length_append, List.length_take, List.length_drop, hx, hw, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s
  have hna := notRegister_counts (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32)
  have hnc := notRegister_counts (work101.drop 65)
  unfold mul977Oop32Rev; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, hna.1, hna.2, hnc.1, hnc.2, notRegister_gateSlots,
    List.length_append, List.length_take, List.length_drop, hx, hw]
  exact ⟨trivial, by omega, by omega⟩

private theorem mul977_32_conds (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101)
    (hnd : (x ++ work101).Nodup) :
    let a_hi := work101.take 33
    let b_hi := (work101.drop 33).take 32
    let c_hi := work101.drop 65
    let ab := (a_hi.drop 2).take 4 ++ b_hi
    ((∀ u ∈ x.drop 4, u ∉ a_hi) ∧ (∀ u ∈ x, u ∉ a_hi) ∧ a_hi.Nodup ∧
      ∀ i (hi : i < (x.drop 4).length), (x.drop 4)[i] ≠ x[i]'(by simp [hx] at hi ⊢; omega)) ∧
    ((a_hi.drop 6 ++ x ++ b_hi).Nodup) ∧
    ((x ++ ab ++ c_hi).Nodup) ∧
    ab.Nodup ∧ c_hi.Nodup ∧ (mul977Out32 x work101).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hw_sp : work101 = work101.take 33 ++ (work101.drop 33).take 32 ++ work101.drop 65 := by
    have h1 := (List.take_append_drop 33 work101).symm
    have h2 : work101.drop 33 = (work101.drop 33).take 32 ++ work101.drop 65 := by
      simpa [List.drop_drop] using (List.take_append_drop 32 (work101.drop 33)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hx_nd : x.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have ha_sp : work101.take 33 = (work101.take 33).take 2 ++ ((work101.take 33).drop 2).take 4 ++ (work101.take 33).drop 6 := by
    have h1 := (List.take_append_drop 2 (work101.take 33)).symm
    have h2 : (work101.take 33).drop 2 = ((work101.take 33).drop 2).take 4 ++ (work101.take 33).drop 6 := by
      simpa [List.drop_drop] using (List.take_append_drop 4 ((work101.take 33).drop 2)).symm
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
    have ht2 : work101.take 2 = (work101.take 33).take 2 := by simp [List.take_take]
    simp only [mul977Out32, ht2, List.count_append] at this ⊢; omega

theorem mul977Oop32Fwd_props (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101)
    (hnd : (x ++ work101).Nodup) :
    ECDSAAdd.wires (mul977Oop32Fwd x work101) ⊆ (x ++ work101).toFinset ∧ GatePhysical (mul977Oop32Fwd x work101) := by
  have hm := mul977_32_conds x work101 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  have hp1 := addOopPad_props true (x.drop 4) x (work101.take 33) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2
  have hp2 := addOopPad_props false ((work101.take 33).drop 6) x ((work101.drop 33).take 32) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hp3 := addOopPad_props false x (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32) (work101.drop 65) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hnw_ab : ECDSAAdd.wires (notRegister (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32)) ⊆ (x ++ work101).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hnw_c : ECDSAAdd.wires (notRegister (work101.drop 65)) ⊆ (x ++ work101).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    exact Or.inr (List.mem_of_mem_drop hu)
  unfold mul977Oop32Fwd; dsimp only; simp only [wires_append, gatePhysical_append]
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

theorem mul977Oop32Rev_props (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101)
    (hnd : (x ++ work101).Nodup) :
    ECDSAAdd.wires (mul977Oop32Rev x work101) ⊆ (x ++ work101).toFinset ∧ GatePhysical (mul977Oop32Rev x work101) := by
  have hm := mul977_32_conds x work101 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  have hp1 := eraseOopPad_props true (x.drop 4) x (work101.take 33) (by simp [hx]) (by simp [hx, hw]) (Or.inr rfl) hm.1.1 hm.1.2.1 hm.1.2.2.1 hm.1.2.2.2
  have hp2 := eraseOopPad_props false ((work101.take 33).drop 6) x ((work101.drop 33).take 32) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hx])) hc2.1 hc2.2.1 hc2.2.2.1 hc2.2.2.2
  have hp3 := eraseOopPad_props false x (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32) (work101.drop 65) (by simp [hx, hw]) (by simp [hx, hw]) (Or.inl (by simp [hw])) hc3.1 hc3.2.1 hc3.2.2.1 hc3.2.2.2
  have hnw_ab : ECDSAAdd.wires (notRegister (((work101.take 33).drop 2).take 4 ++ (work101.drop 33).take 32)) ⊆ (x ++ work101).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hnw_c : ECDSAAdd.wires (notRegister (work101.drop 65)) ⊆ (x ++ work101).toFinset := by
    intro u hu; have hu := notRegister_wires_sub _ hu; simp only [List.mem_toFinset, List.mem_append] at hu ⊢
    exact Or.inr (List.mem_of_mem_drop hu)
  unfold mul977Oop32Rev; dsimp only; simp only [wires_append, gatePhysical_append]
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

theorem mul977Oop32Fwd_correct (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101)
    (hnd : (x ++ work101).Nodup) (s : State) (m : List Bool) (hw0 : ∀ u ∈ work101, s.basis u = false) :
    let t := run (mul977Oop32Fwd x work101) m s
    t.phase = s.phase ∧
    (∀ u, u ∉ work101 → t.basis u = s.basis u) ∧
    regValue (mul977Out32 x work101) t.basis = 977 * regValue x s.basis := by
  have hm := mul977_32_conds x work101 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  set a_hi := work101.take 33
  set b_hi := (work101.drop 33).take 32
  set c_hi := work101.drop 65
  set ab := (a_hi.drop 2).take 4 ++ b_hi
  have hw_sp : work101 = a_hi ++ b_hi ++ c_hi := by
    have h1 := (List.take_append_drop 33 work101).symm
    have h2 : work101.drop 33 = b_hi ++ c_hi := by simpa [b_hi, c_hi, List.drop_drop] using (List.take_append_drop 32 (work101.drop 33)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have ha_sp : a_hi = a_hi.take 2 ++ (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by
    have h1 := (List.take_append_drop 2 a_hi).symm
    have h2 : a_hi.drop 2 = (a_hi.drop 2).take 4 ++ a_hi.drop 6 := by simpa [List.drop_drop] using (List.take_append_drop 4 (a_hi.drop 2)).symm
    simp only [List.append_assoc]; rw [← h2, ← h1]
  have hcnt_a := List.nodup_iff_count.mp (ha_sp ▸ hw_sp ▸ hnd)
  have hdisj_x_w : ∀ u ∈ x, u ∉ work101 := fun u hu hmw => by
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
  unfold mul977Oop32Fwd; dsimp only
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
      have hlen : a_hi.length = 33 := by simp [a_hi, hw]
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
      have hlen : b_hi.length = 32 := by simp [b_hi, hw]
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
      have hlen : c_hi.length = 36 := by simp [c_hi, hw]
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
    have hX_lt : regValue x s.basis < 2 ^ 32 := by have := regValue_lt x s.basis; rwa [hx] at this
    set X := regValue x s.basis
    have hA_val : regValue a_hi s1.basis = X / 2 ^ 4 + X := by
      have hr := h1.2.2
      rw [regValue_drop_eq x 4 (by omega), ha_hd0, Bool.toNat_false, Nat.add_zero, show a_hi.length = 33 by simp [a_hi, hw]] at hr
      rwa [Nat.mod_eq_of_lt (by omega)] at hr
    have hB_val : regValue b_hi s2.basis = (regValue a_hi s1.basis / 2 ^ 6 + X) % 2 ^ 32 := by
      have hr := h2.2.2
      rw [regValue_drop_eq a_hi 6 (by simp [a_hi, hw]), hs1_x, hb_hd0, Bool.toNat_false, Nat.add_zero, show b_hi.length = 32 by simp [b_hi, hw]] at hr
      exact hr
    have hAB_val : regValue ab s2.basis = (regValue a_hi s1.basis / 2 ^ 2) % 2 ^ 4 + 2 ^ 4 * regValue b_hi s2.basis := by
      simp only [ab, regValue_append, show ((a_hi.drop 2).take 4).length = 4 by simp [a_hi, hw]]
      have hsame : regValue ((a_hi.drop 2).take 4) s2.basis = regValue ((a_hi.drop 2).take 4) s1.basis :=
        regValue_congr _ _ _ (fun u hu => hs2_a u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [hsame, regValue_slice_eq a_hi 2 4 (by simp [a_hi, hw])]
    have hC_val : regValue c_hi s6.basis = (regValue ab s2.basis + 2 ^ 36 - X) % 2 ^ 36 := by
      have hc5 : regValue c_hi s5.basis = regValue c_hi s4.basis :=
        regValue_congr _ _ _ (fun u hu => h5.2.1 u (hdisj_c_ab u hu))
      rw [h6.2.2, hc5, h4.2.2, hs3_x, h3.2.2, hc_hd0, Bool.toNat_false, Nat.add_zero,
          show c_hi.length = 36 by simp [c_hi, hw], show ab.length = 36 by simp [ab, a_hi, b_hi, hw]]
      have hab_lt : regValue ab s2.basis < 2 ^ 36 := by have := regValue_lt ab s2.basis; rwa [show ab.length = 36 by simp [ab, a_hi, b_hi, hw]] at this
      by_cases hle : X ≤ regValue ab s2.basis
      · have hlt' : X + (2 ^ 36 - 1 - regValue ab s2.basis) < 2 ^ 36 := by omega
        rw [Nat.mod_eq_of_lt hlt']
        have h1' : regValue ab s2.basis + 2 ^ 36 - X = (regValue ab s2.basis - X) + 2 ^ 36 := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · have h1' : X + (2 ^ 36 - 1 - regValue ab s2.basis) = (X - 1 - regValue ab s2.basis) + 2 ^ 36 := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- Now combine: `mul977Out32 x work101 = x.take 4 ++ a_hi.take 2 ++ c_hi`
    have hout_eq : regValue (mul977Out32 x work101) s6.basis =
        X % 2 ^ 4 + 2 ^ 4 * (regValue a_hi s1.basis % 2 ^ 2) + 2 ^ 6 * regValue c_hi s6.basis := by
      simp only [mul977Out32, regValue_append, List.length_append, show (x.take 4).length = 4 by simp [hx],
        show (work101.take 2).length = 2 by simp [hw]]
      have ha2_alias : work101.take 2 = a_hi.take 2 := by simp [a_hi, List.take_take]
      rw [hx4_eq, ha2_alias, ha2_eq]
    rw [hout_eq, hC_val, hAB_val, hB_val, hA_val]
    -- Pure Nat arithmetic: `X < 2^32`, `977 * X = X % 16 + 16 * ((X/16 + X) % 4) + 64 * (((X/16 + X)/4 % 16 + 16 * (((X/16 + X)/64 + X) % 2^32) + 2^36 - X) % 2^36)`!
    have h17 : X % 16 + 16 * (X / 16 + X) = 17 * X := by omega
    have hA_split : (X / 16 + X) = (X / 16 + X) % 4 + 4 * (((X / 16 + X) / 4) % 16 + 16 * ((X / 16 + X) / 64)) := by omega
    have hmod_mul : (16 * (((X / 16 + X) / 64 + X) % 2 ^ 32)) % 2 ^ 36 = (16 * ((X / 16 + X) / 64 + X)) % 2 ^ 36 := by
      have hdiv := Nat.div_add_mod ((X / 16 + X) / 64 + X) (2 ^ 32)
      have hmul : 16 * ((X / 16 + X) / 64 + X) = 16 * (((X / 16 + X) / 64 + X) % 2 ^ 32) + 2 ^ 36 * (((X / 16 + X) / 64 + X) / 2 ^ 32) := by
        have : 16 * 2 ^ 32 = 2 ^ 36 := by decide
        omega
      rw [hmul, Nat.add_mul_mod_self_left]
    have htop_val : ((X / 16 + X) / 4 % 16 + 16 * (((X / 16 + X) / 64 + X) % 2 ^ 32) + 2 ^ 36 - X) % 2 ^ 36 =
        ((X / 16 + X) / 4 + 15 * X) := by
      have htarget_lt : (X / 16 + X) / 4 + 15 * X < 2 ^ 36 := by omega
      have hsum_eq : (X / 16 + X) / 4 % 16 + 16 * ((X / 16 + X) / 64 + X) = (X / 16 + X) / 4 + 16 * X := by omega
      have hq : ((X / 16 + X) / 64 + X) / 2 ^ 32 ≤ 1 := by omega
      have hdiv := Nat.div_add_mod ((X / 16 + X) / 64 + X) (2 ^ 32)
      have hmod_lt := Nat.mod_lt ((X / 16 + X) / 64 + X) (Nat.two_pow_pos 32)
      have hkey : ((X / 16 + X) / 4 % 16 + 16 * (((X / 16 + X) / 64 + X) % 2 ^ 32) + 2 ^ 36 - X) =
          ((X / 16 + X) / 4 + 15 * X) + (1 - ((X / 16 + X) / 64 + X) / 2 ^ 32) * 2 ^ 36 := by omega
      rw [hkey, Nat.mul_comm (1 - _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htarget_lt]
    simp only [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ 4 = 16 by decide, show (2 : Nat) ^ 6 = 64 by decide]
    rw [htop_val]; omega

theorem mul977Oop32Rev_roundtrip (x work101 : List Wire) (hx : x.length = 32) (hw : work101.length = 101)
    (hnd : (x ++ work101).Nodup) (s t : State) (m : List Bool) (hw0 : ∀ u ∈ work101, s.basis u = false)
    (hagree : ∀ u ∈ x ++ work101, t.basis u = (run (mul977Oop32Fwd x work101) [] s).basis u) :
    let u := run (mul977Oop32Rev x work101) m t
    u.phase = t.phase ∧
    (∀ q ∈ work101, u.basis q = false) ∧
    (∀ q, q ∉ work101 → u.basis q = t.basis q) := by
  have hm := mul977_32_conds x work101 hx hw hnd
  have hc2 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.1
  have hc3 := oop_conds_of_nodup (by simp [hx, hw]) hm.2.2.1
  set a_hi := work101.take 33
  set b_hi := (work101.drop 33).take 32
  set c_hi := work101.drop 65
  set ab := (a_hi.drop 2).take 4 ++ b_hi
  have hw_sp : work101 = a_hi ++ b_hi ++ c_hi := by
    have h1 := (List.take_append_drop 33 work101).symm
    have h2 : work101.drop 33 = b_hi ++ c_hi := by simpa [b_hi, c_hi, List.drop_drop] using (List.take_append_drop 32 (work101.drop 33)).symm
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
  have hdisj_x_w : ∀ u ∈ x, u ∉ work101 := fun u hu hmw => by have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw; simp only [List.count_append] at this; omega
  have hdisj_ab_x : ∀ u ∈ x, u ∉ ab := fun u hu hma => hdisj_x_w u hu (by simp only [ab, List.mem_append] at hma; rcases hma with h | h; exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h)); exact List.mem_of_mem_drop (List.mem_of_mem_take h))
  -- Step states of mul977Oop32Fwd on s:
  set s1 := run (addOopPad true (x.drop 4) x a_hi) [] s
  set s2 := run (addOopPad false (a_hi.drop 6) x b_hi) [] s1
  set s3 := run (notRegister ab) [] s2
  set s4 := run (addOopPad false x ab c_hi) [] s3
  set s5 := run (notRegister ab) [] s4
  set s6 := run (notRegister c_hi) [] s5
  have hs6_eq : s6 = run (mul977Oop32Fwd x work101) [] s := by
    dsimp only [s6, s5, s4, s3, s2, s1, mul977Oop32Fwd, a_hi, b_hi, c_hi, ab]; simp only [run_append, List.take_nil, List.drop_nil]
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
  -- Step states of mul977Oop32Rev on t:
  unfold mul977Oop32Rev; dsimp only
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
  have ht2_ag : ∀ u ∈ x ++ work101, t2.basis u = s4.basis u := fun u hu => by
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
  have ht4_ag : ∀ u ∈ x ++ work101, t4.basis u = s2.basis u := fun u hu => by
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
  have ht5_ag : ∀ u ∈ x ++ work101, t5.basis u = s1.basis u := fun u hu => by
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

attribute [local irreducible] mul977Oop32Fwd mul977Oop32Rev



-- ============================================================================
-- SECTION 4c: COMPOSITIONAL CONJUGATION & BIT-UNIQUENESS COMBINATORS
-- ============================================================================

private theorem mul977_inv_mod16 (V : Nat) :
    (977 * ((inv977_16 * (V % 2 ^ 16)) % 2 ^ 16)) % 2 ^ 16 = V % 2 ^ 16 := by
  calc (977 * ((inv977_16 * (V % 2 ^ 16)) % 2 ^ 16)) % 2 ^ 16
      = (977 * (inv977_16 * (V % 2 ^ 16))) % 2 ^ 16 := Nat.mul_mod_mod _ _ _
    _ = ((977 * inv977_16) * (V % 2 ^ 16)) % 2 ^ 16 := by rw [Nat.mul_assoc]
    _ = (((977 * inv977_16) % 2 ^ 16) * (V % 2 ^ 16)) % 2 ^ 16 := (Nat.mod_mul_mod _ _ _).symm
    _ = (1 * (V % 2 ^ 16)) % 2 ^ 16 := rfl
    _ = V % 2 ^ 16 := by rw [Nat.one_mul, Nat.mod_mod]

private theorem mod_add_lt_of_le_mod {q a M : Nat} (hq : q < M) (h : q ≤ (a + q) % M) :
    a % M + q < M := by
  have hr : a % M < M := Nat.mod_lt a (by omega)
  have hmod : (a + q) % M = (a % M + q) % M := by rw [Nat.add_mod, Nat.mod_eq_of_lt hq]
  rw [hmod] at h
  by_contra hge
  have hrew : a % M + q = (a % M + q - M) + M := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem basis_eq_of_regValue_eq (r : List Wire) (f g : Wire → Bool)
    (heq : regValue r f = regValue r g) : ∀ w ∈ r, f w = g w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  have h1 := regValue_getElem_bit r i hi f
  have h2 := regValue_getElem_bit r i hi g
  rw [heq, ← h2] at h1
  cases hf : f r[i] <;> cases hg : g r[i] <;> simp [hf, hg] at h1 <;> rfl

private theorem list_sub_toFinset {l1 l2 : List Wire} (h : ∀ u ∈ l1, u ∈ l2) :
    l1.toFinset ⊆ l2.toFinset := fun u hu => List.mem_toFinset.mpr (h u (List.mem_toFinset.mp hu))

private theorem conj_props (p1 p2 p3 : Program) (sup : Finset Wire)
    (h1 : ECDSAAdd.wires p1 ⊆ sup ∧ GatePhysical p1)
    (h2 : ECDSAAdd.wires p2 ⊆ sup ∧ GatePhysical p2)
    (h3 : ECDSAAdd.wires p3 ⊆ sup ∧ GatePhysical p3) :
    ECDSAAdd.wires (p1 ++ p2 ++ p3) ⊆ sup ∧ GatePhysical (p1 ++ p2 ++ p3) := by
  simp only [wires_append, gatePhysical_append]
  exact ⟨Finset.union_subset (Finset.union_subset h1.1 h2.1) h3.1, ⟨h1.2, h2.2⟩, h3.2⟩

private theorem copyRegister_props_none (src dst : List Wire) (hlen : src.length = dst.length)
    (hnd : (src ++ dst).Nodup) :
    ECDSAAdd.wires (copyRegister none src dst) ⊆ (src ++ dst).toFinset ∧
    GatePhysical (copyRegister none src dst) :=
  ⟨by simpa using copyRegister_wires_subset none src dst,
   copyRegister_physical none src dst hnd (by simp)⟩

private theorem conj_bMod_correct (pFwd body pRev : Program) (wMod bMod : List Wire)
    (hdisj : ∀ u ∈ bMod, u ∉ wMod)
    (s : State) (m : List Bool)
    (hfwd : ∀ mF : List Bool, run pFwd mF s = run pFwd [] s)
    (hfwd_fr : let s1 := run pFwd [] s
      s1.phase = s.phase ∧ ∀ u, u ∉ wMod → s1.basis u = s.basis u)
    (hbody : ∀ mB : List Bool,
      let outB := run body mB (run pFwd [] s)
      outB.phase = (run pFwd [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run pFwd [] s).basis u)
    (hrev : ∀ (t : State) (mR : List Bool),
      (∀ u, u ∉ bMod → t.basis u = (run pFwd [] s).basis u) →
      let outR := run pRev mR t
      outR.phase = t.phase ∧
      (∀ u ∈ wMod, outR.basis u = s.basis u) ∧
      (∀ u, u ∉ wMod → outR.basis u = t.basis u)) :
    let out := run (pFwd ++ body ++ pRev) m s
    ∃ mB : List Bool,
      out.phase = s.phase ∧
      (∀ u, u ∉ bMod → out.basis u = s.basis u) ∧
      (∀ u ∈ bMod, out.basis u = (run body mB (run pFwd [] s)).basis u) := by
  obtain ⟨m1, m2, m3, hm⟩ := run_append3 pFwd body pRev m s
  rw [hm, hfwd m1]
  set s1 := run pFwd [] s
  set s2 := run body m2 s1
  have hb := hbody m2
  have hr := hrev s2 m3 hb.2
  refine ⟨m2, hr.1.trans (hb.1.trans hfwd_fr.1), fun u hu => ?_, fun u hu => hr.2.2 u (hdisj u hu)⟩
  by_cases hw : u ∈ wMod
  · exact hr.2.1 u hw
  · exact (hr.2.2 u hw).trans ((hb.2 u hu).trans (hfwd_fr.2 u hw))

private theorem conj_addOop_bMod (cout : Bool) (a b out : List Wire) (mid : Program) (bMod : List Wire)
    (hab : a.length ≤ b.length) (ho : out.length = b.length + cout.toNat) (hb : 1 ≤ b.length ∨ cout = true)
    (ha_disj : ∀ u ∈ a, u ∉ out) (hb_disj : ∀ u ∈ b, u ∉ out) (ho_nd : out.Nodup)
    (hab_ne : ∀ i (hi : i < a.length), a[i] ≠ b[i]'(by omega))
    (hdisj_b : ∀ u ∈ bMod, u ∉ a ++ b ++ out)
    (s : State) (m : List Bool) (ho0 : ∀ u ∈ out.drop 1, s.basis u = false)
    (hmid : ∀ mB : List Bool,
      let outB := run mid mB (run (addOopPad cout a b out) [] s)
      outB.phase = (run (addOopPad cout a b out) [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run (addOopPad cout a b out) [] s).basis u) :
    let outS := run (addOopPad cout a b out ++ mid ++ eraseOopPad cout a b out) m s
    ∃ mB : List Bool,
      outS.phase = s.phase ∧
      (∀ u, u ∉ bMod → outS.basis u = s.basis u) ∧
      (∀ u ∈ bMod, outS.basis u = (run mid mB (run (addOopPad cout a b out) [] s)).basis u) := by
  have hc := addOopPad_correct cout a b out hab ho hb ha_disj hb_disj ho_nd hab_ne s [] ho0
  refine conj_bMod_correct (addOopPad cout a b out) mid (eraseOopPad cout a b out) out bMod
    (fun u hu hm => hdisj_b u hu (List.mem_append_right _ hm)) s m
    (fun mF => run_meas_zero_irrel _ s mF [] (addOopPad_counts cout a b out hab ho hb).2.1)
    ⟨hc.1, hc.2.1⟩ hmid (fun t mR ht => ?_)
  exact eraseOopPad_roundtrip cout a b out hab ho hb ha_disj hb_disj ho_nd hab_ne s t mR ho0
    (fun w hw => ht w (fun hmb => hdisj_b w hmb hw))

private theorem conj_copy_bMod (src tmp : List Wire) (mid : Program) (bMod : List Wire)
    (hlen : src.length = tmp.length) (hnd : (src ++ tmp).Nodup)
    (hdisj_b : ∀ u ∈ bMod, u ∉ src ++ tmp)
    (s : State) (m : List Bool) (ht0 : ∀ u ∈ tmp, s.basis u = false)
    (hmid : ∀ mB : List Bool,
      let outB := run mid mB (run (copyRegister none src tmp) [] s)
      outB.phase = (run (copyRegister none src tmp) [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run (copyRegister none src tmp) [] s).basis u) :
    let outS := run (copyRegister none src tmp ++ mid ++ copyRegister none src tmp) m s
    ∃ mB : List Bool,
      outS.phase = s.phase ∧
      (∀ u, u ∉ bMod → outS.basis u = s.basis u) ∧
      (∀ u ∈ bMod, outS.basis u = (run mid mB (run (copyRegister none src tmp) [] s)).basis u) := by
  have hc := copyRegister_correct none src tmp hlen hnd (by simp) s []
  have hdisj_st : ∀ u ∈ src, u ∉ tmp := fun u hu hm => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  refine conj_bMod_correct (copyRegister none src tmp) mid (copyRegister none src tmp) tmp bMod
    (fun u hu hm => hdisj_b u hu (List.mem_append_right _ hm)) s m
    (fun mF => run_meas_zero_irrel _ s mF [] (copyRegister_counts none src tmp hlen).2)
    ⟨hc.1, hc.2.1⟩ hmid (fun t mR ht => ?_)
  have hr := copyRegister_correct none src tmp hlen hnd (by simp) t mR
  refine ⟨hr.1, fun u hu => ?_, hr.2.1⟩
  have hzero : regValue tmp (run (copyRegister none src tmp) mR t).basis = 0 := by
    have ht_tmp : regValue tmp t.basis = regValue tmp (run (copyRegister none src tmp) [] s).basis :=
      regValue_congr _ _ _ (fun w hw => ht w (fun hmb => hdisj_b w hmb (List.mem_append_right _ hw)))
    have ht_src : regValue src t.basis = regValue src s.basis :=
      regValue_congr _ _ _ (fun w hw => (ht w (fun hmb => hdisj_b w hmb (List.mem_append_left _ hw))).trans (hc.2.1 w (hdisj_st w hw)))
    have hs1_tmp : regValue tmp (run (copyRegister none src tmp) [] s).basis = regValue src s.basis := by
      rw [hc.2.2, (regValue_zero tmp s.basis).mpr ht0, copyValue, Nat.zero_xor]
    rw [hr.2.2, ht_tmp, hs1_tmp, ht_src, copyValue, Nat.xor_self]
  exact ((regValue_zero tmp _).mp hzero u hu).trans (ht0 u hu).symm

private theorem conj_not_bMod (r : List Wire) (mid : Program) (bMod : List Wire)
    (hnd : r.Nodup) (hdisj_b : ∀ u ∈ bMod, u ∉ r) (s : State) (m : List Bool)
    (hmid : ∀ mB : List Bool,
      let outB := run mid mB (run (notRegister r) [] s)
      outB.phase = (run (notRegister r) [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run (notRegister r) [] s).basis u) :
    let outS := run (notRegister r ++ mid ++ notRegister r) m s
    ∃ mB : List Bool,
      outS.phase = s.phase ∧
      (∀ u, u ∉ bMod → outS.basis u = s.basis u) ∧
      (∀ u ∈ bMod, outS.basis u = (run mid mB (run (notRegister r) [] s)).basis u) := by
  have hc := notRegister_val r hnd s []
  refine conj_bMod_correct (notRegister r) mid (notRegister r) r bMod hdisj_b s m
    (fun mF => run_meas_zero_irrel _ s mF [] (notRegister_counts r).2)
    ⟨hc.1, hc.2.1⟩ hmid (fun t mR ht => ?_)
  have hr := notRegister_val r hnd t mR
  refine ⟨hr.1, fun u hu => ?_, hr.2.1⟩
  rw [notRegister_basis_mem r hnd u hu t mR, ht u (fun hmb => hdisj_b u hmb hu),
      notRegister_basis_mem r hnd u hu s [], Bool.not_not]

private theorem conj_xorConst_bMod (r : List Wire) (val : Nat) (mid : Program) (bMod : List Wire)
    (hnd : r.Nodup) (hdisj_b : ∀ u ∈ bMod, u ∉ r) (s : State) (m : List Bool)
    (hr0 : ∀ u ∈ r, s.basis u = false)
    (hmid : ∀ mB : List Bool,
      let outB := run mid mB (run (xorConstBits r val) [] s)
      outB.phase = (run (xorConstBits r val) [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run (xorConstBits r val) [] s).basis u) :
    let outS := run (xorConstBits r val ++ mid ++ xorConstBits r val) m s
    ∃ mB : List Bool,
      outS.phase = s.phase ∧
      (∀ u, u ∉ bMod → outS.basis u = s.basis u) ∧
      (∀ u ∈ bMod, outS.basis u = (run mid mB (run (xorConstBits r val) [] s)).basis u) := by
  have hc := xorConstBits_run r val hnd s []
  refine conj_bMod_correct (xorConstBits r val) mid (xorConstBits r val) r bMod hdisj_b s m
    (fun mF => run_meas_zero_irrel _ s mF [] (xorConstBits_counts r val).2)
    ⟨hc.1, hc.2.1⟩ hmid (fun t mR ht => ?_)
  have hr := xorConstBits_run r val hnd t mR
  have hcl := xorConstBits_clear r val hnd s t mR hr0 (fun u hu => ht u (fun hmb => hdisj_b u hmb hu))
  exact ⟨hr.1, fun u hu => (hcl u hu).trans (hr0 u hu).symm, hr.2.1⟩

private theorem conj_mul977_32_bMod (x work101 : List Wire) (mid : Program) (bMod : List Wire)
    (hx : x.length = 32) (hw : work101.length = 101) (hnd : (x ++ work101).Nodup)
    (hdisj_b : ∀ u ∈ bMod, u ∉ x ++ work101) (s : State) (m : List Bool)
    (hw0 : ∀ u ∈ work101, s.basis u = false)
    (hmid : ∀ mB : List Bool,
      let outB := run mid mB (run (mul977Oop32Fwd x work101) [] s)
      outB.phase = (run (mul977Oop32Fwd x work101) [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run (mul977Oop32Fwd x work101) [] s).basis u) :
    let outS := run (mul977Oop32Fwd x work101 ++ mid ++ mul977Oop32Rev x work101) m s
    ∃ mB : List Bool,
      outS.phase = s.phase ∧
      (∀ u, u ∉ bMod → outS.basis u = s.basis u) ∧
      (∀ u ∈ bMod, outS.basis u = (run mid mB (run (mul977Oop32Fwd x work101) [] s)).basis u) := by
  have hc := mul977Oop32Fwd_correct x work101 hx hw hnd s [] hw0
  refine conj_bMod_correct (mul977Oop32Fwd x work101) mid (mul977Oop32Rev x work101) work101 bMod
    (fun u hu hm => hdisj_b u hu (List.mem_append_right _ hm)) s m
    (fun mF => run_meas_zero_irrel _ s mF [] (mul977Oop32Fwd_counts x work101 hx hw).2.1)
    ⟨hc.1, hc.2.1⟩ hmid (fun t mR ht => ?_)
  have hr := mul977Oop32Rev_roundtrip x work101 hx hw hnd s t mR hw0 (fun u hu => ht u (fun hmb => hdisj_b u hmb hu))
  exact ⟨hr.1, fun u hu => (hr.2.1 u hu).trans (hw0 u hu).symm, hr.2.2⟩

-- ============================================================================
-- SECTION 4d: `truncMulInv977Opt` (31 Tof / 20 Meas), `truncMulInv977InvOpt` (20 Tof / 31 Meas),
--             `redc16FwdOpt` (112 + g Tof), AND `redc16InvOpt` (101 + g Tof)
-- ============================================================================

def tm977PrefixFwd (src work46 : List Wire) : Program :=
  let w1 := work46.take 1
  let w2 := (work46.drop 1).take 5
  let w3 := (work46.drop 6).take 8
  let c3 := (work46.drop 14).take 10
  let w4 := (work46.drop 24).take 10
  let c4 := work46.drop 34
  let v1 := src.take 15 ++ w1
  let v2 := v1.take 11 ++ w2
  let v3 := v2.take 8 ++ w3
  let v4 := v3.take 6 ++ w4
  addOopPad false (src.take 1) (src.drop 15) w1 ++
  addOopPad false (v1.take 5) (v1.drop 11) w2 ++
  addOopPad false (v2.take 8) (v2.drop 8) w3 ++
  copyRegister none (v3.drop 6) c3 ++
  addOopPad false (v3.take 10) c3 w4 ++
  copyRegister none (v4.drop 4) c4 ++
  notRegister c4

def tm977PrefixRev (src work46 : List Wire) : Program :=
  let w1 := work46.take 1
  let w2 := (work46.drop 1).take 5
  let w3 := (work46.drop 6).take 8
  let c3 := (work46.drop 14).take 10
  let w4 := (work46.drop 24).take 10
  let c4 := work46.drop 34
  let v1 := src.take 15 ++ w1
  let v2 := v1.take 11 ++ w2
  let v3 := v2.take 8 ++ w3
  let v4 := v3.take 6 ++ w4
  notRegister c4 ++
  copyRegister none (v4.drop 4) c4 ++
  eraseOopPad false (v3.take 10) c3 w4 ++
  copyRegister none (v3.drop 6) c3 ++
  eraseOopPad false (v2.take 8) (v2.drop 8) w3 ++
  eraseOopPad false (v1.take 5) (v1.drop 11) w2 ++
  eraseOopPad false (src.take 1) (src.drop 15) w1

def tm977V4 (src work46 : List Wire) : List Wire :=
  let v1 := src.take 15 ++ work46.take 1
  let v2 := v1.take 11 ++ (work46.drop 1).take 5
  let v3 := v2.take 8 ++ (work46.drop 6).take 8
  v3.take 6 ++ (work46.drop 24).take 10

def truncMulInv977Opt (src dst work46 : List Wire) : Program :=
  let v4 := tm977V4 src work46
  let c4 := work46.drop 34
  tm977PrefixFwd src work46 ++
  (copyRegister none (v4.take 4) (dst.take 4) ++
   addOopPad false (v4.take 12) c4 (dst.drop 4) ++
   notRegister (dst.drop 4)) ++
  tm977PrefixRev src work46

def truncMulInv977InvOpt (src dst work46 : List Wire) : Program :=
  let v4 := tm977V4 src work46
  let c4 := work46.drop 34
  tm977PrefixFwd src work46 ++
  (notRegister (dst.drop 4) ++
   eraseOopPad false (v4.take 12) c4 (dst.drop 4) ++
   copyRegister none (v4.take 4) (dst.take 4)) ++
  tm977PrefixRev src work46

theorem tm977PrefixFwd_counts (src work46 : List Wire) (hs : src.length = 16) (hw : work46.length = 46) :
    toffoliCount (tm977PrefixFwd src work46) = 20 ∧
    measurementCount (tm977PrefixFwd src work46) = 0 ∧
    gateSlots (tm977PrefixFwd src work46) ≤ 300 := by
  set w1 := work46.take 1
  set w2 := (work46.drop 1).take 5
  set w3 := (work46.drop 6).take 8
  set c3 := (work46.drop 14).take 10
  set w4 := (work46.drop 24).take 10
  set c4 := work46.drop 34
  set v1 := src.take 15 ++ w1
  set v2 := v1.take 11 ++ w2
  set v3 := v2.take 8 ++ w3
  set v4 := v3.take 6 ++ w4
  have hv1 : v1.length = 16 := by simp [v1, w1, hs, hw]
  have hv2 : v2.length = 16 := by simp [v2, w2, hv1, hw]
  have hv3 : v3.length = 16 := by simp [v3, w3, hv2, hw]
  have hv4 : v4.length = 16 := by simp [v4, w4, hv3, hw]
  have h1 := addOopPad_counts false (src.take 1) (src.drop 15) w1 (by simp [hs]) (by simp [w1, hs, hw]) (Or.inl (by simp [hs]))
  have h2 := addOopPad_counts false (v1.take 5) (v1.drop 11) w2 (by simp [hv1]) (by simp [w2, hv1, hw]) (Or.inl (by simp [hv1]))
  have h3 := addOopPad_counts false (v2.take 8) (v2.drop 8) w3 (by simp [hv2]) (by simp [w3, hv2, hw]) (Or.inl (by simp [hv2]))
  have hc3 := copyRegister_counts none (v3.drop 6) c3 (by simp [c3, hv3, hw])
  have h4 := addOopPad_counts false (v3.take 10) c3 w4 (by simp [c3, hv3, hw]) (by simp [w4, c3, hw]) (Or.inl (by simp [c3, hw]))
  have hc4 := copyRegister_counts none (v4.drop 4) c4 (by simp [c4, hv4, hw])
  have hn4 := notRegister_counts c4
  have hnone : (none : Option Wire).isSome = false := rfl
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  have h4t := h4.1; have h4m := h4.2.1; have h4s := h4.2.2
  simp only [List.length_take, List.length_drop, hs, hv1, hv2, hv3, hv4, hw, c3, c4, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s h4t h4m h4s hc3 hc4
  have hdef : tm977PrefixFwd src work46 =
      addOopPad false (src.take 1) (src.drop 15) w1 ++ addOopPad false (v1.take 5) (v1.drop 11) w2 ++
      addOopPad false (v2.take 8) (v2.drop 8) w3 ++ copyRegister none (v3.drop 6) c3 ++
      addOopPad false (v3.take 10) c3 w4 ++ copyRegister none (v4.drop 4) c4 ++ notRegister c4 := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, h4t, h4m, hc3.1, hc3.2, hc4.1, hc4.2,
    hn4.1, hn4.2, hnone, Bool.false_eq_true, ↓reduceIte, copyRegister_gateSlots, notRegister_gateSlots,
    List.length_take, List.length_drop, hs, hv1, hv2, hv3, hv4, hw, c3, c4]
  exact ⟨by omega, trivial, by omega⟩

theorem tm977PrefixRev_counts (src work46 : List Wire) (hs : src.length = 16) (hw : work46.length = 46) :
    toffoliCount (tm977PrefixRev src work46) = 0 ∧
    measurementCount (tm977PrefixRev src work46) = 20 ∧
    gateSlots (tm977PrefixRev src work46) ≤ 300 := by
  set w1 := work46.take 1
  set w2 := (work46.drop 1).take 5
  set w3 := (work46.drop 6).take 8
  set c3 := (work46.drop 14).take 10
  set w4 := (work46.drop 24).take 10
  set c4 := work46.drop 34
  set v1 := src.take 15 ++ w1
  set v2 := v1.take 11 ++ w2
  set v3 := v2.take 8 ++ w3
  set v4 := v3.take 6 ++ w4
  have hv1 : v1.length = 16 := by simp [v1, w1, hs, hw]
  have hv2 : v2.length = 16 := by simp [v2, w2, hv1, hw]
  have hv3 : v3.length = 16 := by simp [v3, w3, hv2, hw]
  have hv4 : v4.length = 16 := by simp [v4, w4, hv3, hw]
  have h1 := eraseOopPad_counts false (src.take 1) (src.drop 15) w1 (by simp [hs]) (by simp [w1, hs, hw]) (Or.inl (by simp [hs]))
  have h2 := eraseOopPad_counts false (v1.take 5) (v1.drop 11) w2 (by simp [hv1]) (by simp [w2, hv1, hw]) (Or.inl (by simp [hv1]))
  have h3 := eraseOopPad_counts false (v2.take 8) (v2.drop 8) w3 (by simp [hv2]) (by simp [w3, hv2, hw]) (Or.inl (by simp [hv2]))
  have hc3 := copyRegister_counts none (v3.drop 6) c3 (by simp [c3, hv3, hw])
  have h4 := eraseOopPad_counts false (v3.take 10) c3 w4 (by simp [c3, hv3, hw]) (by simp [w4, c3, hw]) (Or.inl (by simp [c3, hw]))
  have hc4 := copyRegister_counts none (v4.drop 4) c4 (by simp [c4, hv4, hw])
  have hn4 := notRegister_counts c4
  have hnone : (none : Option Wire).isSome = false := rfl
  have h1t := h1.1; have h1m := h1.2.1; have h1s := h1.2.2
  have h2t := h2.1; have h2m := h2.2.1; have h2s := h2.2.2
  have h3t := h3.1; have h3m := h3.2.1; have h3s := h3.2.2
  have h4t := h4.1; have h4m := h4.2.1; have h4s := h4.2.2
  simp only [List.length_take, List.length_drop, hs, hv1, hv2, hv3, hv4, hw, c3, c4, Bool.false_eq_true, ↓reduceIte] at h1t h1m h1s h2t h2m h2s h3t h3m h3s h4t h4m h4s hc3 hc4
  have hdef : tm977PrefixRev src work46 =
      notRegister c4 ++ copyRegister none (v4.drop 4) c4 ++ eraseOopPad false (v3.take 10) c3 w4 ++
      copyRegister none (v3.drop 6) c3 ++ eraseOopPad false (v2.take 8) (v2.drop 8) w3 ++
      eraseOopPad false (v1.take 5) (v1.drop 11) w2 ++ eraseOopPad false (src.take 1) (src.drop 15) w1 := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    h1t, h1m, h2t, h2m, h3t, h3m, h4t, h4m, hc3.1, hc3.2, hc4.1, hc4.2,
    hn4.1, hn4.2, hnone, Bool.false_eq_true, ↓reduceIte, copyRegister_gateSlots, notRegister_gateSlots,
    List.length_take, List.length_drop, hs, hv1, hv2, hv3, hv4, hw, c3, c4]
  exact ⟨trivial, by omega, by omega⟩

theorem truncMulInv977Opt_counts (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46) :
    toffoliCount (truncMulInv977Opt src dst work46) = 31 ∧
    measurementCount (truncMulInv977Opt src dst work46) = 20 ∧
    gateSlots (truncMulInv977Opt src dst work46) ≤ 750 := by
  have hpF := tm977PrefixFwd_counts src work46 hs hw
  have hpR := tm977PrefixRev_counts src work46 hs hw
  have hv4 : (tm977V4 src work46).length = 16 := by simp [tm977V4, hs, hw]
  have hcp := copyRegister_counts none ((tm977V4 src work46).take 4) (dst.take 4) (by simp [hv4, hd])
  have ha := addOopPad_counts false ((tm977V4 src work46).take 12) (work46.drop 34) (dst.drop 4)
    (by simp [hv4, hw]) (by simp [hd, hw]) (Or.inl (by simp [hw]))
  have hn := notRegister_counts (dst.drop 4)
  have hnone : (none : Option Wire).isSome = false := rfl
  have hat := ha.1; have ham := ha.2.1; have has := ha.2.2
  simp only [List.length_drop, hw, hd, Bool.false_eq_true, ↓reduceIte] at hat ham has
  unfold truncMulInv977Opt; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    hpF.1, hpF.2.1, hpR.1, hpR.2.1, hcp.1, hcp.2, hat, ham, hn.1, hn.2, hnone, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, copyRegister_gateSlots, notRegister_gateSlots,
    List.length_take, List.length_drop, hv4, hd]
  have := hpF.2.2; have := hpR.2.2; have := has; exact ⟨trivial, trivial, by omega⟩

theorem truncMulInv977InvOpt_counts (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46) :
    toffoliCount (truncMulInv977InvOpt src dst work46) = 20 ∧
    measurementCount (truncMulInv977InvOpt src dst work46) = 31 ∧
    gateSlots (truncMulInv977InvOpt src dst work46) ≤ 750 := by
  have hpF := tm977PrefixFwd_counts src work46 hs hw
  have hpR := tm977PrefixRev_counts src work46 hs hw
  have hv4 : (tm977V4 src work46).length = 16 := by simp [tm977V4, hs, hw]
  have hcp := copyRegister_counts none ((tm977V4 src work46).take 4) (dst.take 4) (by simp [hv4, hd])
  have he := eraseOopPad_counts false ((tm977V4 src work46).take 12) (work46.drop 34) (dst.drop 4)
    (by simp [hv4, hw]) (by simp [hd, hw]) (Or.inl (by simp [hw]))
  have hn := notRegister_counts (dst.drop 4)
  have hnone : (none : Option Wire).isSome = false := rfl
  have het := he.1; have hem := he.2.1; have hes := he.2.2
  simp only [List.length_drop, hw, hd, Bool.false_eq_true, ↓reduceIte] at het hem hes
  unfold truncMulInv977InvOpt; dsimp only
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    hpF.1, hpF.2.1, hpR.1, hpR.2.1, hcp.1, hcp.2, het, hem, hn.1, hn.2, hnone, Option.isSome,
    Bool.false_eq_true, ↓reduceIte, copyRegister_gateSlots, notRegister_gateSlots,
    List.length_take, List.length_drop, hv4, hd]
  have := hpF.2.2; have := hpR.2.2; have := hes; exact ⟨trivial, trivial, by omega⟩

private theorem tm977_slice_nodup (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup) :
    let w1 := work46.take 1
    let w2 := (work46.drop 1).take 5
    let w3 := (work46.drop 6).take 8
    let c3 := (work46.drop 14).take 10
    let w4 := (work46.drop 24).take 10
    let c4 := work46.drop 34
    let v1 := src.take 15 ++ w1
    let v2 := v1.take 11 ++ w2
    let v3 := v2.take 8 ++ w3
    let v4 := v3.take 6 ++ w4
    (src.take 1 ++ src.drop 15 ++ w1).Nodup ∧
    (v1.take 5 ++ v1.drop 11 ++ w2).Nodup ∧
    (v2.take 8 ++ v2.drop 8 ++ w3).Nodup ∧
    (v3.drop 6 ++ c3).Nodup ∧
    (v3.take 10 ++ c3 ++ w4).Nodup ∧
    (v4.drop 4 ++ c4).Nodup ∧
    c4.Nodup ∧
    (v4.take 4 ++ dst.take 4).Nodup ∧
    (v4.take 12 ++ c4 ++ dst.drop 4).Nodup ∧
    (dst.drop 4).Nodup := by
  dsimp only
  have hw_sp : work46 = work46.take 1 ++ (work46.drop 1).take 5 ++ (work46.drop 6).take 8 ++
      (work46.drop 14).take 10 ++ (work46.drop 24).take 10 ++ work46.drop 34 := by
    have a1 := (List.take_append_drop 1 work46).symm
    have a2 : work46.drop 1 = (work46.drop 1).take 5 ++ work46.drop 6 := by simpa [List.drop_drop] using (List.take_append_drop 5 (work46.drop 1)).symm
    have a3 : work46.drop 6 = (work46.drop 6).take 8 ++ work46.drop 14 := by simpa [List.drop_drop] using (List.take_append_drop 8 (work46.drop 6)).symm
    have a4 : work46.drop 14 = (work46.drop 14).take 10 ++ work46.drop 24 := by simpa [List.drop_drop] using (List.take_append_drop 10 (work46.drop 14)).symm
    have a5 : work46.drop 24 = (work46.drop 24).take 10 ++ work46.drop 34 := by simpa [List.drop_drop] using (List.take_append_drop 10 (work46.drop 24)).symm
    simp only [List.append_assoc]; rw [← a5, ← a4, ← a3, ← a2, ← a1]
  have hs_sp1 : src = src.take 1 ++ (src.drop 1).take 14 ++ src.drop 15 := by
    have a1 := (List.take_append_drop 1 src).symm
    have a2 : src.drop 1 = (src.drop 1).take 14 ++ src.drop 15 := by simpa [List.drop_drop] using (List.take_append_drop 14 (src.drop 1)).symm
    simp only [List.append_assoc]; rw [← a2, ← a1]
  have hd_sp : dst = dst.take 4 ++ dst.drop 4 := (List.take_append_drop 4 dst).symm
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hd_sp ▸ hnd)
  have hv1_t11 : (src.take 15 ++ work46.take 1).take 11 = src.take 11 := by
    rw [List.take_append_of_le_length (by simp [hs]), List.take_take]; simp
  have hv1_t5 : (src.take 15 ++ work46.take 1).take 5 = src.take 5 := by
    rw [List.take_append_of_le_length (by simp [hs]), List.take_take]; simp
  have hv1_d11 : (src.take 15 ++ work46.take 1).drop 11 = (src.drop 11).take 4 ++ work46.take 1 := by
    rw [List.drop_append_of_le_length (by simp [hs])]; simp [List.take_drop]
  have hv2_eq : (src.take 15 ++ work46.take 1).take 11 ++ (work46.drop 1).take 5 = src.take 11 ++ (work46.drop 1).take 5 := by rw [hv1_t11]
  have hv2_t8 : (src.take 11 ++ (work46.drop 1).take 5).take 8 = src.take 8 := by
    rw [List.take_append_of_le_length (by simp [hs]), List.take_take]; simp
  have hv2_d8 : (src.take 11 ++ (work46.drop 1).take 5).drop 8 = (src.drop 8).take 3 ++ (work46.drop 1).take 5 := by
    rw [List.drop_append_of_le_length (by simp [hs])]; simp [List.take_drop]
  have hv3_eq : ((src.take 15 ++ work46.take 1).take 11 ++ (work46.drop 1).take 5).take 8 ++ (work46.drop 6).take 8 =
      src.take 8 ++ (work46.drop 6).take 8 := by rw [hv2_eq, hv2_t8]
  have hv3_t6 : (src.take 8 ++ (work46.drop 6).take 8).take 6 = src.take 6 := by
    rw [List.take_append_of_le_length (by simp [hs]), List.take_take]; simp
  have hv3_t10 : (src.take 8 ++ (work46.drop 6).take 8).take 10 = src.take 8 ++ ((work46.drop 6).take 8).take 2 := by
    rw [List.take_append]; simp [hs]
  have hv3_d6 : (src.take 8 ++ (work46.drop 6).take 8).drop 6 = (src.drop 6).take 2 ++ (work46.drop 6).take 8 := by
    rw [List.drop_append_of_le_length (by simp [hs])]; simp [List.take_drop]
  have hv4_eq : (((src.take 15 ++ work46.take 1).take 11 ++ (work46.drop 1).take 5).take 8 ++ (work46.drop 6).take 8).take 6 ++ (work46.drop 24).take 10 =
      src.take 6 ++ (work46.drop 24).take 10 := by rw [hv3_eq, hv3_t6]
  have hv4_t4 : (src.take 6 ++ (work46.drop 24).take 10).take 4 = src.take 4 := by
    rw [List.take_append_of_le_length (by simp [hs]), List.take_take]; simp
  have hv4_t12 : (src.take 6 ++ (work46.drop 24).take 10).take 12 = src.take 6 ++ ((work46.drop 24).take 10).take 6 := by
    rw [List.take_append]; simp [hs]
  have hv4_d4 : (src.take 6 ++ (work46.drop 24).take 10).drop 4 = (src.drop 4).take 2 ++ (work46.drop 24).take 10 := by
    rw [List.drop_append_of_le_length (by simp [hs])]; simp [List.take_drop]
  have hsub_cnt : ∀ (l : List Wire) (a b : Nat) (u : Wire), ((l.drop a).take b).count u ≤ l.count u := fun l a b u => by
    have s1 := (List.take_append_drop a l).symm
    have s2 := (List.take_append_drop b (l.drop a)).symm
    conv_rhs => rw [s1, List.count_append, s2, List.count_append]
    omega
  have htak_cnt : ∀ (l : List Wire) (b : Nat) (u : Wire), (l.take b).count u ≤ l.count u := fun l b u => by
    simpa using hsub_cnt l 0 b u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp (hs_sp1 ▸ hw_sp ▸ hnd) u
    simp only [List.count_append] at hu ⊢; omega
  · rw [hv1_t5, hv1_d11]
    have hs5 : src = src.take 5 ++ (src.drop 5).take 6 ++ (src.drop 11).take 4 ++ src.drop 15 := by
      have b1 := (List.take_append_drop 5 src).symm
      have b2 : src.drop 5 = (src.drop 5).take 6 ++ src.drop 11 := by simpa [List.drop_drop] using (List.take_append_drop 6 (src.drop 5)).symm
      have b3 : src.drop 11 = (src.drop 11).take 4 ++ src.drop 15 := by simpa [List.drop_drop] using (List.take_append_drop 4 (src.drop 11)).symm
      simp only [List.append_assoc]; rw [← b3, ← b2, ← b1]
    apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp (hs5 ▸ hw_sp ▸ hnd) u
    simp only [List.count_append] at hu ⊢; omega
  · rw [hv2_eq, hv2_t8, hv2_d8]
    have hs8 : src = src.take 8 ++ (src.drop 8).take 3 ++ src.drop 11 := by
      have b1 := (List.take_append_drop 8 src).symm
      have b2 : src.drop 8 = (src.drop 8).take 3 ++ src.drop 11 := by simpa [List.drop_drop] using (List.take_append_drop 3 (src.drop 8)).symm
      simp only [List.append_assoc]; rw [← b2, ← b1]
    apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp (hs8 ▸ hw_sp ▸ hnd) u
    simp only [List.count_append] at hu ⊢; omega
  · rw [hv3_eq, hv3_d6]; apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hc1 := hsub_cnt src 6 2 u; simp only [List.count_append] at hu ⊢; omega
  · rw [hv3_eq, hv3_t10]; apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hc1 := htak_cnt src 8 u; have hc2 := htak_cnt ((work46.drop 6).take 8) 2 u
    simp only [List.count_append] at hu ⊢; omega
  · rw [hv4_eq, hv4_d4]; apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hc1 := hsub_cnt src 4 2 u; simp only [List.count_append] at hu ⊢; omega
  · apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  · rw [hv4_eq, hv4_t4]; apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hc1 := htak_cnt src 4 u; simp only [List.count_append] at hu ⊢; omega
  · rw [hv4_eq, hv4_t12]; apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hc1 := htak_cnt src 6 u; have hc2 := htak_cnt ((work46.drop 24).take 10) 6 u
    simp only [List.count_append] at hu ⊢; omega
  · apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega


private theorem tm977_mem_sub (src dst work46 : List Wire) :
    let w1 := work46.take 1
    let w2 := (work46.drop 1).take 5
    let w3 := (work46.drop 6).take 8
    let w4 := (work46.drop 24).take 10
    let v1 := src.take 15 ++ w1
    let v2 := v1.take 11 ++ w2
    let v3 := v2.take 8 ++ w3
    let v4 := v3.take 6 ++ w4
    (∀ u ∈ v1, u ∈ src ++ dst ++ work46) ∧
    (∀ u ∈ v2, u ∈ src ++ dst ++ work46) ∧
    (∀ u ∈ v3, u ∈ src ++ dst ++ work46) ∧
    (∀ u ∈ v4, u ∈ src ++ dst ++ work46) := by
  dsimp only
  have hv1 : ∀ u ∈ src.take 15 ++ work46.take 1, u ∈ src ++ dst ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take h))
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hv2 : ∀ u ∈ (src.take 15 ++ work46.take 1).take 11 ++ (work46.drop 1).take 5, u ∈ src ++ dst ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hv1 u (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hv3 : ∀ u ∈ ((src.take 15 ++ work46.take 1).take 11 ++ (work46.drop 1).take 5).take 8 ++ (work46.drop 6).take 8, u ∈ src ++ dst ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hv2 u (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hv4 : ∀ u ∈ (((src.take 15 ++ work46.take 1).take 11 ++ (work46.drop 1).take 5).take 8 ++ (work46.drop 6).take 8).take 6 ++ (work46.drop 24).take 10, u ∈ src ++ dst ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hv3 u (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact ⟨hv1, hv2, hv3, hv4⟩

private theorem tm977Prefix_props (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup) :
    (ECDSAAdd.wires (tm977PrefixFwd src work46) ⊆ (src ++ dst ++ work46).toFinset ∧
     GatePhysical (tm977PrefixFwd src work46)) ∧
    (ECDSAAdd.wires (tm977PrefixRev src work46) ⊆ (src ++ dst ++ work46).toFinset ∧
     GatePhysical (tm977PrefixRev src work46)) := by
  have hsn := tm977_slice_nodup src dst work46 hs hd hw hnd
  have hms := tm977_mem_sub src dst work46
  set w1 := work46.take 1
  set w2 := (work46.drop 1).take 5
  set w3 := (work46.drop 6).take 8
  set c3 := (work46.drop 14).take 10
  set w4 := (work46.drop 24).take 10
  set c4 := work46.drop 34
  set v1 := src.take 15 ++ w1
  set v2 := v1.take 11 ++ w2
  set v3 := v2.take 8 ++ w3
  set v4 := v3.take 6 ++ w4
  have hv1 : v1.length = 16 := by simp [v1, w1, hs, hw]
  have hv2 : v2.length = 16 := by simp [v2, w2, hv1, hw]
  have hv3 : v3.length = 16 := by simp [v3, w3, hv2, hw]
  have hv4 : v4.length = 16 := by simp [v4, w4, hv3, hw]
  have o1 := oop_conds_of_nodup (by simp [hs]) hsn.1
  have o2 := oop_conds_of_nodup (by simp [v1, w1, hs, hw]) hsn.2.1
  have o3 := oop_conds_of_nodup (by simp [v2, v1, w2, w1, hs, hw]) hsn.2.2.1
  have o4 := oop_conds_of_nodup (by simp [c3, v3, v2, v1, w3, w2, w1, hs, hw]) hsn.2.2.2.2.1
  have a1 := addOopPad_props false (src.take 1) (src.drop 15) w1 (by simp [hs]) (by simp [w1, hs, hw]) (Or.inl (by simp [hs])) o1.1 o1.2.1 o1.2.2.1 o1.2.2.2
  have a2 := addOopPad_props false (v1.take 5) (v1.drop 11) w2 (by simp [hv1]) (by simp [w2, hv1, hw]) (Or.inl (by simp [hv1])) o2.1 o2.2.1 o2.2.2.1 o2.2.2.2
  have a3 := addOopPad_props false (v2.take 8) (v2.drop 8) w3 (by simp [hv2]) (by simp [w3, hv2, hw]) (Or.inl (by simp [hv2])) o3.1 o3.2.1 o3.2.2.1 o3.2.2.2
  have a4 := addOopPad_props false (v3.take 10) c3 w4 (by simp [c3, hv3, hw]) (by simp [w4, c3, hw]) (Or.inl (by simp [c3, hw])) o4.1 o4.2.1 o4.2.2.1 o4.2.2.2
  have e1 := eraseOopPad_props false (src.take 1) (src.drop 15) w1 (by simp [hs]) (by simp [w1, hs, hw]) (Or.inl (by simp [hs])) o1.1 o1.2.1 o1.2.2.1 o1.2.2.2
  have e2 := eraseOopPad_props false (v1.take 5) (v1.drop 11) w2 (by simp [hv1]) (by simp [w2, hv1, hw]) (Or.inl (by simp [hv1])) o2.1 o2.2.1 o2.2.2.1 o2.2.2.2
  have e3 := eraseOopPad_props false (v2.take 8) (v2.drop 8) w3 (by simp [hv2]) (by simp [w3, hv2, hw]) (Or.inl (by simp [hv2])) o3.1 o3.2.1 o3.2.2.1 o3.2.2.2
  have e4 := eraseOopPad_props false (v3.take 10) c3 w4 (by simp [c3, hv3, hw]) (by simp [w4, c3, hw]) (Or.inl (by simp [c3, hw])) o4.1 o4.2.1 o4.2.2.1 o4.2.2.2
  have cp3 := copyRegister_props_none (v3.drop 6) c3 (by simp [c3, hv3, hw]) hsn.2.2.2.1
  have cp4 := copyRegister_props_none (v4.drop 4) c4 (by simp [c4, hv4, hw]) hsn.2.2.2.2.2.1
  have s1_sub : (src.take 1 ++ src.drop 15 ++ w1).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      simp only [List.mem_append] at hu ⊢
      rcases hu with (h | h) | h
      · exact Or.inl (Or.inl (List.mem_of_mem_take h))
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h))
      · exact Or.inr (List.mem_of_mem_take h))
  have s2_sub : (v1.take 5 ++ v1.drop 11 ++ w2).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hms.1 u (List.mem_of_mem_take h')
        · exact hms.1 u (List.mem_of_mem_drop h')
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have s3_sub : (v2.take 8 ++ v2.drop 8 ++ w3).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hms.2.1 u (List.mem_of_mem_take h')
        · exact hms.2.1 u (List.mem_of_mem_drop h')
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have sc3_sub : (v3.drop 6 ++ c3).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hms.2.2.1 u (List.mem_of_mem_drop h)
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have s4_sub : (v3.take 10 ++ c3 ++ w4).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hms.2.2.1 u (List.mem_of_mem_take h')
        · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have sc4_sub : (v4.drop 4 ++ c4).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hms.2.2.2 u (List.mem_of_mem_drop h)
      · exact List.mem_append_right _ (List.mem_of_mem_drop h))
  have sn4_sub : ECDSAAdd.wires (notRegister c4) ⊆ (src ++ dst ++ work46).toFinset :=
    (notRegister_wires_sub c4).trans (list_sub_toFinset (fun u hu => List.mem_append_right _ (List.mem_of_mem_drop hu)))
  constructor
  · rw [show tm977PrefixFwd src work46 =
        addOopPad false (src.take 1) (src.drop 15) w1 ++ addOopPad false (v1.take 5) (v1.drop 11) w2 ++
        addOopPad false (v2.take 8) (v2.drop 8) w3 ++ copyRegister none (v3.drop 6) c3 ++
        addOopPad false (v3.take 10) c3 w4 ++ copyRegister none (v4.drop 4) c4 ++ notRegister c4 from rfl]
    simp only [wires_append, gatePhysical_append]
    exact ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (a1.1.trans s1_sub) (a2.1.trans s2_sub)) (a3.1.trans s3_sub)) (cp3.1.trans sc3_sub))
        (a4.1.trans s4_sub)) (cp4.1.trans sc4_sub)) sn4_sub,
      ⟨⟨⟨⟨⟨⟨a1.2, a2.2⟩, a3.2⟩, cp3.2⟩, a4.2⟩, cp4.2⟩, notRegister_phys c4⟩⟩
  · rw [show tm977PrefixRev src work46 =
        notRegister c4 ++ copyRegister none (v4.drop 4) c4 ++ eraseOopPad false (v3.take 10) c3 w4 ++
        copyRegister none (v3.drop 6) c3 ++ eraseOopPad false (v2.take 8) (v2.drop 8) w3 ++
        eraseOopPad false (v1.take 5) (v1.drop 11) w2 ++ eraseOopPad false (src.take 1) (src.drop 15) w1 from rfl]
    simp only [wires_append, gatePhysical_append]
    exact ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset sn4_sub (cp4.1.trans sc4_sub)) (e4.1.trans s4_sub)) (cp3.1.trans sc3_sub))
        (e3.1.trans s3_sub)) (e2.1.trans s2_sub)) (e1.1.trans s1_sub),
      ⟨⟨⟨⟨⟨⟨notRegister_phys c4, cp4.2⟩, e4.2⟩, cp3.2⟩, e3.2⟩, e2.2⟩, e1.2⟩⟩

theorem truncMulInv977Opt_props (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup) :
    ECDSAAdd.wires (truncMulInv977Opt src dst work46) ⊆ (src ++ dst ++ work46).toFinset ∧
    GatePhysical (truncMulInv977Opt src dst work46) := by
  have hp := tm977Prefix_props src dst work46 hs hd hw hnd
  have hsn := tm977_slice_nodup src dst work46 hs hd hw hnd
  have hms := tm977_mem_sub src dst work46
  set v4 := tm977V4 src work46
  set c4 := work46.drop 34
  have hv4 : v4.length = 16 := by simp [v4, tm977V4, hs, hw]
  have o5 := oop_conds_of_nodup (by simp [hv4, c4, hw]) hsn.2.2.2.2.2.2.2.2.1
  have hcp := copyRegister_props_none (v4.take 4) (dst.take 4) (by simp [hv4, hd]) hsn.2.2.2.2.2.2.2.1
  have ha := addOopPad_props false (v4.take 12) c4 (dst.drop 4) (by simp [hv4, c4, hw]) (by simp [hd, c4, hw]) (Or.inl (by simp [c4, hw])) o5.1 o5.2.1 o5.2.2.1 o5.2.2.2
  have s_cp : (v4.take 4 ++ dst.take 4).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hms.2.2.2 u (List.mem_of_mem_take h)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take h)))
  have s_ha : (v4.take 12 ++ c4 ++ dst.drop 4).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hms.2.2.2 u (List.mem_of_mem_take h')
        · exact List.mem_append_right _ (List.mem_of_mem_drop h')
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop h)))
  have s_hn : ECDSAAdd.wires (notRegister (dst.drop 4)) ⊆ (src ++ dst ++ work46).toFinset :=
    (notRegister_wires_sub _).trans (list_sub_toFinset (fun u hu => List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop hu))))
  unfold truncMulInv977Opt; dsimp only
  exact conj_props _ _ _ _ hp.1 (conj_props _ _ _ _ ⟨hcp.1.trans s_cp, hcp.2⟩ ⟨ha.1.trans s_ha, ha.2⟩ ⟨s_hn, notRegister_phys _⟩) hp.2

theorem truncMulInv977InvOpt_props (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup) :
    ECDSAAdd.wires (truncMulInv977InvOpt src dst work46) ⊆ (src ++ dst ++ work46).toFinset ∧
    GatePhysical (truncMulInv977InvOpt src dst work46) := by
  have hp := tm977Prefix_props src dst work46 hs hd hw hnd
  have hsn := tm977_slice_nodup src dst work46 hs hd hw hnd
  have hms := tm977_mem_sub src dst work46
  set v4 := tm977V4 src work46
  set c4 := work46.drop 34
  have hv4 : v4.length = 16 := by simp [v4, tm977V4, hs, hw]
  have o5 := oop_conds_of_nodup (by simp [hv4, c4, hw]) hsn.2.2.2.2.2.2.2.2.1
  have hcp := copyRegister_props_none (v4.take 4) (dst.take 4) (by simp [hv4, hd]) hsn.2.2.2.2.2.2.2.1
  have he := eraseOopPad_props false (v4.take 12) c4 (dst.drop 4) (by simp [hv4, c4, hw]) (by simp [hd, c4, hw]) (Or.inl (by simp [c4, hw])) o5.1 o5.2.1 o5.2.2.1 o5.2.2.2
  have s_cp : (v4.take 4 ++ dst.take 4).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hms.2.2.2 u (List.mem_of_mem_take h)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take h)))
  have s_he : (v4.take 12 ++ c4 ++ dst.drop 4).toFinset ⊆ (src ++ dst ++ work46).toFinset :=
    list_sub_toFinset (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hms.2.2.2 u (List.mem_of_mem_take h')
        · exact List.mem_append_right _ (List.mem_of_mem_drop h')
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop h)))
  have s_hn : ECDSAAdd.wires (notRegister (dst.drop 4)) ⊆ (src ++ dst ++ work46).toFinset :=
    (notRegister_wires_sub _).trans (list_sub_toFinset (fun u hu => List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop hu))))
  unfold truncMulInv977InvOpt; dsimp only
  exact conj_props _ _ _ _ hp.1 (conj_props _ _ _ _ ⟨s_hn, notRegister_phys _⟩ ⟨he.1.trans s_he, he.2⟩ ⟨hcp.1.trans s_cp, hcp.2⟩) hp.2

private theorem tm977Prefix_eval_and_conj (src dst work46 : List Wire) (body : Program)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup)
    (s : State) (m : List Bool) (hw0 : ∀ u ∈ work46, s.basis u = false)
    (hbody : (∀ u, u ∉ work46 → (run (tm977PrefixFwd src work46) [] s).basis u = s.basis u) →
      regValue (tm977V4 src work46) (run (tm977PrefixFwd src work46) [] s).basis = (51521 * regValue src s.basis) % 65536 →
      regValue (work46.drop 34) (run (tm977PrefixFwd src work46) [] s).basis = 4095 - (regValue (tm977V4 src work46) (run (tm977PrefixFwd src work46) [] s).basis) / 16 →
      ∀ mB : List Bool,
        let sP := run (tm977PrefixFwd src work46) [] s
        let outB := run body mB sP
        outB.phase = sP.phase ∧ ∀ u, u ∉ dst → outB.basis u = sP.basis u) :
    let sP := run (tm977PrefixFwd src work46) [] s
    let v4 := tm977V4 src work46
    let c4 := work46.drop 34
    let out := run (tm977PrefixFwd src work46 ++ body ++ tm977PrefixRev src work46) m s
    (∀ u, u ∉ work46 → sP.basis u = s.basis u) ∧
    regValue v4 sP.basis = (51521 * regValue src s.basis) % 65536 ∧
    regValue c4 sP.basis = 4095 - (regValue v4 sP.basis) / 16 ∧
    ∃ mB : List Bool,
      out.phase = s.phase ∧
      (∀ u, u ∉ dst → out.basis u = s.basis u) ∧
      (∀ u ∈ dst, out.basis u = (run body mB sP).basis u) := by
  have hsn := tm977_slice_nodup src dst work46 hs hd hw hnd
  have hcnt := List.nodup_iff_count.mp hnd
  have hdisj_d_sw : ∀ u ∈ dst, u ∉ src ++ work46 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
  set w1 := work46.take 1
  set w2 := (work46.drop 1).take 5
  set w3 := (work46.drop 6).take 8
  set c3 := (work46.drop 14).take 10
  set w4 := (work46.drop 24).take 10
  set c4 := work46.drop 34
  set v1 := src.take 15 ++ w1
  set v2 := v1.take 11 ++ w2
  set v3 := v2.take 8 ++ w3
  set v4 := v3.take 6 ++ w4
  have hv1 : v1.length = 16 := by simp [v1, w1, hs, hw]
  have hv2 : v2.length = 16 := by simp [v2, w2, hv1, hw]
  have hv3 : v3.length = 16 := by simp [v3, w3, hv2, hw]
  have hv4 : v4.length = 16 := by simp [v4, w4, hv3, hw]
  have hw_sp : work46 = w1 ++ w2 ++ w3 ++ c3 ++ w4 ++ c4 := by
    have a1 := (List.take_append_drop 1 work46).symm
    have a2 : work46.drop 1 = w2 ++ work46.drop 6 := by simpa [w2, List.drop_drop] using (List.take_append_drop 5 (work46.drop 1)).symm
    have a3 : work46.drop 6 = w3 ++ work46.drop 14 := by simpa [w3, List.drop_drop] using (List.take_append_drop 8 (work46.drop 6)).symm
    have a4 : work46.drop 14 = c3 ++ work46.drop 24 := by simpa [c3, List.drop_drop] using (List.take_append_drop 10 (work46.drop 14)).symm
    have a5 : work46.drop 24 = w4 ++ c4 := by simpa [w4, c4, List.drop_drop] using (List.take_append_drop 10 (work46.drop 24)).symm
    simp only [List.append_assoc]; rw [← a5, ← a4, ← a3, ← a2, ← a1]
  have hcnt_w := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have o1 := oop_conds_of_nodup (by simp [hs]) hsn.1
  have o2 := oop_conds_of_nodup (by simp [v1, w1, hs, hw]) hsn.2.1
  have o3 := oop_conds_of_nodup (by simp [v2, v1, w2, w1, hs, hw]) hsn.2.2.1
  have o4 := oop_conds_of_nodup (by simp [c3, v3, v2, v1, w3, w2, w1, hs, hw]) hsn.2.2.2.2.1
  set p1 := addOopPad false (src.take 1) (src.drop 15) w1
  set p2 := addOopPad false (v1.take 5) (v1.drop 11) w2
  set p3 := addOopPad false (v2.take 8) (v2.drop 8) w3
  set p4 := copyRegister none (v3.drop 6) c3
  set p5 := addOopPad false (v3.take 10) c3 w4
  set p6 := copyRegister none (v4.drop 4) c4
  set p7 := notRegister c4
  set r7 := notRegister c4
  set r6 := copyRegister none (v4.drop 4) c4
  set r5 := eraseOopPad false (v3.take 10) c3 w4
  set r4 := copyRegister none (v3.drop 6) c3
  set r3 := eraseOopPad false (v2.take 8) (v2.drop 8) w3
  set r2 := eraseOopPad false (v1.take 5) (v1.drop 11) w2
  set r1 := eraseOopPad false (src.take 1) (src.drop 15) w1
  set s1 := run p1 [] s
  set s2 := run p2 [] s1
  set s3 := run p3 [] s2
  set s4 := run p4 [] s3
  set s5 := run p5 [] s4
  set s6 := run p6 [] s5
  set s7 := run p7 [] s6
  have hs7_eq : run (tm977PrefixFwd src work46) [] s = s7 := by
    dsimp only [tm977PrefixFwd, w1, w2, w3, c3, w4, c4, v1, v2, v3, v4, s7, s6, s5, s4, s3, s2, s1, p1, p2, p3, p4, p5, p6, p7]
    simp only [run_append, List.take_nil, List.drop_nil]
  have hsw_v1 : ∀ u ∈ v1, u ∈ src ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hsw_v2 : ∀ u ∈ v2, u ∈ src ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hsw_v1 u (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hsw_v3 : ∀ u ∈ v3, u ∈ src ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hsw_v2 u (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hsw_v4 : ∀ u ∈ v4, u ∈ src ++ work46 := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hsw_v3 u (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hc1 := addOopPad_correct false (src.take 1) (src.drop 15) w1 (by simp [hs]) (by simp [w1, hs, hw]) (Or.inl (by simp [hs])) o1.1 o1.2.1 o1.2.2.1 o1.2.2.2 s [] (fun u hu => hw0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  have hs1_rest : ∀ u ∈ w2 ++ w3 ++ c3 ++ w4 ++ c4, s1.basis u = false := fun u hu =>
    (hc1.2.1 u (fun hm => by have := hcnt_w u; have p1' := List.count_pos_iff.mpr hm; have p2' := List.count_pos_iff.mpr hu; simp only [List.count_append] at this p2'; omega)).trans
    (hw0 u (by rw [hw_sp]; simp only [List.mem_append] at hu ⊢; tauto))
  have hc2 := addOopPad_correct false (v1.take 5) (v1.drop 11) w2 (by simp [hv1]) (by simp [w2, hv1, hw]) (Or.inl (by simp [hv1])) o2.1 o2.2.1 o2.2.2.1 o2.2.2.2 s1 [] (fun u hu => hs1_rest u (by simp [List.mem_of_mem_drop hu]))
  have hs2_rest : ∀ u ∈ w3 ++ c3 ++ w4 ++ c4, s2.basis u = false := fun u hu =>
    (hc2.2.1 u (fun hm => by have := hcnt_w u; have p1' := List.count_pos_iff.mpr hm; have p2' := List.count_pos_iff.mpr hu; simp only [List.count_append] at this p2'; omega)).trans
    (hs1_rest u (by simp only [List.mem_append] at hu ⊢; tauto))
  have hc3 := addOopPad_correct false (v2.take 8) (v2.drop 8) w3 (by simp [hv2]) (by simp [w3, hv2, hw]) (Or.inl (by simp [hv2])) o3.1 o3.2.1 o3.2.2.1 o3.2.2.2 s2 [] (fun u hu => hs2_rest u (by simp [List.mem_of_mem_drop hu]))
  have hs3_rest : ∀ u ∈ c3 ++ w4 ++ c4, s3.basis u = false := fun u hu =>
    (hc3.2.1 u (fun hm => by have := hcnt_w u; have p1' := List.count_pos_iff.mpr hm; have p2' := List.count_pos_iff.mpr hu; simp only [List.count_append] at this p2'; omega)).trans
    (hs2_rest u (by simp only [List.mem_append] at hu ⊢; tauto))
  have hcp3 := copyRegister_correct none (v3.drop 6) c3 (by simp [c3, hv3, hw]) hsn.2.2.2.1 (by simp) s3 []
  have hs4_rest : ∀ u ∈ w4 ++ c4, s4.basis u = false := fun u hu =>
    (hcp3.2.1 u (fun hm => by have := hcnt_w u; have p1' := List.count_pos_iff.mpr hm; have p2' := List.count_pos_iff.mpr hu; simp only [List.count_append] at this p2'; omega)).trans
    (hs3_rest u (by simp only [List.mem_append] at hu ⊢; tauto))
  have hc5 := addOopPad_correct false (v3.take 10) c3 w4 (by simp [c3, hv3, hw]) (by simp [w4, c3, hw]) (Or.inl (by simp [c3, hw])) o4.1 o4.2.1 o4.2.2.1 o4.2.2.2 s4 [] (fun u hu => hs4_rest u (List.mem_append_left _ (List.mem_of_mem_drop hu)))
  have hs5_c4 : ∀ u ∈ c4, s5.basis u = false := fun u hu =>
    (hc5.2.1 u (fun hm => by have := hcnt_w u; have p1' := List.count_pos_iff.mpr hm; have p2' := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
    (hs4_rest u (List.mem_append_right _ hu))
  have hcp4 := copyRegister_correct none (v4.drop 4) c4 (by simp [c4, hv4, hw]) hsn.2.2.2.2.2.1 (by simp) s5 []
  have hn4 := notRegister_val c4 hsn.2.2.2.2.2.2.1 s6 []
  have hs7_fr : ∀ u, u ∉ work46 → s7.basis u = s.basis u := fun u hu => by
    rw [hn4.2.1 u (fun h => hu (List.mem_of_mem_drop h)),
        hcp4.2.1 u (fun h => hu (List.mem_of_mem_drop h)),
        hc5.2.1 u (fun h => hu (List.mem_of_mem_drop (List.mem_of_mem_take h))),
        hcp3.2.1 u (fun h => hu (List.mem_of_mem_drop (List.mem_of_mem_take h))),
        hc3.2.1 u (fun h => hu (List.mem_of_mem_drop (List.mem_of_mem_take h))),
        hc2.2.1 u (fun h => hu (List.mem_of_mem_drop (List.mem_of_mem_take h))),
        hc1.2.1 u (fun h => hu (List.mem_of_mem_take h))]
  set X := regValue src s.basis
  have hX_lt : X < 65536 := by have := hs ▸ regValue_lt src s.basis; simpa using this
  have hw1_hd : s.basis (w1.headD 0) = false := by
    cases h : w1 with | nil => have := congrArg List.length h; simp [w1, hw] at this | cons y _ => exact hw0 y (List.mem_of_mem_take (h ▸ List.mem_cons_self))
  have hV1 : regValue v1 s1.basis = (32769 * X) % 65536 := by
    have ht15 : regValue (src.take 15) s1.basis = X % 32768 := by
      rw [regValue_congr _ _ _ (fun u hu => hc1.2.1 u (fun hm => by
        have := hcnt u; have p1' := List.count_pos_iff.mpr (List.mem_of_mem_take hu); have p2' := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
        simp only [List.count_append] at this; omega)), regValue_take_eq src 15 (by omega)]; rfl
    have hw1_v : regValue w1 s1.basis = (X % 2 + X / 32768) % 2 := by
      have hr := hc1.2.2
      rw [regValue_take_eq src 1 (by omega), regValue_drop_eq src 15 (by omega), hw1_hd, Bool.toNat_false, Nat.add_zero, show w1.length = 1 by simp [w1, hw]] at hr
      simpa using hr
    simp only [v1, regValue_append, show (src.take 15).length = 15 by simp [hs], ht15, hw1_v]; omega
  set V1 := regValue v1 s1.basis
  have hV1_lt : V1 < 65536 := by rw [hV1]; exact Nat.mod_lt _ (by decide)
  have hw2_hd : s1.basis (w2.headD 0) = false := by
    cases h : w2 with | nil => have := congrArg List.length h; simp [w2, hw] at this | cons y _ => exact hs1_rest y (by simp [h])
  have hV2 : regValue v2 s2.basis = (2049 * V1) % 65536 := by
    have ht11 : regValue (v1.take 11) s2.basis = V1 % 2048 := by
      rw [regValue_congr _ _ _ (fun u hu => hc2.2.1 u (fun hm => by
        rcases List.mem_append.mp (List.mem_of_mem_take hu) with h' | h'
        · have := hcnt u; have p1' := List.count_pos_iff.mpr (List.mem_of_mem_take h'); have p2' := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
          simp only [List.count_append] at this; omega
        · have := hcnt_w u; have p1' := List.count_pos_iff.mpr h'; have p2' := List.count_pos_iff.mpr hm
          simp only [List.count_append] at this; omega)), regValue_take_eq v1 11 (by omega)]; rfl
    have hw2_v : regValue w2 s2.basis = (V1 % 32 + V1 / 2048) % 32 := by
      have hr := hc2.2.2
      rw [regValue_take_eq v1 5 (by omega), regValue_drop_eq v1 11 (by omega), hw2_hd, Bool.toNat_false, Nat.add_zero, show w2.length = 5 by simp [w2, hw]] at hr
      simpa using hr
    simp only [v2, regValue_append, show (v1.take 11).length = 11 by simp [hv1], ht11, hw2_v]; omega
  set V2 := regValue v2 s2.basis
  have hV2_lt : V2 < 65536 := by rw [hV2]; exact Nat.mod_lt _ (by decide)
  have hw3_hd : s2.basis (w3.headD 0) = false := by
    cases h : w3 with | nil => have := congrArg List.length h; simp [w3, hw] at this | cons y _ => exact hs2_rest y (by simp [h])
  have hV3 : regValue v3 s3.basis = (257 * V2) % 65536 := by
    have ht8 : regValue (v2.take 8) s3.basis = V2 % 256 := by
      rw [regValue_congr _ _ _ (fun u hu => hc3.2.1 u (fun hm => o3.1 u hu hm)), regValue_take_eq v2 8 (by omega)]; rfl
    have hw3_v : regValue w3 s3.basis = (V2 % 256 + V2 / 256) % 256 := by
      have hr := hc3.2.2
      rw [regValue_take_eq v2 8 (by omega), regValue_drop_eq v2 8 (by omega), hw3_hd, Bool.toNat_false, Nat.add_zero, show w3.length = 8 by simp [w3, hw]] at hr
      simpa using hr
    simp only [v3, regValue_append, show (v2.take 8).length = 8 by simp [hv2], ht8, hw3_v]; omega
  set V3 := regValue v3 s3.basis
  have hV3_lt : V3 < 65536 := by rw [hV3]; exact Nat.mod_lt _ (by decide)
  have hv3_not_c3w4c4 : ∀ u ∈ v3, u ∉ c3 ++ w4 ++ c4 := fun u hu hm => by
    have hm1 : u ∈ src ++ w1 ++ w2 ++ w3 := by
      rcases List.mem_append.mp hu with h1 | h1
      · rcases List.mem_append.mp (List.mem_of_mem_take h1) with h2 | h2
        · rcases List.mem_append.mp (List.mem_of_mem_take h2) with h3 | h3
          · simp [List.mem_of_mem_take h3]
          · simp [h3]
        · simp [h2]
      · simp [h1]
    have := hcnt_w u; have p1' := List.count_pos_iff.mpr hm1; have p2' := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this p1' p2'; omega
  have hw4_hd : s4.basis (w4.headD 0) = false := by
    cases h : w4 with | nil => have := congrArg List.length h; simp [w4, hw] at this | cons y _ => exact hs4_rest y (List.mem_append_left _ (h ▸ List.mem_cons_self))
  have hV4_s5 : regValue v4 s5.basis = (65 * V3) % 65536 := by
    have hc3_v : regValue c3 s4.basis = V3 / 64 := by
      rw [hcp3.2.2, (regValue_zero c3 s3.basis).mpr (fun u hu => hs3_rest u (by simp [hu])), copyValue, Nat.zero_xor, regValue_drop_eq v3 6 (by omega)]; rfl
    have ht10_4 : regValue (v3.take 10) s4.basis = V3 % 1024 := by
      rw [regValue_congr _ _ _ (fun u hu => hcp3.2.1 u (fun hm => hv3_not_c3w4c4 u (List.mem_of_mem_take hu) (by simp [hm]))), regValue_take_eq v3 10 (by omega)]; rfl
    have ht6_5 : regValue (v3.take 6) s5.basis = V3 % 64 := by
      rw [regValue_congr _ _ _ (fun u hu => (hc5.2.1 u (fun hm => hv3_not_c3w4c4 u (List.mem_of_mem_take hu) (by simp [hm]))).trans
        (hcp3.2.1 u (fun hm => hv3_not_c3w4c4 u (List.mem_of_mem_take hu) (by simp [hm])))), regValue_take_eq v3 6 (by omega)]; rfl
    have hw4_v : regValue w4 s5.basis = (V3 % 1024 + V3 / 64) % 1024 := by
      have hr := hc5.2.2
      rw [ht10_4, hc3_v, hw4_hd, Bool.toNat_false, Nat.add_zero, show w4.length = 10 by simp [w4, hw]] at hr
      simpa using hr
    simp only [v4, regValue_append, show (v3.take 6).length = 6 by simp [hv3], ht6_5, hw4_v]; omega
  have hv4_not_c4 : ∀ u ∈ v4, u ∉ c4 := fun u hu hm => by
    rcases List.mem_append.mp hu with h1 | h1
    · exact hv3_not_c3w4c4 u (List.mem_of_mem_take h1) (by simp [hm])
    · have := hcnt_w u; have p1' := List.count_pos_iff.mpr h1; have p2' := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega
  have hV4_s7 : regValue v4 s7.basis = regValue v4 s5.basis :=
    regValue_congr _ _ _ (fun u hu => (hn4.2.1 u (hv4_not_c4 u hu)).trans (hcp4.2.1 u (hv4_not_c4 u hu)))
  have hC4_s7 : regValue c4 s7.basis = 4095 - (regValue v4 s7.basis) / 16 := by
    have hc4_s6 : regValue c4 s6.basis = (regValue v4 s5.basis) / 16 := by
      rw [hcp4.2.2, (regValue_zero c4 s5.basis).mpr hs5_c4, copyValue, Nat.zero_xor, regValue_drop_eq v4 4 (by omega)]; rfl
    rw [hn4.2.2, show c4.length = 12 by simp [c4, hw], hc4_s6, hV4_s7]; rfl
  have hchain : ∀ a b c : Nat, (c * ((b * a) % 65536)) % 65536 = ((c * b % 65536) * a) % 65536 := fun a b c => by
    calc (c * ((b * a) % 65536)) % 65536 = (c * (b * a)) % 65536 := Nat.mul_mod_mod _ _ _
      _ = ((c * b) * a) % 65536 := by rw [Nat.mul_assoc]
      _ = ((c * b % 65536) * a) % 65536 := (Nat.mod_mul_mod _ _ _).symm
  have hV4_closed : regValue v4 s7.basis = (51521 * X) % 65536 := by
    rw [hV4_s7, hV4_s5, hV3, hV2, hV1, hchain, hchain, hchain]
  have hrew : tm977PrefixFwd src work46 ++ body ++ tm977PrefixRev src work46 =
      p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ body ++ r7) ++ r6) ++ r5) ++ r4) ++ r3) ++ r2) ++ r1 := by
    dsimp only [tm977PrefixFwd, tm977PrefixRev, w1, w2, w3, c3, w4, c4, v1, v2, v3, v4,
      p1, p2, p3, p4, p5, p6, p7, r1, r2, r3, r4, r5, r6, r7]
    simp only [List.append_assoc]
  have hd_disj7 : ∀ u ∈ dst, u ∉ c4 := fun u hu hm => hdisj_d_sw u hu (List.mem_append_right _ (List.mem_of_mem_drop hm))
  have hd_disj6 : ∀ u ∈ dst, u ∉ v4.drop 4 ++ c4 := fun u hu hm => hdisj_d_sw u hu (by
    rcases List.mem_append.mp hm with h | h
    · exact hsw_v4 u (List.mem_of_mem_drop h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop h))
  have hd_disj5 : ∀ u ∈ dst, u ∉ v3.take 10 ++ c3 ++ w4 := fun u hu hm => hdisj_d_sw u hu (by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hsw_v3 u (List.mem_of_mem_take h')
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have hd_disj4 : ∀ u ∈ dst, u ∉ v3.drop 6 ++ c3 := fun u hu hm => hdisj_d_sw u hu (by
    rcases List.mem_append.mp hm with h | h
    · exact hsw_v3 u (List.mem_of_mem_drop h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have hd_disj3 : ∀ u ∈ dst, u ∉ v2.take 8 ++ v2.drop 8 ++ w3 := fun u hu hm => hdisj_d_sw u hu (by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hsw_v2 u (List.mem_of_mem_take h')
      · exact hsw_v2 u (List.mem_of_mem_drop h')
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have hd_disj2 : ∀ u ∈ dst, u ∉ v1.take 5 ++ v1.drop 11 ++ w2 := fun u hu hm => hdisj_d_sw u hu (by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hsw_v1 u (List.mem_of_mem_take h')
      · exact hsw_v1 u (List.mem_of_mem_drop h')
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have hd_disj1 : ∀ u ∈ dst, u ∉ src.take 1 ++ src.drop 15 ++ w1 := fun u hu hm => hdisj_d_sw u hu (by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact List.mem_append_left _ (List.mem_of_mem_take h')
      · exact List.mem_append_left _ (List.mem_of_mem_drop h')
    · exact List.mem_append_right _ (List.mem_of_mem_take h))
  have hbody' := hbody (by rw [hs7_eq]; exact hs7_fr) (by rw [hs7_eq]; exact hV4_closed) (by rw [hs7_eq]; exact hC4_s7)
  have hb7 : ∀ mB, (let outB := run body mB s7; outB.phase = s7.phase ∧ ∀ u, u ∉ dst → outB.basis u = s7.basis u) := by
    intro mB; simpa only [hs7_eq] using hbody' mB
  have l7 := fun m6 => conj_not_bMod c4 body dst hsn.2.2.2.2.2.2.1 hd_disj7 s6 m6 hb7
  have l6 := fun m5 => conj_copy_bMod (v4.drop 4) c4 (p7 ++ body ++ r7) dst (by simp [c4, hv4, hw]) hsn.2.2.2.2.2.1 hd_disj6 s5 m5 hs5_c4
    (fun m6 => ⟨(l7 m6).choose_spec.1, (l7 m6).choose_spec.2.1⟩)
  have l5 := fun m4 => conj_addOop_bMod false (v3.take 10) c3 w4 (p6 ++ (p7 ++ body ++ r7) ++ r6) dst
    (by simp [c3, hv3, hw]) (by simp [w4, c3, hw]) (Or.inl (by simp [c3, hw])) o4.1 o4.2.1 o4.2.2.1 o4.2.2.2 hd_disj5 s4 m4
    (fun u hu => hs4_rest u (List.mem_append_left _ (List.mem_of_mem_drop hu)))
    (fun m5 => ⟨(l6 m5).choose_spec.1, (l6 m5).choose_spec.2.1⟩)
  have l4 := fun m3 => conj_copy_bMod (v3.drop 6) c3 (p5 ++ (p6 ++ (p7 ++ body ++ r7) ++ r6) ++ r5) dst
    (by simp [c3, hv3, hw]) hsn.2.2.2.1 hd_disj4 s3 m3 (fun u hu => hs3_rest u (by simp [hu]))
    (fun m4 => ⟨(l5 m4).choose_spec.1, (l5 m4).choose_spec.2.1⟩)
  have l3 := fun m2 => conj_addOop_bMod false (v2.take 8) (v2.drop 8) w3 (p4 ++ (p5 ++ (p6 ++ (p7 ++ body ++ r7) ++ r6) ++ r5) ++ r4) dst
    (by simp [hv2]) (by simp [w3, hv2, hw]) (Or.inl (by simp [hv2])) o3.1 o3.2.1 o3.2.2.1 o3.2.2.2 hd_disj3 s2 m2
    (fun u hu => hs2_rest u (by simp [List.mem_of_mem_drop hu]))
    (fun m3 => ⟨(l4 m3).choose_spec.1, (l4 m3).choose_spec.2.1⟩)
  have l2 := fun m1 => conj_addOop_bMod false (v1.take 5) (v1.drop 11) w2 (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ body ++ r7) ++ r6) ++ r5) ++ r4) ++ r3) dst
    (by simp [hv1]) (by simp [w2, hv1, hw]) (Or.inl (by simp [hv1])) o2.1 o2.2.1 o2.2.2.1 o2.2.2.2 hd_disj2 s1 m1
    (fun u hu => hs1_rest u (by simp [List.mem_of_mem_drop hu]))
    (fun m2 => ⟨(l3 m2).choose_spec.1, (l3 m2).choose_spec.2.1⟩)
  have l1 := conj_addOop_bMod false (src.take 1) (src.drop 15) w1
    (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ body ++ r7) ++ r6) ++ r5) ++ r4) ++ r3) ++ r2) dst
    (by simp [hs]) (by simp [w1, hs, hw]) (Or.inl (by simp [hs])) o1.1 o1.2.1 o1.2.2.1 o1.2.2.2 hd_disj1 s m
    (fun u hu => hw0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hd1⟩
  rcases l2 m1 with ⟨m2, _, _, hd2⟩
  rcases l3 m2 with ⟨m3, _, _, hd3⟩
  rcases l4 m3 with ⟨m4, _, _, hd4⟩
  rcases l5 m4 with ⟨m5, _, _, hd5⟩
  rcases l6 m5 with ⟨m6, _, _, hd6⟩
  rcases l7 m6 with ⟨mB, _, _, hd7⟩
  refine ⟨by rw [hs7_eq]; exact hs7_fr, by rw [hs7_eq]; exact hV4_closed, by rw [hs7_eq]; exact hC4_s7,
    mB, ?_, ?_, ?_⟩
  · rw [hrew]; exact hp_out
  · intro u hu; rw [hrew]; exact hfr_out u hu
  · intro u hu; rw [hrew, hd1 u hu, hd2 u hu, hd3 u hu, hd4 u hu, hd5 u hu, hd6 u hu, hd7 u hu, hs7_eq]

theorem truncMulInv977Opt_correct (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup)
    (s : State) (m : List Bool)
    (hd0 : ∀ u ∈ dst, s.basis u = false) (hw0 : ∀ u ∈ work46, s.basis u = false) :
    let out := run (truncMulInv977Opt src dst work46) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ dst → out.basis u = s.basis u) ∧
    regValue dst out.basis = (inv977_16 * regValue src s.basis) % 2 ^ 16 := by
  have hsn := tm977_slice_nodup src dst work46 hs hd hw hnd
  have hcnt := List.nodup_iff_count.mp hnd
  have hd_nd : dst.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hd_sp : dst = dst.take 4 ++ dst.drop 4 := (List.take_append_drop 4 dst).symm
  have hdisj_d4 : ∀ u ∈ dst.take 4, u ∉ dst.drop 4 := fun u hu hm => by
    have := List.nodup_iff_count.mp (hd_sp ▸ hd_nd) u
    have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_d_w : ∀ u ∈ dst, u ∉ work46 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  set v4 := tm977V4 src work46
  set c4 := work46.drop 34
  have hv4 : v4.length = 16 := by simp [v4, tm977V4, hs, hw]
  have o5 := oop_conds_of_nodup (by simp [hv4, c4, hw]) hsn.2.2.2.2.2.2.2.2.1
  have hdisj_v12_dt4 : ∀ u ∈ v4.take 12, u ∉ dst.take 4 := fun u hu hm => by
    have := List.nodup_iff_count.mp hsn.2.2.2.2.2.2.2.2.1 u
    have hm_d : u ∈ dst := List.mem_of_mem_take hm
    have hm_v4 := (tm977_mem_sub src dst work46).2.2.2 u (List.mem_of_mem_take hu)
    -- simpler: v4 ⊆ src ++ work46, disjoint from dst!
    have hsw : u ∈ src ++ work46 := by
      dsimp only [v4, tm977V4] at hu
      rcases List.mem_append.mp (List.mem_of_mem_take hu) with k | k
      · rcases List.mem_append.mp (List.mem_of_mem_take k) with k1 | k1
        · rcases List.mem_append.mp (List.mem_of_mem_take k1) with k2 | k2
          · rcases List.mem_append.mp (List.mem_of_mem_take k2) with k3 | k3
            · exact List.mem_append_left _ (List.mem_of_mem_take k3)
            · exact List.mem_append_right _ (List.mem_of_mem_take k3)
          · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take k2))
        · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take k1))
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take k))
    have hc_all := hcnt u; have p2 := List.count_pos_iff.mpr hm_d
    rcases List.mem_append.mp hsw with hs' | hw' <;>
      (have p1 := List.count_pos_iff.mpr ‹_›; simp only [List.count_append] at hc_all; omega)
  set body := copyRegister none (v4.take 4) (dst.take 4) ++
    addOopPad false (v4.take 12) c4 (dst.drop 4) ++ notRegister (dst.drop 4)
  have hbody_fr : ∀ (st : State) (mB : List Bool),
      (∀ u ∈ dst, st.basis u = false) →
      let outB := run body mB st
      outB.phase = st.phase ∧
      (∀ u, u ∉ dst → outB.basis u = st.basis u) ∧
      regValue dst outB.basis =
        regValue v4 st.basis % 16 + 16 * (4095 - ((regValue v4 st.basis % 4096 + regValue c4 st.basis) % 4096)) := by
    intro st mB hst0
    obtain ⟨m1, m2, m3, hmB⟩ := run_append3
      (copyRegister none (v4.take 4) (dst.take 4)) (addOopPad false (v4.take 12) c4 (dst.drop 4)) (notRegister (dst.drop 4)) mB st
    dsimp only [body]; rw [hmB]
    set b1 := run (copyRegister none (v4.take 4) (dst.take 4)) m1 st
    have k1 := copyRegister_correct none (v4.take 4) (dst.take 4) (by simp [hv4, hd]) hsn.2.2.2.2.2.2.2.1 (by simp) st m1
    have hb1_d4 : ∀ u ∈ dst.drop 4, b1.basis u = false := fun u hu =>
      (k1.2.1 u (fun hm => hdisj_d4 u hm hu)).trans (hst0 u (List.mem_of_mem_drop hu))
    set b2 := run (addOopPad false (v4.take 12) c4 (dst.drop 4)) m2 b1
    have k2 := addOopPad_correct false (v4.take 12) c4 (dst.drop 4) (by simp [hv4, c4, hw]) (by simp [hd, c4, hw]) (Or.inl (by simp [c4, hw]))
      o5.1 o5.2.1 o5.2.2.1 o5.2.2.2 b1 m2 (fun u hu => hb1_d4 u (List.mem_of_mem_drop hu))
    set b3 := run (notRegister (dst.drop 4)) m3 b2
    have k3 := notRegister_val (dst.drop 4) hsn.2.2.2.2.2.2.2.2.2 b2 m3
    have hd4_hd : b1.basis ((dst.drop 4).headD 0) = false := by
      cases h : dst.drop 4 with | nil => have := congrArg List.length h; simp [hd] at this | cons y _ => exact hb1_d4 y (h ▸ List.mem_cons_self)
    have hlo : regValue (dst.take 4) b3.basis = regValue v4 st.basis % 16 := by
      have heq : regValue (dst.take 4) b3.basis = regValue (dst.take 4) b1.basis :=
        regValue_congr _ _ _ (fun u hu => (k3.2.1 u (hdisj_d4 u hu)).trans (k2.2.1 u (hdisj_d4 u hu)))
      rw [heq, k1.2.2, (regValue_zero (dst.take 4) st.basis).mpr (fun u hu => hst0 u (List.mem_of_mem_take hu)),
          copyValue, Nat.zero_xor, regValue_take_eq v4 4 (by omega)]; rfl
    have hhi : regValue (dst.drop 4) b3.basis = 4095 - ((regValue v4 st.basis % 4096 + regValue c4 st.basis) % 4096) := by
      have hv12 : regValue (v4.take 12) b1.basis = regValue v4 st.basis % 4096 := by
        rw [regValue_congr _ _ _ (fun u hu => k1.2.1 u (hdisj_v12_dt4 u hu)), regValue_take_eq v4 12 (by omega)]; rfl
      have hc4_b1 : regValue c4 b1.basis = regValue c4 st.basis :=
        regValue_congr _ _ _ (fun u hu => k1.2.1 u (fun hm => hdisj_d_w u (List.mem_of_mem_take hm) (List.mem_of_mem_drop hu)))
      rw [k3.2.2, k2.2.2, hv12, hc4_b1, hd4_hd, Bool.toNat_false, Nat.add_zero, show (dst.drop 4).length = 12 by simp [hd]]; rfl
    refine ⟨k3.1.trans (k2.1.trans k1.1), fun u hu => ?_, ?_⟩
    · rw [k3.2.1 u (fun h => hu (List.mem_of_mem_drop h)), k2.2.1 u (fun h => hu (List.mem_of_mem_drop h)),
          k1.2.1 u (fun h => hu (List.mem_of_mem_take h))]
    · conv_lhs => rw [hd_sp]
      rw [regValue_append, show (dst.take 4).length = 4 by simp [hd], hlo, hhi]; rfl
  have hmain := tm977Prefix_eval_and_conj src dst work46 body hs hd hw hnd s m hw0 (fun hsP_fr _ _ mB => by
    have hsP_d0 : ∀ u ∈ dst, (run (tm977PrefixFwd src work46) [] s).basis u = false := fun u hu =>
      (hsP_fr u (hdisj_d_w u hu)).trans (hd0 u hu)
    have hbf := hbody_fr (run (tm977PrefixFwd src work46) [] s) mB hsP_d0
    exact ⟨hbf.1, hbf.2.1⟩)
  rcases hmain with ⟨hsP_fr, hV4_eq, hC4_eq, mB, hp_out, hfr_out, hd_out⟩
  have hsP_d0 : ∀ u ∈ dst, (run (tm977PrefixFwd src work46) [] s).basis u = false := fun u hu =>
    (hsP_fr u (hdisj_d_w u hu)).trans (hd0 u hu)
  have hbf := hbody_fr (run (tm977PrefixFwd src work46) [] s) mB hsP_d0
  refine ⟨hp_out, hfr_out, ?_⟩
  have hreg_eq : regValue dst (run (truncMulInv977Opt src dst work46) m s).basis =
      regValue dst (run body mB (run (tm977PrefixFwd src work46) [] s)).basis :=
    regValue_congr _ _ _ hd_out
  rw [hreg_eq, hbf.2.2, hC4_eq]
  set V4 := regValue v4 (run (tm977PrefixFwd src work46) [] s).basis
  have hV4_lt : V4 < 65536 := by rw [hV4_eq]; exact Nat.mod_lt _ (by decide)
  have hstep5 : V4 % 16 + 16 * (4095 - ((V4 % 4096 + (4095 - V4 / 16)) % 4096)) = (65521 * V4) % 65536 := by omega
  rw [hstep5, hV4_eq]
  have hmul : (65521 * ((51521 * regValue src s.basis) % 65536)) % 65536 = (13617 * regValue src s.basis) % 65536 := by
    calc (65521 * ((51521 * regValue src s.basis) % 65536)) % 65536
        = (65521 * (51521 * regValue src s.basis)) % 65536 := Nat.mul_mod_mod _ _ _
      _ = ((65521 * 51521) * regValue src s.basis) % 65536 := by rw [Nat.mul_assoc]
      _ = ((65521 * 51521 % 65536) * regValue src s.basis) % 65536 := (Nat.mod_mul_mod _ _ _).symm
      _ = (13617 * regValue src s.basis) % 65536 := rfl
  simpa [inv977_16] using hmul

theorem truncMulInv977InvOpt_correct (src dst work46 : List Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hw : work46.length = 46)
    (hnd : (src ++ dst ++ work46).Nodup)
    (s : State) (m : List Bool)
    (hw0 : ∀ u ∈ work46, s.basis u = false)
    (hd_val : regValue dst s.basis = (inv977_16 * regValue src s.basis) % 2 ^ 16) :
    let out := run (truncMulInv977InvOpt src dst work46) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ dst → out.basis u = s.basis u) ∧
    (∀ u ∈ dst, out.basis u = false) := by
  have hsn := tm977_slice_nodup src dst work46 hs hd hw hnd
  have hcnt := List.nodup_iff_count.mp hnd
  have hd_nd : dst.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hd_sp : dst = dst.take 4 ++ dst.drop 4 := (List.take_append_drop 4 dst).symm
  have hdisj_d4 : ∀ u ∈ dst.take 4, u ∉ dst.drop 4 := fun u hu hm => by
    have := List.nodup_iff_count.mp (hd_sp ▸ hd_nd) u
    have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_d_w : ∀ u ∈ dst, u ∉ work46 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  set v4 := tm977V4 src work46
  set c4 := work46.drop 34
  have hv4 : v4.length = 16 := by simp [v4, tm977V4, hs, hw]
  have o5 := oop_conds_of_nodup (by simp [hv4, c4, hw]) hsn.2.2.2.2.2.2.2.2.1
  set body := notRegister (dst.drop 4) ++
    eraseOopPad false (v4.take 12) c4 (dst.drop 4) ++ copyRegister none (v4.take 4) (dst.take 4)
  have hbody_run : ∀ (st : State) (mB : List Bool),
      regValue v4 st.basis = (51521 * regValue src s.basis) % 65536 →
      regValue c4 st.basis = 4095 - (regValue v4 st.basis) / 16 →
      regValue dst st.basis = (inv977_16 * regValue src s.basis) % 2 ^ 16 →
      let outB := run body mB st
      outB.phase = st.phase ∧
      (∀ u, u ∉ dst → outB.basis u = st.basis u) ∧
      (∀ u ∈ dst, outB.basis u = false) := by
    intro st mB hV4_eq hC4_eq hdst_st
    obtain ⟨m1, m2, m3, hmB⟩ := run_append3
      (notRegister (dst.drop 4)) (eraseOopPad false (v4.take 12) c4 (dst.drop 4))
      (copyRegister none (v4.take 4) (dst.take 4)) mB st
    dsimp only [body]; rw [hmB]
    set V4 := regValue v4 st.basis
    have hV4_lt : V4 < 65536 := by rw [hV4_eq]; exact Nat.mod_lt _ (by decide)
    have hdst_V4 : regValue dst st.basis = V4 % 16 + 16 * (4095 - ((V4 % 4096 + (4095 - V4 / 16)) % 4096)) := by
      have hmul : (65521 * ((51521 * regValue src s.basis) % 65536)) % 65536 = (13617 * regValue src s.basis) % 65536 := by
        calc (65521 * ((51521 * regValue src s.basis) % 65536)) % 65536
            = (65521 * (51521 * regValue src s.basis)) % 65536 := Nat.mul_mod_mod _ _ _
          _ = ((65521 * 51521) * regValue src s.basis) % 65536 := by rw [Nat.mul_assoc]
          _ = ((65521 * 51521 % 65536) * regValue src s.basis) % 65536 := (Nat.mod_mul_mod _ _ _).symm
          _ = (13617 * regValue src s.basis) % 65536 := rfl
      have h1 : regValue dst st.basis = (65521 * V4) % 65536 := by
        rw [hV4_eq, hmul]; simpa [inv977_16] using hdst_st
      rw [h1]; omega
    set b1 := run (notRegister (dst.drop 4)) m1 st
    have k1 := notRegister_val (dst.drop 4) hsn.2.2.2.2.2.2.2.2.2 st m1
    have hb1_d4_val : regValue (dst.drop 4) b1.basis = (V4 % 4096 + regValue c4 st.basis) % 4096 := by
      have hd4_st : regValue (dst.drop 4) st.basis = 4095 - ((V4 % 4096 + (4095 - V4 / 16)) % 4096) := by
        rw [regValue_drop_eq dst 4 (by omega), hdst_V4]; omega
      rw [k1.2.2, show (dst.drop 4).length = 12 by simp [hd], hd4_st, hC4_eq]; dsimp only [V4] at *; omega
    let sClean : State := ⟨b1.phase, fun w => if w ∈ dst.drop 4 then false else b1.basis w⟩
    have hc_clean := addOopPad_correct false (v4.take 12) c4 (dst.drop 4)
      (by simp [hv4, c4, hw]) (by simp [hd, c4, hw]) (Or.inl (by simp [c4, hw]))
      o5.1 o5.2.1 o5.2.2.1 o5.2.2.2 sClean []
      (fun u hu => by dsimp only [sClean]; simp [List.mem_of_mem_drop hu])
    have hd4_hd : sClean.basis ((dst.drop 4).headD 0) = false := by
      cases h : dst.drop 4 with
      | nil => have := congrArg List.length h; simp [hd] at this
      | cons y _ => dsimp only [sClean]; simp [h ▸ List.mem_cons_self]
    have hv12_cl : regValue (v4.take 12) sClean.basis = V4 % 4096 := by
      have heq1 : regValue (v4.take 12) sClean.basis = regValue (v4.take 12) b1.basis :=
        regValue_congr _ _ _ (fun u hu => by dsimp only [sClean]; simp [o5.1 u hu])
      have heq2 : regValue (v4.take 12) b1.basis = regValue (v4.take 12) st.basis :=
        regValue_congr _ _ _ (fun u hu => k1.2.1 u (o5.1 u hu))
      rw [heq1, heq2, regValue_take_eq v4 12 (by omega)]; rfl
    have hc4_cl : regValue c4 sClean.basis = regValue c4 st.basis := by
      have heq1 : regValue c4 sClean.basis = regValue c4 b1.basis :=
        regValue_congr _ _ _ (fun u hu => by dsimp only [sClean]; simp [o5.2.1 u hu])
      have heq2 : regValue c4 b1.basis = regValue c4 st.basis :=
        regValue_congr _ _ _ (fun u hu => k1.2.1 u (o5.2.1 u hu))
      exact heq1.trans heq2
    have hadd_val : regValue (dst.drop 4) (run (addOopPad false (v4.take 12) c4 (dst.drop 4)) [] sClean).basis =
        regValue (dst.drop 4) b1.basis := by
      rw [hc_clean.2.2, hv12_cl, hc4_cl, hd4_hd, Bool.toNat_false, Nat.add_zero,
          show (dst.drop 4).length = 12 by simp [hd], hb1_d4_val]; rfl
    have hd4_agree := basis_eq_of_regValue_eq (dst.drop 4) b1.basis
      (run (addOopPad false (v4.take 12) c4 (dst.drop 4)) [] sClean).basis hadd_val.symm
    have k2 := eraseOopPad_roundtrip false (v4.take 12) c4 (dst.drop 4)
      (by simp [hv4, c4, hw]) (by simp [hd, c4, hw]) (Or.inl (by simp [c4, hw]))
      o5.1 o5.2.1 o5.2.2.1 o5.2.2.2 sClean b1 m2
      (fun u hu => by dsimp only [sClean]; simp [List.mem_of_mem_drop hu])
      (fun w hw => by
        rcases List.mem_append.mp hw with hvc | hd4
        · have hnd4 : w ∉ dst.drop 4 := by
            rcases List.mem_append.mp hvc with hv' | hc'
            · exact o5.1 w hv'
            · exact o5.2.1 w hc'
          rw [hc_clean.2.1 w hnd4]; dsimp only [sClean]; simp [hnd4]
        · exact hd4_agree w hd4)
    set b2 := run (eraseOopPad false (v4.take 12) c4 (dst.drop 4)) m2 b1
    set b3 := run (copyRegister none (v4.take 4) (dst.take 4)) m3 b2
    have k3 := copyRegister_correct none (v4.take 4) (dst.take 4) (by simp [hv4, hd]) hsn.2.2.2.2.2.2.2.1 (by simp) b2 m3
    have hb3_dt4_zero : ∀ u ∈ dst.take 4, b3.basis u = false := by
      apply (regValue_zero (dst.take 4) b3.basis).mp
      have hdt4_b2 : regValue (dst.take 4) b2.basis = V4 % 16 := by
        have heq : regValue (dst.take 4) b2.basis = regValue (dst.take 4) st.basis :=
          regValue_congr _ _ _ (fun u hu => (k2.2.2 u (hdisj_d4 u hu)).trans (k1.2.1 u (hdisj_d4 u hu)))
        rw [heq, regValue_take_eq dst 4 (by omega), hdst_V4]; omega
      have hv4_b2 : regValue (v4.take 4) b2.basis = V4 % 16 := by
        have hnd4 : ∀ u ∈ v4.take 4, u ∉ dst.drop 4 := fun u hu =>
          o5.1 u (List.mem_of_mem_take (show u ∈ (v4.take 12).take 4 by rw [List.take_take]; simpa using hu))
        have heq : regValue (v4.take 4) b2.basis = regValue (v4.take 4) st.basis :=
          regValue_congr _ _ _ (fun u hu => (k2.2.2 u (hnd4 u hu)).trans (k1.2.1 u (hnd4 u hu)))
        rw [heq, regValue_take_eq v4 4 (by omega)]; rfl
      rw [k3.2.2, hdt4_b2, hv4_b2, copyValue, Nat.xor_self]
    refine ⟨k3.1.trans (k2.1.trans k1.1), fun u hu => ?_, fun u hu => ?_⟩
    · rw [k3.2.1 u (fun h => hu (List.mem_of_mem_take h)), k2.2.2 u (fun h => hu (List.mem_of_mem_drop h)),
          k1.2.1 u (fun h => hu (List.mem_of_mem_drop h))]
    · have hu' : u ∈ dst.take 4 ++ dst.drop 4 := hd_sp ▸ hu
      rcases List.mem_append.mp hu' with ht4 | hd4
      · exact hb3_dt4_zero u ht4
      · rw [k3.2.1 u (fun h => hdisj_d4 u h hd4), k2.2.1 u hd4]; dsimp only [sClean]; simp [hd4]
  have hmain := tm977Prefix_eval_and_conj src dst work46 body hs hd hw hnd s m hw0 (fun hsP_fr hV4_eq hC4_eq mB => by
    have hsP_dst : regValue dst (run (tm977PrefixFwd src work46) [] s).basis = (inv977_16 * regValue src s.basis) % 2 ^ 16 := by
      rw [regValue_congr _ _ _ (fun u hu => hsP_fr u (hdisj_d_w u hu))]; exact hd_val
    have hb := hbody_run (run (tm977PrefixFwd src work46) [] s) mB hV4_eq hC4_eq hsP_dst
    exact ⟨hb.1, hb.2.1⟩)
  rcases hmain with ⟨hsP_fr, hV4_eq, hC4_eq, mB, hp_out, hfr_out, hd_out⟩
  have hsP_dst : regValue dst (run (tm977PrefixFwd src work46) [] s).basis = (inv977_16 * regValue src s.basis) % 2 ^ 16 := by
    rw [regValue_congr _ _ _ (fun u hu => hsP_fr u (hdisj_d_w u hu))]; exact hd_val
  have hb := hbody_run (run (tm977PrefixFwd src work46) [] s) mB hV4_eq hC4_eq hsP_dst
  exact ⟨hp_out, hfr_out, fun u hu => (hd_out u hu).trans (hb.2.2 u hu)⟩

/-- Upgraded `redc16FwdOpt` (`112 + g` Tof, `101 + g` Meas; `-4` Tof vs `redc16Fwd`). -/
def redc16FwdOpt (g : Nat) (view pool : List Wire) : Program :=
  let u := pool.take 16
  let work46 := (pool.drop 16).take 46
  let work53 := (pool.drop 62).take 53
  let z6 := (pool.drop 115).take 6
  let car := (pool.drop 121).take (31 + g)
  let cin0 := pool.getD (152 + g) 0
  let m977 := mul977Out16 u work53
  truncMulInv977Opt (view.take 16) u work46 ++
  mul977Oop16Fwd u work53 ++
  copyRegister none (m977.take 16) (view.take 16) ++
  subInPlacePad (m977.drop 16 ++ z6 ++ u) ((view.drop 16).take (32 + g)) car cin0 ++
  mul977Oop16Rev u work53

/-- Upgraded `redc16InvOpt` (`101 + g` Tof, `112 + g` Meas; `-15` Tof vs `redc16Inv`!). -/
def redc16InvOpt (g : Nat) (view pool : List Wire) : Program :=
  let u := view.drop 240
  let lo := pool.drop (pool.length - 16)
  let oldView := lo ++ view.take 240
  let work53 := pool.take 53
  let z6 := (pool.drop 53).take 6
  let car := (pool.drop 59).take (31 + g)
  let cin0 := pool.getD (90 + g) 0
  let work46 := (pool.drop (91 + g)).take 46
  let m977 := mul977Out16 u work53
  mul977Oop16Fwd u work53 ++
  addInPlacePad (m977.drop 16 ++ z6 ++ u) ((oldView.drop 16).take (32 + g)) car cin0 ++
  copyRegister none (m977.take 16) lo ++
  mul977Oop16Rev u work53 ++
  truncMulInv977InvOpt (oldView.take 16) u work46

theorem redc16FwdOpt_counts (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 153 + g ≤ pool.length) (hvg : 48 + g ≤ 256) :
    toffoliCount (redc16FwdOpt g view pool) = 112 + g ∧
    measurementCount (redc16FwdOpt g view pool) = 101 + g ∧
    gateSlots (redc16FwdOpt g view pool) ≤ 3400 + 28 * g := by
  set u := pool.take 16
  set work46 := (pool.drop 16).take 46
  set work53 := (pool.drop 62).take 53
  set z6 := (pool.drop 115).take 6
  set car := (pool.drop 121).take (31 + g)
  set cin0 := pool.getD (152 + g) 0
  set m977 := mul977Out16 u work53
  have hm_len : m977.length = 26 := mul977Out16_len u work53 (by simp [u]; omega) (by simp [work53]; omega)
  have ht := truncMulInv977Opt_counts (view.take 16) u work46 (by simp [hv]) (by simp [u]; omega) (by simp [work46]; omega)
  have hm1 := mul977Oop16Fwd_counts u work53 (by simp [u]; omega) (by simp [work53]; omega)
  have hcp := copyRegister_counts none (m977.take 16) (view.take 16) (by simp [hm_len, hv])
  have hs := subInPlacePad_counts (m977.drop 16 ++ z6 ++ u) ((view.drop 16).take (32 + g)) car cin0
    (by simp [hm_len, z6, u, hv]; omega) (by simp [car, hv]; omega)
  have hm2 := mul977Oop16Rev_counts u work53 (by simp [u]; omega) (by simp [work53]; omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  have hst := hs.1; have hsm := hs.2.1; have hss := hs.2.2
  simp only [List.length_take, List.length_drop, hv] at hst hsm hss
  rw [show redc16FwdOpt g view pool =
      truncMulInv977Opt (view.take 16) u work46 ++ mul977Oop16Fwd u work53 ++
      copyRegister none (m977.take 16) (view.take 16) ++
      subInPlacePad (m977.drop 16 ++ z6 ++ u) ((view.drop 16).take (32 + g)) car cin0 ++
      mul977Oop16Rev u work53 from rfl]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    ht.1, ht.2.1, hm1.1, hm1.2.1, hcp.1, hcp.2, hst, hsm, hm2.1, hm2.2.1,
    hnone, Bool.false_eq_true, ↓reduceIte, copyRegister_gateSlots, List.length_take, hm_len, hv]
  have := ht.2.2; have := hm1.2.2; have := hm2.2.2; exact ⟨by omega, by omega, by omega⟩

theorem redc16InvOpt_counts (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 153 + g ≤ pool.length) (hvg : 48 + g ≤ 256) :
    toffoliCount (redc16InvOpt g view pool) = 101 + g ∧
    measurementCount (redc16InvOpt g view pool) = 112 + g ∧
    gateSlots (redc16InvOpt g view pool) ≤ 3400 + 28 * g := by
  set u := view.drop 240
  set lo := pool.drop (pool.length - 16)
  set oldView := lo ++ view.take 240
  set work53 := pool.take 53
  set z6 := (pool.drop 53).take 6
  set car := (pool.drop 59).take (31 + g)
  set cin0 := pool.getD (90 + g) 0
  set work46 := (pool.drop (91 + g)).take 46
  set m977 := mul977Out16 u work53
  have hov : oldView.length = 256 := by simp [oldView, lo, hv]; omega
  have hm_len : m977.length = 26 := mul977Out16_len u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have hm1 := mul977Oop16Fwd_counts u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have ha := addInPlacePad_counts (m977.drop 16 ++ z6 ++ u) ((oldView.drop 16).take (32 + g)) car cin0
    (by simp [hm_len, z6, u, hv, hov]; omega) (by simp [car, hov]; omega)
  have hcp := copyRegister_counts none (m977.take 16) lo (by simp [hm_len, lo]; omega)
  have hm2 := mul977Oop16Rev_counts u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have ht := truncMulInv977InvOpt_counts (oldView.take 16) u work46 (by simp [hov]) (by simp [u, hv]) (by simp [work46]; omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  have hat := ha.1; have ham := ha.2.1; have has := ha.2.2
  simp only [List.length_take, List.length_drop, hov] at hat ham has
  rw [show redc16InvOpt g view pool =
      mul977Oop16Fwd u work53 ++
      addInPlacePad (m977.drop 16 ++ z6 ++ u) ((oldView.drop 16).take (32 + g)) car cin0 ++
      copyRegister none (m977.take 16) lo ++
      mul977Oop16Rev u work53 ++
      truncMulInv977InvOpt (oldView.take 16) u work46 from rfl]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    hm1.1, hm1.2.1, hat, ham, hcp.1, hcp.2, hm2.1, hm2.2.1, ht.1, ht.2.1,
    hnone, Bool.false_eq_true, ↓reduceIte, copyRegister_gateSlots, List.length_take, List.length_drop, hm_len, lo]
  have := hm1.2.2; have := hm2.2.2; have := ht.2.2; exact ⟨by omega, by omega, by omega⟩

private theorem mul977Out16_drop16 (u work53 : List Wire) (hu : u.length = 16) (hw : work53.length = 53) :
    (mul977Out16 u work53).drop 16 = work53.drop 43 := by
  have h1 : mul977Out16 u work53 = (u.take 4 ++ work53.take 2) ++ work53.drop 33 := by
    simp [mul977Out16, List.append_assoc]
  rw [h1, List.drop_append, List.drop_eq_nil_of_le (by simp [hu, hw]),
      show (u.take 4 ++ work53.take 2).length = 6 by simp [hu, hw],
      List.nil_append, List.drop_drop]

theorem redc16FwdOpt_props (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 153 + g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup) :
    ECDSAAdd.wires (redc16FwdOpt g view pool) ⊆ (view ++ pool).toFinset ∧
    GatePhysical (redc16FwdOpt g view pool) ∧
    gateSlots (redc16FwdOpt g view pool) ≤ 3400 + 28 * g := by
  set u := pool.take 16
  set work46 := (pool.drop 16).take 46
  set work53 := (pool.drop 62).take 53
  set z6 := (pool.drop 115).take 6
  set car := (pool.drop 121).take (31 + g)
  set cin0 := pool.getD (152 + g) 0
  set m977 := mul977Out16 u work53
  have hcin_eq : cin0 = pool[152 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
  have hpool_sp : pool = u ++ work46 ++ work53 ++ z6 ++ car ++ [cin0] ++ pool.drop (153 + g) := by
    have a1 := (List.take_append_drop 16 pool).symm
    have a2 : pool.drop 16 = work46 ++ pool.drop 62 := by simpa [work46, List.drop_drop] using (List.take_append_drop 46 (pool.drop 16)).symm
    have a3 : pool.drop 62 = work53 ++ pool.drop 115 := by simpa [work53, List.drop_drop] using (List.take_append_drop 53 (pool.drop 62)).symm
    have a4 : pool.drop 115 = z6 ++ pool.drop 121 := by simpa [z6, List.drop_drop] using (List.take_append_drop 6 (pool.drop 115)).symm
    have a5 : pool.drop 121 = car ++ pool.drop (152 + g) := by
      simpa [car, List.drop_drop, show 121 + (31 + g) = 152 + g by omega] using (List.take_append_drop (31 + g) (pool.drop 121)).symm
    have a6 : pool.drop (152 + g) = [cin0] ++ pool.drop (153 + g) := by
      simpa [← hcin_eq, show (152 + g) + 1 = 153 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 152 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4, a5, a6]
    simp only [List.append_assoc, u]
  have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
  have hm_len : m977.length = 26 := mul977Out16_len u work53 (by simp [u]; omega) (by simp [work53]; omega)
  have hnd_tm : (view.take 16 ++ u ++ work46).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hv_sp := (List.take_append_drop 16 view).symm
    conv at hw => lhs; rw [hv_sp]
    simp only [List.count_append] at hw ⊢; omega
  have hnd_mul : (u ++ work53).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
  have hm_nd : m977.Nodup := (mul977_16_conds u work53 (by simp [u]; omega) (by simp [work53]; omega) hnd_mul).2.2.2.2.2
  have hm_sub_pool : ∀ w ∈ m977, w ∈ pool := fun w hw => by
    simp only [m977, mul977Out16, List.mem_append] at hw
    rcases hw with (h | h) | h
    · exact List.mem_of_mem_take (List.mem_of_mem_take h)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h))
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h))
  have hnd_cp : (m977.take 16 ++ view.take 16).Nodup := by
    have hv_nd : (view.take 16).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := List.nodup_iff_count.mp hnd w
      have hv_sp := (List.take_append_drop 16 view).symm
      (conv at hw => lhs; rw [hv_sp])
      simp only [List.count_append] at hw ⊢; omega
    have hm16_nd : (m977.take 16).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := List.nodup_iff_count.mp hm_nd w
      have hm_sp := (List.take_append_drop 16 m977).symm
      (conv at hw => lhs; rw [hm_sp])
      simp only [List.count_append] at hw ⊢; omega
    refine List.nodup_append.mpr ⟨hm16_nd, hv_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have hp_a := hm_sub_pool a (List.mem_of_mem_take ha)
    have hv_a := List.mem_of_mem_take hb
    have hw := List.nodup_iff_count.mp hnd a
    have p1 := List.count_pos_iff.mpr hv_a; have p2 := List.count_pos_iff.mpr hp_a
    simp only [List.count_append] at hw; omega
  have hmd16 : m977.drop 16 = work53.drop 43 := mul977Out16_drop16 u work53 (by simp [u]; omega) (by simp [work53]; omega)
  have hnd_s4 : (cin0 :: ((m977.drop 16 ++ z6 ++ u) ++ (view.drop 16).take (32 + g) ++ car)).Nodup := by
    rw [hmd16]
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hw53_sp := (List.take_append_drop 43 work53).symm
    have hv_sp : view = view.take 16 ++ (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
      have h1 : view.drop 16 = (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
        simpa [List.drop_drop, show 16 + (32 + g) = 48 + g by omega] using (List.take_append_drop (32 + g) (view.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; rw [hw53_sp, hv_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have p1 := truncMulInv977Opt_props (view.take 16) u work46 (by simp [hv]) (by simp [u]; omega) (by simp [work46]; omega) hnd_tm
  have p2 := mul977Oop16Fwd_props u work53 (by simp [u]; omega) (by simp [work53]; omega) hnd_mul
  have p3 := copyRegister_props_none (m977.take 16) (view.take 16) (by simp [hm_len, hv]) hnd_cp
  have p4 := subInPlacePad_props (m977.drop 16 ++ z6 ++ u) ((view.drop 16).take (32 + g)) car cin0
    (by simp [hm_len, z6, u, hv]; omega) (by simp [car, hv]; omega) hnd_s4
  have p5 := mul977Oop16Rev_props u work53 (by simp [u]; omega) (by simp [work53]; omega) hnd_mul
  refine ⟨?_, ?_, (redc16FwdOpt_counts g hg view pool hv hp hvg).2.2⟩
  · rw [show redc16FwdOpt g view pool =
      truncMulInv977Opt (view.take 16) u work46 ++ mul977Oop16Fwd u work53 ++
      copyRegister none (m977.take 16) (view.take 16) ++
      subInPlacePad (m977.drop 16 ++ z6 ++ u) ((view.drop 16).take (32 + g)) car cin0 ++
      mul977Oop16Rev u work53 from rfl]
    simp only [wires_append]
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_) ?_
    · exact p1.1.trans (list_sub_toFinset (fun w hw => by
        simp only [List.mem_append] at hw ⊢
        rcases hw with (h | h) | h
        · exact Or.inl (List.mem_of_mem_take h)
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))))
    · exact p2.1.trans (list_sub_toFinset (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_right _ (List.mem_of_mem_take h)
        · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))))
    · exact p3.1.trans (list_sub_toFinset (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_right _ (hm_sub_pool w (List.mem_of_mem_take h))
        · exact List.mem_append_left _ (List.mem_of_mem_take h)))
    · exact p4.1.trans (list_sub_toFinset (fun w hw => by
        simp only [List.mem_cons, List.mem_append] at hw ⊢
        rcases hw with rfl | ((((h | h) | h) | h) | h)
        · exact Or.inr hcin_mem
        · exact Or.inr (hm_sub_pool w (List.mem_of_mem_drop h))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))))
    · exact p5.1.trans (list_sub_toFinset (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_right _ (List.mem_of_mem_take h)
        · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  · rw [show redc16FwdOpt g view pool =
      truncMulInv977Opt (view.take 16) u work46 ++ mul977Oop16Fwd u work53 ++
      copyRegister none (m977.take 16) (view.take 16) ++
      subInPlacePad (m977.drop 16 ++ z6 ++ u) ((view.drop 16).take (32 + g)) car cin0 ++
      mul977Oop16Rev u work53 from rfl]
    simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨p1.2, p2.2⟩, p3.2⟩, p4.2⟩, p5.2⟩

theorem redc16InvOpt_props (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 153 + g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup) :
    ECDSAAdd.wires (redc16InvOpt g view pool) ⊆ (view ++ pool).toFinset ∧
    GatePhysical (redc16InvOpt g view pool) ∧
    gateSlots (redc16InvOpt g view pool) ≤ 3400 + 28 * g := by
  set u := view.drop 240
  set lo := pool.drop (pool.length - 16)
  set oldView := lo ++ view.take 240
  set work53 := pool.take 53
  set z6 := (pool.drop 53).take 6
  set car := (pool.drop 59).take (31 + g)
  set cin0 := pool.getD (90 + g) 0
  set work46 := (pool.drop (91 + g)).take 46
  set mid := (pool.drop (137 + g)).take (pool.length - 16 - (137 + g))
  set m977 := mul977Out16 u work53
  have hov : oldView.length = 256 := by simp [oldView, lo, hv]; omega
  have hlo_eq : oldView.take 16 = lo := by
    simp only [oldView]; rw [List.take_append_of_le_length (by simp [lo]; omega), List.take_of_length_le (by simp [lo]; omega)]
  have hcin_eq : cin0 = pool[90 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
  have hview_sp : view = view.take 240 ++ u := (List.take_append_drop 240 view).symm
  have hpool_sp : pool = work53 ++ z6 ++ car ++ [cin0] ++ work46 ++ mid ++ lo := by
    have a1 := (List.take_append_drop 53 pool).symm
    have a2 : pool.drop 53 = z6 ++ pool.drop 59 := by simpa [z6, List.drop_drop] using (List.take_append_drop 6 (pool.drop 53)).symm
    have a3 : pool.drop 59 = car ++ pool.drop (90 + g) := by
      simpa [car, List.drop_drop, show 59 + (31 + g) = 90 + g by omega] using (List.take_append_drop (31 + g) (pool.drop 59)).symm
    have a4 : pool.drop (90 + g) = [cin0] ++ pool.drop (91 + g) := by
      simpa [← hcin_eq, show (90 + g) + 1 = 91 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 90 + g) (by omega)
    have a5 : pool.drop (91 + g) = work46 ++ pool.drop (137 + g) := by
      simpa [work46, List.drop_drop, show (91 + g) + 46 = 137 + g by omega] using (List.take_append_drop 46 (pool.drop (91 + g))).symm
    have a6 : pool.drop (137 + g) = mid ++ lo := by
      simpa [mid, lo, List.drop_drop, show (137 + g) + (pool.length - 16 - (137 + g)) = pool.length - 16 by omega] using
        (List.take_append_drop (pool.length - 16 - (137 + g)) (pool.drop (137 + g))).symm
    conv_lhs => rw [a1, a2, a3, a4, a5, a6]
    simp only [List.append_assoc, work53]
  have hcnt_sp := List.nodup_iff_count.mp (hview_sp ▸ hpool_sp ▸ hnd)
  have hm_len : m977.length = 26 := mul977Out16_len u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have hnd_mul : (u ++ work53).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
  have hm_nd : m977.Nodup := (mul977_16_conds u work53 (by simp [u, hv]) (by simp [work53]; omega) hnd_mul).2.2.2.2.2
  have hm_sub : ∀ w ∈ m977, w ∈ u ++ work53 := fun w hw => by
    simp only [m977, mul977Out16, List.mem_append] at hw
    rcases hw with (h | h) | h
    · exact List.mem_append_left _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop h)
  have hmd16 : m977.drop 16 = work53.drop 43 := mul977Out16_drop16 u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have hov_d16 : (oldView.drop 16).take (32 + g) = (view.take 240).take (32 + g) := by
    simp only [oldView, List.drop_append, List.drop_eq_nil_of_le (show lo.length ≤ 16 by simp [lo]; omega),
      show lo.length = 16 by simp [lo]; omega, Nat.sub_self, List.drop_zero, List.nil_append]
  have hnd_a2 : (cin0 :: ((m977.drop 16 ++ z6 ++ u) ++ (oldView.drop 16).take (32 + g) ++ car)).Nodup := by
    rw [hmd16, hov_d16]
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hw53_sp := (List.take_append_drop 43 work53).symm
    have hv240_sp := (List.take_append_drop (32 + g) (view.take 240)).symm
    (conv at hw => lhs; rw [hw53_sp, hv240_sp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_cp : (m977.take 16 ++ lo).Nodup := by
    have hm16_nd : (m977.take 16).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := List.nodup_iff_count.mp hm_nd w
      have hm_sp := (List.take_append_drop 16 m977).symm
      (conv at hw => lhs; rw [hm_sp])
      simp only [List.count_append] at hw ⊢; omega
    have hlo_nd : lo.Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
    refine List.nodup_append.mpr ⟨hm16_nd, hlo_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have h_uw := hm_sub a (List.mem_of_mem_take ha)
    have hw := hcnt_sp a; have p2 := List.count_pos_iff.mpr hb
    rcases List.mem_append.mp h_uw with hu' | hw' <;>
      (have p1 := List.count_pos_iff.mpr ‹_›; simp only [List.count_append] at hw; omega)
  have hnd_tm : (oldView.take 16 ++ u ++ work46).Nodup := by
    rw [hlo_eq]; apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
  have p1 := mul977Oop16Fwd_props u work53 (by simp [u, hv]) (by simp [work53]; omega) hnd_mul
  have p2 := addInPlacePad_props (m977.drop 16 ++ z6 ++ u) ((oldView.drop 16).take (32 + g)) car cin0
    (by simp [hm_len, z6, u, hv, hov]; omega) (by simp [car, hov]; omega) hnd_a2
  have p3 := copyRegister_props_none (m977.take 16) lo (by simp [hm_len, lo]; omega) hnd_cp
  have p4 := mul977Oop16Rev_props u work53 (by simp [u, hv]) (by simp [work53]; omega) hnd_mul
  have p5 := truncMulInv977InvOpt_props (oldView.take 16) u work46 (by simp [hov]) (by simp [u, hv]) (by simp [work46]; omega) hnd_tm
  have hm_vp : ∀ w ∈ m977, w ∈ view ++ pool := fun w hw => by
    rcases List.mem_append.mp (hm_sub w hw) with h | h
    · exact List.mem_append_left _ (List.mem_of_mem_drop h)
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  refine ⟨?_, ?_, (redc16InvOpt_counts g hg view pool hv hp hvg).2.2⟩
  · rw [show redc16InvOpt g view pool =
      mul977Oop16Fwd u work53 ++
      addInPlacePad (m977.drop 16 ++ z6 ++ u) ((oldView.drop 16).take (32 + g)) car cin0 ++
      copyRegister none (m977.take 16) lo ++
      mul977Oop16Rev u work53 ++
      truncMulInv977InvOpt (oldView.take 16) u work46 from rfl]
    simp only [wires_append]
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_) ?_
    · exact p1.1.trans (list_sub_toFinset (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_left _ (List.mem_of_mem_drop h)
        · exact List.mem_append_right _ (List.mem_of_mem_take h)))
    · exact p2.1.trans (list_sub_toFinset (fun w hw => by
        rw [hov_d16] at hw
        simp only [List.mem_cons, List.mem_append] at hw ⊢
        rcases hw with rfl | ((((h | h) | h) | h) | h)
        · exact Or.inr hcin_mem
        · exact List.mem_append.mp (hm_vp w (List.mem_of_mem_drop h))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        · exact Or.inl (List.mem_of_mem_drop h)
        · exact Or.inl (List.mem_of_mem_take (List.mem_of_mem_take h))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))))
    · exact p3.1.trans (list_sub_toFinset (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact hm_vp w (List.mem_of_mem_take h)
        · exact List.mem_append_right _ (List.mem_of_mem_drop h)))
    · exact p4.1.trans (list_sub_toFinset (fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact List.mem_append_left _ (List.mem_of_mem_drop h)
        · exact List.mem_append_right _ (List.mem_of_mem_take h)))
    · exact p5.1.trans (list_sub_toFinset (fun w hw => by
        rw [hlo_eq] at hw
        simp only [List.mem_append] at hw ⊢
        rcases hw with (h | h) | h
        · exact Or.inr (List.mem_of_mem_drop h)
        · exact Or.inl (List.mem_of_mem_drop h)
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  · rw [show redc16InvOpt g view pool =
      mul977Oop16Fwd u work53 ++
      addInPlacePad (m977.drop 16 ++ z6 ++ u) ((oldView.drop 16).take (32 + g)) car cin0 ++
      copyRegister none (m977.take 16) lo ++
      mul977Oop16Rev u work53 ++
      truncMulInv977InvOpt (oldView.take 16) u work46 from rfl]
    simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨p1.2, p2.2⟩, p3.2⟩, p4.2⟩, p5.2⟩


theorem redc16FwdOpt_correct (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 153 + g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodRedc16Fwd g (regValue view s.basis))
    (hp0 : ∀ w ∈ pool, s.basis w = false) :
    let vp' := lifoFwdState (view, pool)
    let out := run (redc16FwdOpt g view pool) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ view ++ pool → out.basis w = s.basis w) ∧
    (∀ w ∈ vp'.2, out.basis w = false) ∧
    regValue vp'.1 out.basis < ECDSAAdd.p ∧
    (2 ^ 16 * regValue vp'.1 out.basis) % ECDSAAdd.p = regValue view s.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_v : view.Nodup := by apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this; omega
  have hnd_p : pool.Nodup := by apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this; omega
  set u := pool.take 16
  set work46 := (pool.drop 16).take 46
  set work53 := (pool.drop 62).take 53
  set z6 := (pool.drop 115).take 6
  set car := (pool.drop 121).take (31 + g)
  set cin0 := pool.getD (152 + g) 0
  set m977 := mul977Out16 u work53
  have hcin_eq : cin0 = pool[152 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
  have hpool_sp : pool = u ++ work46 ++ work53 ++ z6 ++ car ++ [cin0] ++ pool.drop (153 + g) := by
    have a1 := (List.take_append_drop 16 pool).symm
    have a2 : pool.drop 16 = work46 ++ pool.drop 62 := by simpa [work46, List.drop_drop] using (List.take_append_drop 46 (pool.drop 16)).symm
    have a3 : pool.drop 62 = work53 ++ pool.drop 115 := by simpa [work53, List.drop_drop] using (List.take_append_drop 53 (pool.drop 62)).symm
    have a4 : pool.drop 115 = z6 ++ pool.drop 121 := by simpa [z6, List.drop_drop] using (List.take_append_drop 6 (pool.drop 115)).symm
    have a5 : pool.drop 121 = car ++ pool.drop (152 + g) := by
      simpa [car, List.drop_drop, show 121 + (31 + g) = 152 + g by omega] using (List.take_append_drop (31 + g) (pool.drop 121)).symm
    have a6 : pool.drop (152 + g) = [cin0] ++ pool.drop (153 + g) := by
      simpa [← hcin_eq, show (152 + g) + 1 = 153 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 152 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4, a5, a6]
    simp only [List.append_assoc, u]
  have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
  have hm_len : m977.length = 26 := mul977Out16_len u work53 (by simp [u]; omega) (by simp [work53]; omega)
  have hnd_tm : (view.take 16 ++ u ++ work46).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hv_sp := (List.take_append_drop 16 view).symm
    conv at hw => lhs; rw [hv_sp]
    simp only [List.count_append] at hw ⊢; omega
  have hnd_mul : (u ++ work53).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
  have hm_nd : m977.Nodup := (mul977_16_conds u work53 (by simp [u]; omega) (by simp [work53]; omega) hnd_mul).2.2.2.2.2
  have hm_sub_pool : ∀ w ∈ m977, w ∈ pool := fun w hw => by
    simp only [m977, mul977Out16, List.mem_append] at hw
    rcases hw with (h | h) | h
    · exact List.mem_of_mem_take (List.mem_of_mem_take h)
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h))
    · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h))
  have hnd_cp : (m977.take 16 ++ view.take 16).Nodup := by
    have hv_nd : (view.take 16).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
      have hv_sp := (List.take_append_drop 16 view).symm
      (conv at hw => lhs; rw [hv_sp])
      simp only [List.count_append] at hw ⊢; omega
    have hm16_nd : (m977.take 16).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := List.nodup_iff_count.mp hm_nd w
      have hm_sp := (List.take_append_drop 16 m977).symm
      (conv at hw => lhs; rw [hm_sp])
      simp only [List.count_append] at hw ⊢; omega
    refine List.nodup_append.mpr ⟨hm16_nd, hv_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have hp_a := hm_sub_pool a (List.mem_of_mem_take ha)
    have hv_a := List.mem_of_mem_take hb
    have hw := hcnt a; have p1 := List.count_pos_iff.mpr hv_a; have p2 := List.count_pos_iff.mpr hp_a
    simp only [List.count_append] at hw; omega
  have hmd16 : m977.drop 16 = work53.drop 43 := mul977Out16_drop16 u work53 (by simp [u]; omega) (by simp [work53]; omega)
  set src4 := m977.drop 16 ++ z6 ++ u
  have hnd_s4 : (cin0 :: (src4 ++ (view.drop 16).take (32 + g) ++ car)).Nodup := by
    dsimp only [src4]; rw [hmd16]
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hw53_sp := (List.take_append_drop 43 work53).symm
    have hv_sp : view = view.take 16 ++ (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
      have h1 : view.drop 16 = (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
        simpa [List.drop_drop, show 16 + (32 + g) = 48 + g by omega] using (List.take_append_drop (32 + g) (view.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; rw [hw53_sp, hv_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hpool_d16 : pool.drop 16 = work46 ++ work53 ++ z6 ++ car ++ [cin0] ++ pool.drop (153 + g) := by
    have h1 : u ++ pool.drop 16 = u ++ (work46 ++ work53 ++ z6 ++ car ++ [cin0] ++ pool.drop (153 + g)) := by
      conv_lhs => rw [List.take_append_drop, hpool_sp]
      simp only [List.append_assoc]
    exact List.append_cancel_left h1
  have hd16_mem : ∀ w, (w ∈ work53 ∨ w ∈ z6 ∨ w ∈ car ∨ w = cin0) → w ∈ pool.drop 16 := fun w hw => by
    rw [hpool_d16]; simp only [List.mem_append, List.mem_singleton]; tauto
  set V := regValue view s.basis
  set uVal := (inv977_16 * (V % 2 ^ 16)) % 2 ^ 16
  set qVal := (977 * uVal) / 2 ^ 16 + 2 ^ 16 * uVal
  have huVal_lt : uVal < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have h977_mod : (977 * uVal) % 2 ^ 16 = V % 2 ^ 16 := mul977_inv_mod16 V
  have h2q_eq : 2 ^ 16 * qVal + V % 2 ^ 16 = uVal * secpC := by
    have hdm := Nat.div_add_mod (977 * uVal) (2 ^ 16); unfold secpC qVal; omega
  rw [show redc16FwdOpt g view pool =
      truncMulInv977Opt (view.take 16) u work46 ++ mul977Oop16Fwd u work53 ++
      copyRegister none (m977.take 16) (view.take 16) ++
      subInPlacePad src4 ((view.drop 16).take (32 + g)) car cin0 ++
      mul977Oop16Rev u work53 from rfl]
  rw [run_append, run_append, run_append, run_append]
  generalize ((((m.take _).take _).take _).take _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  set s1 := run (truncMulInv977Opt (view.take 16) u work46) m1 s
  have h1 := truncMulInv977Opt_correct (view.take 16) u work46 (by simp [hv]) (by simp [u]; omega) (by simp [work46]; omega)
    hnd_tm s m1 (fun w hw => hp0 w (List.mem_of_mem_take hw))
    (fun w hw => hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hs1_u : regValue u s1.basis = uVal := by rw [h1.2.2, regValue_take_eq view 16 (by omega) s.basis]
  have hs1_v : regValue view s1.basis = V := regValue_congr _ _ _ (fun w hw => h1.2.1 w (fun hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at this; omega))
  have hs1_d16 : ∀ w ∈ pool.drop 16, s1.basis w = false := fun w hw => by
    have hwn : w ∉ u := fun hm => by
      have hsp : pool = u ++ pool.drop 16 := (List.take_append_drop 16 pool).symm
      have hc := List.nodup_iff_count.mp (hsp ▸ hnd_p) w
      have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_append] at hc; omega
    exact (h1.2.1 w hwn).trans (hp0 w (List.mem_of_mem_drop hw))
  set s2 := run (mul977Oop16Fwd u work53) m2 s1
  have h2 := mul977Oop16Fwd_correct u work53 (by simp [u]; omega) (by simp [work53]; omega) hnd_mul s1 m2
    (fun w hw => hs1_d16 w (hd16_mem w (Or.inl hw)))
  have hm2_eq : s2 = run (mul977Oop16Fwd u work53) [] s1 :=
    run_meas_zero_irrel _ s1 m2 [] (mul977Oop16Fwd_counts u work53 (by simp [u]; omega) (by simp [work53]; omega)).2.1
  have hs2_m977 : regValue m977 s2.basis = 977 * uVal := by rw [h2.2.2, hs1_u]
  have hs2_v : regValue view s2.basis = V := (regValue_congr _ _ _ (fun w hw => h2.2.1 w (fun hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (hd16_mem w (Or.inl hm)))
    simp only [List.count_append] at this; omega))).trans hs1_v
  have hs2_car : ∀ w ∈ car, s2.basis w = false := fun w hw =>
    (h2.2.1 w (fun hm => by have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at hc; omega)).trans
    (hs1_d16 w (hd16_mem w (by tauto)))
  have hs2_z6 : ∀ w ∈ z6, s2.basis w = false := fun w hw =>
    (h2.2.1 w (fun hm => by have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at hc; omega)).trans
    (hs1_d16 w (hd16_mem w (by tauto)))
  have hs2_cin : s2.basis cin0 = false :=
    (h2.2.1 cin0 (fun hm => by have hc := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc; omega)).trans
    (hs1_d16 cin0 (hd16_mem cin0 (by tauto)))
  have hs2_u : regValue u s2.basis = uVal := (regValue_congr _ _ _ (fun w hw => h2.2.1 w (fun hm => by
    have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at hc; omega))).trans hs1_u
  set s3 := run (copyRegister none (m977.take 16) (view.take 16)) m3 s2
  have h3 := copyRegister_correct none (m977.take 16) (view.take 16) (by simp [hm_len, hv]) hnd_cp (by simp) s2 m3
  have hs3_pool : ∀ w ∈ pool, s3.basis w = s2.basis w := fun w hw => h3.2.1 w (fun hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
    simp only [List.count_append] at this; omega)
  have hs3_lo0 : ∀ w ∈ view.take 16, s3.basis w = false := by
    apply (regValue_zero (view.take 16) s3.basis).mp
    rw [h3.2.2, copyValue, regValue_take_eq view 16 (by omega) s2.basis, hs2_v,
        regValue_take_eq m977 16 (by omega) s2.basis, hs2_m977, h977_mod, Nat.xor_self]
  have hs3_v : regValue view s3.basis = 2 ^ 16 * (V / 2 ^ 16) := by
    have hsp : view = view.take 16 ++ view.drop 16 := (List.take_append_drop 16 view).symm
    have hd16_eq : regValue (view.drop 16) s3.basis = V / 2 ^ 16 := by
      have h1' : regValue (view.drop 16) s3.basis = regValue (view.drop 16) s2.basis := regValue_congr _ _ _ (fun w hw => h3.2.1 w (fun hm => by
        have hc := List.nodup_iff_count.mp (hsp ▸ hnd_v) w; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_append] at hc; omega))
      rw [h1', regValue_drop_eq view 16 (by omega) s2.basis, hs2_v]
    conv_lhs => rw [hsp]
    rw [regValue_append, show (view.take 16).length = 16 by simp [hv], (regValue_zero _ _).mpr hs3_lo0, zero_add, hd16_eq]
  have hs3_src4 : regValue src4 s3.basis = qVal := by
    have ht10 : regValue (m977.drop 16) s3.basis = (977 * uVal) / 2 ^ 16 := by
      have heq : regValue (m977.drop 16) s3.basis = regValue (m977.drop 16) s2.basis :=
        regValue_congr _ _ _ (fun w hw => hs3_pool w (hm_sub_pool w (List.mem_of_mem_drop hw)))
      rw [heq, regValue_drop_eq m977 16 (by omega) s2.basis, hs2_m977]
    have hz6_v : regValue z6 s3.basis = 0 := (regValue_zero _ _).mpr (fun w hw =>
      (hs3_pool w (List.mem_of_mem_drop (hd16_mem w (by tauto)))).trans (hs2_z6 w hw))
    have hu3 : regValue u s3.basis = uVal := (regValue_congr _ _ _ (fun w hw => hs3_pool w (List.mem_of_mem_take hw))).trans hs2_u
    dsimp only [src4]
    rw [regValue_append, regValue_append, ht10, hz6_v, hu3, List.length_append,
        show (m977.drop 16).length = 10 by simp [hm_len], show z6.length = 6 by simp [z6]; omega]
    dsimp only [qVal]; omega
  set s4 := run (subInPlacePad src4 ((view.drop 16).take (32 + g)) car cin0) m4 s3
  have h4 := subInPlacePad_correct src4 ((view.drop 16).take (32 + g)) car cin0
    (by simp [src4, hm_len, z6, u, hv]; omega) (by simp [car, hv]; omega) hnd_s4 s3 m4
    (fun w hw => (hs3_pool w (List.mem_of_mem_drop (hd16_mem w (by tauto)))).trans (hs2_car w hw))
    ((hs3_pool cin0 hcin_mem).trans hs2_cin)
  have hs4_lo0 : ∀ w ∈ view.take 16, s4.basis w = false := fun w hw => by
    have hwn : w ∉ (view.drop 16).take (32 + g) := fun hm => by
      have hsp := (List.take_append_drop 16 view).symm
      have hc := List.nodup_iff_count.mp (hsp ▸ hnd_v) w; have p1 := List.count_pos_iff.mpr hw
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); simp only [List.count_append] at hc; omega
    exact (h4.2.1 w hwn).trans (hs3_lo0 w hw)
  have hs4_v : regValue view s4.basis = V - uVal * secpC := by
    have hfr : ∀ w ∈ view, w ∉ (view.drop 16).take (32 + g) → s4.basis w = s3.basis w := fun w _ hwn => h4.2.1 w hwn
    have hdel := regValue_slice_delta view 16 (32 + g) (by omega) hnd_v s3.basis s4.basis hfr
    have hsl3 : regValue ((view.drop 16).take (32 + g)) s3.basis = (V / 2 ^ 16) % 2 ^ (32 + g) := by
      rw [regValue_slice_eq view 16 (32 + g) (by omega), hs3_v, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 16)]
    have hgood' : qVal ≤ (V / 2 ^ 16) % 2 ^ (32 + g) := hgood
    have hsl4 : regValue ((view.drop 16).take (32 + g)) s4.basis = (V / 2 ^ 16) % 2 ^ (32 + g) - qVal := by
      rw [h4.2.2, hs3_src4, hsl3, show ((view.drop 16).take (32 + g)).length = 32 + g by simp [hv]; omega]
      have hlt_m := Nat.mod_lt (V / 2 ^ 16) (Nat.two_pow_pos (32 + g))
      have hrew : (V / 2 ^ 16) % 2 ^ (32 + g) + 2 ^ (32 + g) - qVal = ((V / 2 ^ 16) % 2 ^ (32 + g) - qVal) + 2 ^ (32 + g) := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hge_q : qVal ≤ V / 2 ^ 16 := hgood'.trans (Nat.mod_le _ _)
    have hdmV := Nat.div_add_mod V (2 ^ 16)
    rw [hs3_v, hsl3, hsl4] at hdel
    have hsub_i : ((((V / 2 ^ 16) % 2 ^ (32 + g) - qVal : Nat) : Int) -
        (((V / 2 ^ 16) % 2 ^ (32 + g) : Nat) : Int)) = -(qVal : Int) := by omega
    rw [hsub_i] at hdel; omega
  have hs4_pool : ∀ w ∈ pool, s4.basis w = s2.basis w := fun w hw => by
    have hwn : w ∉ (view.drop 16).take (32 + g) := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have p2 := List.count_pos_iff.mpr hw; simp only [List.count_append] at this; omega
    exact (h4.2.1 w hwn).trans (hs3_pool w hw)
  set s5 := run (mul977Oop16Rev u work53) m5 s4
  have h5 := mul977Oop16Rev_roundtrip u work53 (by simp [u]; omega) (by simp [work53]; omega) hnd_mul s1 s4 m5
    (fun w hw => hs1_d16 w (hd16_mem w (Or.inl hw)))
    (fun w hw => by
      rw [← hm2_eq]; apply hs4_pool w
      rcases List.mem_append.mp hw with h | h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop (hd16_mem w (Or.inl h)))
  have hs5_v : regValue view s5.basis = V - uVal * secpC :=
    (regValue_congr _ _ _ (fun w hw => h5.2.2 w (fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr hw
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (hd16_mem w (Or.inl hm)))
      simp only [List.count_append] at this; omega))).trans hs4_v
  have hs5_u : regValue u s5.basis = uVal := by
    have hwn : ∀ w ∈ u, w ∉ work53 := fun w hw hm => by
      have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hc; omega
    exact (regValue_congr _ _ _ (fun w hw =>
      ((h5.2.2 w (hwn w hw)).trans (hs4_pool w (List.mem_of_mem_take hw))).trans (h2.2.1 w (hwn w hw)))).trans hs1_u
  have hge_c : uVal * secpC ≤ V := by
    have hge_q : qVal ≤ V / 2 ^ 16 := hgood.trans (Nat.mod_le _ _)
    have hdmV := Nat.div_add_mod V (2 ^ 16); omega
  have hredc := secp_redc16_exact V
  have hlo0 : ∀ w ∈ view.take 16, s5.basis w = false := fun w hw => by
    have hwn : w ∉ work53 := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hw)
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (hd16_mem w (Or.inl hm)))
      simp only [List.count_append] at this; omega
    exact (h5.2.2 w hwn).trans (hs4_lo0 w hw)
  have hvp1_val : regValue (view.drop 16 ++ u) s5.basis = (V + uVal * ECDSAAdd.p) / 2 ^ 16 := by
    rw [regValue_append, show (view.drop 16).length = 240 by simp [hv], regValue_drop_eq view 16 (by omega), hs5_v, hs5_u]
    have hp_c := secp_p_add_c
    have h256 : 2 ^ 256 = 2 ^ 16 * 2 ^ 240 := by norm_num
    have hsum : V + uVal * ECDSAAdd.p = (V - uVal * secpC) + 2 ^ 16 * (2 ^ 240 * uVal) := by
      have : uVal * ECDSAAdd.p + uVal * secpC = uVal * 2 ^ 256 := by rw [← Nat.mul_add, hp_c]
      have hmul : uVal * 2 ^ 256 = 2 ^ 16 * (2 ^ 240 * uVal) := by rw [h256]; ring
      omega
    rw [hsum, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 16)]
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · have hwn_v : w ∉ view := fun hm => hw (List.mem_append_left _ hm)
    have hwn_p : w ∉ pool := fun hm => hw (List.mem_append_right _ hm)
    have hwn5 : w ∉ work53 := fun hm => hwn_p (List.mem_of_mem_drop (hd16_mem w (Or.inl hm)))
    have hwn4 : w ∉ (view.drop 16).take (32 + g) := fun hm => hwn_v (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    have hwn3 : w ∉ view.take 16 := fun hm => hwn_v (List.mem_of_mem_take hm)
    have hwn1 : w ∉ u := fun hm => hwn_p (List.mem_of_mem_take hm)
    rw [h5.2.2 w hwn5, h4.2.1 w hwn4, h3.2.1 w hwn3, h2.2.1 w hwn5, h1.2.1 w hwn1]
  · simp only [lifoFwdState, List.mem_append] at hw
    rcases hw with hp16 | hv16
    · by_cases hw53 : w ∈ work53
      · exact h5.2.1 w hw53
      · rw [h5.2.2 w hw53, hs4_pool w (List.mem_of_mem_drop hp16), h2.2.1 w hw53, hs1_d16 w hp16]
    · exact hlo0 w hv16
  · simp only [lifoFwdState]; rw [hvp1_val]; exact Nat.div_lt_of_lt_mul (by nlinarith)
  · simp only [lifoFwdState]; rw [hvp1_val, hredc.2, Nat.mod_eq_of_lt hv_lt]

theorem redc16InvOpt_correct (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 153 + g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodRedc16Inv g (regValue view s.basis))
    (hp0 : ∀ w ∈ pool, s.basis w = false) :
    let out := run (redc16InvOpt g view pool) m s
    let vp1 := lifoInvState (view, pool)
    out.phase = s.phase ∧
    (∀ w, w ∉ view ++ pool → out.basis w = s.basis w) ∧
    (∀ w ∈ vp1.2, out.basis w = false) ∧
    regValue vp1.1 out.basis < ECDSAAdd.p ∧
    regValue vp1.1 out.basis = (2 ^ 16 * regValue view s.basis) % ECDSAAdd.p := by
  have hcnt := List.nodup_iff_count.mp hnd
  set u := view.drop 240
  set lo := pool.drop (pool.length - 16)
  set oldView := lo ++ view.take 240
  set work53 := pool.take 53
  set z6 := (pool.drop 53).take 6
  set car := (pool.drop 59).take (31 + g)
  set cin0 := pool.getD (90 + g) 0
  set work46 := (pool.drop (91 + g)).take 46
  set mid := (pool.drop (137 + g)).take (pool.length - 16 - (137 + g))
  set m977 := mul977Out16 u work53
  have hov_len : oldView.length = 256 := by simp [oldView, lo, hv]; omega
  have hlo_eq : oldView.take 16 = lo := by
    simp only [oldView]; rw [List.take_append_of_le_length (by simp [lo]; omega), List.take_of_length_le (by simp [lo]; omega)]
  have hcin_eq : cin0 = pool[90 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
  have hview_sp : view = view.take 240 ++ u := (List.take_append_drop 240 view).symm
  have hpool_sp : pool = work53 ++ z6 ++ car ++ [cin0] ++ work46 ++ mid ++ lo := by
    have a1 := (List.take_append_drop 53 pool).symm
    have a2 : pool.drop 53 = z6 ++ pool.drop 59 := by simpa [z6, List.drop_drop] using (List.take_append_drop 6 (pool.drop 53)).symm
    have a3 : pool.drop 59 = car ++ pool.drop (90 + g) := by
      simpa [car, List.drop_drop, show 59 + (31 + g) = 90 + g by omega] using (List.take_append_drop (31 + g) (pool.drop 59)).symm
    have a4 : pool.drop (90 + g) = [cin0] ++ pool.drop (91 + g) := by
      simpa [← hcin_eq, show (90 + g) + 1 = 91 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 90 + g) (by omega)
    have a5 : pool.drop (91 + g) = work46 ++ pool.drop (137 + g) := by
      simpa [work46, List.drop_drop, show (91 + g) + 46 = 137 + g by omega] using (List.take_append_drop 46 (pool.drop (91 + g))).symm
    have a6 : pool.drop (137 + g) = mid ++ lo := by
      simpa [mid, lo, List.drop_drop, show (137 + g) + (pool.length - 16 - (137 + g)) = pool.length - 16 by omega] using
        (List.take_append_drop (pool.length - 16 - (137 + g)) (pool.drop (137 + g))).symm
    conv_lhs => rw [a1, a2, a3, a4, a5, a6]
    simp only [List.append_assoc, work53]
  have hpool_pre_eq : pool.take (pool.length - 16) = work53 ++ z6 ++ car ++ [cin0] ++ work46 ++ mid := by
    have hlen : (work53 ++ z6 ++ car ++ [cin0] ++ work46 ++ mid).length = pool.length - 16 := by
      simp [work53, z6, car, work46, mid]; omega
    have hsp2 : pool = (work53 ++ z6 ++ car ++ [cin0] ++ work46 ++ mid) ++ lo := by simpa only [List.append_assoc] using hpool_sp
    conv_lhs => arg 2; rw [hsp2]
    rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  have hcnt_sp := List.nodup_iff_count.mp (hview_sp ▸ hpool_sp ▸ hnd)
  have hnd_ov : oldView.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [oldView, List.count_append] at hw ⊢; omega
  have hm_len : m977.length = 26 := mul977Out16_len u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have hnd_mul : (u ++ work53).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
  have hm_nd : m977.Nodup := (mul977_16_conds u work53 (by simp [u, hv]) (by simp [work53]; omega) hnd_mul).2.2.2.2.2
  have hm_sub : ∀ w ∈ m977, w ∈ u ++ work53 := fun w hw => by
    simp only [m977, mul977Out16, List.mem_append] at hw
    rcases hw with (h | h) | h
    · exact List.mem_append_left _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop h)
  have hmd16 : m977.drop 16 = work53.drop 43 := mul977Out16_drop16 u work53 (by simp [u, hv]) (by simp [work53]; omega)
  have hov_d16 : (oldView.drop 16).take (32 + g) = (view.take 240).take (32 + g) := by
    simp only [oldView, List.drop_append, List.drop_eq_nil_of_le (show lo.length ≤ 16 by simp [lo]; omega),
      show lo.length = 16 by simp [lo]; omega, Nat.sub_self, List.drop_zero, List.nil_append]
  set src2 := m977.drop 16 ++ z6 ++ u
  have hnd_a2 : (cin0 :: (src2 ++ (oldView.drop 16).take (32 + g) ++ car)).Nodup := by
    dsimp only [src2]; rw [hmd16, hov_d16]
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hw53_sp := (List.take_append_drop 43 work53).symm
    have hv240_sp := (List.take_append_drop (32 + g) (view.take 240)).symm
    (conv at hw => lhs; rw [hw53_sp, hv240_sp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_cp : (m977.take 16 ++ lo).Nodup := by
    have hm16_nd : (m977.take 16).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := List.nodup_iff_count.mp hm_nd w
      have hm_sp := (List.take_append_drop 16 m977).symm
      (conv at hw => lhs; rw [hm_sp])
      simp only [List.count_append] at hw ⊢; omega
    have hlo_nd : lo.Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
    refine List.nodup_append.mpr ⟨hm16_nd, hlo_nd, fun a ha b hb hab => ?_⟩
    subst hab
    have h_uw := hm_sub a (List.mem_of_mem_take ha)
    have hw := hcnt_sp a; have p2 := List.count_pos_iff.mpr hb
    rcases List.mem_append.mp h_uw with hu' | hw' <;>
      (have p1 := List.count_pos_iff.mpr ‹_›; simp only [List.count_append] at hw; omega)
  have hnd_tm : (oldView.take 16 ++ u ++ work46).Nodup := by
    rw [hlo_eq]; apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w; simp only [List.count_append] at hw ⊢; omega
  -- Number-theoretic decomposition of `V`:
  set V := regValue view s.basis
  set oldV := (2 ^ 16 * V) % ECDSAAdd.p
  have holdV_lt : oldV < ECDSAAdd.p := Nat.mod_lt _ (by norm_num [ECDSAAdd.p])
  have hgood_fwd : GoodRedc16Fwd g oldV := hgood
  set uVal := (inv977_16 * (oldV % 2 ^ 16)) % 2 ^ 16
  set qVal := (977 * uVal) / 2 ^ 16 + 2 ^ 16 * uVal
  have hu_lt : uVal < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hq_lt : qVal < 2 ^ 32 := by dsimp only [qVal]; omega
  have h977_mod : (977 * uVal) % 2 ^ 16 = oldV % 2 ^ 16 := mul977_inv_mod16 oldV
  have h2q_eq : 2 ^ 16 * qVal + oldV % 2 ^ 16 = uVal * secpC := by
    have hdm := Nat.div_add_mod (977 * uVal) (2 ^ 16); unfold secpC qVal; omega
  have hge_q : qVal ≤ oldV / 2 ^ 16 := hgood_fwd.trans (Nat.mod_le _ _)
  have hge_c : uVal * secpC ≤ oldV := by have hdm := Nat.div_add_mod oldV (2 ^ 16); omega
  have hredc := secp_redc16_exact oldV
  have hV_eq_redc : (oldV + uVal * ECDSAAdd.p) / 2 ^ 16 = V := by
    have hdiv_mul : 2 ^ 16 * ((oldV + uVal * ECDSAAdd.p) / 2 ^ 16) = oldV + uVal * ECDSAAdd.p := by
      have hd := Nat.div_add_mod (oldV + uVal * ECDSAAdd.p) (2 ^ 16); have hm : (oldV + uVal * ECDSAAdd.p) % 2 ^ 16 = 0 := hredc.1; omega
    have hfp1 : (2 ^ 16 : ECDSAAdd.Fp) * (((oldV + uVal * ECDSAAdd.p) / 2 ^ 16 : Nat) : ECDSAAdd.Fp) = (oldV : ECDSAAdd.Fp) := by
      have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hdiv_mul
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, mul_zero, add_zero] at hc; exact hc
    have hfp2 : (oldV : ECDSAAdd.Fp) = (2 ^ 16 : ECDSAAdd.Fp) * (V : ECDSAAdd.Fp) := by
      have hd := Nat.div_add_mod (2 ^ 16 * V) ECDSAAdd.p
      have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hd
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, zero_mul, zero_add] at hc; exact hc
    have hinj := mul_2Pow16_inj (hfp1.trans hfp2)
    have hval := congrArg ZMod.val hinj
    have hq_lt' : (oldV + uVal * ECDSAAdd.p) / 2 ^ 16 < ECDSAAdd.p := Nat.div_lt_of_lt_mul (by nlinarith)
    rwa [ZMod.val_natCast_of_lt hq_lt', ZMod.val_natCast_of_lt hv_lt] at hval
  have hsub_eq_2q : oldV - uVal * secpC = 2 ^ 16 * (oldV / 2 ^ 16 - qVal) := by have hdm := Nat.div_add_mod oldV (2 ^ 16); omega
  have hV_decomp : V = (oldV / 2 ^ 16 - qVal) + 2 ^ 240 * uVal := by
    have hp_c := secp_p_add_c
    have hsum : oldV + uVal * ECDSAAdd.p = (oldV - uVal * secpC) + 2 ^ 16 * (2 ^ 240 * uVal) := by
      have : uVal * ECDSAAdd.p + uVal * secpC = uVal * 2 ^ 256 := by rw [← Nat.mul_add, hp_c]
      have h256 : 2 ^ 256 = 2 ^ 16 * 2 ^ 240 := by norm_num
      have hmul : uVal * 2 ^ 256 = 2 ^ 16 * (2 ^ 240 * uVal) := by rw [h256]; ring
      omega
    rw [← hV_eq_redc, hsum, hsub_eq_2q, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 16)]
  have hlow_lt : oldV / 2 ^ 16 - qVal < 2 ^ 240 := by
    have hp_lt : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
    have hdiv_lt : oldV / 2 ^ 16 < 2 ^ 240 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hs0_u : regValue u s.basis = uVal := by
    rw [regValue_drop_eq view 240 (by omega)]; change V / 2 ^ 240 = uVal
    rw [hV_decomp, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 240), Nat.div_eq_of_lt hlow_lt, zero_add]
  have hs0_ov : regValue oldView s.basis = 2 ^ 16 * (oldV / 2 ^ 16 - qVal) := by
    have hlo0 : regValue lo s.basis = 0 := (regValue_zero lo s.basis).mpr (fun w hw => hp0 w (List.mem_of_mem_drop hw))
    have htak : regValue (view.take 240) s.basis = oldV / 2 ^ 16 - qVal := by
      rw [regValue_take_eq view 240 (by omega)]; change V % 2 ^ 240 = oldV / 2 ^ 16 - qVal
      rw [hV_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
    rw [show oldView = lo ++ view.take 240 from rfl, regValue_append, show lo.length = 16 by simp [lo]; omega, hlo0, zero_add, htak]
  rw [show redc16InvOpt g view pool =
      mul977Oop16Fwd u work53 ++
      addInPlacePad src2 ((oldView.drop 16).take (32 + g)) car cin0 ++
      copyRegister none (m977.take 16) lo ++
      mul977Oop16Rev u work53 ++
      truncMulInv977InvOpt (oldView.take 16) u work46 from rfl]
  rw [run_append, run_append, run_append, run_append]
  generalize ((((m.take _).take _).take _).take _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  set s1 := run (mul977Oop16Fwd u work53) m1 s
  have h1 := mul977Oop16Fwd_correct u work53 (by simp [u, hv]) (by simp [work53]; omega) hnd_mul s m1
    (fun w hw => hp0 w (List.mem_of_mem_take hw))
  have hm1_eq : s1 = run (mul977Oop16Fwd u work53) [] s :=
    run_meas_zero_irrel _ s m1 [] (mul977Oop16Fwd_counts u work53 (by simp [u, hv]) (by simp [work53]; omega)).2.1
  have hs1_m977 : regValue m977 s1.basis = 977 * uVal := by rw [h1.2.2, hs0_u]
  have hs1_u : regValue u s1.basis = uVal := (regValue_congr _ _ _ (fun w hw => h1.2.1 w (fun hm => by
    have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))).trans hs0_u
  have hs1_z6 : ∀ w ∈ z6, s1.basis w = false := fun w hw =>
    (h1.2.1 w (fun hm => by have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hs1_src2 : regValue src2 s1.basis = qVal := by
    have ht10 : regValue (m977.drop 16) s1.basis = (977 * uVal) / 2 ^ 16 := by
      rw [regValue_drop_eq m977 16 (by omega) s1.basis, hs1_m977]
    have hz6_v : regValue z6 s1.basis = 0 := (regValue_zero _ _).mpr hs1_z6
    dsimp only [src2]
    rw [regValue_append, regValue_append, ht10, hz6_v, hs1_u, List.length_append,
        show (m977.drop 16).length = 10 by simp [hm_len], show z6.length = 6 by simp [z6]; omega]
    dsimp only [qVal]; omega
  have hnot_ov_pre : ∀ w ∈ work53 ++ z6 ++ car ++ [cin0] ++ work46 ++ mid, w ∉ oldView := fun w hw hm => by
    have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw
    rcases List.mem_append.mp hm with hlo_m | hv_m <;>
      (have p2 := List.count_pos_iff.mpr ‹_›; simp only [List.count_append] at this p1; omega)
  have hs1_ov : regValue oldView s1.basis = 2 ^ 16 * (oldV / 2 ^ 16 - qVal) :=
    (regValue_congr _ _ _ (fun w hw => h1.2.1 w (fun hm => hnot_ov_pre w (by simp [hm]) hw))).trans hs0_ov
  have hs1_lo0 : ∀ w ∈ lo, s1.basis w = false := fun w hw =>
    (h1.2.1 w (fun hm => hnot_ov_pre w (by simp [hm]) (List.mem_append_left _ hw))).trans (hp0 w (List.mem_of_mem_drop hw))
  have hs1_car : ∀ w ∈ car, s1.basis w = false := fun w hw =>
    (h1.2.1 w (fun hm => by have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hs1_cin : s1.basis cin0 = false :=
    (h1.2.1 cin0 (fun hm => by have := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
    (hp0 cin0 hcin_mem)
  set s2 := run (addInPlacePad src2 ((oldView.drop 16).take (32 + g)) car cin0) m2 s1
  have h2 := addInPlacePad_correct src2 ((oldView.drop 16).take (32 + g)) car cin0
    (by simp [src2, hm_len, z6, u, hv, hov_len]; omega) (by simp [car, hov_len]; omega) hnd_a2 s1 m2 hs1_car
  have hs2_ov : regValue oldView s2.basis = 2 ^ 16 * (oldV / 2 ^ 16) := by
    have hfr : ∀ w ∈ oldView, w ∉ (oldView.drop 16).take (32 + g) → s2.basis w = s1.basis w := fun w _ hwn => h2.2.1 w hwn
    have hdel := regValue_slice_delta oldView 16 (32 + g) (by omega) hnd_ov s1.basis s2.basis hfr
    have hsl1 : regValue ((oldView.drop 16).take (32 + g)) s1.basis = (oldV / 2 ^ 16 - qVal) % 2 ^ (32 + g) := by
      rw [regValue_slice_eq oldView 16 (32 + g) (by omega), hs1_ov, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 16)]
    have hnowrap : (oldV / 2 ^ 16 - qVal) % 2 ^ (32 + g) + qVal < 2 ^ (32 + g) := by
      have h32g : 2 ^ 32 < 2 ^ (32 + g) := Nat.pow_lt_pow_right (by decide) (by omega)
      have heq : (oldV / 2 ^ 16 - qVal) + qVal = oldV / 2 ^ 16 := by omega
      have hgf : qVal ≤ ((oldV / 2 ^ 16 - qVal) + qVal) % 2 ^ (32 + g) := heq.symm ▸ hgood_fwd
      exact mod_add_lt_of_le_mod (hq_lt.trans h32g) hgf
    have hsl2 : regValue ((oldView.drop 16).take (32 + g)) s2.basis = (oldV / 2 ^ 16 - qVal) % 2 ^ (32 + g) + qVal := by
      rw [h2.2.2, hs1_src2, hsl1, hs1_cin, Bool.toNat_false, Nat.add_zero,
        show ((oldView.drop 16).take (32 + g)).length = 32 + g by simp [hov_len]; omega,
        Nat.add_comm qVal, Nat.mod_eq_of_lt hnowrap]
    rw [hs1_ov, hsl1, hsl2] at hdel; omega
  have hs2_not_ov : ∀ w, w ∉ oldView → s2.basis w = s1.basis w := fun w hw =>
    h2.2.1 w (fun hm => hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
  have hnot_ov_u : ∀ w ∈ u, w ∉ oldView := fun w hw hm => by
    have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw
    rcases List.mem_append.mp hm with hlo_m | hv_m <;>
      (have p2 := List.count_pos_iff.mpr ‹_›; simp only [List.count_append] at this; omega)
  have hs2_lo0 : ∀ w ∈ lo, s2.basis w = false := fun w hw => by
    have hwn : w ∉ (oldView.drop 16).take (32 + g) := fun hm => by
      have hsp : oldView = lo ++ oldView.drop 16 := by rw [← hlo_eq]; exact (List.take_append_drop 16 oldView).symm
      have hc := List.nodup_iff_count.mp (hsp ▸ hnd_ov) w; have p1 := List.count_pos_iff.mpr hw
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); simp only [List.count_append] at hc; omega
    exact (h2.2.1 w hwn).trans (hs1_lo0 w hw)
  set s3 := run (copyRegister none (m977.take 16) lo) m3 s2
  have h3 := copyRegister_correct none (m977.take 16) lo (by simp [hm_len, lo]; omega) hnd_cp (by simp) s2 m3
  have hs3_ov : regValue oldView s3.basis = oldV := by
    have ht16 : regValue (m977.take 16) s2.basis = oldV % 2 ^ 16 := by
      have heq : regValue (m977.take 16) s2.basis = regValue (m977.take 16) s1.basis :=
        regValue_congr _ _ _ (fun w hw => hs2_not_ov w (by
          rcases List.mem_append.mp (hm_sub w (List.mem_of_mem_take hw)) with h | h
          · exact hnot_ov_u w h
          · exact hnot_ov_pre w (by simp [h])))
      rw [heq, regValue_take_eq m977 16 (by omega) s1.basis, hs1_m977, h977_mod]
    have hlo3 : regValue lo s3.basis = oldV % 2 ^ 16 := by
      rw [h3.2.2, (regValue_zero lo _).mpr hs2_lo0, copyValue, ht16, Nat.zero_xor]
    have hd16 : regValue (oldView.drop 16) s3.basis = oldV / 2 ^ 16 := by
      have hsp : oldView = lo ++ oldView.drop 16 := by rw [← hlo_eq]; exact (List.take_append_drop 16 oldView).symm
      have heq : regValue (oldView.drop 16) s3.basis = regValue (oldView.drop 16) s2.basis :=
        regValue_congr _ _ _ (fun w hw => h3.2.1 w (fun hm => by
          have hc := List.nodup_iff_count.mp (hsp ▸ hnd_ov) w; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hw
          simp only [List.count_append] at hc; omega))
      rw [heq, regValue_drop_eq oldView 16 (by omega) s2.basis, hs2_ov, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 16)]
    have hsp : oldView = lo ++ oldView.drop 16 := by rw [← hlo_eq]; exact (List.take_append_drop 16 oldView).symm
    conv_lhs => rw [hsp]
    rw [regValue_append, show lo.length = 16 by simp [lo]; omega, hlo3, hd16]
    have hdm := Nat.div_add_mod oldV (2 ^ 16); omega
  have hs3_not_ov : ∀ w, w ∉ oldView → s3.basis w = s1.basis w := fun w hw =>
    (h3.2.1 w (fun hm => hw (List.mem_append_left _ hm))).trans (hs2_not_ov w hw)
  set s4 := run (mul977Oop16Rev u work53) m4 s3
  have h4 := mul977Oop16Rev_roundtrip u work53 (by simp [u, hv]) (by simp [work53]; omega) hnd_mul s s3 m4
    (fun w hw => hp0 w (List.mem_of_mem_take hw))
    (fun w hw => by
      rw [← hm1_eq]; apply hs3_not_ov w
      rcases List.mem_append.mp hw with hu' | hw'
      · exact hnot_ov_u w hu'
      · exact hnot_ov_pre w (by simp [hw']))
  have hs4_ov : regValue oldView s4.basis = oldV :=
    (regValue_congr _ _ _ (fun w hw => h4.2.2 w (fun hm => hnot_ov_pre w (by simp [hm]) hw))).trans hs3_ov
  have hs4_u : regValue u s4.basis = uVal := by
    have hwn : ∀ w ∈ u, w ∉ work53 := fun w hw hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
    exact (regValue_congr _ _ _ (fun w hw =>
      ((h4.2.2 w (hwn w hw)).trans (hs3_not_ov w (hnot_ov_u w hw))).trans (h1.2.1 w (hwn w hw)))).trans hs0_u
  have hs4_w46 : ∀ w ∈ work46, s4.basis w = false := fun w hw => by
    have hwn : w ∉ work53 := fun hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
    exact ((h4.2.2 w hwn).trans (hs3_not_ov w (hnot_ov_pre w (by simp [hw])))).trans
      ((h1.2.1 w hwn).trans (hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
  have hs4_ov16 : regValue (oldView.take 16) s4.basis = oldV % 2 ^ 16 := by
    rw [regValue_take_eq oldView 16 (by omega), hs4_ov]
  set s5 := run (truncMulInv977InvOpt (oldView.take 16) u work46) m5 s4
  have h5 := truncMulInv977InvOpt_correct (oldView.take 16) u work46
    (by simp [hov_len]) (by simp [u, hv]) (by simp [work46]; omega) hnd_tm s4 m5 hs4_w46
    (by rw [hs4_u, hs4_ov16])
  have hs5_ov : regValue oldView s5.basis = oldV :=
    (regValue_congr _ _ _ (fun w hw => h5.2.1 w (fun hu_m => hnot_ov_u w hu_m hw))).trans hs4_ov
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · have hwn_v : w ∉ view := fun hm => hw (List.mem_append_left _ hm)
    have hwn_p : w ∉ pool := fun hm => hw (List.mem_append_right _ hm)
    have hwn_u : w ∉ u := fun hm => hwn_v (List.mem_of_mem_drop hm)
    have hwn_ov : w ∉ oldView := fun hm => by
      rcases List.mem_append.mp hm with hlo_m | hv_m
      · exact hwn_p (List.mem_of_mem_drop hlo_m)
      · exact hwn_v (List.mem_of_mem_take hv_m)
    have hwn53 : w ∉ work53 := fun hm => hwn_p (List.mem_of_mem_take hm)
    rw [h5.2.1 w hwn_u, h4.2.2 w hwn53, hs3_not_ov w hwn_ov, h1.2.1 w hwn53]
  · simp only [lifoInvState, List.mem_append] at hw
    rcases hw with hu_m | hpre_m
    · exact h5.2.2 w hu_m
    · rw [hpool_pre_eq] at hpre_m
      have hwn_u : w ∉ u := fun hu_m => by
        have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hu_m; have p2 := List.count_pos_iff.mpr hpre_m
        simp only [List.count_append] at this p2; omega
      rw [h5.2.1 w hwn_u]
      by_cases hw53 : w ∈ work53
      · exact h4.2.1 w hw53
      · rw [h4.2.2 w hw53, hs3_not_ov w (hnot_ov_pre w hpre_m), h1.2.1 w hw53]
        exact hp0 w (List.mem_of_mem_take (hpool_pre_eq ▸ hpre_m))
  · simp only [lifoInvState]; exact hs5_ov.symm ▸ holdV_lt
  · simp only [lifoInvState]; exact hs5_ov

attribute [local irreducible] tm977PrefixFwd tm977PrefixRev truncMulInv977Opt truncMulInv977InvOpt redc16FwdOpt redc16InvOpt


-- ============================================================================
-- SECTION 4e: `leaf2WrapOptProg` (846 + 4*g Tof, badMult = 4; -25 Tof & -1 guard per call)
-- ============================================================================

private theorem conj_ptriLeaf_bMod (z0 : Wire) (x prodAct leafHold : List Wire) (mid : Program) (bMod : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ leafHold.length)
    (hnd : (z0 :: (x ++ prodAct ++ leafHold)).Nodup)
    (hdisj_b : ∀ u ∈ bMod, u ∉ z0 :: (x ++ prodAct ++ leafHold))
    (s : State) (m : List Bool)
    (hz0 : s.basis z0 = false)
    (hpa0 : ∀ u ∈ prodAct, s.basis u = false)
    (hho0 : ∀ u ∈ leafHold, s.basis u = false)
    (hmid : ∀ mB : List Bool,
      let outB := run mid mB (run (ptriLeafFwd z0 x prodAct leafHold) [] s)
      outB.phase = (run (ptriLeafFwd z0 x prodAct leafHold) [] s).phase ∧
      ∀ u, u ∉ bMod → outB.basis u = (run (ptriLeafFwd z0 x prodAct leafHold) [] s).basis u) :
    let outS := run (ptriLeafFwd z0 x prodAct leafHold ++ mid ++ ptriLeafRev z0 x prodAct leafHold) m s
    ∃ mB : List Bool,
      outS.phase = s.phase ∧
      (∀ u, u ∉ bMod → outS.basis u = s.basis u) ∧
      (∀ u ∈ bMod, outS.basis u = (run mid mB (run (ptriLeafFwd z0 x prodAct leafHold) [] s)).basis u) := by
  have hc := ptriLeafFwd_correct z0 x prodAct leafHold hm hpa hho hnd s [] hz0 hpa0 hho0
  refine conj_bMod_correct (ptriLeafFwd z0 x prodAct leafHold) mid (ptriLeafRev z0 x prodAct leafHold)
    (prodAct ++ leafHold) bMod
    (fun u hu hm' => hdisj_b u hu (List.mem_cons_of_mem _ (by
      rcases List.mem_append.mp hm' with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h2)))
    s m
    (fun mF => run_meas_zero_irrel _ s mF [] (ptriLeafFwd_counts z0 x prodAct leafHold hm hpa hho).2)
    ⟨hc.1, hc.2.1⟩ hmid (fun t mR ht => ?_)
  have hr := ptriLeafRev_roundtrip z0 x prodAct leafHold hm hpa hho hnd s t mR hpa0 hho0
    (fun u hu => ht u (fun hmb => hdisj_b u hmb hu))
  refine ⟨hr.1, fun u hu => ?_, hr.2.2.2⟩
  rcases List.mem_append.mp hu with h1 | h2
  · exact (hr.2.1 u h1).trans (hpa0 u h1).symm
  · exact (hr.2.2.1 u h2).trans (hho0 u h2).symm

def leaf2WrapOptProg (g : Nat) (ya yb view work : List Wire) (wrapAdd : Bool) : Program :=
  let xBuf := work.take 33
  let prodAct := (work.drop 33).take 64
  let leafHold := (work.drop 97).take 496
  let scratch := work.drop 593
  let z0 := scratch.getD 0 0
  let loComp := scratch.take 31
  let car95 := (scratch.drop 31).take (94 + g)
  let cin95 := scratch.getD (125 + g) 0
  addOopPad true ya yb xBuf ++
  (ptriLeafFwd z0 xBuf prodAct leafHold ++
   (foldManyPad 64 g prodAct view (car95.take (63 + g)) cin95 [(1, wrapAdd), (65, !wrapAdd)] ++
    (copyRegister none (prodAct.take 31) loComp ++
     (notRegister loComp ++
      foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95 ++
      notRegister loComp) ++
     copyRegister none (prodAct.take 31) loComp) ++
    foldWrapped32 wrapAdd (.same (prodAct.getD 63 0)) g ((prodAct.drop 31).take 32) view scratch) ++
   ptriLeafRev z0 xBuf prodAct leafHold) ++
  eraseOopPad true ya yb xBuf

def GoodLeaf2WrapOpt (wrapAdd : Bool) (g pa : Nat) (v : ECDSAAdd.Fp) : Prop :=
  let folds := [(1, wrapAdd), (65, !wrapAdd)]
  let reg95Val : Nat := pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31)
  let v1 := v + foldManyDelta pa folds
  let v2 := v1 + (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (reg95Val : ECDSAAdd.Fp)
  foldManyGood 64 g pa v folds ∧
  GoodFold (!wrapAdd) 129 95 g reg95Val v1.val ∧
  GoodFoldWrapped32 wrapAdd 34 g ((pa / 2 ^ 31) % 2 ^ 32) ((pa / 2 ^ 63 : Nat) : Int) v2.val

theorem goodLeaf2WrapOpt_bad_card (wrapAdd : Bool) (g pa : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (hpa : pa < 2 ^ 64) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2WrapOpt wrapAdd g pa v)).card ≤
      4 * 2 ^ (256 - g) + (foldManyB2Units 64 [(1, wrapAdd), (65, !wrapAdd)] + if !wrapAdd then 8 else 0) * 2 ^ 221 := by
  let folds := [(1, wrapAdd), (65, !wrapAdd)]
  set reg95Val := pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31)
  have hlo : pa % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
  have hr95 : reg95Val < 2 ^ 95 := by dsimp only [reg95Val]; omega
  have hhi : (pa / 2 ^ 31) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  set b63 : Int := ((pa / 2 ^ 63 : Nat) : Int)
  have hb63 : 0 ≤ b63 ∧ b63 ≤ 1 := by
    have hd : pa / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul (by omega)
    dsimp only [b63]; omega
  set d1 : ECDSAAdd.Fp := foldManyDelta pa folds
  set d2 : ECDSAAdd.Fp := (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (reg95Val : ECDSAAdd.Fp)
  let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldManyGood 64 g pa v folds)
  let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold (!wrapAdd) 129 95 g reg95Val (v + d1).val)
  let B3 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapAdd 34 g ((pa / 2 ^ 31) % 2 ^ 32) b63 (v + d1 + d2).val)
  have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2WrapOpt wrapAdd g pa v) ⊆ (B1 ∪ B2) ∪ B3 := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3, GoodLeaf2WrapOpt] at hv ⊢
    by_contra hnot; push_neg at hnot; exact hv ⟨hnot.1.1, hnot.1.2, hnot.2⟩
  have h1 := foldMany_bad_card 64 g pa hpa folds (by
    intro p hp; simp only [folds, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega)
  have h1_bm : foldManyBadMult folds = 2 := rfl
  rw [h1_bm] at h1
  have h1' : B1.card ≤ 2 * 2 ^ (256 - g) + foldManyB2Units 64 folds * 2 ^ 221 := h1
  have h2 : B2.card ≤ 2 ^ (256 - g) + (if !wrapAdd then 2 ^ (129 + 95) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel heq
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold (!wrapAdd) 129 95 g reg95Val x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card (!wrapAdd) 129 95 g reg95Val hr95 (by omega))
  have h3 : B3.card ≤ 2 ^ (256 - g) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel (add_right_cancel heq)
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapAdd 34 g ((pa / 2 ^ 31) % 2 ^ 32) b63 x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B3] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
      (goodFoldWrapped32_bad_card wrapAdd 34 g ((pa / 2 ^ 31) % 2 ^ 32) b63 hg (by omega) hhi (Or.inr ⟨rfl, hb63.1, hb63.2⟩))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1' h2)) h3))
  have hp224 : 2 ^ (129 + 95) = 8 * 2 ^ 221 := by rw [show 129 + 95 = 3 + 221 by decide, pow_add]; norm_num
  rw [hp224] at hu
  dsimp only [folds] at hu
  rw [Nat.add_mul]
  cases wrapAdd <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hu ⊢ <;> omega

theorem leaf2WrapOptProg_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (ya yb view work : List Wire) (wrapAdd : Bool)
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length) :
    toffoliCount (leaf2WrapOptProg g ya yb view work wrapAdd) = 846 + 4 * g ∧
    measurementCount (leaf2WrapOptProg g ya yb view work wrapAdd) = 846 + 4 * g := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set scratch := work.drop 593
  set z0 := scratch.getD 0 0
  set loComp := scratch.take 31
  set car95 := (scratch.drop 31).take (94 + g)
  set cin95 := scratch.getD (125 + g) 0
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have ha1 := addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have he1 := eraseOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have hp1 := ptriLeafFwd_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hp2 := ptriLeafRev_counts z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have hfm := foldManyPad_counts 64 g prodAct view (car95.take (63 + g)) cin95 hpa (by omega) hv
    (by simp [car95, scratch]; omega) [(1, wrapAdd), (65, !wrapAdd)]
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
  have hcp := copyRegister_counts none (prodAct.take 31) loComp (by simp [hpa, loComp, scratch]; omega)
  have hnr := notRegister_counts loComp
  have hfw95 := foldWindowedPad_counts (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95
    (by simp [hpa, loComp, scratch]; omega) (by omega) hv (by omega) (by simp [car95, scratch]; omega)
  have hfw32 := foldWrapped32_counts wrapAdd (.same (prodAct.getD 63 0)) g hg (by omega)
    ((prodAct.drop 31).take 32) view scratch (by simp [hpa]) hv (by simp [scratch]; omega)
  have ha1t := ha1.1; have ha1m := ha1.2.1
  have he1t := he1.1; have he1m := he1.2.1
  simp only [hb, ↓reduceIte] at ha1t ha1m he1t he1m
  rw [hx] at hp1 hp2
  have hdef : leaf2WrapOptProg g ya yb view work wrapAdd =
      addOopPad true ya yb xBuf ++
      (ptriLeafFwd z0 xBuf prodAct leafHold ++
       (foldManyPad 64 g prodAct view (car95.take (63 + g)) cin95 [(1, wrapAdd), (65, !wrapAdd)] ++
        (copyRegister none (prodAct.take 31) loComp ++
         (notRegister loComp ++
          foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95 ++
          notRegister loComp) ++
         copyRegister none (prodAct.take 31) loComp) ++
        foldWrapped32 wrapAdd (.same (prodAct.getD 63 0)) g ((prodAct.drop 31).take 32) view scratch) ++
       ptriLeafRev z0 xBuf prodAct leafHold) ++
      eraseOopPad true ya yb xBuf := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append,
    ha1t, ha1m, he1t, he1m, hp1.1, hp1.2, hp2.1, hp2.2, hfm.1, hfm.2.1,
    hcp.1, hcp.2, hnr.1, hnr.2, hfw95.1, hfw95.2.1, hfw32.1, hfw32.2,
    Option.isSome, Bool.false_eq_true, ↓reduceIte,
    WrapExtra.andTof, WrapExtra.wc, List.length_cons, List.length_nil]
  have hsub : 64 + g - 1 = 63 + g := by omega
  have hsub2 : 95 + g - 1 = 94 + g := by omega
  exact ⟨by omega, by omega⟩

theorem leaf2WrapOptProg_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (ya yb view work : List Wire) (wrapAdd : Bool)
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
    (hnd : (ya ++ yb ++ view ++ work).Nodup) :
    ECDSAAdd.wires (leaf2WrapOptProg g ya yb view work wrapAdd) ⊆ (ya ++ yb ++ view ++ work).toFinset ∧
    GatePhysical (leaf2WrapOptProg g ya yb view work wrapAdd) ∧
    gateSlots (leaf2WrapOptProg g ya yb view work wrapAdd) ≤ 45000 + 80 * g := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set scratch := work.drop 593
  set z0 := scratch.getD 0 0
  set loComp := scratch.take 31
  set car95 := (scratch.drop 31).take (94 + g)
  set cin95 := scratch.getD (125 + g) 0
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hsc : 193 ≤ scratch.length := by simp [scratch]; omega
  have hw_sp : work = xBuf ++ prodAct ++ leafHold ++ scratch := by
    have a1 := (List.take_append_drop 33 work).symm
    have a2 : work.drop 33 = prodAct ++ work.drop 97 := by simpa [prodAct, List.drop_drop] using (List.take_append_drop 64 (work.drop 33)).symm
    have a3 : work.drop 97 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 496 (work.drop 97)).symm
    simp only [List.append_assoc]; rw [← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin95_eq : cin95 = scratch[125 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin95_m : cin95 ∈ scratch := hcin95_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = loComp ++ car95 ++ [cin95] ++ scratch.drop (126 + g) := by
    have a1 := (List.take_append_drop 31 scratch).symm
    have a2 : scratch.drop 31 = car95 ++ scratch.drop (125 + g) := by
      simpa [car95, List.drop_drop, show 31 + (94 + g) = 125 + g by omega] using (List.take_append_drop (94 + g) (scratch.drop 31)).symm
    have a3 : scratch.drop (125 + g) = [cin95] ++ scratch.drop (126 + g) := by
      simpa [← hcin95_eq, show (125 + g) + 1 = 126 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 125 + g) (by omega)
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc, loComp]
  have hpa63_eq : prodAct.getD 63 0 = prodAct[63]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hpa_sp : prodAct = prodAct.take 31 ++ (prodAct.drop 31).take 32 ++ [prodAct.getD 63 0] := by
    have a1 := (List.take_append_drop 31 prodAct).symm
    have a2 : prodAct.drop 31 = (prodAct.drop 31).take 32 ++ prodAct.drop 63 := by
      simpa [List.drop_drop] using (List.take_append_drop 32 (prodAct.drop 31)).symm
    have a3 : prodAct.drop 63 = [prodAct.getD 63 0] ++ prodAct.drop 64 := by
      simpa [← hpa63_eq] using List.drop_eq_getElem_cons (l := prodAct) (i := 63) (by omega)
    have a4 : prodAct.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
    rw [a4, List.append_nil] at a3
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hnd_add : (ya ++ yb ++ xBuf).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho_add := oop_conds_of_nodup (by omega) hnd_add
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hcar63_sp : car95 = car95.take (63 + g) ++ car95.drop (63 + g) := (List.take_append_drop (63 + g) car95).symm
  have hnd_fm : (cin95 :: (prodAct ++ view ++ car95.take (63 + g))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    (conv at hu => lhs; rw [hcar63_sp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_cp : (prodAct.take 31 ++ loComp).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    (conv at hu => lhs; rw [hpa_sp])
    simp only [List.count_append] at hu ⊢; omega
  have hnd_fw95 : (cin95 :: ((prodAct ++ loComp) ++ view ++ car95)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_fw32 : (WrapExtra.toList (.same (prodAct.getD 63 0)) ++ (prodAct.drop 31).take 32 ++ view ++ scratch).Nodup := by
    dsimp only [WrapExtra.toList]
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    (conv at hu => lhs; rw [hpa_sp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have pa1 := addOopPad_props true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2
  have ca1 := addOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have pe1 := eraseOopPad_props true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2
  have ce1 := eraseOopPad_counts true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
  have pp1 := ptriLeafFwd_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have pp2 := ptriLeafRev_props z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have pfm := foldManyPad_props 64 g prodAct view (car95.take (63 + g)) cin95 hpa (by omega) hv (by simp [car95]; omega) hnd_fm
    [(1, wrapAdd), (65, !wrapAdd)] (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
  have cfm := foldManyPad_counts 64 g prodAct view (car95.take (63 + g)) cin95 hpa (by omega) hv (by simp [car95]; omega)
    [(1, wrapAdd), (65, !wrapAdd)] (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
  have pcp := copyRegister_props_none (prodAct.take 31) loComp (by simp [hpa, loComp]; omega) hnd_cp
  have pfw95 := foldWindowedPad_props (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95
    (by simp [hpa, loComp]; omega) (by omega) hv (by omega) (by simp [car95]; omega) hnd_fw95
  have cfw95 := foldWindowedPad_counts (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95
    (by simp [hpa, loComp]; omega) (by omega) hv (by omega) (by simp [car95]; omega)
  have pfw32 := foldWrapped32_props wrapAdd (.same (prodAct.getD 63 0)) g hg (by omega)
    ((prodAct.drop 31).take 32) view scratch (by simp [hpa]) hv (by omega) hnd_fw32
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  let sup := (ya ++ yb ++ view ++ work).toFinset
  have s_add : (ya ++ yb ++ xBuf).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_append] at hu ⊢
    rcases hu with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (hx_m u h))
  have s_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | ((h | h) | h)
    · exact Or.inr (hsc_m _ hz0_m)
    · exact Or.inr (hx_m _ h)
    · exact Or.inr (hpa_m _ h)
    · exact Or.inr (hho_m _ h))
  have s_fm : (cin95 :: (prodAct ++ view ++ car95.take (63 + g))).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | ((h | h) | h)
    · exact Or.inr (hsc_m _ hcin95_m)
    · exact Or.inr (hpa_m _ h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hsc_m _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h)))))
  have s_cp : (prodAct.take 31 ++ loComp).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_append] at hu ⊢
    rcases hu with h | h
    · exact Or.inr (hpa_m _ (List.mem_of_mem_take h))
    · exact Or.inr (hsc_m _ (List.mem_of_mem_take h)))
  have s_nr : ECDSAAdd.wires (notRegister loComp) ⊆ sup :=
    (notRegister_wires_sub loComp).trans (list_sub_toFinset (fun u hu => List.mem_append_right _ (hsc_m _ (List.mem_of_mem_take hu))))
  have s_fw95 : (cin95 :: ((prodAct ++ loComp) ++ view ++ car95)).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | (((h | h) | h) | h)
    · exact Or.inr (hsc_m _ hcin95_m)
    · exact Or.inr (hpa_m _ h)
    · exact Or.inr (hsc_m _ (List.mem_of_mem_take h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hsc_m _ (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  have s_fw32 : (WrapExtra.toList (.same (prodAct.getD 63 0)) ++ (prodAct.drop 31).take 32 ++ view ++ scratch).toFinset ⊆ sup :=
    list_sub_toFinset (fun u hu => by
      simp only [WrapExtra.toList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with ((rfl | h) | h) | h
      · exact Or.inr (hpa_m _ (hpa63_eq ▸ List.getElem_mem _))
      · exact Or.inr (hpa_m _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hsc_m _ h))
  have p_mid95 := conj_props _ _ _ sup ⟨pcp.1.trans s_cp, pcp.2⟩
    (conj_props _ _ _ sup ⟨s_nr, notRegister_phys loComp⟩ ⟨pfw95.1.trans s_fw95, pfw95.2⟩ ⟨s_nr, notRegister_phys loComp⟩)
    ⟨pcp.1.trans s_cp, pcp.2⟩
  have p_body := conj_props _ _ _ sup ⟨pfm.1.trans s_fm, pfm.2⟩ p_mid95 ⟨pfw32.1.trans s_fw32, pfw32.2.1⟩
  have p_ptri := conj_props _ _ _ sup ⟨pp1.1.trans s_ptri, pp1.2.1⟩ p_body ⟨pp2.1.trans s_ptri, pp2.2.1⟩
  have p_all := conj_props _ _ _ sup ⟨pa1.1.trans s_add, pa1.2⟩ p_ptri ⟨pe1.1.trans s_add, pe1.2⟩
  refine ⟨p_all.1, p_all.2, ?_⟩
  have hdef : leaf2WrapOptProg g ya yb view work wrapAdd =
      addOopPad true ya yb xBuf ++
      (ptriLeafFwd z0 xBuf prodAct leafHold ++
       (foldManyPad 64 g prodAct view (car95.take (63 + g)) cin95 [(1, wrapAdd), (65, !wrapAdd)] ++
        (copyRegister none (prodAct.take 31) loComp ++
         (notRegister loComp ++
          foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95 ++
          notRegister loComp) ++
         copyRegister none (prodAct.take 31) loComp) ++
        foldWrapped32 wrapAdd (.same (prodAct.getD 63 0)) g ((prodAct.drop 31).take 32) view scratch) ++
       ptriLeafRev z0 xBuf prodAct leafHold) ++
      eraseOopPad true ya yb xBuf := rfl
  rw [hdef]
  have hpa_t31 : (prodAct.take 31).length = 31 := by simp [hpa]
  have hlo_len : loComp.length = 31 := by simp [loComp]; omega
  simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, hpa_t31, hlo_len]
  have q1 := ca1.2.2; have q2 := ce1.2.2; have q3 := pp1.2.2; have q4 := pp2.2.2
  have q5 := cfm.2.2; have q6 := cfw95.2.2; have q7 := pfw32.2.2
  simp only [hb, hx, hpa, List.length_cons, List.length_nil] at q1 q2 q3 q4 q5 q6 q7 ⊢
  omega

theorem leaf2WrapOptProg_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (ya yb view work : List Wire) (wrapAdd : Bool)
    (ha : ya.length = 32) (hb : yb.length = 32) (hv : view.length = 256) (hw : 786 ≤ work.length)
    (hnd : (ya ++ yb ++ view ++ work).Nodup)
    (s : State) (m : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let pa := (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat / 2
      GoodLeaf2WrapOpt wrapAdd g pa ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (leaf2WrapOptProg g ya yb view work wrapAdd) m s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    let pv := ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if wrapAdd then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * (pv : ECDSAAdd.Fp) +
        (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * B ^ 6 * ((2 * (2 ^ 31 - 1) : Nat) : ECDSAAdd.Fp) := by
  set xBuf := work.take 33
  set prodAct := (work.drop 33).take 64
  set leafHold := (work.drop 97).take 496
  set scratch := work.drop 593
  set z0 := scratch.getD 0 0
  set loComp := scratch.take 31
  set car95 := (scratch.drop 31).take (94 + g)
  set cin95 := scratch.getD (125 + g) 0
  have hx : xBuf.length = 33 := by simp [xBuf]; omega
  have hpa : prodAct.length = 64 := by simp [prodAct]; omega
  have hho : leafHold.length = 496 := by simp [leafHold]; omega
  have hsc : 193 ≤ scratch.length := by simp [scratch]; omega
  have hw_sp : work = xBuf ++ prodAct ++ leafHold ++ scratch := by
    have a1 := (List.take_append_drop 33 work).symm
    have a2 : work.drop 33 = prodAct ++ work.drop 97 := by simpa [prodAct, List.drop_drop] using (List.take_append_drop 64 (work.drop 33)).symm
    have a3 : work.drop 97 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 496 (work.drop 97)).symm
    simp only [List.append_assoc]; rw [← a3, ← a2, ← a1]
  have hz0_eq : z0 = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_m : z0 ∈ scratch := hz0_eq ▸ List.getElem_mem _
  have hcin95_eq : cin95 = scratch[125 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin95_m : cin95 ∈ scratch := hcin95_eq ▸ List.getElem_mem _
  have hsc_sp : scratch = loComp ++ car95 ++ [cin95] ++ scratch.drop (126 + g) := by
    have a1 := (List.take_append_drop 31 scratch).symm
    have a2 : scratch.drop 31 = car95 ++ scratch.drop (125 + g) := by
      simpa [car95, List.drop_drop, show 31 + (94 + g) = 125 + g by omega] using (List.take_append_drop (94 + g) (scratch.drop 31)).symm
    have a3 : scratch.drop (125 + g) = [cin95] ++ scratch.drop (126 + g) := by
      simpa [← hcin95_eq, show (125 + g) + 1 = 126 + g by omega] using List.drop_eq_getElem_cons (l := scratch) (i := 125 + g) (by omega)
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc, loComp]
  have hpa63_eq : prodAct.getD 63 0 = prodAct[63]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hpa_sp : prodAct = prodAct.take 31 ++ (prodAct.drop 31).take 32 ++ [prodAct.getD 63 0] := by
    have a1 := (List.take_append_drop 31 prodAct).symm
    have a2 : prodAct.drop 31 = (prodAct.drop 31).take 32 ++ prodAct.drop 63 := by
      simpa [List.drop_drop] using (List.take_append_drop 32 (prodAct.drop 31)).symm
    have a3 : prodAct.drop 63 = [prodAct.getD 63 0] ++ prodAct.drop 64 := by
      simpa [← hpa63_eq] using List.drop_eq_getElem_cons (l := prodAct) (i := 63) (by omega)
    have a4 : prodAct.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
    rw [a4, List.append_nil] at a3
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc]
  have hcnt := List.nodup_iff_count.mp (hw_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hw_sp ▸ hnd)
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu hmw => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmw
    simp only [List.count_append] at this; omega
  have hx_m : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hpa_m : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hho_m : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hsc_m : ∀ u ∈ scratch, u ∈ work := fun u hu => List.mem_of_mem_drop hu
  have hnd_add : (ya ++ yb ++ xBuf).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho_add := oop_conds_of_nodup (by omega) hnd_add
  have hnd_ptri : (z0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hzc : [z0].count u ≤ scratch.count u := by
      have hsp0 : scratch = z0 :: scratch.drop 1 := by simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
      rw [hsp0, List.count_cons, List.count_cons, List.count_nil]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hzc ⊢; omega
  have hcar63_sp : car95 = car95.take (63 + g) ++ car95.drop (63 + g) := (List.take_append_drop (63 + g) car95).symm
  have hnd_fm : (cin95 :: (prodAct ++ view ++ car95.take (63 + g))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    (conv at hu => lhs; rw [hcar63_sp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_cp : (prodAct.take 31 ++ loComp).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    (conv at hu => lhs; rw [hpa_sp])
    simp only [List.count_append] at hu ⊢; omega
  have hnd_lo : loComp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_append] at hu ⊢; omega
  have hnd_fw95 : (cin95 :: ((prodAct ++ loComp) ++ view ++ car95)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_fw32 : (WrapExtra.toList (.same (prodAct.getD 63 0)) ++ (prodAct.drop 31).take 32 ++ view ++ scratch).Nodup := by
    dsimp only [WrapExtra.toList]
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    (conv at hu => lhs; rw [hpa_sp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hdisj_v_add : ∀ u ∈ view, u ∉ ya ++ yb ++ xBuf := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    simp only [List.mem_append] at hm
    rcases hm with (h | h) | h <;> (have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega)
  have hdisj_v_ptri : ∀ u ∈ view, u ∉ z0 :: (xBuf ++ prodAct ++ leafHold) := fun u hu hm => by
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | ((h | h) | h)
    · exact hdisj_vw z0 hu (hsc_m _ hz0_m)
    · exact hdisj_vw u hu (hx_m _ h)
    · exact hdisj_vw u hu (hpa_m _ h)
    · exact hdisj_vw u hu (hho_m _ h)
  have hdisj_v_cp : ∀ u ∈ view, u ∉ prodAct.take 31 ++ loComp := fun u hu hm => by
    rcases List.mem_append.mp hm with h | h
    · exact hdisj_vw u hu (hpa_m _ (List.mem_of_mem_take h))
    · exact hdisj_vw u hu (hsc_m _ (List.mem_of_mem_take h))
  have hdisj_v_lo : ∀ u ∈ view, u ∉ loComp := fun u hu hm => hdisj_vw u hu (hsc_m _ (List.mem_of_mem_take hm))
  set s1 := run (addOopPad true ya yb xBuf) [] s
  have ha1 := addOopPad_correct true ya yb xBuf (by omega) (by simp [hx, hb]) (Or.inr rfl)
    ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2 s [] (fun u hu => hw0 u (hx_m u (List.mem_of_mem_drop hu)))
  have hx_hd : s.basis (xBuf.headD 0) = false := by
    cases h : xBuf with | nil => simp [h] at hx | cons y _ => exact hw0 y (hx_m y (h ▸ List.mem_cons_self))
  have hx_val : regValue xBuf s1.basis = regValue ya s.basis + regValue yb s.basis := by
    have hlt : regValue ya s.basis + regValue yb s.basis < 2 ^ 33 := by
      have a := ha ▸ regValue_lt ya s.basis; have b := hb ▸ regValue_lt yb s.basis; omega
    rw [ha1.2.2, hx_hd, Bool.toNat_false, Nat.add_zero, hx, Nat.mod_eq_of_lt hlt]
  have hs1_pa : ∀ u ∈ prodAct, s1.basis u = false := fun u hu =>
    (ha1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hpa_m u hu))
  have hs1_ho : ∀ u ∈ leafHold, s1.basis u = false := fun u hu =>
    (ha1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hho_m u hu))
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu =>
    (ha1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hw0 u (hsc_m u hu))
  have hs1_v : regValue view s1.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu => ha1.2.1 u (fun hm => hdisj_vw u hu (hx_m u hm)))
  set s2 := run (ptriLeafFwd z0 xBuf prodAct leafHold) [] s1
  have hp1 := ptriLeafFwd_correct z0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri s1 [] (hs1_sc _ hz0_m) hs1_pa hs1_ho
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu =>
    (hp1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs1_sc u hu)
  have hs2_v : regValue view s2.basis = regValue view s.basis :=
    (regValue_congr _ _ _ (fun u hu => hp1.2.1 u (fun hm => by
      rcases List.mem_append.mp hm with h | h
      · exact hdisj_vw u hu (hpa_m u h)
      · exact hdisj_vw u hu (hho_m u h)))).trans hs1_v
  set pa := regValue prodAct s2.basis
  have hsum_lt : regValue ya s.basis + regValue yb s.basis < 2 ^ 33 := by
    have a := ha ▸ regValue_lt ya s.basis; have b := hb ▸ regValue_lt yb s.basis; omega
  have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hsum_lt)
  have h2pa : 2 * pa = (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat := by
    have h2e := hp1.2.2; rw [hx, hx_val] at h2e
    have hcast : ((2 * pa : Nat) : Int) = ((ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat : Int) := by
      rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
    exact Int.ofNat.inj hcast
  have hpa_eq : pa = (ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)).toNat / 2 := by omega
  have hpa_lt : pa < 2 ^ 64 := hpa ▸ regValue_lt prodAct s2.basis
  have hpa_b63 : (s2.basis (prodAct.getD 63 0)).toNat = pa / 2 ^ 63 := by
    have hd63 := regValue_drop_eq prodAct 63 (by omega) s2.basis
    have hdrop : prodAct.drop 63 = [prodAct.getD 63 0] := by
      have a3 : prodAct.drop 63 = [prodAct.getD 63 0] ++ prodAct.drop 64 := by
        simpa [← hpa63_eq] using List.drop_eq_getElem_cons (l := prodAct) (i := 63) (by omega)
      have a4 : prodAct.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
      rw [a4, List.append_nil] at a3; exact a3
    rw [hdrop, regValue_one] at hd63; exact hd63
  let folds := [(1, wrapAdd), (65, !wrapAdd)]
  set fmProg := foldManyPad 64 g prodAct view (car95.take (63 + g)) cin95 folds
  set mid95 := copyRegister none (prodAct.take 31) loComp ++
    (notRegister loComp ++ foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95 ++ notRegister loComp) ++
    copyRegister none (prodAct.take 31) loComp
  set fw32Prog := foldWrapped32 wrapAdd (.same (prodAct.getD 63 0)) g ((prodAct.drop 31).take 32) view scratch
  set bodyProg := fmProg ++ mid95 ++ fw32Prog
  have hgood' : GoodLeaf2WrapOpt wrapAdd g pa ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) := by
    rw [hs2_v, hpa_eq]; exact hgood
  have hbody_run : ∀ mB : List Bool,
      let outB := run bodyProg mB s2
      outB.phase = s2.phase ∧
      (∀ u, u ∉ view → outB.basis u = s2.basis u) ∧
      regValue view outB.basis < ECDSAAdd.p ∧
      ((regValue view outB.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) +
          foldManyDelta pa folds +
          (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) *
            ((pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31) : Nat) : ECDSAAdd.Fp) +
          (if wrapAdd then (1 : ECDSAAdd.Fp) else -1) *
            (((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (((pa / 2 ^ 31) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) +
             ((2 ^ 256 : Nat) : ECDSAAdd.Fp) * ((pa / 2 ^ 63 : Nat) : ECDSAAdd.Fp)) := by
    intro mB
    obtain ⟨mA, mM, mC, hmB⟩ := run_append3 fmProg mid95 fw32Prog mB s2
    dsimp only [bodyProg]; rw [hmB]
    set tA := run fmProg mA s2
    have kA := foldManyPad_correct 64 g prodAct view (car95.take (63 + g)) cin95 hpa (by omega) hv
      (by simp [car95]; omega) hnd_fm folds
      (fun p hp => by simp only [folds, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
      s2 mA (hs2_sc _ hcin95_m)
      (fun u hu => hs2_sc u (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hu))))
      (hs2_v ▸ hv_lt) hgood'.1
    have htA_pa : regValue prodAct tA.basis = pa :=
      regValue_congr _ _ _ (fun u hu => kA.2.1 u (fun hm => hdisj_vw u hm (hpa_m u hu)))
    have htA_sc : ∀ u ∈ scratch, tA.basis u = false := fun u hu =>
      (kA.2.1 u (fun hm => hdisj_vw u hm (hsc_m u hu))).trans (hs2_sc u hu)
    -- Analyze `mid95` on `tA` via `conj_copy_bMod` + `conj_not_bMod`:
    set tA1 := run (copyRegister none (prodAct.take 31) loComp) [] tA
    have kcp1 := copyRegister_correct none (prodAct.take 31) loComp (by simp [hpa, loComp]; omega) hnd_cp (by simp) tA []
    set tA2 := run (notRegister loComp) [] tA1
    have knr1 := notRegister_val loComp hnd_lo tA1 []
    have hdisj_pa_lo : ∀ u ∈ prodAct, u ∉ loComp := fun u hu hm => by
      have := hcnt_sc u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this; omega
    have htA2_reg95 : regValue (prodAct ++ loComp) tA2.basis = pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31) := by
      have hpa2 : regValue prodAct tA2.basis = pa :=
        (regValue_congr _ _ _ (fun u hu => (knr1.2.1 u (hdisj_pa_lo u hu)).trans (kcp1.2.1 u (hdisj_pa_lo u hu)))).trans htA_pa
      have hlo1 : regValue loComp tA1.basis = pa % 2 ^ 31 := by
        rw [kcp1.2.2, (regValue_zero loComp tA.basis).mpr (fun u hu => htA_sc u (List.mem_of_mem_take hu)),
            copyValue, Nat.zero_xor, regValue_take_eq prodAct 31 (by omega), htA_pa]
      have hlo2 : regValue loComp tA2.basis = 2 ^ 31 - 1 - pa % 2 ^ 31 := by
        rw [knr1.2.2, show loComp.length = 31 by simp [loComp]; omega, hlo1]
      rw [regValue_append, hpa, hpa2, hlo2]
    have htA2_v : regValue view tA2.basis = regValue view tA.basis :=
      regValue_congr _ _ _ (fun u hu => (knr1.2.1 u (hdisj_v_lo u hu)).trans (kcp1.2.1 u (hdisj_v_lo u hu)))
    have htA2_cin : tA2.basis cin95 = false := by
      have hnl : cin95 ∉ loComp := fun hm => by
        have := hcnt_sc cin95; have p1 := List.count_pos_iff.mpr hm
        simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
      exact ((knr1.2.1 cin95 hnl).trans (kcp1.2.1 cin95 hnl)).trans (htA_sc cin95 hcin95_m)
    have htA2_car : ∀ u ∈ car95, tA2.basis u = false := fun u hu => by
      have hnl : u ∉ loComp := fun hm => by
        have := hcnt_sc u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu
        simp only [List.count_append] at this; omega
      exact ((knr1.2.1 u hnl).trans (kcp1.2.1 u hnl)).trans (htA_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    have kfw95_all : ∀ mF,
        let outF := run (foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95) mF tA2
        outF.phase = tA2.phase ∧
        (∀ u, u ∉ view → outF.basis u = tA2.basis u) ∧
        regValue view outF.basis < ECDSAAdd.p ∧
        ((regValue view outF.basis : Nat) : ECDSAAdd.Fp) =
          ((regValue view tA2.basis : Nat) : ECDSAAdd.Fp) +
            (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) *
              ((regValue (prodAct ++ loComp) tA2.basis : Nat) : ECDSAAdd.Fp) := by
      intro mF
      exact foldWindowedPad_correct (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95
        (by simp [hpa, loComp]; omega) (by omega) hv (by omega) (by simp [car95]; omega) hnd_fw95
        tA2 mF htA2_cin htA2_car (htA2_v ▸ kA.2.2.1)
        (by
          have hg2 : GoodFold (!wrapAdd) 129 95 g (pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31))
            (((regValue view s2.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta pa folds).val := hgood'.2.1
          have kA_fp : ((regValue view tA.basis : Nat) : ECDSAAdd.Fp) =
            ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta pa folds := kA.2.2.2
          rw [htA2_reg95, htA2_v]; rwa [← kA_fp, ZMod.val_natCast_of_lt kA.2.2.1] at hg2)
    have hcj_not := fun mN => conj_not_bMod loComp
      (foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95) view
      hnd_lo hdisj_v_lo tA1 mN (fun mF => ⟨(kfw95_all mF).1, (kfw95_all mF).2.1⟩)
    have hcj_cp := conj_copy_bMod (prodAct.take 31) loComp
      (notRegister loComp ++ foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95 ++ notRegister loComp) view
      (by simp [hpa, loComp]; omega) hnd_cp hdisj_v_cp tA mM
      (fun u hu => htA_sc u (List.mem_of_mem_take hu))
      (fun mN => ⟨(hcj_not mN).choose_spec.1, (hcj_not mN).choose_spec.2.1⟩)
    rcases hcj_cp with ⟨mN, hpM, hfrM, hvM1⟩
    rcases hcj_not mN with ⟨mF, _, _, hvM2⟩
    set tB := run mid95 mM tA
    have kF := kfw95_all mF
    have htB_v_eq : regValue view tB.basis = regValue view (run (foldWindowedPad (!wrapAdd) 129 95 g (prodAct ++ loComp) view car95 cin95) mF tA2).basis :=
      regValue_congr _ _ _ (fun u hu => (hvM1 u hu).trans (hvM2 u hu))
    have htB_lt : regValue view tB.basis < ECDSAAdd.p := htB_v_eq ▸ kF.2.2.1
    have htB_fp : ((regValue view tB.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta pa folds +
          (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) *
            ((pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31) : Nat) : ECDSAAdd.Fp) := by
      rw [htB_v_eq, kF.2.2.2, htA2_v, htA2_reg95, kA.2.2.2]
    have htB_sc : ∀ u ∈ scratch, tB.basis u = false := fun u hu =>
      (hfrM u (fun hm => hdisj_vw u hm (hsc_m u hu))).trans (htA_sc u hu)
    have htB_mid : regValue ((prodAct.drop 31).take 32) tB.basis = (pa / 2 ^ 31) % 2 ^ 32 := by
      have heq : regValue ((prodAct.drop 31).take 32) tB.basis = regValue ((prodAct.drop 31).take 32) s2.basis :=
        regValue_congr _ _ _ (fun u hu =>
          (hfrM u (fun hm => hdisj_vw u hm (hpa_m u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))).trans
          (kA.2.1 u (fun hm => hdisj_vw u hm (hpa_m u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))))
      rw [heq, regValue_slice_eq prodAct 31 32 (by omega)]
    have htB_b63 : WrapExtra.val (.same (prodAct.getD 63 0)) tB.basis = ((pa / 2 ^ 63 : Nat) : Int) := by
      dsimp only [WrapExtra.val]
      have hbit : tB.basis (prodAct.getD 63 0) = s2.basis (prodAct.getD 63 0) :=
        (hfrM _ (fun hm => hdisj_vw _ hm (hpa_m _ (hpa63_eq ▸ List.getElem_mem _)))).trans
        (kA.2.1 _ (fun hm => hdisj_vw _ hm (hpa_m _ (hpa63_eq ▸ List.getElem_mem _))))
      rw [hbit, hpa_b63]
    have kC := foldWrapped32_correct wrapAdd (.same (prodAct.getD 63 0)) g hg (by omega)
      ((prodAct.drop 31).take 32) view scratch (by simp [hpa]) hv (by omega) hnd_fw32
      tB mC htB_sc htB_lt (by
        have hg3 : GoodFoldWrapped32 wrapAdd 34 g ((pa / 2 ^ 31) % 2 ^ 32) ((pa / 2 ^ 63 : Nat) : Int)
          (((regValue view s2.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta pa folds +
            (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 129 : Nat) : ECDSAAdd.Fp) *
              ((pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31) : Nat) : ECDSAAdd.Fp)).val := hgood'.2.2
        dsimp only [WrapExtra.wc]; rw [htB_mid, htB_b63]
        rwa [← htB_fp, ZMod.val_natCast_of_lt htB_lt] at hg3)
    refine ⟨kC.1.trans (hpM.trans kA.1), fun u hu => (kC.2.1 u hu).trans ((hfrM u hu).trans (kA.2.1 u hu)),
      kC.2.2.1, ?_⟩
    rw [kC.2.2.2, htB_fp, htB_mid, htB_b63]; simp only [Int.cast_natCast]
  have hcj_ptri := fun m1 => conj_ptriLeaf_bMod z0 xBuf prodAct leafHold bodyProg view
    (by omega) (by omega) (by rw [hx, hho]) hnd_ptri hdisj_v_ptri s1 m1 (hs1_sc _ hz0_m) hs1_pa hs1_ho
    (fun mB => ⟨(hbody_run mB).1, (hbody_run mB).2.1⟩)
  have hcj_add := conj_addOop_bMod true ya yb xBuf
    (ptriLeafFwd z0 xBuf prodAct leafHold ++ bodyProg ++ ptriLeafRev z0 xBuf prodAct leafHold) view
    (by omega) (by simp [hx, hb]) (Or.inr rfl) ho_add.1 ho_add.2.1 ho_add.2.2.1 ho_add.2.2.2 hdisj_v_add s m
    (fun u hu => hw0 u (hx_m u (List.mem_of_mem_drop hu)))
    (fun m1 => ⟨(hcj_ptri m1).choose_spec.1, (hcj_ptri m1).choose_spec.2.1⟩)
  rcases hcj_add with ⟨m1, hp_out, hfr_out, hv_out1⟩
  rcases hcj_ptri m1 with ⟨mB, _, _, hv_out2⟩
  have hb := hbody_run mB
  have hrv_out : regValue view (run (leaf2WrapOptProg g ya yb view work wrapAdd) m s).basis =
      regValue view (run bodyProg mB s2).basis :=
    regValue_congr _ _ _ (fun u hu => (hv_out1 u hu).trans (hv_out2 u hu))
  refine ⟨hp_out, hfr_out, hrv_out ▸ hb.2.2.1, ?_⟩
  rw [hrv_out, hb.2.2.2, hs2_v]
  set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
  set pv := ptriVal 33 ((regValue ya s.basis + regValue yb s.basis : Nat) : Int)
  have h2pa_fp : ((2 * pa : Nat) : ECDSAAdd.Fp) = (pv : ECDSAAdd.Fp) := by
    have h1 : ((2 * pa : Nat) : Int) = pv := by rw [h2pa, Int.toNat_of_nonneg hpb.1]
    have hc := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h1
    simpa only [Int.cast_natCast] using hc
  have hpa_lo : pa % 2 ^ 31 ≤ 2 ^ 31 - 1 := by have := Nat.mod_lt pa (Nat.two_pow_pos 31); omega
  have hpa_split : 2 * pa = 2 * (pa % 2 ^ 31) + 2 ^ 32 * ((pa / 2 ^ 31) % 2 ^ 32) + 2 ^ 64 * (pa / 2 ^ 63) := by
    have d1 := Nat.div_add_mod pa (2 ^ 31)
    have d2 := Nat.div_add_mod (pa / 2 ^ 31) (2 ^ 32)
    have hdiv : (pa / 2 ^ 31) / 2 ^ 32 = pa / 2 ^ 63 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [hdiv] at d2; omega
  have hpa_fp_split : (pv : ECDSAAdd.Fp) =
      2 * ((pa % 2 ^ 31 : Nat) : ECDSAAdd.Fp) + B * (((pa / 2 ^ 31) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) +
      B ^ 2 * ((pa / 2 ^ 63 : Nat) : ECDSAAdd.Fp) := by
    rw [← h2pa_fp, hpa_split]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, B, ← Nat.cast_pow, ← pow_mul]
  have hfm_eq : foldManyDelta pa folds = (if wrapAdd then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2) * (pv : ECDSAAdd.Fp) := by
    dsimp only [folds, foldManyDelta]
    have h65 : ((2 ^ 65 : Nat) : ECDSAAdd.Fp) * (pa : ECDSAAdd.Fp) = B ^ 2 * ((2 * pa : Nat) : ECDSAAdd.Fp) := by
      dsimp only [B]; push_cast; ring
    have h1' : ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * (pa : ECDSAAdd.Fp) = ((2 * pa : Nat) : ECDSAAdd.Fp) := by push_cast; ring
    rw [mul_assoc _ ((2 ^ 1 : Nat) : ECDSAAdd.Fp), h1', mul_assoc _ ((2 ^ 65 : Nat) : ECDSAAdd.Fp), h65, h2pa_fp]
    cases wrapAdd <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> ring
  have hreg95_fp : ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((pa + 2 ^ 64 * (2 ^ 31 - 1 - pa % 2 ^ 31) : Nat) : ECDSAAdd.Fp) =
      B ^ 4 * (pv : ECDSAAdd.Fp) + B ^ 6 * ((2 * (2 ^ 31 - 1) : Nat) : ECDSAAdd.Fp) -
      2 * B ^ 6 * ((pa % 2 ^ 31 : Nat) : ECDSAAdd.Fp) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpa_lo]
    have h129_pa : ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (pa : ECDSAAdd.Fp) = B ^ 4 * ((2 * pa : Nat) : ECDSAAdd.Fp) := by
      dsimp only [B]; push_cast; ring
    have h193_eq : ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((2 ^ 64 : Nat) : ECDSAAdd.Fp) = 2 * B ^ 6 := by
      dsimp only [B]; push_cast; ring
    calc ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((pa : ECDSAAdd.Fp) + ((2 ^ 64 : Nat) : ECDSAAdd.Fp) * (((2 ^ 31 - 1 : Nat) : ECDSAAdd.Fp) - ((pa % 2 ^ 31 : Nat) : ECDSAAdd.Fp)))
        = ((2 ^ 129 : Nat) : ECDSAAdd.Fp) * (pa : ECDSAAdd.Fp) + (((2 ^ 129 : Nat) : ECDSAAdd.Fp) * ((2 ^ 64 : Nat) : ECDSAAdd.Fp)) * (((2 ^ 31 - 1 : Nat) : ECDSAAdd.Fp) - ((pa % 2 ^ 31 : Nat) : ECDSAAdd.Fp)) := by ring
      _ = B ^ 4 * (pv : ECDSAAdd.Fp) + B ^ 6 * ((2 * (2 ^ 31 - 1) : Nat) : ECDSAAdd.Fp) - 2 * B ^ 6 * ((pa % 2 ^ 31 : Nat) : ECDSAAdd.Fp) := by
          rw [h129_pa, h2pa_fp, h193_eq]; push_cast; ring
  have h224_eq : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
  have h256_eq : ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = B ^ 8 := by dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
  rw [hfm_eq, mul_assoc _ ((2 ^ 129 : Nat) : ECDSAAdd.Fp), hreg95_fp, h224_eq, h256_eq]
  cases wrapAdd <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · linear_combination B ^ 6 * hpa_fp_split
  · linear_combination -B ^ 6 * hpa_fp_split

-- ============================================================================
-- SECTION 4f: `leafSeq35TreeProg` (1017 + g Tof, badMult = 1, 790 pool wires; -87 Tof)
-- ============================================================================

private def parXor4 (a b c d t : Wire) : Program :=
  [CX a t, CX b t, CX c t, CX d t]

private theorem parXor4_props (a b c d t : Wire) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) (hdt : d ≠ t) :
    toffoliCount (parXor4 a b c d t) = 0 ∧
    measurementCount (parXor4 a b c d t) = 0 ∧
    gateSlots (parXor4 a b c d t) = 4 ∧
    ECDSAAdd.wires (parXor4 a b c d t) ⊆ ([a, b, c, d, t] : List Wire).toFinset ∧
    GatePhysical (parXor4 a b c d t) := by
  refine ⟨rfl, rfl, rfl, fun w hw => ?_, fun i hi => ?_⟩
  · simp [parXor4, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto
  · simp [parXor4] at hi; rcases hi with rfl | rfl | rfl | rfl <;>
      simp [RecordedQuantum.PhysicalInstr, ProperGate, hat, hbt, hct, hdt]

private theorem parXor4_run (a b c d t : Wire) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) (hdt : d ≠ t)
    (s : State) (m : List Bool) :
    let out := run (parXor4 a b c d t) m s
    out.phase = s.phase ∧
    (∀ u, u ≠ t → out.basis u = s.basis u) ∧
    out.basis t = ((((s.basis t ^^ s.basis a) ^^ s.basis b) ^^ s.basis c) ^^ s.basis d) := by
  refine ⟨by simp [parXor4, run], fun u hu => ?_, ?_⟩
  · simp [parXor4, run, writeBit, Function.update, hu]
  · simp [parXor4, run, writeBit, Function.update, hat, hbt, hct, hdt]

private def parXor8 (a0 a1 a2 a3 a4 a5 a6 a7 t : Wire) : Program :=
  [CX a0 t, CX a1 t, CX a2 t, CX a3 t, CX a4 t, CX a5 t, CX a6 t, CX a7 t]

private theorem parXor8_props (a0 a1 a2 a3 a4 a5 a6 a7 t : Wire)
    (h0 : a0 ≠ t) (h1 : a1 ≠ t) (h2 : a2 ≠ t) (h3 : a3 ≠ t)
    (h4 : a4 ≠ t) (h5 : a5 ≠ t) (h6 : a6 ≠ t) (h7 : a7 ≠ t) :
    toffoliCount (parXor8 a0 a1 a2 a3 a4 a5 a6 a7 t) = 0 ∧
    measurementCount (parXor8 a0 a1 a2 a3 a4 a5 a6 a7 t) = 0 ∧
    gateSlots (parXor8 a0 a1 a2 a3 a4 a5 a6 a7 t) = 8 ∧
    ECDSAAdd.wires (parXor8 a0 a1 a2 a3 a4 a5 a6 a7 t) ⊆ ([a0, a1, a2, a3, a4, a5, a6, a7, t] : List Wire).toFinset ∧
    GatePhysical (parXor8 a0 a1 a2 a3 a4 a5 a6 a7 t) := by
  refine ⟨rfl, rfl, rfl, fun w hw => ?_, fun i hi => ?_⟩
  · simp [parXor8, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto
  · simp [parXor8] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [RecordedQuantum.PhysicalInstr, ProperGate, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem parXor8_run (a0 a1 a2 a3 a4 a5 a6 a7 t : Wire)
    (h0 : a0 ≠ t) (h1 : a1 ≠ t) (h2 : a2 ≠ t) (h3 : a3 ≠ t)
    (h4 : a4 ≠ t) (h5 : a5 ≠ t) (h6 : a6 ≠ t) (h7 : a7 ≠ t)
    (s : State) (m : List Bool) :
    let out := run (parXor8 a0 a1 a2 a3 a4 a5 a6 a7 t) m s
    out.phase = s.phase ∧
    (∀ u, u ≠ t → out.basis u = s.basis u) ∧
    out.basis t = ((((((((s.basis t ^^ s.basis a0) ^^ s.basis a1) ^^ s.basis a2) ^^ s.basis a3) ^^ s.basis a4) ^^ s.basis a5) ^^ s.basis a6) ^^ s.basis a7) := by
  refine ⟨by simp [parXor8, run], fun u hu => ?_, ?_⟩
  · simp [parXor8, run, writeBit, Function.update, hu]
  · simp [parXor8, run, writeBit, Function.update, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem regValue_lsb (r : List Wire) (hr : 1 ≤ r.length) (b : Wire → Bool) :
    b (r.getD 0 0) = decide (regValue r b % 2 = 1) := by
  cases r with
  | nil => simp at hr
  | cons w ws =>
    have hc := regValue_cons w ws b
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    cases hbw : b w <;> simp [hbw] at hc ⊢ <;> omega

def leafSeq35TreeProg (g : Nat) (yReg view work : List Wire) : Program :=
  let y0 := yLimb yReg 0
  let y1 := yLimb yReg 1
  let y2 := yLimb yReg 2
  let y3 := yLimb yReg 3
  let y4 := yLimb yReg 4
  let y5 := yLimb yReg 5
  let y6 := yLimb yReg 6
  let y7 := yLimb yReg 7
  let xBuf := work.take 35
  let prodAct := (work.drop 35).take 68
  let leafHold := (work.drop 103).take 561
  let s0123_hi := (work.drop 664).take 33
  let rem94 := work.drop 697
  let s0123_0 := rem94.getD 0 0
  let s0123 := s0123_0 :: s0123_hi
  let s01 := prodAct.take 33
  let s23 := (prodAct.drop 33).take 33
  let s45 := leafHold.take 33
  let s67 := (leafHold.drop 33).take 33
  let s4567 := (leafHold.drop 66).take 34
  let cin68 := xBuf.getD 0 0
  let car68 := cin68 :: rem94.take (66 + g)
  let z0 := rem94.getD 0 0
  let t0123F := addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23
  let t0123R := eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01
  let t4567F := addOopPad true y4 y5 s45 ++ addOopPad true y6 y7 s67 ++ addOopPad true s45 s67 s4567
  let t4567R := eraseOopPad true s45 s67 s4567 ++ eraseOopPad true y6 y7 s67 ++ eraseOopPad true y4 y5 s45
  let px := parXor4 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0
  let px8 := parXor8 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
    (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68
  (t0123F ++ addOopPad true s01 s23 s0123 ++ t0123R) ++
  ((t4567F ++ addOopPad true s0123 s4567 xBuf ++ t4567R) ++
   (px ++
    (ptriLeafFwd z0 xBuf prodAct leafHold ++
     (px8 ++ foldWindowedPad0 false 1 68 g prodAct view car68 ++ px8) ++
     ptriLeafRev z0 xBuf prodAct leafHold) ++
    px) ++
   (t4567F ++ eraseOopPad true s0123 s4567 xBuf ++ t4567R)) ++
  (t0123F ++ eraseOopPad true s01 s23 s0123 ++ t0123R)

theorem leafSeq35TreeProg_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 789 ≤ work.length) :
    toffoliCount (leafSeq35TreeProg g yReg view work) = 1017 + g ∧
    measurementCount (leafSeq35TreeProg g yReg view work) = 1017 + g := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set xBuf := work.take 35
  set prodAct := (work.drop 35).take 68
  set leafHold := (work.drop 103).take 561
  set s0123_hi := (work.drop 664).take 33
  set rem94 := work.drop 697
  set s0123_0 := rem94.getD 0 0
  set s0123 := s0123_0 :: s0123_hi
  set s01 := prodAct.take 33
  set s23 := (prodAct.drop 33).take 33
  set s45 := leafHold.take 33
  set s67 := (leafHold.drop 33).take 33
  set s4567 := (leafHold.drop 66).take 34
  set cin68 := xBuf.getD 0 0
  set car68 := cin68 :: rem94.take (66 + g)
  have hx : xBuf.length = 35 := by simp [xBuf]; omega
  have hpa : prodAct.length = 68 := by simp [prodAct]; omega
  have hho : leafHold.length = 561 := by simp [leafHold]; omega
  have hs01 : s01.length = 33 := by simp [s01, hpa]
  have hs23 : s23.length = 33 := by simp [s23, hpa]
  have hs45 : s45.length = 33 := by simp [s45, hho]
  have hs67 : s67.length = 33 := by simp [s67, hho]
  have hs4567 : s4567.length = 34 := by simp [s4567, hho]
  have hs0123 : s0123.length = 34 := by simp [s0123, s0123_hi]; omega
  have a01 := addOopPad_counts true (yLimb yReg 0) (yLimb yReg 1) s01 (by simp [hyL]) (by simp [hs01, hyL]) (Or.inr rfl)
  have e01 := eraseOopPad_counts true (yLimb yReg 0) (yLimb yReg 1) s01 (by simp [hyL]) (by simp [hs01, hyL]) (Or.inr rfl)
  have a23 := addOopPad_counts true (yLimb yReg 2) (yLimb yReg 3) s23 (by simp [hyL]) (by simp [hs23, hyL]) (Or.inr rfl)
  have e23 := eraseOopPad_counts true (yLimb yReg 2) (yLimb yReg 3) s23 (by simp [hyL]) (by simp [hs23, hyL]) (Or.inr rfl)
  have a0123 := addOopPad_counts true s01 s23 s0123 (by omega) (by simp [hs0123, hs23]) (Or.inr rfl)
  have e0123 := eraseOopPad_counts true s01 s23 s0123 (by omega) (by simp [hs0123, hs23]) (Or.inr rfl)
  have a45 := addOopPad_counts true (yLimb yReg 4) (yLimb yReg 5) s45 (by simp [hyL]) (by simp [hs45, hyL]) (Or.inr rfl)
  have e45 := eraseOopPad_counts true (yLimb yReg 4) (yLimb yReg 5) s45 (by simp [hyL]) (by simp [hs45, hyL]) (Or.inr rfl)
  have a67 := addOopPad_counts true (yLimb yReg 6) (yLimb yReg 7) s67 (by simp [hyL]) (by simp [hs67, hyL]) (Or.inr rfl)
  have e67 := eraseOopPad_counts true (yLimb yReg 6) (yLimb yReg 7) s67 (by simp [hyL]) (by simp [hs67, hyL]) (Or.inr rfl)
  have a4567 := addOopPad_counts true s45 s67 s4567 (by omega) (by simp [hs4567, hs67]) (Or.inr rfl)
  have e4567 := eraseOopPad_counts true s45 s67 s4567 (by omega) (by simp [hs4567, hs67]) (Or.inr rfl)
  have ax := addOopPad_counts true s0123 s4567 xBuf (by omega) (by simp [hx, hs4567]) (Or.inr rfl)
  have ex := eraseOopPad_counts true s0123 s4567 xBuf (by omega) (by simp [hx, hs4567]) (Or.inr rfl)
  have p1 := ptriLeafFwd_counts s0123_0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have p2 := ptriLeafRev_counts s0123_0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho])
  have fw := foldWindowedPad0_counts false 1 68 g prodAct view car68 (by decide) hpa (by omega) hv (by omega) (by simp [car68, rem94]; omega)
  have hpx_t : toffoliCount (parXor4 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0) s0123_0) = 0 := rfl
  have hpx_m : measurementCount (parXor4 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0) s0123_0) = 0 := rfl
  have hpx8_t : toffoliCount (parXor8 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0)
      ((yLimb yReg 4).getD 0 0) ((yLimb yReg 5).getD 0 0) ((yLimb yReg 6).getD 0 0) ((yLimb yReg 7).getD 0 0) cin68) = 0 := rfl
  have hpx8_m : measurementCount (parXor8 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0)
      ((yLimb yReg 4).getD 0 0) ((yLimb yReg 5).getD 0 0) ((yLimb yReg 6).getD 0 0) ((yLimb yReg 7).getD 0 0) cin68) = 0 := rfl
  rw [hx] at p1 p2
  have hdef : leafSeq35TreeProg g yReg view work =
      ((addOopPad true (yLimb yReg 0) (yLimb yReg 1) s01 ++ addOopPad true (yLimb yReg 2) (yLimb yReg 3) s23) ++
       addOopPad true s01 s23 s0123 ++
       (eraseOopPad true (yLimb yReg 2) (yLimb yReg 3) s23 ++ eraseOopPad true (yLimb yReg 0) (yLimb yReg 1) s01)) ++
      (((addOopPad true (yLimb yReg 4) (yLimb yReg 5) s45 ++ addOopPad true (yLimb yReg 6) (yLimb yReg 7) s67 ++ addOopPad true s45 s67 s4567) ++
        addOopPad true s0123 s4567 xBuf ++
        (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true (yLimb yReg 6) (yLimb yReg 7) s67 ++ eraseOopPad true (yLimb yReg 4) (yLimb yReg 5) s45)) ++
       (parXor4 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0) s0123_0 ++
        (ptriLeafFwd s0123_0 xBuf prodAct leafHold ++
         (parXor8 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0)
            ((yLimb yReg 4).getD 0 0) ((yLimb yReg 5).getD 0 0) ((yLimb yReg 6).getD 0 0) ((yLimb yReg 7).getD 0 0) cin68 ++
          foldWindowedPad0 false 1 68 g prodAct view car68 ++
          parXor8 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0)
            ((yLimb yReg 4).getD 0 0) ((yLimb yReg 5).getD 0 0) ((yLimb yReg 6).getD 0 0) ((yLimb yReg 7).getD 0 0) cin68) ++
         ptriLeafRev s0123_0 xBuf prodAct leafHold) ++
        parXor4 ((yLimb yReg 0).getD 0 0) ((yLimb yReg 1).getD 0 0) ((yLimb yReg 2).getD 0 0) ((yLimb yReg 3).getD 0 0) s0123_0) ++
       ((addOopPad true (yLimb yReg 4) (yLimb yReg 5) s45 ++ addOopPad true (yLimb yReg 6) (yLimb yReg 7) s67 ++ addOopPad true s45 s67 s4567) ++
        eraseOopPad true s0123 s4567 xBuf ++
        (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true (yLimb yReg 6) (yLimb yReg 7) s67 ++ eraseOopPad true (yLimb yReg 4) (yLimb yReg 5) s45))) ++
      ((addOopPad true (yLimb yReg 0) (yLimb yReg 1) s01 ++ addOopPad true (yLimb yReg 2) (yLimb yReg 3) s23) ++
       eraseOopPad true s01 s23 s0123 ++
       (eraseOopPad true (yLimb yReg 2) (yLimb yReg 3) s23 ++ eraseOopPad true (yLimb yReg 0) (yLimb yReg 1) s01)) := rfl
  rw [hdef]
  simp only [toffoliCount_append, measurementCount_append,
    a01.1, a01.2.1, e01.1, e01.2.1, a23.1, a23.2.1, e23.1, e23.2.1,
    a0123.1, a0123.2.1, e0123.1, e0123.2.1,
    a45.1, a45.2.1, e45.1, e45.2.1, a67.1, a67.2.1, e67.1, e67.2.1,
    a4567.1, a4567.2.1, e4567.1, e4567.2.1, ax.1, ax.2.1, ex.1, ex.2.1,
    p1.1, p1.2, p2.1, p2.2, fw.1, fw.2.1, hpx_t, hpx_m, hpx8_t, hpx8_m,
    hyL 1 (by decide), hyL 3 (by decide), hyL 5 (by decide), hyL 7 (by decide),
    hs23, hs67, hs4567, ↓reduceIte]
  exact ⟨by omega, by omega⟩


private theorem xor4_parity_cancel (a b c d : Nat) :
    ((((decide (((a + b) + (c + d)) % 2 = 1) ^^ decide (a % 2 = 1)) ^^ decide (b % 2 = 1)) ^^
      decide (c % 2 = 1)) ^^ decide (d % 2 = 1)) = false := by
  have hmod : ((a + b) + (c + d)) % 2 = ((a % 2 + b % 2) + (c % 2 + d % 2)) % 2 := by omega
  rw [hmod]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases ha with h0 | h0 <;> rcases hb with h1 | h1 <;> rcases hc with h2 | h2 <;> rcases hd with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> decide

private theorem xor4_parity_restore (a b c d : Nat) :
    ((((false ^^ decide (a % 2 = 1)) ^^ decide (b % 2 = 1)) ^^
      decide (c % 2 = 1)) ^^ decide (d % 2 = 1)) = decide (((a + b) + (c + d)) % 2 = 1) := by
  have hmod : ((a + b) + (c + d)) % 2 = ((a % 2 + b % 2) + (c % 2 + d % 2)) % 2 := by omega
  rw [hmod]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases ha with h0 | h0 <;> rcases hb with h1 | h1 <;> rcases hc with h2 | h2 <;> rcases hd with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> decide

private theorem xor8_parity_cancel (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    ((((((((decide ((((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) % 2 = 1) ^^ decide (a0 % 2 = 1)) ^^
      decide (a1 % 2 = 1)) ^^ decide (a2 % 2 = 1)) ^^ decide (a3 % 2 = 1)) ^^
      decide (a4 % 2 = 1)) ^^ decide (a5 % 2 = 1)) ^^ decide (a6 % 2 = 1)) ^^ decide (a7 % 2 = 1)) = false := by
  have h1 := xor4_parity_cancel a0 a1 a2 a3
  have h2 := xor4_parity_cancel a4 a5 a6 a7
  have hmod : (((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) % 2 =
      (((a0 + a1) + (a2 + a3)) % 2 + ((a4 + a5) + (a6 + a7)) % 2) % 2 := by omega
  rw [hmod]
  have hu : ((a0 + a1) + (a2 + a3)) % 2 = 0 ∨ ((a0 + a1) + (a2 + a3)) % 2 = 1 := by omega
  have hv : ((a4 + a5) + (a6 + a7)) % 2 = 0 ∨ ((a4 + a5) + (a6 + a7)) % 2 = 1 := by omega
  generalize ((a0 + a1) + (a2 + a3)) % 2 = u at h1 hu ⊢
  generalize ((a4 + a5) + (a6 + a7)) % 2 = v at h2 hv ⊢
  generalize decide (a0 % 2 = 1) = b0 at h1 ⊢; generalize decide (a1 % 2 = 1) = b1 at h1 ⊢
  generalize decide (a2 % 2 = 1) = b2 at h1 ⊢; generalize decide (a3 % 2 = 1) = b3 at h1 ⊢
  generalize decide (a4 % 2 = 1) = b4 at h2 ⊢; generalize decide (a5 % 2 = 1) = b5 at h2 ⊢
  generalize decide (a6 % 2 = 1) = b6 at h2 ⊢; generalize decide (a7 % 2 = 1) = b7 at h2 ⊢
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at h1 <;>
     cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> simp_all)

private theorem xor8_parity_restore (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    ((((((((false ^^ decide (a0 % 2 = 1)) ^^
      decide (a1 % 2 = 1)) ^^ decide (a2 % 2 = 1)) ^^ decide (a3 % 2 = 1)) ^^
      decide (a4 % 2 = 1)) ^^ decide (a5 % 2 = 1)) ^^ decide (a6 % 2 = 1)) ^^ decide (a7 % 2 = 1)) =
      decide ((((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) % 2 = 1) := by
  have h := xor8_parity_cancel a0 a1 a2 a3 a4 a5 a6 a7
  generalize decide ((((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) % 2 = 1) = s at h ⊢
  generalize decide (a0 % 2 = 1) = b0 at h ⊢; generalize decide (a1 % 2 = 1) = b1 at h ⊢
  generalize decide (a2 % 2 = 1) = b2 at h ⊢; generalize decide (a3 % 2 = 1) = b3 at h ⊢
  generalize decide (a4 % 2 = 1) = b4 at h ⊢; generalize decide (a5 % 2 = 1) = b5 at h ⊢
  generalize decide (a6 % 2 = 1) = b6 at h ⊢; generalize decide (a7 % 2 = 1) = b7 at h ⊢
  cases s <;> simp only [Bool.false_xor, Bool.true_xor] at h ⊢
  · exact h
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> simp_all

private theorem tree4_compute_correct
    (a0 a1 a2 a3 s01 s23 dst34 : List Wire)
    (h0 : a0.length = 32) (h1 : a1.length = 32) (h2 : a2.length = 32) (h3 : a3.length = 32)
    (hs01 : s01.length = 33) (hs23 : s23.length = 33) (hdst : dst34.length = 34)
    (hnd : (a0 ++ a1 ++ a2 ++ a3 ++ s01 ++ s23 ++ dst34).Nodup)
    (st : State) (m : List Bool)
    (hzero : ∀ u ∈ s01 ++ s23 ++ dst34, st.basis u = false) :
    let tF := addOopPad true a0 a1 s01 ++ addOopPad true a2 a3 s23
    let tR := eraseOopPad true a2 a3 s23 ++ eraseOopPad true a0 a1 s01
    let out := run (tF ++ addOopPad true s01 s23 dst34 ++ tR) m st
    out.phase = st.phase ∧
    (∀ u, u ∉ dst34 → out.basis u = st.basis u) ∧
    regValue dst34 out.basis = (regValue a0 st.basis + regValue a1 st.basis) + (regValue a2 st.basis + regValue a3 st.basis) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have o01 := oop_conds_of_nodup (by omega) (show (a0 ++ a1 ++ s01).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have o23 := oop_conds_of_nodup (by omega) (show (a2 ++ a3 ++ s23).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have od := oop_conds_of_nodup (by omega) (show (s01 ++ s23 ++ dst34).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have hdisj1 : ∀ u ∈ dst34, u ∉ a0 ++ a1 ++ s01 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  have hdisj2 : ∀ u ∈ dst34, u ∉ a2 ++ a3 ++ s23 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  set st1 := run (addOopPad true a0 a1 s01) [] st
  have c01 := addOopPad_correct true a0 a1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl)
    o01.1 o01.2.1 o01.2.2.1 o01.2.2.2 st [] (fun u hu => hzero u (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop hu))))
  set st2 := run (addOopPad true a2 a3 s23) [] st1
  have hst1_s23 : ∀ u ∈ s23, st1.basis u = false := fun u hu =>
    (c01.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hzero u (List.mem_append_left _ (List.mem_append_right _ hu)))
  have c23 := addOopPad_correct true a2 a3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl)
    o23.1 o23.2.1 o23.2.2.1 o23.2.2.2 st1 [] (fun u hu => hst1_s23 u (List.mem_of_mem_drop hu))
  have hst2_dst : ∀ u ∈ dst34, st2.basis u = false := fun u hu =>
    (c23.2.1 u (fun hm => hdisj2 u hu (List.mem_append_right _ hm))).trans
    ((c01.2.1 u (fun hm => hdisj1 u hu (List.mem_append_right _ hm))).trans
     (hzero u (List.mem_append_right _ hu)))
  have cd_all : ∀ mB,
      let outB := run (addOopPad true s01 s23 dst34) mB st2
      outB.phase = st2.phase ∧
      (∀ u, u ∉ dst34 → outB.basis u = st2.basis u) ∧
      regValue dst34 outB.basis = (regValue a0 st.basis + regValue a1 st.basis) + (regValue a2 st.basis + regValue a3 st.basis) := by
    intro mB
    have cd := addOopPad_correct true s01 s23 dst34 (by omega) (by simp [hdst, hs23]) (Or.inr rfl)
      od.1 od.2.1 od.2.2.1 od.2.2.2 st2 mB (fun u hu => hst2_dst u (List.mem_of_mem_drop hu))
    have hd01 : st.basis (s01.headD 0) = false := by
      cases h : s01 with | nil => simp [h] at hs01 | cons y _ => exact hzero y (List.mem_append_left _ (List.mem_append_left _ (h ▸ List.mem_cons_self)))
    have hd23 : st1.basis (s23.headD 0) = false := by
      cases h : s23 with | nil => simp [h] at hs23 | cons y _ => exact hst1_s23 y (h ▸ List.mem_cons_self)
    have hdd : st2.basis (dst34.headD 0) = false := by
      cases h : dst34 with | nil => simp [h] at hdst | cons y _ => exact hst2_dst y (h ▸ List.mem_cons_self)
    have lt0 : regValue a0 st.basis < 2 ^ 32 := h0 ▸ regValue_lt a0 st.basis
    have lt1 : regValue a1 st.basis < 2 ^ 32 := h1 ▸ regValue_lt a1 st.basis
    have lt2 : regValue a2 st.basis < 2 ^ 32 := h2 ▸ regValue_lt a2 st.basis
    have lt3 : regValue a3 st.basis < 2 ^ 32 := h3 ▸ regValue_lt a3 st.basis
    have hv01 : regValue s01 st2.basis = regValue a0 st.basis + regValue a1 st.basis := by
      have heq : regValue s01 st2.basis = regValue s01 st1.basis :=
        regValue_congr _ _ _ (fun u hu => c23.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c01.2.2; rw [hd01, Bool.toNat_false, Nat.add_zero, hs01, Nat.mod_eq_of_lt (by omega)] at hr
      exact heq.trans hr
    have hv23 : regValue s23 st2.basis = regValue a2 st.basis + regValue a3 st.basis := by
      have ha2_1 : regValue a2 st1.basis = regValue a2 st.basis :=
        regValue_congr _ _ _ (fun u hu => c01.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have ha3_1 : regValue a3 st1.basis = regValue a3 st.basis :=
        regValue_congr _ _ _ (fun u hu => c01.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c23.2.2; rw [ha2_1, ha3_1, hd23, Bool.toNat_false, Nat.add_zero, hs23, Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    refine ⟨cd.1, cd.2.1, ?_⟩
    have hr := cd.2.2
    rw [hv01, hv23, hdd, Bool.toNat_false, Nat.add_zero, hdst, Nat.mod_eq_of_lt (by omega)] at hr
    exact hr
  have l2 := fun m1 => conj_addOop_bMod true a2 a3 s23 (addOopPad true s01 s23 dst34) dst34
    (by omega) (by simp [hs23, h3]) (Or.inr rfl) o23.1 o23.2.1 o23.2.2.1 o23.2.2.2 hdisj2 st1 m1
    (fun u hu => hst1_s23 u (List.mem_of_mem_drop hu))
    (fun mB => ⟨(cd_all mB).1, (cd_all mB).2.1⟩)
  have l1 := conj_addOop_bMod true a0 a1 s01
    (addOopPad true a2 a3 s23 ++ addOopPad true s01 s23 dst34 ++ eraseOopPad true a2 a3 s23) dst34
    (by omega) (by simp [hs01, h1]) (Or.inr rfl) o01.1 o01.2.1 o01.2.2.1 o01.2.2.2 hdisj1 st m
    (fun u hu => hzero u (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop hu))))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hd1⟩
  rcases l2 m1 with ⟨mB, _, _, hd2⟩
  have hrew : (addOopPad true a0 a1 s01 ++ addOopPad true a2 a3 s23) ++ addOopPad true s01 s23 dst34 ++
      (eraseOopPad true a2 a3 s23 ++ eraseOopPad true a0 a1 s01) =
      addOopPad true a0 a1 s01 ++ (addOopPad true a2 a3 s23 ++ addOopPad true s01 s23 dst34 ++ eraseOopPad true a2 a3 s23) ++
      eraseOopPad true a0 a1 s01 := by simp only [List.append_assoc]
  refine ⟨by rw [hrew]; exact hp_out, fun u hu => by rw [hrew]; exact hfr_out u hu, ?_⟩
  rw [hrew]
  have hrv : regValue dst34 (run (addOopPad true a0 a1 s01 ++ (addOopPad true a2 a3 s23 ++ addOopPad true s01 s23 dst34 ++ eraseOopPad true a2 a3 s23) ++ eraseOopPad true a0 a1 s01) m st).basis =
      regValue dst34 (run (addOopPad true s01 s23 dst34) mB st2).basis :=
    regValue_congr _ _ _ (fun u hu => (hd1 u hu).trans (hd2 u hu))
  exact hrv.trans (cd_all mB).2.2

private theorem tree4_erase_correct
    (a0 a1 a2 a3 s01 s23 dst34 : List Wire)
    (h0 : a0.length = 32) (h1 : a1.length = 32) (h2 : a2.length = 32) (h3 : a3.length = 32)
    (hs01 : s01.length = 33) (hs23 : s23.length = 33) (hdst : dst34.length = 34)
    (hnd : (a0 ++ a1 ++ a2 ++ a3 ++ s01 ++ s23 ++ dst34).Nodup)
    (st : State) (m : List Bool)
    (hzero : ∀ u ∈ s01 ++ s23, st.basis u = false)
    (hval : regValue dst34 st.basis = (regValue a0 st.basis + regValue a1 st.basis) + (regValue a2 st.basis + regValue a3 st.basis)) :
    let tF := addOopPad true a0 a1 s01 ++ addOopPad true a2 a3 s23
    let tR := eraseOopPad true a2 a3 s23 ++ eraseOopPad true a0 a1 s01
    let out := run (tF ++ eraseOopPad true s01 s23 dst34 ++ tR) m st
    out.phase = st.phase ∧
    (∀ u, u ∉ dst34 → out.basis u = st.basis u) ∧
    (∀ u ∈ dst34, out.basis u = false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have o01 := oop_conds_of_nodup (by omega) (show (a0 ++ a1 ++ s01).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have o23 := oop_conds_of_nodup (by omega) (show (a2 ++ a3 ++ s23).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have od := oop_conds_of_nodup (by omega) (show (s01 ++ s23 ++ dst34).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have hdisj1 : ∀ u ∈ dst34, u ∉ a0 ++ a1 ++ s01 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  have hdisj2 : ∀ u ∈ dst34, u ∉ a2 ++ a3 ++ s23 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  set st1 := run (addOopPad true a0 a1 s01) [] st
  have c01 := addOopPad_correct true a0 a1 s01 (by omega) (by simp [hs01, h1]) (Or.inr rfl)
    o01.1 o01.2.1 o01.2.2.1 o01.2.2.2 st [] (fun u hu => hzero u (List.mem_append_left _ (List.mem_of_mem_drop hu)))
  set st2 := run (addOopPad true a2 a3 s23) [] st1
  have hst1_s23 : ∀ u ∈ s23, st1.basis u = false := fun u hu =>
    (c01.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hzero u (List.mem_append_right _ hu))
  have c23 := addOopPad_correct true a2 a3 s23 (by omega) (by simp [hs23, h3]) (Or.inr rfl)
    o23.1 o23.2.1 o23.2.2.1 o23.2.2.2 st1 [] (fun u hu => hst1_s23 u (List.mem_of_mem_drop hu))
  have ed_all : ∀ mB,
      let outB := run (eraseOopPad true s01 s23 dst34) mB st2
      outB.phase = st2.phase ∧
      (∀ u, u ∉ dst34 → outB.basis u = st2.basis u) ∧
      (∀ u ∈ dst34, outB.basis u = false) := by
    intro mB
    let stCl : State := ⟨st2.phase, fun w => if w ∈ dst34 then false else st2.basis w⟩
    have cCl := addOopPad_correct true s01 s23 dst34 (by omega) (by simp [hdst, hs23]) (Or.inr rfl)
      od.1 od.2.1 od.2.2.1 od.2.2.2 stCl [] (fun u hu => by dsimp only [stCl]; simp [List.mem_of_mem_drop hu])
    have hd01 : st.basis (s01.headD 0) = false := by
      cases h : s01 with | nil => simp [h] at hs01 | cons y _ => exact hzero y (List.mem_append_left _ (h ▸ List.mem_cons_self))
    have hd23 : st1.basis (s23.headD 0) = false := by
      cases h : s23 with | nil => simp [h] at hs23 | cons y _ => exact hst1_s23 y (h ▸ List.mem_cons_self)
    have hdd : stCl.basis (dst34.headD 0) = false := by
      cases h : dst34 with | nil => simp [h] at hdst | cons y _ => dsimp only [stCl]; simp [h ▸ List.mem_cons_self]
    have lt0 : regValue a0 st.basis < 2 ^ 32 := h0 ▸ regValue_lt a0 st.basis
    have lt1 : regValue a1 st.basis < 2 ^ 32 := h1 ▸ regValue_lt a1 st.basis
    have lt2 : regValue a2 st.basis < 2 ^ 32 := h2 ▸ regValue_lt a2 st.basis
    have lt3 : regValue a3 st.basis < 2 ^ 32 := h3 ▸ regValue_lt a3 st.basis
    have hv01 : regValue s01 stCl.basis = regValue a0 st.basis + regValue a1 st.basis := by
      have heq0 : regValue s01 stCl.basis = regValue s01 st2.basis := regValue_congr _ _ _ (fun u hu => by dsimp only [stCl]; simp [od.1 u hu])
      have heq : regValue s01 st2.basis = regValue s01 st1.basis :=
        regValue_congr _ _ _ (fun u hu => c23.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c01.2.2; rw [hd01, Bool.toNat_false, Nat.add_zero, hs01, Nat.mod_eq_of_lt (by omega)] at hr
      exact heq0.trans (heq.trans hr)
    have hv23 : regValue s23 stCl.basis = regValue a2 st.basis + regValue a3 st.basis := by
      have heq0 : regValue s23 stCl.basis = regValue s23 st2.basis := regValue_congr _ _ _ (fun u hu => by dsimp only [stCl]; simp [od.2.1 u hu])
      have ha2_1 : regValue a2 st1.basis = regValue a2 st.basis :=
        regValue_congr _ _ _ (fun u hu => c01.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have ha3_1 : regValue a3 st1.basis = regValue a3 st.basis :=
        regValue_congr _ _ _ (fun u hu => c01.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c23.2.2; rw [ha2_1, ha3_1, hd23, Bool.toNat_false, Nat.add_zero, hs23, Nat.mod_eq_of_lt (by omega)] at hr
      exact heq0.trans hr
    have hdst_st2 : regValue dst34 st2.basis = (regValue a0 st.basis + regValue a1 st.basis) + (regValue a2 st.basis + regValue a3 st.basis) := by
      have heq : regValue dst34 st2.basis = regValue dst34 st.basis :=
        regValue_congr _ _ _ (fun u hu => (c23.2.1 u (fun hm => hdisj2 u hu (List.mem_append_right _ hm))).trans
          (c01.2.1 u (fun hm => hdisj1 u hu (List.mem_append_right _ hm))))
      exact heq.trans hval
    have hcl_eq : regValue dst34 (run (addOopPad true s01 s23 dst34) [] stCl).basis = regValue dst34 st2.basis := by
      have hr := cCl.2.2
      rw [hv01, hv23, hdd, Bool.toNat_false, Nat.add_zero, hdst, Nat.mod_eq_of_lt (by omega), ← hdst_st2] at hr
      exact hr
    have hbit_eq := basis_eq_of_regValue_eq dst34 st2.basis (run (addOopPad true s01 s23 dst34) [] stCl).basis hcl_eq.symm
    have er := eraseOopPad_roundtrip true s01 s23 dst34 (by omega) (by simp [hdst, hs23]) (Or.inr rfl)
      od.1 od.2.1 od.2.2.1 od.2.2.2 stCl st2 mB (fun u hu => by dsimp only [stCl]; simp [List.mem_of_mem_drop hu])
      (fun w hw => by
        rcases List.mem_append.mp hw with hs12 | hd'
        · have hnd' : w ∉ dst34 := by rcases List.mem_append.mp hs12 with h | h; exact od.1 w h; exact od.2.1 w h
          rw [cCl.2.1 w hnd']; dsimp only [stCl]; simp [hnd']
        · exact hbit_eq w hd')
    exact ⟨er.1, er.2.2, fun u hu => by rw [er.2.1 u hu]; dsimp only [stCl]; simp [hu]⟩
  have l2 := fun m1 => conj_addOop_bMod true a2 a3 s23 (eraseOopPad true s01 s23 dst34) dst34
    (by omega) (by simp [hs23, h3]) (Or.inr rfl) o23.1 o23.2.1 o23.2.2.1 o23.2.2.2 hdisj2 st1 m1
    (fun u hu => hst1_s23 u (List.mem_of_mem_drop hu))
    (fun mB => ⟨(ed_all mB).1, (ed_all mB).2.1⟩)
  have l1 := conj_addOop_bMod true a0 a1 s01
    (addOopPad true a2 a3 s23 ++ eraseOopPad true s01 s23 dst34 ++ eraseOopPad true a2 a3 s23) dst34
    (by omega) (by simp [hs01, h1]) (Or.inr rfl) o01.1 o01.2.1 o01.2.2.1 o01.2.2.2 hdisj1 st m
    (fun u hu => hzero u (List.mem_append_left _ (List.mem_of_mem_drop hu)))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hd1⟩
  rcases l2 m1 with ⟨mB, _, _, hd2⟩
  have hrew : (addOopPad true a0 a1 s01 ++ addOopPad true a2 a3 s23) ++ eraseOopPad true s01 s23 dst34 ++
      (eraseOopPad true a2 a3 s23 ++ eraseOopPad true a0 a1 s01) =
      addOopPad true a0 a1 s01 ++ (addOopPad true a2 a3 s23 ++ eraseOopPad true s01 s23 dst34 ++ eraseOopPad true a2 a3 s23) ++
      eraseOopPad true a0 a1 s01 := by simp only [List.append_assoc]
  refine ⟨by rw [hrew]; exact hp_out, fun u hu => by rw [hrew]; exact hfr_out u hu,
    fun u hu => by rw [hrew, hd1 u hu, hd2 u hu]; exact (ed_all mB).2.2 u hu⟩

private theorem tree4_accum_correct
    (a4 a5 a6 a7 s45 s67 s4567 acc34 dst35 : List Wire)
    (h4 : a4.length = 32) (h5 : a5.length = 32) (h6 : a6.length = 32) (h7 : a7.length = 32)
    (hs45 : s45.length = 33) (hs67 : s67.length = 33) (hs4567 : s4567.length = 34)
    (hacc : acc34.length = 34) (hdst : dst35.length = 35)
    (hnd : (a4 ++ a5 ++ a6 ++ a7 ++ s45 ++ s67 ++ s4567 ++ acc34 ++ dst35).Nodup)
    (st : State) (m : List Bool)
    (hzero : ∀ u ∈ s45 ++ s67 ++ s4567 ++ dst35, st.basis u = false) :
    let tF := addOopPad true a4 a5 s45 ++ addOopPad true a6 a7 s67 ++ addOopPad true s45 s67 s4567
    let tR := eraseOopPad true s45 s67 s4567 ++ eraseOopPad true a6 a7 s67 ++ eraseOopPad true a4 a5 s45
    let out := run (tF ++ addOopPad true acc34 s4567 dst35 ++ tR) m st
    out.phase = st.phase ∧
    (∀ u, u ∉ dst35 → out.basis u = st.basis u) ∧
    regValue dst35 out.basis = regValue acc34 st.basis + ((regValue a4 st.basis + regValue a5 st.basis) + (regValue a6 st.basis + regValue a7 st.basis)) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have o45 := oop_conds_of_nodup (by omega) (show (a4 ++ a5 ++ s45).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have o67 := oop_conds_of_nodup (by omega) (show (a6 ++ a7 ++ s67).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have o4567 := oop_conds_of_nodup (by omega) (show (s45 ++ s67 ++ s4567).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have od := oop_conds_of_nodup (by omega) (show (acc34 ++ s4567 ++ dst35).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have hdisj1 : ∀ u ∈ dst35, u ∉ a4 ++ a5 ++ s45 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  have hdisj2 : ∀ u ∈ dst35, u ∉ a6 ++ a7 ++ s67 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  have hdisj3 : ∀ u ∈ dst35, u ∉ s45 ++ s67 ++ s4567 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  set st1 := run (addOopPad true a4 a5 s45) [] st
  have c45 := addOopPad_correct true a4 a5 s45 (by omega) (by simp [hs45, h5]) (Or.inr rfl)
    o45.1 o45.2.1 o45.2.2.1 o45.2.2.2 st [] (fun u hu => hzero u (by simp [List.mem_of_mem_drop hu]))
  set st2 := run (addOopPad true a6 a7 s67) [] st1
  have hst1_s67 : ∀ u ∈ s67, st1.basis u = false := fun u hu =>
    (c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hzero u (by simp [hu]))
  have c67 := addOopPad_correct true a6 a7 s67 (by omega) (by simp [hs67, h7]) (Or.inr rfl)
    o67.1 o67.2.1 o67.2.2.1 o67.2.2.2 st1 [] (fun u hu => hst1_s67 u (List.mem_of_mem_drop hu))
  set st3 := run (addOopPad true s45 s67 s4567) [] st2
  have hst2_s4567 : ∀ u ∈ s4567, st2.basis u = false := fun u hu =>
    (c67.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    ((c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
     (hzero u (by simp [hu])))
  have c4567 := addOopPad_correct true s45 s67 s4567 (by omega) (by simp [hs4567, hs67]) (Or.inr rfl)
    o4567.1 o4567.2.1 o4567.2.2.1 o4567.2.2.2 st2 [] (fun u hu => hst2_s4567 u (List.mem_of_mem_drop hu))
  have hst3_dst : ∀ u ∈ dst35, st3.basis u = false := fun u hu =>
    (c4567.2.1 u (fun hm => hdisj3 u hu (List.mem_append_right _ hm))).trans
    ((c67.2.1 u (fun hm => hdisj2 u hu (List.mem_append_right _ hm))).trans
     ((c45.2.1 u (fun hm => hdisj1 u hu (List.mem_append_right _ hm))).trans
      (hzero u (by simp [hu]))))
  have cd_all : ∀ mB,
      let outB := run (addOopPad true acc34 s4567 dst35) mB st3
      outB.phase = st3.phase ∧
      (∀ u, u ∉ dst35 → outB.basis u = st3.basis u) ∧
      regValue dst35 outB.basis = regValue acc34 st.basis + ((regValue a4 st.basis + regValue a5 st.basis) + (regValue a6 st.basis + regValue a7 st.basis)) := by
    intro mB
    have cd := addOopPad_correct true acc34 s4567 dst35 (by omega) (by simp [hdst, hs4567]) (Or.inr rfl)
      od.1 od.2.1 od.2.2.1 od.2.2.2 st3 mB (fun u hu => hst3_dst u (List.mem_of_mem_drop hu))
    have hd45 : st.basis (s45.headD 0) = false := by
      cases h : s45 with | nil => simp [h] at hs45 | cons y _ => exact hzero y (by simp [h])
    have hd67 : st1.basis (s67.headD 0) = false := by
      cases h : s67 with | nil => simp [h] at hs67 | cons y _ => exact hst1_s67 y (h ▸ List.mem_cons_self)
    have hd4567 : st2.basis (s4567.headD 0) = false := by
      cases h : s4567 with | nil => simp [h] at hs4567 | cons y _ => exact hst2_s4567 y (h ▸ List.mem_cons_self)
    have hdd : st3.basis (dst35.headD 0) = false := by
      cases h : dst35 with | nil => simp [h] at hdst | cons y _ => exact hst3_dst y (h ▸ List.mem_cons_self)
    have lt4 : regValue a4 st.basis < 2 ^ 32 := h4 ▸ regValue_lt a4 st.basis
    have lt5 : regValue a5 st.basis < 2 ^ 32 := h5 ▸ regValue_lt a5 st.basis
    have lt6 : regValue a6 st.basis < 2 ^ 32 := h6 ▸ regValue_lt a6 st.basis
    have lt7 : regValue a7 st.basis < 2 ^ 32 := h7 ▸ regValue_lt a7 st.basis
    have ltAcc : regValue acc34 st.basis < 2 ^ 34 := hacc ▸ regValue_lt acc34 st.basis
    have hv45 : regValue s45 st2.basis = regValue a4 st.basis + regValue a5 st.basis := by
      have heq : regValue s45 st2.basis = regValue s45 st1.basis :=
        regValue_congr _ _ _ (fun u hu => c67.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c45.2.2; rw [hd45, Bool.toNat_false, Nat.add_zero, hs45, Nat.mod_eq_of_lt (by omega)] at hr
      exact heq.trans hr
    have hv67 : regValue s67 st2.basis = regValue a6 st.basis + regValue a7 st.basis := by
      have ha6_1 : regValue a6 st1.basis = regValue a6 st.basis :=
        regValue_congr _ _ _ (fun u hu => c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have ha7_1 : regValue a7 st1.basis = regValue a7 st.basis :=
        regValue_congr _ _ _ (fun u hu => c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c67.2.2; rw [ha6_1, ha7_1, hd67, Bool.toNat_false, Nat.add_zero, hs67, Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    have hv4567 : regValue s4567 st3.basis = (regValue a4 st.basis + regValue a5 st.basis) + (regValue a6 st.basis + regValue a7 st.basis) := by
      have hr := c4567.2.2; rw [hv45, hv67, hd4567, Bool.toNat_false, Nat.add_zero, hs4567, Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    have hvAcc : regValue acc34 st3.basis = regValue acc34 st.basis :=
      regValue_congr _ _ _ (fun u hu =>
        (c4567.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
        ((c67.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
         (c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))))
    refine ⟨cd.1, cd.2.1, ?_⟩
    have hr := cd.2.2
    rw [hvAcc, hv4567, hdd, Bool.toNat_false, Nat.add_zero, hdst, Nat.mod_eq_of_lt (by omega)] at hr
    exact hr
  have l3 := fun m2 => conj_addOop_bMod true s45 s67 s4567 (addOopPad true acc34 s4567 dst35) dst35
    (by omega) (by simp [hs4567, hs67]) (Or.inr rfl) o4567.1 o4567.2.1 o4567.2.2.1 o4567.2.2.2 hdisj3 st2 m2
    (fun u hu => hst2_s4567 u (List.mem_of_mem_drop hu))
    (fun mB => ⟨(cd_all mB).1, (cd_all mB).2.1⟩)
  have l2 := fun m1 => conj_addOop_bMod true a6 a7 s67
    (addOopPad true s45 s67 s4567 ++ addOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) dst35
    (by omega) (by simp [hs67, h7]) (Or.inr rfl) o67.1 o67.2.1 o67.2.2.1 o67.2.2.2 hdisj2 st1 m1
    (fun u hu => hst1_s67 u (List.mem_of_mem_drop hu))
    (fun m2 => ⟨(l3 m2).choose_spec.1, (l3 m2).choose_spec.2.1⟩)
  have l1 := conj_addOop_bMod true a4 a5 s45
    (addOopPad true a6 a7 s67 ++ (addOopPad true s45 s67 s4567 ++ addOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) ++ eraseOopPad true a6 a7 s67) dst35
    (by omega) (by simp [hs45, h5]) (Or.inr rfl) o45.1 o45.2.1 o45.2.2.1 o45.2.2.2 hdisj1 st m
    (fun u hu => hzero u (by simp [List.mem_of_mem_drop hu]))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hd1⟩
  rcases l2 m1 with ⟨m2, _, _, hd2⟩
  rcases l3 m2 with ⟨mB, _, _, hd3⟩
  have hrew : (addOopPad true a4 a5 s45 ++ addOopPad true a6 a7 s67 ++ addOopPad true s45 s67 s4567) ++
      addOopPad true acc34 s4567 dst35 ++
      (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true a6 a7 s67 ++ eraseOopPad true a4 a5 s45) =
      addOopPad true a4 a5 s45 ++ (addOopPad true a6 a7 s67 ++ (addOopPad true s45 s67 s4567 ++ addOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) ++ eraseOopPad true a6 a7 s67) ++
      eraseOopPad true a4 a5 s45 := by simp only [List.append_assoc]
  refine ⟨by rw [hrew]; exact hp_out, fun u hu => by rw [hrew]; exact hfr_out u hu, ?_⟩
  rw [hrew]
  have hrv : regValue dst35 (run (addOopPad true a4 a5 s45 ++ (addOopPad true a6 a7 s67 ++ (addOopPad true s45 s67 s4567 ++ addOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) ++ eraseOopPad true a6 a7 s67) ++ eraseOopPad true a4 a5 s45) m st).basis =
      regValue dst35 (run (addOopPad true acc34 s4567 dst35) mB st3).basis :=
    regValue_congr _ _ _ (fun u hu => ((hd1 u hu).trans (hd2 u hu)).trans (hd3 u hu))
  exact hrv.trans (cd_all mB).2.2

private theorem tree4_accum_erase_correct
    (a4 a5 a6 a7 s45 s67 s4567 acc34 dst35 : List Wire)
    (h4 : a4.length = 32) (h5 : a5.length = 32) (h6 : a6.length = 32) (h7 : a7.length = 32)
    (hs45 : s45.length = 33) (hs67 : s67.length = 33) (hs4567 : s4567.length = 34)
    (hacc : acc34.length = 34) (hdst : dst35.length = 35)
    (hnd : (a4 ++ a5 ++ a6 ++ a7 ++ s45 ++ s67 ++ s4567 ++ acc34 ++ dst35).Nodup)
    (st : State) (m : List Bool)
    (hzero : ∀ u ∈ s45 ++ s67 ++ s4567, st.basis u = false)
    (hval : regValue dst35 st.basis = regValue acc34 st.basis + ((regValue a4 st.basis + regValue a5 st.basis) + (regValue a6 st.basis + regValue a7 st.basis))) :
    let tF := addOopPad true a4 a5 s45 ++ addOopPad true a6 a7 s67 ++ addOopPad true s45 s67 s4567
    let tR := eraseOopPad true s45 s67 s4567 ++ eraseOopPad true a6 a7 s67 ++ eraseOopPad true a4 a5 s45
    let out := run (tF ++ eraseOopPad true acc34 s4567 dst35 ++ tR) m st
    out.phase = st.phase ∧
    (∀ u, u ∉ dst35 → out.basis u = st.basis u) ∧
    (∀ u ∈ dst35, out.basis u = false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have o45 := oop_conds_of_nodup (by omega) (show (a4 ++ a5 ++ s45).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have o67 := oop_conds_of_nodup (by omega) (show (a6 ++ a7 ++ s67).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have o4567 := oop_conds_of_nodup (by omega) (show (s45 ++ s67 ++ s4567).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have od := oop_conds_of_nodup (by omega) (show (acc34 ++ s4567 ++ dst35).Nodup by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega)
  have hdisj1 : ∀ u ∈ dst35, u ∉ a4 ++ a5 ++ s45 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  have hdisj2 : ∀ u ∈ dst35, u ∉ a6 ++ a7 ++ s67 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  have hdisj3 : ∀ u ∈ dst35, u ∉ s45 ++ s67 ++ s4567 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h' <;> (have p2 := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    · have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega
  set st1 := run (addOopPad true a4 a5 s45) [] st
  have c45 := addOopPad_correct true a4 a5 s45 (by omega) (by simp [hs45, h5]) (Or.inr rfl)
    o45.1 o45.2.1 o45.2.2.1 o45.2.2.2 st [] (fun u hu => hzero u (by simp [List.mem_of_mem_drop hu]))
  set st2 := run (addOopPad true a6 a7 s67) [] st1
  have hst1_s67 : ∀ u ∈ s67, st1.basis u = false := fun u hu =>
    (c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hzero u (by simp [hu]))
  have c67 := addOopPad_correct true a6 a7 s67 (by omega) (by simp [hs67, h7]) (Or.inr rfl)
    o67.1 o67.2.1 o67.2.2.1 o67.2.2.2 st1 [] (fun u hu => hst1_s67 u (List.mem_of_mem_drop hu))
  set st3 := run (addOopPad true s45 s67 s4567) [] st2
  have hst2_s4567 : ∀ u ∈ s4567, st2.basis u = false := fun u hu =>
    (c67.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    ((c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
     (hzero u (by simp [hu])))
  have c4567 := addOopPad_correct true s45 s67 s4567 (by omega) (by simp [hs4567, hs67]) (Or.inr rfl)
    o4567.1 o4567.2.1 o4567.2.2.1 o4567.2.2.2 st2 [] (fun u hu => hst2_s4567 u (List.mem_of_mem_drop hu))
  have ed_all : ∀ mB,
      let outB := run (eraseOopPad true acc34 s4567 dst35) mB st3
      outB.phase = st3.phase ∧
      (∀ u, u ∉ dst35 → outB.basis u = st3.basis u) ∧
      (∀ u ∈ dst35, outB.basis u = false) := by
    intro mB
    let stCl : State := ⟨st3.phase, fun w => if w ∈ dst35 then false else st3.basis w⟩
    have cCl := addOopPad_correct true acc34 s4567 dst35 (by omega) (by simp [hdst, hs4567]) (Or.inr rfl)
      od.1 od.2.1 od.2.2.1 od.2.2.2 stCl [] (fun u hu => by dsimp only [stCl]; simp [List.mem_of_mem_drop hu])
    have hd45 : st.basis (s45.headD 0) = false := by
      cases h : s45 with | nil => simp [h] at hs45 | cons y _ => exact hzero y (by simp [h])
    have hd67 : st1.basis (s67.headD 0) = false := by
      cases h : s67 with | nil => simp [h] at hs67 | cons y _ => exact hst1_s67 y (h ▸ List.mem_cons_self)
    have hd4567 : st2.basis (s4567.headD 0) = false := by
      cases h : s4567 with | nil => simp [h] at hs4567 | cons y _ => exact hst2_s4567 y (h ▸ List.mem_cons_self)
    have hdd : stCl.basis (dst35.headD 0) = false := by
      cases h : dst35 with | nil => simp [h] at hdst | cons y _ => dsimp only [stCl]; simp [h ▸ List.mem_cons_self]
    have lt4 : regValue a4 st.basis < 2 ^ 32 := h4 ▸ regValue_lt a4 st.basis
    have lt5 : regValue a5 st.basis < 2 ^ 32 := h5 ▸ regValue_lt a5 st.basis
    have lt6 : regValue a6 st.basis < 2 ^ 32 := h6 ▸ regValue_lt a6 st.basis
    have lt7 : regValue a7 st.basis < 2 ^ 32 := h7 ▸ regValue_lt a7 st.basis
    have ltAcc : regValue acc34 st.basis < 2 ^ 34 := hacc ▸ regValue_lt acc34 st.basis
    have hv45 : regValue s45 st2.basis = regValue a4 st.basis + regValue a5 st.basis := by
      have heq : regValue s45 st2.basis = regValue s45 st1.basis :=
        regValue_congr _ _ _ (fun u hu => c67.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c45.2.2; rw [hd45, Bool.toNat_false, Nat.add_zero, hs45, Nat.mod_eq_of_lt (by omega)] at hr
      exact heq.trans hr
    have hv67 : regValue s67 st2.basis = regValue a6 st.basis + regValue a7 st.basis := by
      have ha6_1 : regValue a6 st1.basis = regValue a6 st.basis :=
        regValue_congr _ _ _ (fun u hu => c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have ha7_1 : regValue a7 st1.basis = regValue a7 st.basis :=
        regValue_congr _ _ _ (fun u hu => c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
      have hr := c67.2.2; rw [ha6_1, ha7_1, hd67, Bool.toNat_false, Nat.add_zero, hs67, Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    have hv4567 : regValue s4567 stCl.basis = (regValue a4 st.basis + regValue a5 st.basis) + (regValue a6 st.basis + regValue a7 st.basis) := by
      have heq0 : regValue s4567 stCl.basis = regValue s4567 st3.basis := regValue_congr _ _ _ (fun u hu => by dsimp only [stCl]; simp [od.2.1 u hu])
      have hr := c4567.2.2; rw [hv45, hv67, hd4567, Bool.toNat_false, Nat.add_zero, hs4567, Nat.mod_eq_of_lt (by omega)] at hr
      exact heq0.trans hr
    have hvAcc : regValue acc34 stCl.basis = regValue acc34 st.basis := by
      have heq0 : regValue acc34 stCl.basis = regValue acc34 st3.basis := regValue_congr _ _ _ (fun u hu => by dsimp only [stCl]; simp [od.1 u hu])
      exact heq0.trans (regValue_congr _ _ _ (fun u hu =>
        (c4567.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
        ((c67.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
         (c45.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)))))
    have hdst_st3 : regValue dst35 st3.basis = regValue acc34 st.basis + ((regValue a4 st.basis + regValue a5 st.basis) + (regValue a6 st.basis + regValue a7 st.basis)) := by
      have heq : regValue dst35 st3.basis = regValue dst35 st.basis :=
        regValue_congr _ _ _ (fun u hu =>
          (c4567.2.1 u (fun hm => hdisj3 u hu (List.mem_append_right _ hm))).trans
          ((c67.2.1 u (fun hm => hdisj2 u hu (List.mem_append_right _ hm))).trans
           (c45.2.1 u (fun hm => hdisj1 u hu (List.mem_append_right _ hm)))))
      exact heq.trans hval
    have hcl_eq : regValue dst35 (run (addOopPad true acc34 s4567 dst35) [] stCl).basis = regValue dst35 st3.basis := by
      have hr := cCl.2.2
      rw [hvAcc, hv4567, hdd, Bool.toNat_false, Nat.add_zero, hdst, Nat.mod_eq_of_lt (by omega), ← hdst_st3] at hr
      exact hr
    have hbit_eq := basis_eq_of_regValue_eq dst35 st3.basis (run (addOopPad true acc34 s4567 dst35) [] stCl).basis hcl_eq.symm
    have er := eraseOopPad_roundtrip true acc34 s4567 dst35 (by omega) (by simp [hdst, hs4567]) (Or.inr rfl)
      od.1 od.2.1 od.2.2.1 od.2.2.2 stCl st3 mB (fun u hu => by dsimp only [stCl]; simp [List.mem_of_mem_drop hu])
      (fun w hw => by
        rcases List.mem_append.mp hw with hs12 | hd'
        · have hnd' : w ∉ dst35 := by rcases List.mem_append.mp hs12 with h | h; exact od.1 w h; exact od.2.1 w h
          rw [cCl.2.1 w hnd']; dsimp only [stCl]; simp [hnd']
        · exact hbit_eq w hd')
    exact ⟨er.1, er.2.2, fun u hu => by rw [er.2.1 u hu]; dsimp only [stCl]; simp [hu]⟩
  have l3 := fun m2 => conj_addOop_bMod true s45 s67 s4567 (eraseOopPad true acc34 s4567 dst35) dst35
    (by omega) (by simp [hs4567, hs67]) (Or.inr rfl) o4567.1 o4567.2.1 o4567.2.2.1 o4567.2.2.2 hdisj3 st2 m2
    (fun u hu => hst2_s4567 u (List.mem_of_mem_drop hu))
    (fun mB => ⟨(ed_all mB).1, (ed_all mB).2.1⟩)
  have l2 := fun m1 => conj_addOop_bMod true a6 a7 s67
    (addOopPad true s45 s67 s4567 ++ eraseOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) dst35
    (by omega) (by simp [hs67, h7]) (Or.inr rfl) o67.1 o67.2.1 o67.2.2.1 o67.2.2.2 hdisj2 st1 m1
    (fun u hu => hst1_s67 u (List.mem_of_mem_drop hu))
    (fun m2 => ⟨(l3 m2).choose_spec.1, (l3 m2).choose_spec.2.1⟩)
  have l1 := conj_addOop_bMod true a4 a5 s45
    (addOopPad true a6 a7 s67 ++ (addOopPad true s45 s67 s4567 ++ eraseOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) ++ eraseOopPad true a6 a7 s67) dst35
    (by omega) (by simp [hs45, h5]) (Or.inr rfl) o45.1 o45.2.1 o45.2.2.1 o45.2.2.2 hdisj1 st m
    (fun u hu => hzero u (by simp [List.mem_of_mem_drop hu]))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hd1⟩
  rcases l2 m1 with ⟨m2, _, _, hd2⟩
  rcases l3 m2 with ⟨mB, _, _, hd3⟩
  have hrew : (addOopPad true a4 a5 s45 ++ addOopPad true a6 a7 s67 ++ addOopPad true s45 s67 s4567) ++
      eraseOopPad true acc34 s4567 dst35 ++
      (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true a6 a7 s67 ++ eraseOopPad true a4 a5 s45) =
      addOopPad true a4 a5 s45 ++ (addOopPad true a6 a7 s67 ++ (addOopPad true s45 s67 s4567 ++ eraseOopPad true acc34 s4567 dst35 ++ eraseOopPad true s45 s67 s4567) ++ eraseOopPad true a6 a7 s67) ++
      eraseOopPad true a4 a5 s45 := by simp only [List.append_assoc]
  refine ⟨by rw [hrew]; exact hp_out, fun u hu => by rw [hrew]; exact hfr_out u hu,
    fun u hu => by rw [hrew, hd1 u hu, hd2 u hu, hd3 u hu]; exact (ed_all mB).2.2 u hu⟩

private theorem yReg_8limbs_eq (yReg : List Wire) (hy : yReg.length = 256) :
    yReg = yLimb yReg 0 ++ yLimb yReg 1 ++ yLimb yReg 2 ++ yLimb yReg 3 ++
      yLimb yReg 4 ++ yLimb yReg 5 ++ yLimb yReg 6 ++ yLimb yReg 7 := by
  have sp : ∀ k, yReg.drop (32 * k) = yLimb yReg k ++ yReg.drop (32 * (k + 1)) := fun k => by
    simpa [yLimb, List.drop_drop, Nat.mul_add] using (List.take_append_drop 32 (yReg.drop (32 * k))).symm
  have h0 : yReg = yReg.drop (32 * 0) := rfl
  have h8 : yReg.drop (32 * 8) = [] := List.drop_eq_nil_of_le (by omega)
  conv_lhs => rw [h0, sp 0, sp 1, sp 2, sp 3, sp 4, sp 5, sp 6, sp 7, h8]
  simp only [List.append_nil, List.append_assoc]

theorem leafSeq35TreeProg_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 789 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup) :
    ECDSAAdd.wires (leafSeq35TreeProg g yReg view work) ⊆ (yReg ++ view ++ work).toFinset ∧
    GatePhysical (leafSeq35TreeProg g yReg view work) ∧
    gateSlots (leafSeq35TreeProg g yReg view work) ≤ 55000 + 14 * g := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set y0 := yLimb yReg 0; set y1 := yLimb yReg 1; set y2 := yLimb yReg 2; set y3 := yLimb yReg 3
  set y4 := yLimb yReg 4; set y5 := yLimb yReg 5; set y6 := yLimb yReg 6; set y7 := yLimb yReg 7
  set xBuf := work.take 35
  set prodAct := (work.drop 35).take 68
  set leafHold := (work.drop 103).take 561
  set s0123_hi := (work.drop 664).take 33
  set rem94 := work.drop 697
  set s0123_0 := rem94.getD 0 0
  set s0123 := s0123_0 :: s0123_hi
  set s01 := prodAct.take 33
  set s23 := (prodAct.drop 33).take 33
  set s45 := leafHold.take 33
  set s67 := (leafHold.drop 33).take 33
  set s4567 := (leafHold.drop 66).take 34
  set cin68 := xBuf.getD 0 0
  set car68 := cin68 :: rem94.take (66 + g)
  have hx : xBuf.length = 35 := by simp [xBuf]; omega
  have hpa : prodAct.length = 68 := by simp [prodAct]; omega
  have hho : leafHold.length = 561 := by simp [leafHold]; omega
  have hrem : 92 ≤ rem94.length := by simp [rem94]; omega
  have hs01 : s01.length = 33 := by simp [s01, hpa]
  have hs23 : s23.length = 33 := by simp [s23, hpa]
  have hs45 : s45.length = 33 := by simp [s45, hho]
  have hs67 : s67.length = 33 := by simp [s67, hho]
  have hs4567 : s4567.length = 34 := by simp [s4567, hho]
  have hs0123 : s0123.length = 34 := by simp [s0123, s0123_hi]; omega
  have hw_sp : work = xBuf ++ prodAct ++ leafHold ++ s0123_hi ++ rem94 := by
    have a1 := (List.take_append_drop 35 work).symm
    have a2 : work.drop 35 = prodAct ++ work.drop 103 := by simpa [prodAct, List.drop_drop] using (List.take_append_drop 68 (work.drop 35)).symm
    have a3 : work.drop 103 = leafHold ++ work.drop 664 := by simpa [leafHold, List.drop_drop] using (List.take_append_drop 561 (work.drop 103)).symm
    have a4 : work.drop 664 = s0123_hi ++ rem94 := by simpa [s0123_hi, rem94, List.drop_drop] using (List.take_append_drop 33 (work.drop 664)).symm
    conv_lhs => rw [a1, a2, a3, a4]
    simp only [List.append_assoc, xBuf]
  have hpa_sp : prodAct = s01 ++ s23 ++ prodAct.drop 66 := by
    have a1 := (List.take_append_drop 33 prodAct).symm
    have a2 : prodAct.drop 33 = s23 ++ prodAct.drop 66 := by simpa [s23, List.drop_drop] using (List.take_append_drop 33 (prodAct.drop 33)).symm
    conv_lhs => rw [a1, a2]
    simp only [List.append_assoc, s01]
  have hho_sp : leafHold = s45 ++ s67 ++ s4567 ++ leafHold.drop 100 := by
    have a1 := (List.take_append_drop 33 leafHold).symm
    have a2 : leafHold.drop 33 = s67 ++ leafHold.drop 66 := by simpa [s67, List.drop_drop] using (List.take_append_drop 33 (leafHold.drop 33)).symm
    have a3 : leafHold.drop 66 = s4567 ++ leafHold.drop 100 := by simpa [s4567, List.drop_drop] using (List.take_append_drop 34 (leafHold.drop 66)).symm
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc, s45]
  have hs0_eq : s0123_0 = rem94[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hs0_m : s0123_0 ∈ rem94 := hs0_eq ▸ List.getElem_mem _
  have hcin_eq : cin68 = xBuf[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_m : cin68 ∈ xBuf := hcin_eq ▸ List.getElem_mem _
  have hx_sp0 : xBuf = [cin68] ++ xBuf.drop 1 := by
    simpa [← hcin_eq] using List.drop_eq_getElem_cons (l := xBuf) (i := 0) (by omega)
  have hrem_sp0 : rem94 = [s0123_0] ++ rem94.drop 1 := by
    simpa [← hs0_eq] using List.drop_eq_getElem_cons (l := rem94) (i := 0) (by omega)
  have hrem_sp68 : rem94 = rem94.take (66 + g) ++ rem94.drop (66 + g) := (List.take_append_drop (66 + g) rem94).symm
  have hy_sp := yReg_8limbs_eq yReg hy
  have hnd_f := hnd; rw [hy_sp, hw_sp, hpa_sp, hho_sp, hrem_sp0] at hnd_f
  have hcnt_f := List.nodup_iff_count.mp hnd_f
  have hnd_68 := hnd; rw [hw_sp, hx_sp0, hrem_sp68] at hnd_68
  have hcnt_68 := List.nodup_iff_count.mp hnd_68
  have hnd_ptri : (s0123_0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    have hnd_p := hnd; rw [hw_sp, hrem_sp0] at hnd_p
    apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp hnd_p u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_fw : (prodAct ++ view ++ car68).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_68 u
    simp only [car68, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hy0_m : ∀ k < 8, (yLimb yReg k).getD 0 0 ∈ yReg := fun k hk => by
    have hge : (yLimb yReg k).getD 0 0 = (yLimb yReg k)[0]'(by rw [hyL k hk]; omega) := List.getD_eq_getElem _ _ (by rw [hyL k hk]; omega)
    exact yLimb_sub_mem yReg k _ (hge ▸ List.getElem_mem _)
  have hne_s0 : ∀ k < 8, (yLimb yReg k).getD 0 0 ≠ s0123_0 := fun k hk heq => by
    have hy_m := hy0_m k hk
    have hw_m : s0123_0 ∈ work := List.mem_of_mem_drop hs0_m
    have hc := List.nodup_iff_count.mp hnd s0123_0
    have p1 := List.count_pos_iff.mpr (heq ▸ hy_m); have p2 := List.count_pos_iff.mpr hw_m
    simp only [List.count_append] at hc; omega
  have hne_c68 : ∀ k < 8, (yLimb yReg k).getD 0 0 ≠ cin68 := fun k hk heq => by
    have hy_m := hy0_m k hk
    have hw_m : cin68 ∈ work := List.mem_of_mem_take hcin_m
    have hc := List.nodup_iff_count.mp hnd cin68
    have p1 := List.count_pos_iff.mpr (heq ▸ hy_m); have p2 := List.count_pos_iff.mpr hw_m
    simp only [List.count_append] at hc; omega
  have ppx := parXor4_props (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0
    (hne_s0 0 (by decide)) (hne_s0 1 (by decide)) (hne_s0 2 (by decide)) (hne_s0 3 (by decide))
  have ppx8 := parXor8_props (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
    (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68
    (hne_c68 0 (by decide)) (hne_c68 1 (by decide)) (hne_c68 2 (by decide)) (hne_c68 3 (by decide))
    (hne_c68 4 (by decide)) (hne_c68 5 (by decide)) (hne_c68 6 (by decide)) (hne_c68 7 (by decide))
  let sup := (yReg ++ view ++ work).toFinset
  have hsub_y : ∀ k < 8, ∀ u ∈ yLimb yReg k, u ∈ yReg ++ view ++ work := fun k _ u hu =>
    List.mem_append_left _ (List.mem_append_left _ (yLimb_sub_mem yReg k u hu))
  have hsub_w : ∀ u ∈ work, u ∈ yReg ++ view ++ work := fun u hu => List.mem_append_right _ hu
  have hm_x : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hm_pa : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hm_ho : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hm_s0123 : ∀ u ∈ s0123, u ∈ work := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_of_mem_drop hs0_m
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  have mk_add_p : ∀ {a b o : List Wire} (hab : a.length ≤ b.length) (ho : o.length = b.length + 1)
      (hnd_o : (a ++ b ++ o).Nodup) (hsub : ∀ u ∈ a ++ b ++ o, u ∈ yReg ++ view ++ work),
      (ECDSAAdd.wires (addOopPad true a b o) ⊆ sup ∧ GatePhysical (addOopPad true a b o)) ∧
      (ECDSAAdd.wires (eraseOopPad true a b o) ⊆ sup ∧ GatePhysical (eraseOopPad true a b o)) := by
    intro a b o hab ho hnd_o hsub
    have c := oop_conds_of_nodup hab hnd_o
    have p1 := addOopPad_props true a b o hab ho (Or.inr rfl) c.1 c.2.1 c.2.2.1 c.2.2.2
    have p2 := eraseOopPad_props true a b o hab ho (Or.inr rfl) c.1 c.2.1 c.2.2.1 c.2.2.2
    exact ⟨⟨p1.1.trans (list_sub_toFinset hsub), p1.2⟩, ⟨p2.1.trans (list_sub_toFinset hsub), p2.2⟩⟩
  have p01 := mk_add_p (a := y0) (b := y1) (o := s01) (by simp [y0, y1, hyL]) (by simp [hs01, y1, hyL])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; dsimp only [y0, y1]; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_y 0 (by decide) u h'; exact hsub_y 1 (by decide) u h'); exact hsub_w u (hm_pa u (List.mem_of_mem_take h)))
  have p23 := mk_add_p (a := y2) (b := y3) (o := s23) (by simp [y2, y3, hyL]) (by simp [hs23, y3, hyL])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; dsimp only [y2, y3]; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_y 2 (by decide) u h'; exact hsub_y 3 (by decide) u h'); exact hsub_w u (hm_pa u (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  have p0123 := mk_add_p (a := s01) (b := s23) (o := s0123) (by omega) (by simp [hs0123, hs23])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_w u (hm_pa u (List.mem_of_mem_take h')); exact hsub_w u (hm_pa u (List.mem_of_mem_drop (List.mem_of_mem_take h')))); exact hsub_w u (hm_s0123 u h))
  have p45 := mk_add_p (a := y4) (b := y5) (o := s45) (by simp [y4, y5, hyL]) (by simp [hs45, y5, hyL])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; dsimp only [y4, y5]; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_y 4 (by decide) u h'; exact hsub_y 5 (by decide) u h'); exact hsub_w u (hm_ho u (List.mem_of_mem_take h)))
  have p67 := mk_add_p (a := y6) (b := y7) (o := s67) (by simp [y6, y7, hyL]) (by simp [hs67, y7, hyL])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; dsimp only [y6, y7]; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_y 6 (by decide) u h'; exact hsub_y 7 (by decide) u h'); exact hsub_w u (hm_ho u (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  have p4567 := mk_add_p (a := s45) (b := s67) (o := s4567) (by omega) (by simp [hs4567, hs67])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_w u (hm_ho u (List.mem_of_mem_take h')); exact hsub_w u (hm_ho u (List.mem_of_mem_drop (List.mem_of_mem_take h')))); exact hsub_w u (hm_ho u (List.mem_of_mem_drop (List.mem_of_mem_take h))))
  have px_a := mk_add_p (a := s0123) (b := s4567) (o := xBuf) (by omega) (by simp [hx, hs4567])
    (by apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u; simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega)
    (fun u hu => by rcases List.mem_append.mp hu with h | h; (rcases List.mem_append.mp h with h' | h'; exact hsub_w u (hm_s0123 u h'); exact hsub_w u (hm_ho u (List.mem_of_mem_drop (List.mem_of_mem_take h')))); exact hsub_w u (hm_x u h))
  have pp1 := ptriLeafFwd_props s0123_0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have pp2 := ptriLeafRev_props s0123_0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
  have pfw := foldWindowedPad0_props false 1 68 g prodAct view car68 (by decide) hpa (by omega) hv (by omega) (by simp [car68, rem94]; omega) hnd_fw
  have cfw := foldWindowedPad0_counts false 1 68 g prodAct view car68 (by decide) hpa (by omega) hv (by omega) (by simp [car68, rem94]; omega)
  have s_ptri : (s0123_0 :: (xBuf ++ prodAct ++ leafHold)).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | ((h | h) | h)
    · exact hsub_w _ (List.mem_of_mem_drop hs0_m)
    · exact hsub_w _ (hm_x _ h)
    · exact hsub_w _ (hm_pa _ h)
    · exact hsub_w _ (hm_ho _ h))
  have s_fw : (prodAct ++ view ++ car68).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [car68, List.mem_cons, List.mem_append] at hu
    rcases hu with (h | h) | rfl | h
    · exact hsub_w _ (hm_pa _ h)
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact hsub_w _ (hm_x _ hcin_m)
    · exact hsub_w _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have s_px8 : ECDSAAdd.wires (parXor8 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
      (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68) ⊆ sup :=
    ppx8.2.2.2.1.trans (list_sub_toFinset (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 0 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 1 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 2 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 3 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 4 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 5 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 6 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 7 (by decide)))
      · exact hsub_w _ (hm_x _ hcin_m)))
  have s_px : ECDSAAdd.wires (parXor4 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0) ⊆ sup :=
    ppx.2.2.2.1.trans (list_sub_toFinset (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 0 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 1 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 2 (by decide)))
      · exact List.mem_append_left _ (List.mem_append_left _ (hy0_m 3 (by decide)))
      · exact hsub_w _ (List.mem_of_mem_drop hs0_m)))
  have pt0123F : ECDSAAdd.wires (addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23) ⊆ sup ∧ GatePhysical (addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23) := by
    simp only [wires_append, gatePhysical_append]; exact ⟨Finset.union_subset p01.1.1 p23.1.1, p01.1.2, p23.1.2⟩
  have pt0123R : ECDSAAdd.wires (eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01) ⊆ sup ∧ GatePhysical (eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01) := by
    simp only [wires_append, gatePhysical_append]; exact ⟨Finset.union_subset p23.2.1 p01.2.1, p23.2.2, p01.2.2⟩
  have pt4567F : ECDSAAdd.wires (addOopPad true y4 y5 s45 ++ addOopPad true y6 y7 s67 ++ addOopPad true s45 s67 s4567) ⊆ sup ∧
      GatePhysical (addOopPad true y4 y5 s45 ++ addOopPad true y6 y7 s67 ++ addOopPad true s45 s67 s4567) :=
    conj_props _ _ _ sup p45.1 p67.1 p4567.1
  have pt4567R : ECDSAAdd.wires (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true y6 y7 s67 ++ eraseOopPad true y4 y5 s45) ⊆ sup ∧
      GatePhysical (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true y6 y7 s67 ++ eraseOopPad true y4 y5 s45) :=
    conj_props _ _ _ sup p4567.2 p67.2 p45.2
  have p_fw8 := conj_props _ _ _ sup ⟨s_px8, ppx8.2.2.2.2⟩ ⟨pfw.1.trans s_fw, pfw.2⟩ ⟨s_px8, ppx8.2.2.2.2⟩
  have p_core := conj_props _ _ _ sup ⟨s_px, ppx.2.2.2.2⟩
    (conj_props _ _ _ sup ⟨pp1.1.trans s_ptri, pp1.2.1⟩ p_fw8 ⟨pp2.1.trans s_ptri, pp2.2.1⟩)
    ⟨s_px, ppx.2.2.2.2⟩
  have p_mid := conj_props _ _ _ sup (conj_props _ _ _ sup pt4567F px_a.1 pt4567R) p_core (conj_props _ _ _ sup pt4567F px_a.2 pt4567R)
  have p_all := conj_props _ _ _ sup (conj_props _ _ _ sup pt0123F p0123.1 pt0123R) p_mid (conj_props _ _ _ sup pt0123F p0123.2 pt0123R)
  refine ⟨p_all.1, p_all.2, ?_⟩
  have ca01 := (addOopPad_counts true y0 y1 s01 (by simp [y0, y1, hyL]) (by simp [hs01, y1, hyL]) (Or.inr rfl)).2.2
  have ce01 := (eraseOopPad_counts true y0 y1 s01 (by simp [y0, y1, hyL]) (by simp [hs01, y1, hyL]) (Or.inr rfl)).2.2
  have ca23 := (addOopPad_counts true y2 y3 s23 (by simp [y2, y3, hyL]) (by simp [hs23, y3, hyL]) (Or.inr rfl)).2.2
  have ce23 := (eraseOopPad_counts true y2 y3 s23 (by simp [y2, y3, hyL]) (by simp [hs23, y3, hyL]) (Or.inr rfl)).2.2
  have ca0123 := (addOopPad_counts true s01 s23 s0123 (by omega) (by simp [hs0123, hs23]) (Or.inr rfl)).2.2
  have ce0123 := (eraseOopPad_counts true s01 s23 s0123 (by omega) (by simp [hs0123, hs23]) (Or.inr rfl)).2.2
  have ca45 := (addOopPad_counts true y4 y5 s45 (by simp [y4, y5, hyL]) (by simp [hs45, y5, hyL]) (Or.inr rfl)).2.2
  have ce45 := (eraseOopPad_counts true y4 y5 s45 (by simp [y4, y5, hyL]) (by simp [hs45, y5, hyL]) (Or.inr rfl)).2.2
  have ca67 := (addOopPad_counts true y6 y7 s67 (by simp [y6, y7, hyL]) (by simp [hs67, y7, hyL]) (Or.inr rfl)).2.2
  have ce67 := (eraseOopPad_counts true y6 y7 s67 (by simp [y6, y7, hyL]) (by simp [hs67, y7, hyL]) (Or.inr rfl)).2.2
  have ca4567 := (addOopPad_counts true s45 s67 s4567 (by omega) (by simp [hs4567, hs67]) (Or.inr rfl)).2.2
  have ce4567 := (eraseOopPad_counts true s45 s67 s4567 (by omega) (by simp [hs4567, hs67]) (Or.inr rfl)).2.2
  have cax := (addOopPad_counts true s0123 s4567 xBuf (by omega) (by simp [hx, hs4567]) (Or.inr rfl)).2.2
  have cex := (eraseOopPad_counts true s0123 s4567 xBuf (by omega) (by simp [hx, hs4567]) (Or.inr rfl)).2.2
  have q1 := pp1.2.2; have q2 := pp2.2.2; have q3 := cfw.2.2; have q4 := ppx.2.2.1; have q5 := ppx8.2.2.1
  have hy1 : y1.length = 32 := hyL 1 (by decide)
  have hy3 : y3.length = 32 := hyL 3 (by decide)
  have hy5 : y5.length = 32 := hyL 5 (by decide)
  have hy7 : y7.length = 32 := hyL 7 (by decide)
  simp only [hy1, hy3, hy5, hy7, hs23, hs67, hs4567, hx] at ca01 ce01 ca23 ce23 ca0123 ce0123 ca45 ce45 ca67 ce67 ca4567 ce4567 cax cex q1 q2
  have hdef : leafSeq35TreeProg g yReg view work =
      ((addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23) ++ addOopPad true s01 s23 s0123 ++ (eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01)) ++
      (((addOopPad true y4 y5 s45 ++ addOopPad true y6 y7 s67 ++ addOopPad true s45 s67 s4567) ++ addOopPad true s0123 s4567 xBuf ++ (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true y6 y7 s67 ++ eraseOopPad true y4 y5 s45)) ++
       (parXor4 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0 ++
        (ptriLeafFwd s0123_0 xBuf prodAct leafHold ++
         (parXor8 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
            (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68 ++
          foldWindowedPad0 false 1 68 g prodAct view car68 ++
          parXor8 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
            (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68) ++
         ptriLeafRev s0123_0 xBuf prodAct leafHold) ++
        parXor4 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0) ++
       ((addOopPad true y4 y5 s45 ++ addOopPad true y6 y7 s67 ++ addOopPad true s45 s67 s4567) ++ eraseOopPad true s0123 s4567 xBuf ++ (eraseOopPad true s45 s67 s4567 ++ eraseOopPad true y6 y7 s67 ++ eraseOopPad true y4 y5 s45))) ++
      ((addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23) ++ eraseOopPad true s01 s23 s0123 ++ (eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01)) := rfl
  rw [hdef]
  simp only [gateSlots_append, q4, q5]
  omega

theorem leafSeq35TreeProg_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view work : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hw : 789 ≤ work.length)
    (hnd : (yReg ++ view ++ work).Nodup)
    (s : State) (m : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let s8 := limbSumVal (regValue yReg s.basis) [0, 4, 2, 6, 1, 5, 3, 7]
      GoodFold false 1 68 g ((ptriVal 35 (s8 : Int)).toNat / 2) (regValue view s.basis)) :
    let out := run (leafSeq35TreeProg g yReg view work) m s
    let s8 := limbSumVal (regValue yReg s.basis) [0, 4, 2, 6, 1, 5, 3, 7]
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) - (ptriVal 35 (s8 : Int) : ECDSAAdd.Fp) := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set y0 := yLimb yReg 0; set y1 := yLimb yReg 1; set y2 := yLimb yReg 2; set y3 := yLimb yReg 3
  set y4 := yLimb yReg 4; set y5 := yLimb yReg 5; set y6 := yLimb yReg 6; set y7 := yLimb yReg 7
  set xBuf := work.take 35
  set prodAct := (work.drop 35).take 68
  set leafHold := (work.drop 103).take 561
  set s0123_hi := (work.drop 664).take 33
  set rem94 := work.drop 697
  set s0123_0 := rem94.getD 0 0
  set s0123 := s0123_0 :: s0123_hi
  set s01 := prodAct.take 33
  set s23 := (prodAct.drop 33).take 33
  set s45 := leafHold.take 33
  set s67 := (leafHold.drop 33).take 33
  set s4567 := (leafHold.drop 66).take 34
  set cin68 := xBuf.getD 0 0
  set car68 := cin68 :: rem94.take (66 + g)
  have hx : xBuf.length = 35 := by simp [xBuf]; omega
  have hpa : prodAct.length = 68 := by simp [prodAct]; omega
  have hho : leafHold.length = 561 := by simp [leafHold]; omega
  have hrem : 92 ≤ rem94.length := by simp [rem94]; omega
  have hs01 : s01.length = 33 := by simp [s01, hpa]
  have hs23 : s23.length = 33 := by simp [s23, hpa]
  have hs45 : s45.length = 33 := by simp [s45, hho]
  have hs67 : s67.length = 33 := by simp [s67, hho]
  have hs4567 : s4567.length = 34 := by simp [s4567, hho]
  have hs0123 : s0123.length = 34 := by simp [s0123, s0123_hi]; omega
  have hw_sp : work = xBuf ++ prodAct ++ leafHold ++ s0123_hi ++ rem94 := by
    have a1 := (List.take_append_drop 35 work).symm
    have a2 : work.drop 35 = prodAct ++ work.drop 103 := by simpa [prodAct, List.drop_drop] using (List.take_append_drop 68 (work.drop 35)).symm
    have a3 : work.drop 103 = leafHold ++ work.drop 664 := by simpa [leafHold, List.drop_drop] using (List.take_append_drop 561 (work.drop 103)).symm
    have a4 : work.drop 664 = s0123_hi ++ rem94 := by simpa [s0123_hi, rem94, List.drop_drop] using (List.take_append_drop 33 (work.drop 664)).symm
    conv_lhs => rw [a1, a2, a3, a4]
    simp only [List.append_assoc, xBuf]
  have hpa_sp : prodAct = s01 ++ s23 ++ prodAct.drop 66 := by
    have a1 := (List.take_append_drop 33 prodAct).symm
    have a2 : prodAct.drop 33 = s23 ++ prodAct.drop 66 := by simpa [s23, List.drop_drop] using (List.take_append_drop 33 (prodAct.drop 33)).symm
    conv_lhs => rw [a1, a2]
    simp only [List.append_assoc, s01]
  have hho_sp : leafHold = s45 ++ s67 ++ s4567 ++ leafHold.drop 100 := by
    have a1 := (List.take_append_drop 33 leafHold).symm
    have a2 : leafHold.drop 33 = s67 ++ leafHold.drop 66 := by simpa [s67, List.drop_drop] using (List.take_append_drop 33 (leafHold.drop 33)).symm
    have a3 : leafHold.drop 66 = s4567 ++ leafHold.drop 100 := by simpa [s4567, List.drop_drop] using (List.take_append_drop 34 (leafHold.drop 66)).symm
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc, s45]
  have hs0_eq : s0123_0 = rem94[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hs0_m : s0123_0 ∈ rem94 := hs0_eq ▸ List.getElem_mem _
  have hcin_eq : cin68 = xBuf[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_m : cin68 ∈ xBuf := hcin_eq ▸ List.getElem_mem _
  have hx_sp0 : xBuf = [cin68] ++ xBuf.drop 1 := by
    simpa [← hcin_eq] using List.drop_eq_getElem_cons (l := xBuf) (i := 0) (by omega)
  have hrem_sp0 : rem94 = [s0123_0] ++ rem94.drop 1 := by
    simpa [← hs0_eq] using List.drop_eq_getElem_cons (l := rem94) (i := 0) (by omega)
  have hrem_sp68 : rem94 = rem94.take (66 + g) ++ rem94.drop (66 + g) := (List.take_append_drop (66 + g) rem94).symm
  have hy_sp := yReg_8limbs_eq yReg hy
  have hnd_f := hnd; rw [hy_sp, hw_sp, hpa_sp, hho_sp, hrem_sp0] at hnd_f
  have hcnt_f := List.nodup_iff_count.mp hnd_f
  have hnd_68 := hnd; rw [hw_sp, hx_sp0, hrem_sp68] at hnd_68
  have hcnt_68 := List.nodup_iff_count.mp hnd_68
  have hdisj_vw : ∀ u ∈ view, u ∉ work := fun u hu hm => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_yw : ∀ u ∈ yReg, u ∉ work := fun u hu hm => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_yv : ∀ u ∈ yReg, u ∉ view := fun u hu hm => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hm_x : ∀ u ∈ xBuf, u ∈ work := fun u hu => List.mem_of_mem_take hu
  have hm_pa : ∀ u ∈ prodAct, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hm_ho : ∀ u ∈ leafHold, u ∈ work := fun u hu => List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hm_s0123 : ∀ u ∈ s0123, u ∈ work := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_of_mem_drop hs0_m
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  have hdisj_x_s0123 : ∀ u ∈ s0123, u ∉ xBuf := fun u hu hm => by
    have := hcnt_f u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this p1; omega
  have hnd_t1 : (y0 ++ y1 ++ y2 ++ y3 ++ s01 ++ s23 ++ s0123).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u
    dsimp only [y0, y1, y2, y3]
    simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_t2 : (y4 ++ y5 ++ y6 ++ y7 ++ s45 ++ s67 ++ s4567 ++ s0123 ++ xBuf).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_f u
    dsimp only [y4, y5, y6, y7]
    simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_ptri : (s0123_0 :: (xBuf ++ prodAct ++ leafHold)).Nodup := by
    have hnd_p := hnd; rw [hw_sp, hrem_sp0] at hnd_p
    apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp hnd_p u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_fw : (prodAct ++ view ++ car68).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_68 u
    simp only [car68, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hy0_m : ∀ k < 8, (yLimb yReg k).getD 0 0 ∈ yReg := fun k hk => by
    have hge : (yLimb yReg k).getD 0 0 = (yLimb yReg k)[0]'(by rw [hyL k hk]; omega) := List.getD_eq_getElem _ _ (by rw [hyL k hk]; omega)
    exact yLimb_sub_mem yReg k _ (hge ▸ List.getElem_mem _)
  have hne_s0 : ∀ k < 8, (yLimb yReg k).getD 0 0 ≠ s0123_0 := fun k hk heq =>
    hdisj_yw _ (hy0_m k hk) (heq ▸ List.mem_of_mem_drop hs0_m)
  set t0123F := addOopPad true y0 y1 s01 ++ addOopPad true y2 y3 s23
  set t0123R := eraseOopPad true y2 y3 s23 ++ eraseOopPad true y0 y1 s01
  set t4567F := addOopPad true y4 y5 s45 ++ addOopPad true y6 y7 s67 ++ addOopPad true s45 s67 s4567
  set t4567R := eraseOopPad true s45 s67 s4567 ++ eraseOopPad true y6 y7 s67 ++ eraseOopPad true y4 y5 s45
  have hne_c68 : ∀ k < 8, (yLimb yReg k).getD 0 0 ≠ cin68 := fun k hk heq =>
    hdisj_yw _ (hy0_m k hk) (heq ▸ hm_x _ hcin_m)
  set px := parXor4 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0
  set px8 := parXor8 (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
    (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68
  set midF := px8 ++ foldWindowedPad0 false 1 68 g prodAct view car68 ++ px8
  set P1 := t0123F ++ addOopPad true s01 s23 s0123 ++ t0123R
  set P2 := t4567F ++ addOopPad true s0123 s4567 xBuf ++ t4567R
  set P4 := ptriLeafFwd s0123_0 xBuf prodAct leafHold ++ midF ++ ptriLeafRev s0123_0 xBuf prodAct leafHold
  set P6 := t4567F ++ eraseOopPad true s0123 s4567 xBuf ++ t4567R
  set P7 := t0123F ++ eraseOopPad true s01 s23 s0123 ++ t0123R
  have hdef : leafSeq35TreeProg g yReg view work = P1 ++ P2 ++ px ++ P4 ++ px ++ P6 ++ P7 := by
    unfold leafSeq35TreeProg; dsimp only [P1, P2, P4, P6, P7, midF, px, px8, t0123F, t0123R, t4567F, t4567R,
      y0, y1, y2, y3, y4, y5, y6, y7, xBuf, prodAct, leafHold, s0123_hi, rem94, s0123_0, s0123,
      s01, s23, s45, s67, s4567, car68, cin68]
    simp only [List.append_assoc]
  rw [hdef]
  simp only [run_append]
  generalize ((((((m.take _).take _).take _).take _).take _).take _) = m1
  generalize ((((((m.take _).take _).take _).take _).take _).drop _) = m2
  generalize (((((m.take _).take _).take _).take _).drop _) = m3
  generalize ((((m.take _).take _).take _).drop _) = m4
  generalize (((m.take _).take _).drop _) = m5
  generalize ((m.take _).drop _) = m6
  generalize (m.drop _) = m7
  set V0123 := (regValue y0 s.basis + regValue y1 s.basis) + (regValue y2 s.basis + regValue y3 s.basis)
  set V4567 := (regValue y4 s.basis + regValue y5 s.basis) + (regValue y6 s.basis + regValue y7 s.basis)
  set Vsum := V0123 + V4567
  have hs8_eq : limbSumVal (regValue yReg s.basis) [0, 4, 2, 6, 1, 5, 3, 7] = Vsum := by
    dsimp only [limbSumVal, Vsum, V0123, V4567, y0, y1, y2, y3, y4, y5, y6, y7]
    rw [yLimb_val yReg hy 0 (by decide) s.basis, yLimb_val yReg hy 1 (by decide) s.basis,
        yLimb_val yReg hy 2 (by decide) s.basis, yLimb_val yReg hy 3 (by decide) s.basis,
        yLimb_val yReg hy 4 (by decide) s.basis, yLimb_val yReg hy 5 (by decide) s.basis,
        yLimb_val yReg hy 6 (by decide) s.basis, yLimb_val yReg hy 7 (by decide) s.basis]
    omega
  -- Step 1: `P1` computes `s0123 = V0123`
  set st1 := run P1 m1 s
  have h1 := tree4_compute_correct y0 y1 y2 y3 s01 s23 s0123
    (hyL 0 (by decide)) (hyL 1 (by decide)) (hyL 2 (by decide)) (hyL 3 (by decide)) hs01 hs23 hs0123 hnd_t1 s m1
    (fun u hu => hw0 u (by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact hm_pa u (List.mem_of_mem_take h')
        · exact hm_pa u (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact hm_s0123 u h))
  -- Step 2: `P2` computes `xBuf = Vsum`
  set st2 := run P2 m2 st1
  have hst1_y : ∀ u ∈ yReg, st1.basis u = s.basis u := fun u hu => h1.2.1 u (fun hm => hdisj_yw u hu (hm_s0123 u hm))
  have h2 := tree4_accum_correct y4 y5 y6 y7 s45 s67 s4567 s0123 xBuf
    (hyL 4 (by decide)) (hyL 5 (by decide)) (hyL 6 (by decide)) (hyL 7 (by decide)) hs45 hs67 hs4567 hs0123 hx hnd_t2 st1 m2
    (fun u hu => by
      have hnot : u ∉ s0123 := fun hm => by
        have := hcnt_f u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu
        simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this p1 p2; omega
      rw [h1.2.1 u hnot]
      apply hw0 u
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h1' | h1'
        · rcases List.mem_append.mp h1' with h2' | h2'
          · exact hm_ho u (List.mem_of_mem_take h2')
          · exact hm_ho u (List.mem_of_mem_drop (List.mem_of_mem_take h2'))
        · exact hm_ho u (List.mem_of_mem_drop (List.mem_of_mem_take h1'))
      · exact hm_x u h)
  have hst2_x : regValue xBuf st2.basis = Vsum := by
    rw [h2.2.2, h1.2.2,
        regValue_congr y4 st1.basis s.basis (fun u hu => hst1_y u (yLimb_sub_mem yReg 4 u hu)),
        regValue_congr y5 st1.basis s.basis (fun u hu => hst1_y u (yLimb_sub_mem yReg 5 u hu)),
        regValue_congr y6 st1.basis s.basis (fun u hu => hst1_y u (yLimb_sub_mem yReg 6 u hu)),
        regValue_congr y7 st1.basis s.basis (fun u hu => hst1_y u (yLimb_sub_mem yReg 7 u hu))]
  have hst2_y : ∀ u ∈ yReg, st2.basis u = s.basis u := fun u hu =>
    (h2.2.1 u (fun hm => hdisj_yw u hu (hm_x u hm))).trans (hst1_y u hu)
  have hst2_s0123 : regValue s0123 st2.basis = V0123 :=
    (regValue_congr _ _ _ (fun u hu => h2.2.1 u (hdisj_x_s0123 u hu))).trans h1.2.2
  -- Step 3: `px` clears `s0123_0` so all of `rem94`, `prodAct`, `leafHold` are `false`!
  set st3 := run px m3 st2
  have h3 := parXor4_run (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0
    (hne_s0 0 (by decide)) (hne_s0 1 (by decide)) (hne_s0 2 (by decide)) (hne_s0 3 (by decide)) st2 m3
  have hst2_s0_bit : st2.basis s0123_0 = decide (V0123 % 2 = 1) := by
    have hlsb := regValue_lsb s0123 (by omega) st2.basis
    simpa only [s0123, List.getD, List.getElem?_cons_zero, Option.getD_some, hst2_s0123] using hlsb
  have hst2_yk_bit : ∀ k (hk : k < 8), st2.basis ((yLimb yReg k).getD 0 0) = decide (regValue (yLimb yReg k) s.basis % 2 = 1) := fun k hk => by
    have heq : regValue (yLimb yReg k) st2.basis = regValue (yLimb yReg k) s.basis :=
      regValue_congr _ _ _ (fun u hu => hst2_y u (yLimb_sub_mem yReg k u hu))
    rw [regValue_lsb (yLimb yReg k) (by rw [hyL k hk]; omega) st2.basis, heq]
  have hst3_s0_zero : st3.basis s0123_0 = false := by
    rw [h3.2.2, hst2_s0_bit, hst2_yk_bit 0 (by decide), hst2_yk_bit 1 (by decide), hst2_yk_bit 2 (by decide), hst2_yk_bit 3 (by decide)]
    exact xor4_parity_cancel _ _ _ _
  have hst3_pa : ∀ u ∈ prodAct, st3.basis u = false := fun u hu => by
    have hne : u ≠ s0123_0 := fun he => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hpa_sp ▸ hu)
      subst he; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p1; omega
    have hns : u ∉ s0123 := fun hm => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hpa_sp ▸ hu); have p2 := List.count_pos_iff.mpr hm
      simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this p1 p2; omega
    have hnx : u ∉ xBuf := fun hm => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hpa_sp ▸ hu); have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append, List.count_nil] at this p1; omega
    exact ((h3.2.1 u hne).trans ((h2.2.1 u hnx).trans (h1.2.1 u hns))).trans (hw0 u (hm_pa u hu))
  have hst3_ho : ∀ u ∈ leafHold, st3.basis u = false := fun u hu => by
    have hne : u ≠ s0123_0 := fun he => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hho_sp ▸ hu)
      subst he; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p1; omega
    have hns : u ∉ s0123 := fun hm => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hho_sp ▸ hu); have p2 := List.count_pos_iff.mpr hm
      simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this p1 p2; omega
    have hnx : u ∉ xBuf := fun hm => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hho_sp ▸ hu); have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append, List.count_nil] at this p1; omega
    exact ((h3.2.1 u hne).trans ((h2.2.1 u hnx).trans (h1.2.1 u hns))).trans (hw0 u (hm_ho u hu))
  have hst3_rem : ∀ u ∈ rem94, st3.basis u = false := fun u hu => by
    by_cases he : u = s0123_0
    · exact he ▸ hst3_s0_zero
    · have hd1 : u ∈ rem94.drop 1 := by
        have hm' : u ∈ [s0123_0] ++ rem94.drop 1 := hrem_sp0 ▸ hu
        rcases List.mem_append.mp hm' with h0' | h1'
        · exfalso; exact he (List.mem_singleton.mp h0')
        · exact h1'
      have hns : u ∉ s0123 := fun hm => by
        have := hcnt_f u; have p1 := List.count_pos_iff.mpr hd1; have p2 := List.count_pos_iff.mpr hm
        simp only [s0123, List.count_cons, List.count_append, List.count_nil] at this p2; omega
      have hnx : u ∉ xBuf := fun hm => by
        have := hcnt_f u; have p1 := List.count_pos_iff.mpr hd1; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_cons, List.count_append, List.count_nil] at this; omega
      exact ((h3.2.1 u he).trans ((h2.2.1 u hnx).trans (h1.2.1 u hns))).trans (hw0 u (List.mem_of_mem_drop hu))
  have hst3_x : regValue xBuf st3.basis = Vsum :=
    (regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun he => hdisj_x_s0123 s0123_0 List.mem_cons_self (he ▸ hu)))).trans hst2_x
  have hst3_v : regValue view st3.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu =>
      (h3.2.1 u (fun he => hdisj_vw u hu (he ▸ List.mem_of_mem_drop hs0_m))).trans
      ((h2.2.1 u (fun hm => hdisj_vw u hu (hm_x u hm))).trans
       (h1.2.1 u (fun hm => hdisj_vw u hu (hm_s0123 u hm)))))
  -- Step 4: `P4 = ptriLeafFwd ++ foldWindowedPad ++ ptriLeafRev` folds `-ptriVal 35 Vsum` into `view`!
  set sP := run (ptriLeafFwd s0123_0 xBuf prodAct leafHold) [] st3
  have hpF := ptriLeafFwd_correct s0123_0 xBuf prodAct leafHold (by omega) (by omega) (by rw [hx, hho]) hnd_ptri
    st3 [] hst3_s0_zero hst3_pa hst3_ho
  have hVsum_lt : Vsum < 2 ^ 35 := by
    have b0 := hyL 0 (by decide) ▸ regValue_lt y0 s.basis; have b1 := hyL 1 (by decide) ▸ regValue_lt y1 s.basis
    have b2 := hyL 2 (by decide) ▸ regValue_lt y2 s.basis; have b3 := hyL 3 (by decide) ▸ regValue_lt y3 s.basis
    have b4 := hyL 4 (by decide) ▸ regValue_lt y4 s.basis; have b5 := hyL 5 (by decide) ▸ regValue_lt y5 s.basis
    have b6 := hyL 6 (by decide) ▸ regValue_lt y6 s.basis; have b7 := hyL 7 (by decide) ▸ regValue_lt y7 s.basis
    dsimp only [Vsum, V0123, V4567]; omega
  have hpb := ptri_bounds (m := 35) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hVsum_lt)
  have h2pa : 2 * regValue prodAct sP.basis = (ptriVal 35 (Vsum : Int)).toNat := by
    have h2e := hpF.2.2; rw [hx, hst3_x] at h2e
    have hcast : ((2 * regValue prodAct sP.basis : Nat) : Int) = ((ptriVal 35 (Vsum : Int)).toNat : Int) := by
      rw [Int.toNat_of_nonneg hpb.1]; exact_mod_cast h2e
    exact Int.ofNat.inj hcast
  have hpa_val : regValue prodAct sP.basis = (ptriVal 35 (Vsum : Int)).toNat / 2 := by omega
  have hsP_v : regValue view sP.basis = regValue view s.basis :=
    (regValue_congr _ _ _ (fun u hu => hpF.2.1 u (fun hm => by
      rcases List.mem_append.mp hm with h | h
      · exact hdisj_vw u hu (hm_pa u h)
      · exact hdisj_vw u hu (hm_ho u h)))).trans hst3_v
  have hsP_rem : ∀ u ∈ rem94, sP.basis u = false := fun u hu =>
    (hpF.2.1 u (fun hm => by
      have := List.nodup_iff_count.mp (hw_sp ▸ hnd) u
      have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega)).trans (hst3_rem u hu)
  have hsP_y : ∀ u ∈ yReg, sP.basis u = s.basis u := fun u hu => by
    have hns0 : u ≠ s0123_0 := fun he => hdisj_yw u hu (he ▸ List.mem_of_mem_drop hs0_m)
    have hnot : u ∉ prodAct ++ leafHold := fun hm => by
      rcases List.mem_append.mp hm with h | h
      · exact hdisj_yw u hu (hm_pa u h)
      · exact hdisj_yw u hu (hm_ho u h)
    exact (hpF.2.1 u hnot).trans ((h3.2.1 u hns0).trans (hst2_y u hu))
  have hsP_yk_bit : ∀ k (hk : k < 8), sP.basis ((yLimb yReg k).getD 0 0) = decide (regValue (yLimb yReg k) s.basis % 2 = 1) := fun k hk => by
    have heq : regValue (yLimb yReg k) sP.basis = regValue (yLimb yReg k) s.basis :=
      regValue_congr _ _ _ (fun u hu => hsP_y u (yLimb_sub_mem yReg k u hu))
    rw [regValue_lsb (yLimb yReg k) (by rw [hyL k hk]; omega) sP.basis, heq]
  have hsP_x_eq : regValue xBuf sP.basis = Vsum :=
    (regValue_congr _ _ _ (fun u hu => hpF.2.1 u (fun hm => by
      have := List.nodup_iff_count.mp (hw_sp ▸ hnd) u
      have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega))).trans hst3_x
  have hsP_cin_bit : sP.basis cin68 = decide (Vsum % 2 = 1) := by
    have hlsb := regValue_lsb xBuf (by omega) sP.basis
    simpa only [cin68, hsP_x_eq] using hlsb
  have hcin_nv : cin68 ∉ view := fun hv' => hdisj_vw cin68 hv' (hm_x cin68 hcin_m)
  have hcin_npa : cin68 ∉ prodAct := fun hp' => by
    have := List.nodup_iff_count.mp (hw_sp ▸ hnd) cin68
    have p1 := List.count_pos_iff.mpr hcin_m; have p2 := List.count_pos_iff.mpr hp'
    simp only [List.count_append] at this; omega
  have hcin_nrem66 : cin68 ∉ rem94.take (66 + g) := fun hc' => by
    have := List.nodup_iff_count.mp (hw_sp ▸ hnd) cin68
    have p1 := List.count_pos_iff.mpr hcin_m; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hc')
    simp only [List.count_append] at this; omega
  have kfw_all : ∀ mF,
      let outF := run midF mF sP
      outF.phase = sP.phase ∧
      (∀ u, u ∉ view → outF.basis u = sP.basis u) ∧
      regValue view outF.basis < ECDSAAdd.p ∧
      ((regValue view outF.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view sP.basis : Nat) : ECDSAAdd.Fp) + (-1 : ECDSAAdd.Fp) * ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((regValue prodAct sP.basis : Nat) : ECDSAAdd.Fp) := by
    intro mF
    dsimp only [midF]
    rw [run_append, run_append]
    set mF1 := (mF.take (measurementCount (px8 ++ foldWindowedPad0 false 1 68 g prodAct view car68))).take (measurementCount px8)
    set mF2 := (mF.take (measurementCount (px8 ++ foldWindowedPad0 false 1 68 g prodAct view car68))).drop (measurementCount px8)
    set mF3 := mF.drop (measurementCount (px8 ++ foldWindowedPad0 false 1 68 g prodAct view car68))
    set sM1 := run px8 mF1 sP
    set sM2 := run (foldWindowedPad0 false 1 68 g prodAct view car68) mF2 sM1
    set sM3 := run px8 mF3 sM2
    have hm1 := parXor8_run (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
      (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68
      (hne_c68 0 (by decide)) (hne_c68 1 (by decide)) (hne_c68 2 (by decide)) (hne_c68 3 (by decide))
      (hne_c68 4 (by decide)) (hne_c68 5 (by decide)) (hne_c68 6 (by decide)) (hne_c68 7 (by decide)) sP mF1
    have hsM1_cin : sM1.basis cin68 = false := by
      dsimp only [sM1, px8]; rw [hm1.2.2, hsP_cin_bit,
        hsP_yk_bit 0 (by decide), hsP_yk_bit 1 (by decide), hsP_yk_bit 2 (by decide), hsP_yk_bit 3 (by decide),
        hsP_yk_bit 4 (by decide), hsP_yk_bit 5 (by decide), hsP_yk_bit 6 (by decide), hsP_yk_bit 7 (by decide)]
      exact xor8_parity_cancel _ _ _ _ _ _ _ _
    have hsM1_v : regValue view sM1.basis = regValue view sP.basis :=
      regValue_congr _ _ _ (fun u hu => hm1.2.1 u (fun he => hcin_nv (he ▸ hu)))
    have hsM1_pa : regValue prodAct sM1.basis = regValue prodAct sP.basis :=
      regValue_congr _ _ _ (fun u hu => hm1.2.1 u (fun he => hcin_npa (he ▸ hu)))
    have hsM1_car : ∀ u ∈ car68, sM1.basis u = false := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | h
      · exact hsM1_cin
      · exact (hm1.2.1 u (fun he => hcin_nrem66 (he ▸ h))).trans (hsP_rem u (List.mem_of_mem_take h))
    have hm2 := foldWindowedPad0_correct false 1 68 g prodAct view car68 (by decide) hpa (by omega) hv (by omega) (by simp [car68, rem94]; omega) hnd_fw
      sM1 mF2 hsM1_car (by rw [hsM1_v, hsP_v]; exact hv_lt) (by rw [hsM1_pa, hpa_val, hsM1_v, hsP_v, ← hs8_eq]; exact hgood)
    have hm3 := parXor8_run (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0)
      (y4.getD 0 0) (y5.getD 0 0) (y6.getD 0 0) (y7.getD 0 0) cin68
      (hne_c68 0 (by decide)) (hne_c68 1 (by decide)) (hne_c68 2 (by decide)) (hne_c68 3 (by decide))
      (hne_c68 4 (by decide)) (hne_c68 5 (by decide)) (hne_c68 6 (by decide)) (hne_c68 7 (by decide)) sM2 mF3
    have hsM2_cin : sM2.basis cin68 = false := (hm2.2.1 cin68 hcin_nv).trans hsM1_cin
    have hsM2_yk : ∀ k (hk : k < 8), sM2.basis ((yLimb yReg k).getD 0 0) = decide (regValue (yLimb yReg k) s.basis % 2 = 1) := fun k hk => by
      have hnv : (yLimb yReg k).getD 0 0 ∉ view := fun hv' => hdisj_yv _ (hy0_m k hk) hv'
      exact ((hm2.2.1 _ hnv).trans (hm1.2.1 _ (hne_c68 k hk))).trans (hsP_yk_bit k hk)
    have hsM3_cin : sM3.basis cin68 = sP.basis cin68 := by
      dsimp only [sM3, px8]; rw [hm3.2.2, hsM2_cin,
        hsM2_yk 0 (by decide), hsM2_yk 1 (by decide), hsM2_yk 2 (by decide), hsM2_yk 3 (by decide),
        hsM2_yk 4 (by decide), hsM2_yk 5 (by decide), hsM2_yk 6 (by decide), hsM2_yk 7 (by decide),
        hsP_cin_bit]
      exact xor8_parity_restore _ _ _ _ _ _ _ _
    have hsM3_v : regValue view sM3.basis = regValue view sM2.basis :=
      regValue_congr _ _ _ (fun u hu => hm3.2.1 u (fun he => hcin_nv (he ▸ hu)))
    refine ⟨hm3.1.trans (hm2.1.trans hm1.1), fun u hu => ?_, ?_, ?_⟩
    · by_cases he : u = cin68
      · exact he ▸ hsM3_cin
      · exact (hm3.2.1 u he).trans ((hm2.2.1 u hu).trans (hm1.2.1 u he))
    · rw [hsM3_v]; exact hm2.2.2.1
    · rw [hsM3_v, hm2.2.2.2, hsM1_v, hsM1_pa]; simp
  have hdisj_v_ptri : ∀ u ∈ view, u ∉ s0123_0 :: (xBuf ++ prodAct ++ leafHold) := fun u hu hm => by
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | ((h | h) | h)
    · exact hdisj_vw s0123_0 hu (List.mem_of_mem_drop hs0_m)
    · exact hdisj_vw u hu (hm_x u h)
    · exact hdisj_vw u hu (hm_pa u h)
    · exact hdisj_vw u hu (hm_ho u h)
  have hcj4 := conj_ptriLeaf_bMod s0123_0 xBuf prodAct leafHold
    midF view
    (by omega) (by omega) (by rw [hx, hho]) hnd_ptri hdisj_v_ptri st3 m4 hst3_s0_zero hst3_pa hst3_ho
    (fun mF => ⟨(kfw_all mF).1, (kfw_all mF).2.1⟩)
  rcases hcj4 with ⟨mF, hp4, hfr4, hv4⟩
  set st4 := run P4 m4 st3
  have kF := kfw_all mF
  have hst4_v_eq : regValue view st4.basis = regValue view (run midF mF sP).basis :=
    regValue_congr _ _ _ hv4
  -- Step 5: `px` restores `s0123_0` so `s0123` holds `V0123` again!
  set st5 := run px m5 st4
  have h5 := parXor4_run (y0.getD 0 0) (y1.getD 0 0) (y2.getD 0 0) (y3.getD 0 0) s0123_0
    (hne_s0 0 (by decide)) (hne_s0 1 (by decide)) (hne_s0 2 (by decide)) (hne_s0 3 (by decide)) st4 m5
  have hst5_y : ∀ u ∈ yReg, st5.basis u = s.basis u := fun u hu =>
    (h5.2.1 u (fun he => hdisj_yw u hu (he ▸ List.mem_of_mem_drop hs0_m))).trans
    ((hfr4 u (hdisj_yv u hu)).trans
     ((h3.2.1 u (fun he => hdisj_yw u hu (he ▸ List.mem_of_mem_drop hs0_m))).trans (hst2_y u hu)))
  have hst5_s0_bit : st5.basis s0123_0 = st2.basis s0123_0 := by
    have h4_s0 : st4.basis s0123_0 = false :=
      (hfr4 s0123_0 (fun hm => hdisj_vw s0123_0 hm (List.mem_of_mem_drop hs0_m))).trans hst3_s0_zero
    have h4_yk : ∀ k (hk : k < 8), st4.basis ((yLimb yReg k).getD 0 0) = decide (regValue (yLimb yReg k) s.basis % 2 = 1) := fun k hk => by
      have hm_y := hy0_m k hk
      rw [hfr4 _ (hdisj_yv _ hm_y), h3.2.1 _ (hne_s0 k hk), hst2_yk_bit k hk]
    rw [h5.2.2, h4_s0, h4_yk 0 (by decide), h4_yk 1 (by decide), h4_yk 2 (by decide), h4_yk 3 (by decide),
        xor4_parity_restore, hst2_s0_bit]
  have hst5_s0123 : regValue s0123 st5.basis = V0123 := by
    have heq : regValue s0123 st5.basis = regValue s0123 st2.basis :=
      regValue_congr _ _ _ (fun u hu => by
        by_cases he : u = s0123_0
        · exact he ▸ hst5_s0_bit
        · exact (h5.2.1 u he).trans
            ((hfr4 u (fun hm => hdisj_vw u hm (hm_s0123 u hu))).trans (h3.2.1 u he)))
    exact heq.trans hst2_s0123
  have hst5_x : regValue xBuf st5.basis = Vsum :=
    (regValue_congr _ _ _ (fun u hu =>
      (h5.2.1 u (fun he => hdisj_x_s0123 s0123_0 List.mem_cons_self (he ▸ hu))).trans
      (hfr4 u (fun hm => hdisj_vw u hm (hm_x u hu))))).trans hst3_x
  have hst5_ho : ∀ u ∈ leafHold, st5.basis u = false := fun u hu => by
    have hne : u ≠ s0123_0 := fun he => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hho_sp ▸ hu)
      subst he; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p1; omega
    exact (h5.2.1 u hne).trans ((hfr4 u (fun hm => hdisj_vw u hm (hm_ho u hu))).trans (hst3_ho u hu))
  have hst5_pa : ∀ u ∈ prodAct, st5.basis u = false := fun u hu => by
    have hne : u ≠ s0123_0 := fun he => by
      have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hpa_sp ▸ hu)
      subst he; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p1; omega
    exact (h5.2.1 u hne).trans ((hfr4 u (fun hm => hdisj_vw u hm (hm_pa u hu))).trans (hst3_pa u hu))
  -- Step 6: `P6` erases `xBuf`
  set st6 := run P6 m6 st5
  have h6 := tree4_accum_erase_correct y4 y5 y6 y7 s45 s67 s4567 s0123 xBuf
    (hyL 4 (by decide)) (hyL 5 (by decide)) (hyL 6 (by decide)) (hyL 7 (by decide)) hs45 hs67 hs4567 hs0123 hx hnd_t2 st5 m6
    (fun u hu => hst5_ho u (by
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with h' | h'
        · exact List.mem_of_mem_take h'
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h')
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
    (by
      rw [hst5_x, hst5_s0123,
          regValue_congr y4 st5.basis s.basis (fun u hu => hst5_y u (yLimb_sub_mem yReg 4 u hu)),
          regValue_congr y5 st5.basis s.basis (fun u hu => hst5_y u (yLimb_sub_mem yReg 5 u hu)),
          regValue_congr y6 st5.basis s.basis (fun u hu => hst5_y u (yLimb_sub_mem yReg 6 u hu)),
          regValue_congr y7 st5.basis s.basis (fun u hu => hst5_y u (yLimb_sub_mem yReg 7 u hu))])
  -- Step 7: `P7` erases `s0123`
  set st7 := run P7 m7 st6
  have hst6_y : ∀ u ∈ yReg, st6.basis u = s.basis u := fun u hu =>
    (h6.2.1 u (fun hm => hdisj_yw u hu (hm_x u hm))).trans (hst5_y u hu)
  have h7 := tree4_erase_correct y0 y1 y2 y3 s01 s23 s0123
    (hyL 0 (by decide)) (hyL 1 (by decide)) (hyL 2 (by decide)) (hyL 3 (by decide)) hs01 hs23 hs0123 hnd_t1 st6 m7
    (fun u hu => by
      have hpa' : u ∈ prodAct := by
        rcases List.mem_append.mp hu with h | h
        · exact List.mem_of_mem_take h
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
      have hnx : u ∉ xBuf := fun hm => by
        have := hcnt_f u; have p1 := List.count_pos_iff.mpr (hpa_sp ▸ hpa'); have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_cons, List.count_append, List.count_nil] at this p1; omega
      exact (h6.2.1 u hnx).trans (hst5_pa u hpa'))
    (by
      have hs0123_6 : regValue s0123 st6.basis = V0123 :=
        (regValue_congr _ _ _ (fun u hu => h6.2.1 u (hdisj_x_s0123 u hu))).trans hst5_s0123
      rw [hs0123_6,
          regValue_congr y0 st6.basis s.basis (fun u hu => hst6_y u (yLimb_sub_mem yReg 0 u hu)),
          regValue_congr y1 st6.basis s.basis (fun u hu => hst6_y u (yLimb_sub_mem yReg 1 u hu)),
          regValue_congr y2 st6.basis s.basis (fun u hu => hst6_y u (yLimb_sub_mem yReg 2 u hu)),
          regValue_congr y3 st6.basis s.basis (fun u hu => hst6_y u (yLimb_sub_mem yReg 3 u hu))])
  have hst7_v : regValue view st7.basis = regValue view st4.basis :=
    regValue_congr _ _ _ (fun u hu =>
      (h7.2.1 u (fun hm => hdisj_vw u hu (hm_s0123 u hm))).trans
      ((h6.2.1 u (fun hm => hdisj_vw u hu (hm_x u hm))).trans
       (h5.2.1 u (fun he => hdisj_vw u hu (he ▸ List.mem_of_mem_drop hs0_m)))))
  refine ⟨h7.1.trans (h6.1.trans (h5.1.trans (hp4.trans (h3.1.trans (h2.1.trans h1.1))))),
    fun u hu => ?_, ?_, ?_⟩
  · by_cases hs' : u ∈ s0123
    · exact (h7.2.2 u hs').trans (hw0 u (hm_s0123 u hs')).symm
    · rw [h7.2.1 u hs']
      by_cases hx' : u ∈ xBuf
      · exact (h6.2.2 u hx').trans (hw0 u (hm_x u hx')).symm
      · have hne : u ≠ s0123_0 := fun he => hs' (he ▸ List.mem_cons_self)
        rw [h6.2.1 u hx', h5.2.1 u hne, hfr4 u hu, h3.2.1 u hne, h2.2.1 u hx', h1.2.1 u hs']
  · rw [hst7_v, hst4_v_eq]; exact kF.2.2.1
  · rw [hst7_v, hst4_v_eq, kF.2.2.2, hsP_v, hs8_eq]
    have h2pa_fp : ((2 ^ 1 : Nat) : ECDSAAdd.Fp) * ((regValue prodAct sP.basis : Nat) : ECDSAAdd.Fp) = (ptriVal 35 (Vsum : Int) : ECDSAAdd.Fp) := by
      have h1' : ((2 * regValue prodAct sP.basis : Nat) : Int) = ptriVal 35 (Vsum : Int) := by
        rw [h2pa, Int.toNat_of_nonneg hpb.1]
      have h2' : ((2 * regValue prodAct sP.basis : Nat) : ECDSAAdd.Fp) = (ptriVal 35 (Vsum : Int) : ECDSAAdd.Fp) := by
        have hc := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h1'
        simpa only [Int.cast_natCast] using hc
      simpa [Nat.cast_mul] using h2'
    rw [mul_assoc (-1 : ECDSAAdd.Fp), h2pa_fp]; ring

attribute [local irreducible] leaf2WrapOptProg leafSeq35TreeProg


-- ============================================================================
-- SECTION 4g: `ySumLoHiSubProg` (-48 Tof, -2 badMult),
--             `frame0Y0ConstProg` (-24 Tof, -1 badMult),
--             `frame7YLin1Prog` & `frame7YLin2Prog` (-194 Tof, -9 badMult)
-- ============================================================================

private theorem yLimb_ne_at (yReg : List Wire) (hy : yReg.length = 256) (hnd : yReg.Nodup)
    (a b : Nat) (ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    ∀ i (hi : i < (yLimb yReg a).length), (yLimb yReg a)[i] ≠ (yLimb yReg b)[i]'(by
      rw [yLimb_len yReg hy a ha] at hi; rw [yLimb_len yReg hy b hb]; exact hi) := by
  intro i hi heq
  exact yLimb_disj yReg hy hnd a b ha hb hne _ (List.getElem_mem hi) (heq ▸ List.getElem_mem _)

private theorem pack_ne_at' {l1 l2 r1 r2 : List Wire} (hl : l1.length = l2.length) (hr : r1.length ≤ r2.length)
    (hL : ∀ i (hi : i < l1.length), l1[i] ≠ l2[i]'(by omega))
    (hR : ∀ i (hi : i < r1.length), r1[i] ≠ r2[i]'(by omega)) :
    ∀ i (hi : i < (l1 ++ r1).length), (l1 ++ r1)[i] ≠ (l2 ++ r2)[i]'(by simp at hi ⊢; omega) := by
  intro i hi
  by_cases hlt : i < l1.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
    exact hL i hlt
  · have hge1 : l1.length ≤ i := by omega
    have hge2 : l2.length ≤ i := by omega
    rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
    have hi' : i - l1.length < r1.length := by simp at hi; omega
    have heq_sub : i - l2.length = i - l1.length := by omega
    intro heq
    have heq' : r1[i - l1.length]'hi' = r2[i - l1.length]'(by omega) := by simpa [heq_sub] using heq
    exact hR (i - l1.length) hi' heq'

/-- `ySumLoHiSubProg`: computes `view ← (view - (Ylo + Yhi)) mod p` in `256 + g` Toffolis (`1` guard). -/
def ySumLoHiSubProg (g : Nat) (yReg view pool : List Wire) : Program :=
  let s129 := pool.take 129
  let car129 := (pool.drop 129).take (128 + g)
  let cin129 := pool.getD (257 + g) 0
  addOopPad true (yReg.take 128) (yReg.drop 128) s129 ++
  foldWindowedPad false 0 129 g s129 view car129 cin129 ++
  eraseOopPad true (yReg.take 128) (yReg.drop 128) s129

theorem ySumLoHiSubProg_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 258 + g ≤ pool.length) :
    toffoliCount (ySumLoHiSubProg g yReg view pool) = 256 + g ∧
    measurementCount (ySumLoHiSubProg g yReg view pool) = 256 + g ∧
    gateSlots (ySumLoHiSubProg g yReg view pool) ≤ 4000 + 14 * g := by
  have ha := addOopPad_counts true (yReg.take 128) (yReg.drop 128) (pool.take 129) (by simp [hy]) (by simp [hy]; omega) (Or.inr rfl)
  have hf := foldWindowedPad_counts false 0 129 g (pool.take 129) view ((pool.drop 129).take (128 + g)) (pool.getD (257 + g) 0)
    (by simp; omega) (by omega) hv (by omega) (by simp; omega)
  have he := eraseOopPad_counts true (yReg.take 128) (yReg.drop 128) (pool.take 129) (by simp [hy]) (by simp [hy]; omega) (Or.inr rfl)
  have hat := ha.1; have ham := ha.2.1; have has := ha.2.2
  have het := he.1; have hem := he.2.1; have hes := he.2.2
  simp only [List.length_drop, hy, ↓reduceIte] at hat ham has het hem hes
  rw [show ySumLoHiSubProg g yReg view pool =
      addOopPad true (yReg.take 128) (yReg.drop 128) (pool.take 129) ++
      foldWindowedPad false 0 129 g (pool.take 129) view ((pool.drop 129).take (128 + g)) (pool.getD (257 + g) 0) ++
      eraseOopPad true (yReg.take 128) (yReg.drop 128) (pool.take 129) from rfl]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    hat, ham, hf.1, hf.2.1, het, hem]
  have := hf.2.2; exact ⟨by omega, by omega, by omega⟩

theorem ySumLoHiSubProg_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 258 + g ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (ySumLoHiSubProg g yReg view pool) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (ySumLoHiSubProg g yReg view pool) ∧
    gateSlots (ySumLoHiSubProg g yReg view pool) ≤ 4000 + 14 * g := by
  set s129 := pool.take 129
  set car129 := (pool.drop 129).take (128 + g)
  set cin129 := pool.getD (257 + g) 0
  have hs129 : s129.length = 129 := by simp [s129]; omega
  have hcin_eq : cin129 = pool[257 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = s129 ++ car129 ++ [cin129] ++ pool.drop (258 + g) := by
    have a1 := (List.take_append_drop 129 pool).symm
    have a2 : pool.drop 129 = car129 ++ pool.drop (257 + g) := by
      simpa [car129, List.drop_drop, show 129 + (128 + g) = 257 + g by omega] using (List.take_append_drop (128 + g) (pool.drop 129)).symm
    have a3 : pool.drop (257 + g) = [cin129] ++ pool.drop (258 + g) := by
      simpa [← hcin_eq, show (257 + g) + 1 = 258 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 257 + g) (by omega)
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc, s129]
  have hy_sp := (List.take_append_drop 128 yReg).symm
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hy_sp ▸ hnd)
  have hnd_a : (yReg.take 128 ++ yReg.drop 128 ++ s129).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho := oop_conds_of_nodup (by simp [hy]) hnd_a
  have hnd_f : (cin129 :: (s129 ++ view ++ car129)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp (hp_sp ▸ hnd) u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have pa := addOopPad_props true (yReg.take 128) (yReg.drop 128) s129 (by simp [hy]) (by simp [s129, hy]; omega) (Or.inr rfl) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have pf := foldWindowedPad_props false 0 129 g s129 view car129 cin129 (by simp [s129]; omega) (by omega) hv (by omega) (by simp [car129]; omega) hnd_f
  have pe := eraseOopPad_props true (yReg.take 128) (yReg.drop 128) s129 (by simp [hy]) (by simp [s129, hy]; omega) (Or.inr rfl) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have sa : (yReg.take 128 ++ yReg.drop 128 ++ s129).toFinset ⊆ (yReg ++ view ++ pool).toFinset :=
    list_sub_toFinset (fun u hu => by
      simp only [List.mem_append] at hu ⊢
      rcases hu with (h | h) | h
      · exact Or.inl (Or.inl (List.mem_of_mem_take h))
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h))
      · exact Or.inr (List.mem_of_mem_take h))
  have sf : (cin129 :: (s129 ++ view ++ car129)).toFinset ⊆ (yReg ++ view ++ pool).toFinset :=
    list_sub_toFinset (fun u hu => by
      simp only [List.mem_cons, List.mem_append] at hu ⊢
      rcases hu with rfl | ((h | h) | h)
      · exact Or.inr (hcin_eq ▸ List.getElem_mem _)
      · exact Or.inr (List.mem_of_mem_take h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have pr := conj_props _ _ _ _ ⟨pa.1.trans sa, pa.2⟩ ⟨pf.1.trans sf, pf.2⟩ ⟨pe.1.trans sa, pe.2⟩
  exact ⟨pr.1, pr.2, (ySumLoHiSubProg_counts g hg hg26 yReg view pool hy hv hp).2.2⟩

theorem ySumLoHiSubProg_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 258 + g ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup)
    (s : State) (m : List Bool) (hp0 : ∀ u ∈ pool, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold false 0 129 g (regValue yReg s.basis % 2 ^ 128 + regValue yReg s.basis / 2 ^ 128) (regValue view s.basis)) :
    let out := run (ySumLoHiSubProg g yReg view pool) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) -
        (((regValue yReg s.basis % 2 ^ 128 : Nat) : ECDSAAdd.Fp) + (((regValue yReg s.basis / 2 ^ 128 : Nat) : ECDSAAdd.Fp))) := by
  set s129 := pool.take 129
  set car129 := (pool.drop 129).take (128 + g)
  set cin129 := pool.getD (257 + g) 0
  have hs129 : s129.length = 129 := by simp [s129]; omega
  have hcin_eq : cin129 = pool[257 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = s129 ++ car129 ++ [cin129] ++ pool.drop (258 + g) := by
    have a1 := (List.take_append_drop 129 pool).symm
    have a2 : pool.drop 129 = car129 ++ pool.drop (257 + g) := by
      simpa [car129, List.drop_drop, show 129 + (128 + g) = 257 + g by omega] using (List.take_append_drop (128 + g) (pool.drop 129)).symm
    have a3 : pool.drop (257 + g) = [cin129] ++ pool.drop (258 + g) := by
      simpa [← hcin_eq, show (257 + g) + 1 = 258 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 257 + g) (by omega)
    conv_lhs => rw [a1, a2, a3]
    simp only [List.append_assoc, s129]
  have hy_sp := (List.take_append_drop 128 yReg).symm
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hy_sp ▸ hnd)
  have hnd_a : (yReg.take 128 ++ yReg.drop 128 ++ s129).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho := oop_conds_of_nodup (by simp [hy]) hnd_a
  have hnd_f : (cin129 :: (s129 ++ view ++ car129)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp (hp_sp ▸ hnd) u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hdisj_v : ∀ u ∈ view, u ∉ yReg.take 128 ++ yReg.drop 128 ++ s129 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; simp only [List.mem_append] at hm
    rcases hm with (h | h) | h <;> (have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega)
  set s1 := run (addOopPad true (yReg.take 128) (yReg.drop 128) s129) [] s
  have ha := addOopPad_correct true (yReg.take 128) (yReg.drop 128) s129 (by simp [hy]) (by simp [s129, hy]; omega) (Or.inr rfl)
    ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 s [] (fun u hu => hp0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  have hs129_hd : s.basis (s129.headD 0) = false := by
    cases h : s129 with | nil => simp [h] at hs129 | cons y _ => exact hp0 y (List.mem_of_mem_take (h ▸ List.mem_cons_self))
  have hs1_val : regValue s129 s1.basis = regValue yReg s.basis % 2 ^ 128 + regValue yReg s.basis / 2 ^ 128 := by
    have hY_lt : regValue yReg s.basis < 2 ^ 256 := hy ▸ regValue_lt yReg s.basis
    have hlt : regValue yReg s.basis % 2 ^ 128 + regValue yReg s.basis / 2 ^ 128 < 2 ^ 129 := by
      have m1 := Nat.mod_lt (regValue yReg s.basis) (Nat.two_pow_pos 128)
      have d1 : regValue yReg s.basis / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hr := ha.2.2
    rw [regValue_take_eq yReg 128 (by omega), regValue_drop_eq yReg 128 (by omega), hs129_hd, Bool.toNat_false, Nat.add_zero, hs129] at hr
    rw [Nat.mod_eq_of_lt hlt] at hr
    exact hr
  have hs1_v : regValue view s1.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu => ha.2.1 u (fun hm => hdisj_v u hu (List.mem_append_right _ hm)))
  have hs1_cin : s1.basis cin129 = false :=
    (ha.2.1 cin129 (fun hm => by have := hcnt cin129; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
    (hp0 cin129 (hcin_eq ▸ List.getElem_mem _))
  have hs1_car : ∀ u ∈ car129, s1.basis u = false := fun u hu =>
    (ha.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
    (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hf_all : ∀ mB,
      let outB := run (foldWindowedPad false 0 129 g s129 view car129 cin129) mB s1
      outB.phase = s1.phase ∧
      (∀ u, u ∉ view → outB.basis u = s1.basis u) ∧
      regValue view outB.basis < ECDSAAdd.p ∧
      ((regValue view outB.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s1.basis : Nat) : ECDSAAdd.Fp) + (-1 : ECDSAAdd.Fp) * ((2 ^ 0 : Nat) : ECDSAAdd.Fp) * ((regValue s129 s1.basis : Nat) : ECDSAAdd.Fp) := by
    intro mB
    exact foldWindowedPad_correct false 0 129 g s129 view car129 cin129 (by simp [s129]; omega) (by omega) hv (by omega) (by simp [car129]; omega) hnd_f
      s1 mB hs1_cin hs1_car (hs1_v ▸ hv_lt) (by rw [hs1_val, hs1_v]; exact hgood)
  have hcj := conj_addOop_bMod true (yReg.take 128) (yReg.drop 128) s129
    (foldWindowedPad false 0 129 g s129 view car129 cin129) view
    (by simp [hy]) (by simp [s129, hy]; omega) (Or.inr rfl) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 hdisj_v s m
    (fun u hu => hp0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
    (fun mB => ⟨(hf_all mB).1, (hf_all mB).2.1⟩)
  rcases hcj with ⟨mB, hp_out, hfr_out, hv_out⟩
  have hfb := hf_all mB
  have hrv_eq : regValue view (run (ySumLoHiSubProg g yReg view pool) m s).basis =
      regValue view (run (foldWindowedPad false 0 129 g s129 view car129 cin129) mB s1).basis :=
    regValue_congr _ _ _ hv_out
  refine ⟨hp_out, hfr_out, hrv_eq ▸ hfb.2.2.1, ?_⟩
  rw [hrv_eq, hfb.2.2.2, hs1_v, hs1_val, Nat.cast_add]; simp; ring

/-- `frame0Y0ConstProg`: fuses `ySlice true 0 1 0` + `const c0 0` when `c0 < 2^224` and `(c0 / 2^32) % 2 = 0`
    in `255 + g` Toffolis (`1` guard, `b2Units = 8`). -/
def frame0Y0ConstProg (g c0 : Nat) (y0 view pool : List Wire) : Program :=
  let tmp32 := pool.take 32
  let out33 := (pool.drop 32).take 33
  let hi191 := (pool.drop 65).take 191
  let car224 := (pool.drop 256).take (223 + g)
  let cin224 := pool.getD (479 + g) 0
  xorConstBits tmp32 (c0 % 2 ^ 32) ++
  (addOopPad true y0 tmp32 out33 ++
   (xorConstBits hi191 (c0 / 2 ^ 33) ++
    foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224 ++
    xorConstBits hi191 (c0 / 2 ^ 33)) ++
   eraseOopPad true y0 tmp32 out33) ++
  xorConstBits tmp32 (c0 % 2 ^ 32)

theorem frame0Y0ConstProg_counts (g c0 : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (y0 view pool : List Wire) (hy0 : y0.length = 32) (hv : view.length = 256) (hp : 480 + g ≤ pool.length) :
    toffoliCount (frame0Y0ConstProg g c0 y0 view pool) = 255 + g ∧
    measurementCount (frame0Y0ConstProg g c0 y0 view pool) = 255 + g ∧
    gateSlots (frame0Y0ConstProg g c0 y0 view pool) ≤ 5000 + 14 * g := by
  set tmp32 := pool.take 32
  set out33 := (pool.drop 32).take 33
  set hi191 := (pool.drop 65).take 191
  set car224 := (pool.drop 256).take (223 + g)
  set cin224 := pool.getD (479 + g) 0
  have hx1 := xorConstBits_counts tmp32 (c0 % 2 ^ 32)
  have hx1p := xorConstBits_props tmp32 (c0 % 2 ^ 32)
  have hx2 := xorConstBits_counts hi191 (c0 / 2 ^ 33)
  have hx2p := xorConstBits_props hi191 (c0 / 2 ^ 33)
  have ha := addOopPad_counts true y0 tmp32 out33 (by simp [hy0, tmp32]; omega) (by simp [out33, tmp32]; omega) (Or.inr rfl)
  have he := eraseOopPad_counts true y0 tmp32 out33 (by simp [hy0, tmp32]; omega) (by simp [out33, tmp32]; omega) (Or.inr rfl)
  have hf := foldWindowedPad_counts true 0 224 g (out33 ++ hi191) view car224 cin224
    (by simp [out33, hi191]; omega) (by omega) hv (by omega) (by simp [car224]; omega)
  have htmp_len : tmp32.length = 32 := by simp [tmp32]; omega
  have hhi_len : hi191.length = 191 := by simp [hi191]; omega
  have hat := ha.1; have ham := ha.2.1; have has := ha.2.2
  have het := he.1; have hem := he.2.1; have hes := he.2.2
  simp only [htmp_len, ↓reduceIte] at hat ham has het hem hes
  rw [show frame0Y0ConstProg g c0 y0 view pool =
      xorConstBits tmp32 (c0 % 2 ^ 32) ++
      (addOopPad true y0 tmp32 out33 ++
       (xorConstBits hi191 (c0 / 2 ^ 33) ++
        foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224 ++
        xorConstBits hi191 (c0 / 2 ^ 33)) ++
       eraseOopPad true y0 tmp32 out33) ++
      xorConstBits tmp32 (c0 % 2 ^ 32) from rfl]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    hx1.1, hx1.2, hx2.1, hx2.2, hat, ham, het, hem, hf.1, hf.2.1]
  have := hx1p.2.2; have := hx2p.2.2; have := hf.2.2
  exact ⟨by omega, by omega, by omega⟩

theorem frame0Y0ConstProg_props (g c0 : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (y0 view pool : List Wire) (hy0 : y0.length = 32) (hv : view.length = 256) (hp : 480 + g ≤ pool.length)
    (hnd : (y0 ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (frame0Y0ConstProg g c0 y0 view pool) ⊆ (y0 ++ view ++ pool).toFinset ∧
    GatePhysical (frame0Y0ConstProg g c0 y0 view pool) ∧
    gateSlots (frame0Y0ConstProg g c0 y0 view pool) ≤ 5000 + 14 * g := by
  set tmp32 := pool.take 32
  set out33 := (pool.drop 32).take 33
  set hi191 := (pool.drop 65).take 191
  set car224 := (pool.drop 256).take (223 + g)
  set cin224 := pool.getD (479 + g) 0
  have hcin_eq : cin224 = pool[479 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = tmp32 ++ out33 ++ hi191 ++ car224 ++ [cin224] ++ pool.drop (480 + g) := by
    have a1 := (List.take_append_drop 32 pool).symm
    have a2 : pool.drop 32 = out33 ++ pool.drop 65 := by simpa [out33, List.drop_drop] using (List.take_append_drop 33 (pool.drop 32)).symm
    have a3 : pool.drop 65 = hi191 ++ pool.drop 256 := by simpa [hi191, List.drop_drop] using (List.take_append_drop 191 (pool.drop 65)).symm
    have a4 : pool.drop 256 = car224 ++ pool.drop (479 + g) := by
      simpa [car224, List.drop_drop, show 256 + (223 + g) = 479 + g by omega] using (List.take_append_drop (223 + g) (pool.drop 256)).symm
    have a5 : pool.drop (479 + g) = [cin224] ++ pool.drop (480 + g) := by
      simpa [← hcin_eq, show (479 + g) + 1 = 480 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 479 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4, a5]
    simp only [List.append_assoc, tmp32]
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hnd)
  have hnd_a : (y0 ++ tmp32 ++ out33).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho := oop_conds_of_nodup (by simp [hy0, tmp32]; omega) hnd_a
  have hnd_f : (cin224 :: ((out33 ++ hi191) ++ view ++ car224)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have px1 := xorConstBits_props tmp32 (c0 % 2 ^ 32)
  have px2 := xorConstBits_props hi191 (c0 / 2 ^ 33)
  have pa := addOopPad_props true y0 tmp32 out33 (by simp [hy0, tmp32]; omega) (by simp [out33, tmp32]; omega) (Or.inr rfl) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have pe := eraseOopPad_props true y0 tmp32 out33 (by simp [hy0, tmp32]; omega) (by simp [out33, tmp32]; omega) (Or.inr rfl) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have pf := foldWindowedPad_props true 0 224 g (out33 ++ hi191) view car224 cin224
    (by simp [out33, hi191]; omega) (by omega) hv (by omega) (by simp [car224]; omega) hnd_f
  let sup := (y0 ++ view ++ pool).toFinset
  have sx1 : tmp32.toFinset ⊆ sup := list_sub_toFinset (fun u hu => List.mem_append_right _ (List.mem_of_mem_take hu))
  have sx2 : hi191.toFinset ⊆ sup := list_sub_toFinset (fun u hu => List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have sa : (y0 ++ tmp32 ++ out33).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_append] at hu ⊢
    rcases hu with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have sf : (cin224 :: ((out33 ++ hi191) ++ view ++ car224)).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | (((h | h) | h) | h)
    · exact Or.inr (hcin_eq ▸ List.getElem_mem _)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have pr := conj_props _ _ _ sup ⟨px1.1.trans sx1, px1.2.1⟩
    (conj_props _ _ _ sup ⟨pa.1.trans sa, pa.2⟩
      (conj_props _ _ _ sup ⟨px2.1.trans sx2, px2.2.1⟩ ⟨pf.1.trans sf, pf.2⟩ ⟨px2.1.trans sx2, px2.2.1⟩)
      ⟨pe.1.trans sa, pe.2⟩)
    ⟨px1.1.trans sx1, px1.2.1⟩
  exact ⟨pr.1, pr.2, (frame0Y0ConstProg_counts g c0 hg hg26 y0 view pool hy0 hv hp).2.2⟩

theorem frame0Y0ConstProg_correct (g c0 : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (hc0 : c0 < 2 ^ 224 ∧ (c0 / 2 ^ 32) % 2 = 0)
    (y0 view pool : List Wire) (hy0 : y0.length = 32) (hv : view.length = 256) (hp : 480 + g ≤ pool.length)
    (hnd : (y0 ++ view ++ pool).Nodup)
    (s : State) (m : List Bool) (hp0 : ∀ u ∈ pool, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold true 0 224 g (regValue y0 s.basis + c0) (regValue view s.basis)) :
    let out := run (frame0Y0ConstProg g c0 y0 view pool) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) + ((regValue y0 s.basis : Nat) : ECDSAAdd.Fp) + ((c0 : Nat) : ECDSAAdd.Fp) := by
  set tmp32 := pool.take 32
  set out33 := (pool.drop 32).take 33
  set hi191 := (pool.drop 65).take 191
  set car224 := (pool.drop 256).take (223 + g)
  set cin224 := pool.getD (479 + g) 0
  have hcin_eq : cin224 = pool[479 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = tmp32 ++ out33 ++ hi191 ++ car224 ++ [cin224] ++ pool.drop (480 + g) := by
    have a1 := (List.take_append_drop 32 pool).symm
    have a2 : pool.drop 32 = out33 ++ pool.drop 65 := by simpa [out33, List.drop_drop] using (List.take_append_drop 33 (pool.drop 32)).symm
    have a3 : pool.drop 65 = hi191 ++ pool.drop 256 := by simpa [hi191, List.drop_drop] using (List.take_append_drop 191 (pool.drop 65)).symm
    have a4 : pool.drop 256 = car224 ++ pool.drop (479 + g) := by
      simpa [car224, List.drop_drop, show 256 + (223 + g) = 479 + g by omega] using (List.take_append_drop (223 + g) (pool.drop 256)).symm
    have a5 : pool.drop (479 + g) = [cin224] ++ pool.drop (480 + g) := by
      simpa [← hcin_eq, show (479 + g) + 1 = 480 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 479 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4, a5]
    simp only [List.append_assoc, tmp32]
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hnd)
  have hnd_t32 : tmp32.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd_hi : hi191.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have hnd_a : (y0 ++ tmp32 ++ out33).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
  have ho := oop_conds_of_nodup (by simp [hy0, tmp32]; omega) hnd_a
  have hnd_f : (cin224 :: ((out33 ++ hi191) ++ view ++ car224)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hdisj_vp : ∀ u ∈ view, u ∉ pool := fun u hu hm => by
    have := List.nodup_iff_count.mp hnd u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_va : ∀ u ∈ view, u ∉ y0 ++ tmp32 ++ out33 := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; simp only [List.mem_append] at hm
    rcases hm with (h | h) | h <;> (have p2 := List.count_pos_iff.mpr h; simp only [List.count_append] at this; omega)
  set s1 := run (xorConstBits tmp32 (c0 % 2 ^ 32)) [] s
  have hx1 := xorConstBits_run tmp32 (c0 % 2 ^ 32) hnd_t32 s []
  have hx1_val := xorConstBits_set tmp32 (c0 % 2 ^ 32) hnd_t32 s [] (fun u hu => hp0 u (List.mem_of_mem_take hu))
  set s2 := run (addOopPad true y0 tmp32 out33) [] s1
  have hs1_out0 : ∀ u ∈ out33, s1.basis u = false := fun u hu =>
    (hx1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have ha := addOopPad_correct true y0 tmp32 out33 (by simp [hy0, tmp32]; omega) (by simp [out33, tmp32]; omega) (Or.inr rfl)
    ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 s1 [] (fun u hu => hs1_out0 u (List.mem_of_mem_drop hu))
  set s3 := run (xorConstBits hi191 (c0 / 2 ^ 33)) [] s2
  have hx2 := xorConstBits_run hi191 (c0 / 2 ^ 33) hnd_hi s2 []
  have hs2_hi0 : ∀ u ∈ hi191, s2.basis u = false := fun u hu =>
    (ha.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    ((hx1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
     (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
  have hx2_val := xorConstBits_set hi191 (c0 / 2 ^ 33) hnd_hi s2 [] hs2_hi0
  have hout_hd : s1.basis (out33.headD 0) = false := by
    have hout33 : out33.length = 33 := by simp [out33]; omega
    cases h : out33 with | nil => simp [h] at hout33 | cons y _ => exact hs1_out0 y (h ▸ List.mem_cons_self)
  have hs3_reg : regValue (out33 ++ hi191) s3.basis = regValue y0 s.basis + c0 := by
    have hy0_s1 : regValue y0 s1.basis = regValue y0 s.basis :=
      regValue_congr _ _ _ (fun u hu => hx1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
    have ht32_val : regValue tmp32 s1.basis = c0 % 2 ^ 32 := by
      rw [hx1_val, show tmp32.length = 32 by simp [tmp32]; omega, Nat.mod_mod]
    have hy0_lt : regValue y0 s.basis < 2 ^ 32 := hy0 ▸ regValue_lt y0 s.basis
    have hc0_lo_lt : c0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hs2_out : regValue out33 s2.basis = regValue y0 s.basis + c0 % 2 ^ 32 := by
      have hr := ha.2.2
      rw [hy0_s1, ht32_val, hout_hd, Bool.toNat_false, Nat.add_zero, show out33.length = 33 by simp [out33]; omega] at hr
      rw [Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    have hs3_out : regValue out33 s3.basis = regValue y0 s.basis + c0 % 2 ^ 32 :=
      (regValue_congr _ _ _ (fun u hu => hx2.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))).trans hs2_out
    have hc0_hi_lt : c0 / 2 ^ 33 < 2 ^ 191 := Nat.div_lt_of_lt_mul (by omega)
    have hs3_hi : regValue hi191 s3.basis = c0 / 2 ^ 33 := by
      rw [hx2_val, show hi191.length = 191 by simp [hi191]; omega, Nat.mod_eq_of_lt hc0_hi_lt]
    have hc0_decomp : c0 % 2 ^ 32 + 2 ^ 33 * (c0 / 2 ^ 33) = c0 := by
      have d1 := Nat.div_add_mod c0 (2 ^ 32)
      have d2 := Nat.div_add_mod (c0 / 2 ^ 32) 2
      have hdiv : (c0 / 2 ^ 32) / 2 = c0 / 2 ^ 33 := by rw [Nat.div_div_eq_div_mul]; rfl
      rw [hc0.2, hdiv] at d2; omega
    rw [regValue_append, show out33.length = 33 by simp [out33]; omega, hs3_out, hs3_hi]; omega
  have hs3_v : regValue view s3.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu =>
      (hx2.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
      ((ha.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
       (hx1.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_take hm)))))
  have hs3_cin : s3.basis cin224 = false :=
    (hx2.2.1 cin224 (fun hm => by have := hcnt cin224; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
    ((ha.2.1 cin224 (fun hm => by have := hcnt cin224; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
     ((hx1.2.1 cin224 (fun hm => by have := hcnt cin224; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
      (hp0 cin224 (hcin_eq ▸ List.getElem_mem _))))
  have hs3_car : ∀ u ∈ car224, s3.basis u = false := fun u hu =>
    (hx2.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
    ((ha.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
     ((hx1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
      (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))))
  have kf_all : ∀ mF,
      let outF := run (foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224) mF s3
      outF.phase = s3.phase ∧
      (∀ u, u ∉ view → outF.basis u = s3.basis u) ∧
      regValue view outF.basis < ECDSAAdd.p ∧
      ((regValue view outF.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s3.basis : Nat) : ECDSAAdd.Fp) + (1 : ECDSAAdd.Fp) * ((2 ^ 0 : Nat) : ECDSAAdd.Fp) * ((regValue (out33 ++ hi191) s3.basis : Nat) : ECDSAAdd.Fp) := by
    intro mF
    exact foldWindowedPad_correct true 0 224 g (out33 ++ hi191) view car224 cin224
      (by simp [out33, hi191]; omega) (by omega) hv (by omega) (by simp [car224]; omega) hnd_f
      s3 mF hs3_cin hs3_car (hs3_v ▸ hv_lt) (by rw [hs3_reg, hs3_v]; exact hgood)
  have l3 := fun m2 => conj_xorConst_bMod hi191 (c0 / 2 ^ 33)
    (foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224) view
    hnd_hi (fun u hu hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))) s2 m2 hs2_hi0
    (fun mF => ⟨(kf_all mF).1, (kf_all mF).2.1⟩)
  have l2 := fun m1 => conj_addOop_bMod true y0 tmp32 out33
    (xorConstBits hi191 (c0 / 2 ^ 33) ++ foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224 ++ xorConstBits hi191 (c0 / 2 ^ 33)) view
    (by simp [hy0, tmp32]; omega) (by simp [out33, tmp32]; omega) (Or.inr rfl) ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 hdisj_va s1 m1
    (fun u hu => hs1_out0 u (List.mem_of_mem_drop hu))
    (fun m2 => ⟨(l3 m2).choose_spec.1, (l3 m2).choose_spec.2.1⟩)
  have l1 := conj_xorConst_bMod tmp32 (c0 % 2 ^ 32)
    (addOopPad true y0 tmp32 out33 ++
     (xorConstBits hi191 (c0 / 2 ^ 33) ++ foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224 ++ xorConstBits hi191 (c0 / 2 ^ 33)) ++
     eraseOopPad true y0 tmp32 out33) view
    hnd_t32 (fun u hu hm => hdisj_vp u hu (List.mem_of_mem_take hm)) s m
    (fun u hu => hp0 u (List.mem_of_mem_take hu))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hv1⟩
  rcases l2 m1 with ⟨m2, _, _, hv2⟩
  rcases l3 m2 with ⟨mF, _, _, hv3⟩
  have kf := kf_all mF
  have hrv : regValue view (run (frame0Y0ConstProg g c0 y0 view pool) m s).basis =
      regValue view (run (foldWindowedPad true 0 224 g (out33 ++ hi191) view car224 cin224) mF s3).basis :=
    regValue_congr _ _ _ (fun u hu => ((hv1 u hu).trans (hv2 u hu)).trans (hv3 u hu))
  refine ⟨hp_out, hfr_out, hrv ▸ kf.2.2.1, ?_⟩
  rw [hrv, kf.2.2.2, hs3_v, hs3_reg, Nat.cast_add]; simp; ring


def frame7YLin1Val (Yval : Nat) : Nat :=
  let y (k : Nat) := (Yval / 2 ^ (32 * k)) % 2 ^ 32
  (y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 5 + 2 ^ 32 * (y 7 + 2 ^ 32 * y 6)))))) +
  (y 4 + 2 ^ 32 * (y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 6 + 2 ^ 32 * (y 5 + 2 ^ 32 * y 7)))))) +
  2 ^ 32 * (y 7 + 2 ^ 32 * (y 6 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 4 + 2 ^ 32 * y 5)))))

theorem frame7YLin1Val_lt (Yval : Nat) : frame7YLin1Val Yval < 2 ^ 226 := by
  unfold frame7YLin1Val
  dsimp only
  have h : ∀ k, (Yval / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  omega

def frame7YLin2Val (c7 Yval : Nat) : Nat :=
  let y (k : Nat) := (Yval / 2 ^ (32 * k)) % 2 ^ 32
  (977 * y 7 + c7) +
  2 ^ 32 * (y 5 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 6 + 2 ^ 32 * y 7))) +
  2 ^ 64 * (y 5 + 2 ^ 32 * (y 7 + 2 ^ 32 * y 4))

theorem frame7YLin2Val_lt (c7 Yval : Nat) (hc7 : c7 < 2 ^ 31) : frame7YLin2Val c7 Yval < 2 ^ 161 := by
  unfold frame7YLin2Val
  dsimp only
  have h : ∀ k, (Yval / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := fun k => Nat.mod_lt _ (Nat.two_pow_pos 32)
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  omega

def frame7YLin1Prog (g : Nat) (yReg view pool : List Wire) : Program :=
  let y (k : Nat) := yLimb yReg k
  let vecA := y 0 ++ (y 1 ++ (y 2 ++ (y 4 ++ (y 5 ++ (y 7 ++ y 6)))))
  let vecB := y 4 ++ (y 0 ++ (y 1 ++ (y 3 ++ (y 6 ++ (y 5 ++ y 7)))))
  let vecC := y 7 ++ (y 6 ++ (y 2 ++ (y 3 ++ (y 4 ++ y 5))))
  let sAB := pool.take 225
  let sABC_hi := (pool.drop 225).take 194
  let car226 := (pool.drop 419).take (225 + g)
  let cin226 := pool.getD (644 + g) 0
  addOopPad true vecA vecB sAB ++
  (addOopPad true vecC (sAB.drop 32) sABC_hi ++
   foldWindowedPad false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226 ++
   eraseOopPad true vecC (sAB.drop 32) sABC_hi) ++
  eraseOopPad true vecA vecB sAB

theorem frame7YLin1Prog_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 645 + g ≤ pool.length) :
    toffoliCount (frame7YLin1Prog g yReg view pool) = 642 + g ∧
    measurementCount (frame7YLin1Prog g yReg view pool) = 642 + g ∧
    gateSlots (frame7YLin1Prog g yReg view pool) ≤ 10000 + 14 * g := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set vecA := yLimb yReg 0 ++ (yLimb yReg 1 ++ (yLimb yReg 2 ++ (yLimb yReg 4 ++ (yLimb yReg 5 ++ (yLimb yReg 7 ++ yLimb yReg 6)))))
  set vecB := yLimb yReg 4 ++ (yLimb yReg 0 ++ (yLimb yReg 1 ++ (yLimb yReg 3 ++ (yLimb yReg 6 ++ (yLimb yReg 5 ++ yLimb yReg 7)))))
  set vecC := yLimb yReg 7 ++ (yLimb yReg 6 ++ (yLimb yReg 2 ++ (yLimb yReg 3 ++ (yLimb yReg 4 ++ yLimb yReg 5))))
  set sAB := pool.take 225
  set sABC_hi := (pool.drop 225).take 194
  set car226 := (pool.drop 419).take (225 + g)
  set cin226 := pool.getD (644 + g) 0
  have hvA : vecA.length = 224 := by simp [vecA, hyL]
  have hvB : vecB.length = 224 := by simp [vecB, hyL]
  have hvC : vecC.length = 192 := by simp [vecC, hyL]
  have hsAB : sAB.length = 225 := by simp [sAB]; omega
  have hsHI : sABC_hi.length = 194 := by simp [sABC_hi]; omega
  have ha1 := addOopPad_counts true vecA vecB sAB (by omega) (by simp [hsAB, hvB]) (Or.inr rfl)
  have he1 := eraseOopPad_counts true vecA vecB sAB (by omega) (by simp [hsAB, hvB]) (Or.inr rfl)
  have ha2 := addOopPad_counts true vecC (sAB.drop 32) sABC_hi (by simp [hvC, hsAB]) (by simp [hsHI, hsAB]) (Or.inr rfl)
  have he2 := eraseOopPad_counts true vecC (sAB.drop 32) sABC_hi (by simp [hvC, hsAB]) (by simp [hsHI, hsAB]) (Or.inr rfl)
  have hf := foldWindowedPad_counts false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226
    (by simp [hsAB, hsHI]) (by omega) hv (by omega) (by simp [car226]; omega)
  have ha1t := ha1.1; have ha1m := ha1.2.1; have ha1s := ha1.2.2
  have he1t := he1.1; have he1m := he1.2.1; have he1s := he1.2.2
  have ha2t := ha2.1; have ha2m := ha2.2.1; have ha2s := ha2.2.2
  have he2t := he2.1; have he2m := he2.2.1; have he2s := he2.2.2
  simp only [hvB, List.length_drop, hsAB, ↓reduceIte] at ha1t ha1m ha1s he1t he1m he1s ha2t ha2m ha2s he2t he2m he2s
  rw [show frame7YLin1Prog g yReg view pool =
      addOopPad true vecA vecB sAB ++
      (addOopPad true vecC (sAB.drop 32) sABC_hi ++
       foldWindowedPad false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226 ++
       eraseOopPad true vecC (sAB.drop 32) sABC_hi) ++
      eraseOopPad true vecA vecB sAB from rfl]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    ha1t, ha1m, he1t, he1m, ha2t, ha2m, he2t, he2m, hf.1, hf.2.1]
  have := hf.2.2; exact ⟨by omega, by omega, by omega⟩

theorem frame7YLin1Prog_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 645 + g ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (frame7YLin1Prog g yReg view pool) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (frame7YLin1Prog g yReg view pool) ∧
    gateSlots (frame7YLin1Prog g yReg view pool) ≤ 10000 + 14 * g := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hcnt_all := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt_all u; simp only [List.count_append] at this; omega
  have hdisj_yp : ∀ u ∈ yReg, u ∉ pool := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  set vecA := yLimb yReg 0 ++ (yLimb yReg 1 ++ (yLimb yReg 2 ++ (yLimb yReg 4 ++ (yLimb yReg 5 ++ (yLimb yReg 7 ++ yLimb yReg 6)))))
  set vecB := yLimb yReg 4 ++ (yLimb yReg 0 ++ (yLimb yReg 1 ++ (yLimb yReg 3 ++ (yLimb yReg 6 ++ (yLimb yReg 5 ++ yLimb yReg 7)))))
  set vecC := yLimb yReg 7 ++ (yLimb yReg 6 ++ (yLimb yReg 2 ++ (yLimb yReg 3 ++ (yLimb yReg 4 ++ yLimb yReg 5))))
  set sAB := pool.take 225
  set sABC_hi := (pool.drop 225).take 194
  set car226 := (pool.drop 419).take (225 + g)
  set cin226 := pool.getD (644 + g) 0
  have hvA : vecA.length = 224 := by simp [vecA, hyL]
  have hvB : vecB.length = 224 := by simp [vecB, hyL]
  have hvC : vecC.length = 192 := by simp [vecC, hyL]
  have hsAB : sAB.length = 225 := by simp [sAB]; omega
  have hsHI : sABC_hi.length = 194 := by simp [sABC_hi]; omega
  have hcin_eq : cin226 = pool[644 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = sAB ++ sABC_hi ++ car226 ++ [cin226] ++ pool.drop (645 + g) := by
    have a1 := (List.take_append_drop 225 pool).symm
    have a2 : pool.drop 225 = sABC_hi ++ pool.drop 419 := by simpa [sABC_hi, List.drop_drop] using (List.take_append_drop 194 (pool.drop 225)).symm
    have a3 : pool.drop 419 = car226 ++ pool.drop (644 + g) := by
      simpa [car226, List.drop_drop, show 419 + (225 + g) = 644 + g by omega] using (List.take_append_drop (225 + g) (pool.drop 419)).symm
    have a4 : pool.drop (644 + g) = [cin226] ++ pool.drop (645 + g) := by
      simpa [← hcin_eq, show (644 + g) + 1 = 645 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 644 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4]
    simp only [List.append_assoc, sAB]
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hnd)
  have hvA_sub : ∀ u ∈ vecA, u ∈ yReg := fun u hu => by
    simp only [vecA, List.mem_append] at hu
    rcases hu with h | h | h | h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hvB_sub : ∀ u ∈ vecB, u ∈ yReg := fun u hu => by
    simp only [vecB, List.mem_append] at hu
    rcases hu with h | h | h | h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hvC_sub : ∀ u ∈ vecC, u ∈ yReg := fun u hu => by
    simp only [vecC, List.mem_append] at hu
    rcases hu with h | h | h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hsAB_nd : sAB.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hsHI_nd : sABC_hi.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hab_ne1 : ∀ i (hi : i < vecA.length), vecA[i] ≠ vecB[i]'(by omega) := by
    dsimp only [vecA, vecB]
    exact pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 0 4 (by decide) (by decide) (by decide))
      (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 1 0 (by decide) (by decide) (by decide))
        (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 2 1 (by decide) (by decide) (by decide))
          (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 4 3 (by decide) (by decide) (by decide))
            (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 5 6 (by decide) (by decide) (by decide))
              (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 7 5 (by decide) (by decide) (by decide))
                (yLimb_ne_at yReg hy hy_nd 6 7 (by decide) (by decide) (by decide)))))))
  have ha1_d : ∀ u ∈ vecA, u ∉ sAB := fun u hu hm => hdisj_yp u (hvA_sub u hu) (List.mem_of_mem_take hm)
  have hb1_d : ∀ u ∈ vecB, u ∉ sAB := fun u hu hm => hdisj_yp u (hvB_sub u hu) (List.mem_of_mem_take hm)
  have ha2_d : ∀ u ∈ vecC, u ∉ sABC_hi := fun u hu hm => hdisj_yp u (hvC_sub u hu) (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hb2_d : ∀ u ∈ sAB.drop 32, u ∉ sABC_hi := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hu); have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hab_ne2 : ∀ i (hi : i < vecC.length), vecC[i] ≠ (sAB.drop 32)[i]'(by simp [hsAB, hvC] at hi ⊢; omega) := fun i hi heq =>
    hdisj_yp _ (hvC_sub _ (List.getElem_mem hi)) (List.mem_of_mem_take (List.mem_of_mem_drop (heq ▸ List.getElem_mem (show i < (sAB.drop 32).length by simp [hsAB, hvC] at hi ⊢; omega))))
  have hnd_f : (cin226 :: ((sAB.take 32 ++ sABC_hi) ++ view ++ car226)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 sAB).symm
    (conv at hu => lhs; rw [hsp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have pa1 := addOopPad_props true vecA vecB sAB (by omega) (by simp [hsAB, hvB]) (Or.inr rfl) ha1_d hb1_d hsAB_nd hab_ne1
  have pe1 := eraseOopPad_props true vecA vecB sAB (by omega) (by simp [hsAB, hvB]) (Or.inr rfl) ha1_d hb1_d hsAB_nd hab_ne1
  have pa2 := addOopPad_props true vecC (sAB.drop 32) sABC_hi (by simp [hvC, hsAB]) (by simp [hsHI, hsAB]) (Or.inr rfl) ha2_d hb2_d hsHI_nd hab_ne2
  have pe2 := eraseOopPad_props true vecC (sAB.drop 32) sABC_hi (by simp [hvC, hsAB]) (by simp [hsHI, hsAB]) (Or.inr rfl) ha2_d hb2_d hsHI_nd hab_ne2
  have pf := foldWindowedPad_props false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226
    (by simp [hsAB, hsHI]) (by omega) hv (by omega) (by simp [car226]; omega) hnd_f
  let sup := (yReg ++ view ++ pool).toFinset
  have s1_sub : (vecA ++ vecB ++ sAB).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_append] at hu ⊢
    rcases hu with (h | h) | h
    · exact Or.inl (Or.inl (hvA_sub u h))
    · exact Or.inl (Or.inl (hvB_sub u h))
    · exact Or.inr (List.mem_of_mem_take h))
  have s2_sub : (vecC ++ sAB.drop 32 ++ sABC_hi).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_append] at hu ⊢
    rcases hu with (h | h) | h
    · exact Or.inl (Or.inl (hvC_sub u h))
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop h))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have sf_sub : (cin226 :: ((sAB.take 32 ++ sABC_hi) ++ view ++ car226)).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | (((h | h) | h) | h)
    · exact Or.inr (hcin_eq ▸ List.getElem_mem _)
    · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have pr := conj_props _ _ _ sup ⟨pa1.1.trans s1_sub, pa1.2⟩
    (conj_props _ _ _ sup ⟨pa2.1.trans s2_sub, pa2.2⟩ ⟨pf.1.trans sf_sub, pf.2⟩ ⟨pe2.1.trans s2_sub, pe2.2⟩)
    ⟨pe1.1.trans s1_sub, pe1.2⟩
  exact ⟨pr.1, pr.2, (frame7YLin1Prog_counts g hg hg26 yReg view pool hy hv hp).2.2⟩

theorem frame7YLin1Prog_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 645 + g ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup)
    (s : State) (m : List Bool) (hp0 : ∀ u ∈ pool, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold false 0 226 g (frame7YLin1Val (regValue yReg s.basis)) (regValue view s.basis)) :
    let out := run (frame7YLin1Prog g yReg view pool) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) - ((frame7YLin1Val (regValue yReg s.basis) : Nat) : ECDSAAdd.Fp) := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hcnt_all := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt_all u; simp only [List.count_append] at this; omega
  have hdisj_yp : ∀ u ∈ yReg, u ∉ pool := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_vy : ∀ u ∈ view, u ∉ yReg := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_vp : ∀ u ∈ view, u ∉ pool := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  set vecA := yLimb yReg 0 ++ (yLimb yReg 1 ++ (yLimb yReg 2 ++ (yLimb yReg 4 ++ (yLimb yReg 5 ++ (yLimb yReg 7 ++ yLimb yReg 6)))))
  set vecB := yLimb yReg 4 ++ (yLimb yReg 0 ++ (yLimb yReg 1 ++ (yLimb yReg 3 ++ (yLimb yReg 6 ++ (yLimb yReg 5 ++ yLimb yReg 7)))))
  set vecC := yLimb yReg 7 ++ (yLimb yReg 6 ++ (yLimb yReg 2 ++ (yLimb yReg 3 ++ (yLimb yReg 4 ++ yLimb yReg 5))))
  set sAB := pool.take 225
  set sABC_hi := (pool.drop 225).take 194
  set car226 := (pool.drop 419).take (225 + g)
  set cin226 := pool.getD (644 + g) 0
  have hvA : vecA.length = 224 := by simp [vecA, hyL]
  have hvB : vecB.length = 224 := by simp [vecB, hyL]
  have hvC : vecC.length = 192 := by simp [vecC, hyL]
  have hsAB : sAB.length = 225 := by simp [sAB]; omega
  have hsHI : sABC_hi.length = 194 := by simp [sABC_hi]; omega
  have hcin_eq : cin226 = pool[644 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = sAB ++ sABC_hi ++ car226 ++ [cin226] ++ pool.drop (645 + g) := by
    have a1 := (List.take_append_drop 225 pool).symm
    have a2 : pool.drop 225 = sABC_hi ++ pool.drop 419 := by simpa [sABC_hi, List.drop_drop] using (List.take_append_drop 194 (pool.drop 225)).symm
    have a3 : pool.drop 419 = car226 ++ pool.drop (644 + g) := by
      simpa [car226, List.drop_drop, show 419 + (225 + g) = 644 + g by omega] using (List.take_append_drop (225 + g) (pool.drop 419)).symm
    have a4 : pool.drop (644 + g) = [cin226] ++ pool.drop (645 + g) := by
      simpa [← hcin_eq, show (644 + g) + 1 = 645 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 644 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4]
    simp only [List.append_assoc, sAB]
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hnd)
  have hvA_sub : ∀ u ∈ vecA, u ∈ yReg := fun u hu => by
    simp only [vecA, List.mem_append] at hu
    rcases hu with h | h | h | h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hvB_sub : ∀ u ∈ vecB, u ∈ yReg := fun u hu => by
    simp only [vecB, List.mem_append] at hu
    rcases hu with h | h | h | h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hvC_sub : ∀ u ∈ vecC, u ∈ yReg := fun u hu => by
    simp only [vecC, List.mem_append] at hu
    rcases hu with h | h | h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hsAB_nd : sAB.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hsHI_nd : sABC_hi.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hab_ne1 : ∀ i (hi : i < vecA.length), vecA[i] ≠ vecB[i]'(by omega) := by
    dsimp only [vecA, vecB]
    exact pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 0 4 (by decide) (by decide) (by decide))
      (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 1 0 (by decide) (by decide) (by decide))
        (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 2 1 (by decide) (by decide) (by decide))
          (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 4 3 (by decide) (by decide) (by decide))
            (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 5 6 (by decide) (by decide) (by decide))
              (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 7 5 (by decide) (by decide) (by decide))
                (yLimb_ne_at yReg hy hy_nd 6 7 (by decide) (by decide) (by decide)))))))
  have ha1_d : ∀ u ∈ vecA, u ∉ sAB := fun u hu hm => hdisj_yp u (hvA_sub u hu) (List.mem_of_mem_take hm)
  have hb1_d : ∀ u ∈ vecB, u ∉ sAB := fun u hu hm => hdisj_yp u (hvB_sub u hu) (List.mem_of_mem_take hm)
  have ha2_d : ∀ u ∈ vecC, u ∉ sABC_hi := fun u hu hm => hdisj_yp u (hvC_sub u hu) (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hb2_d : ∀ u ∈ sAB.drop 32, u ∉ sABC_hi := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hu); have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hab_ne2 : ∀ i (hi : i < vecC.length), vecC[i] ≠ (sAB.drop 32)[i]'(by simp [hsAB, hvC] at hi ⊢; omega) := fun i hi heq =>
    hdisj_yp _ (hvC_sub _ (List.getElem_mem hi)) (List.mem_of_mem_take (List.mem_of_mem_drop (heq ▸ List.getElem_mem (show i < (sAB.drop 32).length by simp [hsAB, hvC] at hi ⊢; omega))))
  have hnd_f : (cin226 :: ((sAB.take 32 ++ sABC_hi) ++ view ++ car226)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 sAB).symm
    (conv at hu => lhs; rw [hsp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hdisj_v1 : ∀ u ∈ view, u ∉ vecA ++ vecB ++ sAB := fun u hu hm => by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hdisj_vy u hu (hvA_sub u h')
      · exact hdisj_vy u hu (hvB_sub u h')
    · exact hdisj_vp u hu (List.mem_of_mem_take h)
  have hdisj_v2 : ∀ u ∈ view, u ∉ vecC ++ sAB.drop 32 ++ sABC_hi := fun u hu hm => by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hdisj_vy u hu (hvC_sub u h')
      · exact hdisj_vp u hu (List.mem_of_mem_take (List.mem_of_mem_drop h'))
    · exact hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take h))
  set s1 := run (addOopPad true vecA vecB sAB) [] s
  have ca1 := addOopPad_correct true vecA vecB sAB (by omega) (by simp [hsAB, hvB]) (Or.inr rfl)
    ha1_d hb1_d hsAB_nd hab_ne1 s [] (fun u hu => hp0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
  set s2 := run (addOopPad true vecC (sAB.drop 32) sABC_hi) [] s1
  have hs1_hi0 : ∀ u ∈ sABC_hi, s1.basis u = false := fun u hu =>
    (ca1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
    (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have ca2 := addOopPad_correct true vecC (sAB.drop 32) sABC_hi (by simp [hvC, hsAB]) (by simp [hsHI, hsAB]) (Or.inr rfl)
    ha2_d hb2_d hsHI_nd hab_ne2 s1 [] (fun u hu => hs1_hi0 u (List.mem_of_mem_drop hu))
  have hs2_reg : regValue (sAB.take 32 ++ sABC_hi) s2.basis = frame7YLin1Val (regValue yReg s.basis) := by
    have hsAB_hd : s.basis (sAB.headD 0) = false := by
      cases h : sAB with | nil => simp [h] at hsAB | cons y _ => exact hp0 y (List.mem_of_mem_take (h ▸ List.mem_cons_self))
    have hsHI_hd : s1.basis (sABC_hi.headD 0) = false := by
      cases h : sABC_hi with | nil => simp [h] at hsHI | cons y _ => exact hs1_hi0 y (h ▸ List.mem_cons_self)
    have hA_lt : regValue vecA s.basis < 2 ^ 224 := hvA ▸ regValue_lt vecA s.basis
    have hB_lt : regValue vecB s.basis < 2 ^ 224 := hvB ▸ regValue_lt vecB s.basis
    have hs1_AB : regValue sAB s1.basis = regValue vecA s.basis + regValue vecB s.basis := by
      have hr := ca1.2.2; rw [hsAB_hd, Bool.toNat_false, Nat.add_zero, hsAB] at hr; rw [Nat.mod_eq_of_lt (by omega)] at hr; exact hr
    have hs1_vC : regValue vecC s1.basis = regValue vecC s.basis :=
      regValue_congr _ _ _ (fun u hu => ca1.2.1 u (fun hm => hdisj_yp u (hvC_sub u hu) (List.mem_of_mem_take hm)))
    have hC_lt : regValue vecC s.basis < 2 ^ 192 := hvC ▸ regValue_lt vecC s.basis
    have hAB_d32_lt : (regValue vecA s.basis + regValue vecB s.basis) / 2 ^ 32 < 2 ^ 193 := Nat.div_lt_of_lt_mul (by omega)
    have hs2_HI : regValue sABC_hi s2.basis = regValue vecC s.basis + (regValue vecA s.basis + regValue vecB s.basis) / 2 ^ 32 := by
      have hr := ca2.2.2
      rw [hs1_vC, regValue_drop_eq sAB 32 (by omega), hs1_AB, hsHI_hd, Bool.toNat_false, Nat.add_zero, hsHI] at hr
      rw [Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    have hs2_LO : regValue (sAB.take 32) s2.basis = (regValue vecA s.basis + regValue vecB s.basis) % 2 ^ 32 := by
      have heq : regValue (sAB.take 32) s2.basis = regValue (sAB.take 32) s1.basis :=
        regValue_congr _ _ _ (fun u hu => ca2.2.1 u (fun hm => by
          have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hu); have p2 := List.count_pos_iff.mpr hm
          simp only [List.count_append] at this; omega))
      rw [heq, regValue_take_eq sAB 32 (by omega), hs1_AB]
    let y (k : Nat) := (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
    have hvA_val : regValue vecA s.basis =
        y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 5 + 2 ^ 32 * (y 7 + 2 ^ 32 * y 6))))) := by
      dsimp only [vecA, y]
      simp only [regValue_append, hyL 0 (by decide), hyL 1 (by decide), hyL 2 (by decide), hyL 4 (by decide), hyL 5 (by decide), hyL 7 (by decide),
        yLimb_val yReg hy 0 (by decide) s.basis, yLimb_val yReg hy 1 (by decide) s.basis, yLimb_val yReg hy 2 (by decide) s.basis,
        yLimb_val yReg hy 4 (by decide) s.basis, yLimb_val yReg hy 5 (by decide) s.basis, yLimb_val yReg hy 6 (by decide) s.basis,
        yLimb_val yReg hy 7 (by decide) s.basis]
    have hvB_val : regValue vecB s.basis =
        y 4 + 2 ^ 32 * (y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 6 + 2 ^ 32 * (y 5 + 2 ^ 32 * y 7))))) := by
      dsimp only [vecB, y]
      simp only [regValue_append, hyL 4 (by decide), hyL 0 (by decide), hyL 1 (by decide), hyL 3 (by decide), hyL 6 (by decide), hyL 5 (by decide),
        yLimb_val yReg hy 0 (by decide) s.basis, yLimb_val yReg hy 1 (by decide) s.basis, yLimb_val yReg hy 3 (by decide) s.basis,
        yLimb_val yReg hy 4 (by decide) s.basis, yLimb_val yReg hy 5 (by decide) s.basis, yLimb_val yReg hy 6 (by decide) s.basis,
        yLimb_val yReg hy 7 (by decide) s.basis]
    have hvC_val : regValue vecC s.basis =
        y 7 + 2 ^ 32 * (y 6 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 4 + 2 ^ 32 * y 5)))) := by
      dsimp only [vecC, y]
      simp only [regValue_append, hyL 7 (by decide), hyL 6 (by decide), hyL 2 (by decide), hyL 3 (by decide), hyL 4 (by decide),
        yLimb_val yReg hy 2 (by decide) s.basis, yLimb_val yReg hy 3 (by decide) s.basis, yLimb_val yReg hy 4 (by decide) s.basis,
        yLimb_val yReg hy 5 (by decide) s.basis, yLimb_val yReg hy 6 (by decide) s.basis, yLimb_val yReg hy 7 (by decide) s.basis]
    have hf7_def : frame7YLin1Val (regValue yReg s.basis) =
        (y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 5 + 2 ^ 32 * (y 7 + 2 ^ 32 * y 6)))))) +
        (y 4 + 2 ^ 32 * (y 0 + 2 ^ 32 * (y 1 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 6 + 2 ^ 32 * (y 5 + 2 ^ 32 * y 7)))))) +
        2 ^ 32 * (y 7 + 2 ^ 32 * (y 6 + 2 ^ 32 * (y 2 + 2 ^ 32 * (y 3 + 2 ^ 32 * (y 4 + 2 ^ 32 * y 5))))) := rfl
    rw [regValue_append, show (sAB.take 32).length = 32 by simp [hsAB], hs2_LO, hs2_HI, hf7_def,
        ← hvA_val, ← hvB_val, ← hvC_val]
    calc (regValue vecA s.basis + regValue vecB s.basis) % 2 ^ 32 +
            2 ^ 32 * (regValue vecC s.basis + (regValue vecA s.basis + regValue vecB s.basis) / 2 ^ 32)
        = (2 ^ 32 * ((regValue vecA s.basis + regValue vecB s.basis) / 2 ^ 32) +
            (regValue vecA s.basis + regValue vecB s.basis) % 2 ^ 32) + 2 ^ 32 * regValue vecC s.basis := by ring
      _ = regValue vecA s.basis + regValue vecB s.basis + 2 ^ 32 * regValue vecC s.basis := by rw [Nat.div_add_mod]
  have hs2_v : regValue view s2.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu =>
      (ca2.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
      (ca1.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_take hm))))
  have hs2_cin : s2.basis cin226 = false :=
    (ca2.2.1 cin226 (fun hm => by have := hcnt cin226; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
    ((ca1.2.1 cin226 (fun hm => by have := hcnt cin226; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
     (hp0 cin226 (hcin_eq ▸ List.getElem_mem _)))
  have hs2_car : ∀ u ∈ car226, s2.basis u = false := fun u hu =>
    (ca2.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
    ((ca1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
     (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
  have kf_all : ∀ mF,
      let outF := run (foldWindowedPad false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226) mF s2
      outF.phase = s2.phase ∧
      (∀ u, u ∉ view → outF.basis u = s2.basis u) ∧
      regValue view outF.basis < ECDSAAdd.p ∧
      ((regValue view outF.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) + (-1 : ECDSAAdd.Fp) * ((2 ^ 0 : Nat) : ECDSAAdd.Fp) * ((regValue (sAB.take 32 ++ sABC_hi) s2.basis : Nat) : ECDSAAdd.Fp) := by
    intro mF
    exact foldWindowedPad_correct false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226
      (by simp [hsAB, hsHI]) (by omega) hv (by omega) (by simp [car226]; omega) hnd_f
      s2 mF hs2_cin hs2_car (hs2_v ▸ hv_lt) (by rw [hs2_reg, hs2_v]; exact hgood)
  have l2 := fun m1 => conj_addOop_bMod true vecC (sAB.drop 32) sABC_hi
    (foldWindowedPad false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226) view
    (by simp [hvC, hsAB]) (by simp [hsHI, hsAB]) (Or.inr rfl) ha2_d hb2_d hsHI_nd hab_ne2 hdisj_v2 s1 m1
    (fun u hu => hs1_hi0 u (List.mem_of_mem_drop hu))
    (fun mF => ⟨(kf_all mF).1, (kf_all mF).2.1⟩)
  have l1 := conj_addOop_bMod true vecA vecB sAB
    (addOopPad true vecC (sAB.drop 32) sABC_hi ++ foldWindowedPad false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226 ++ eraseOopPad true vecC (sAB.drop 32) sABC_hi) view
    (by omega) (by simp [hsAB, hvB]) (Or.inr rfl) ha1_d hb1_d hsAB_nd hab_ne1 hdisj_v1 s m
    (fun u hu => hp0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hv1⟩
  rcases l2 m1 with ⟨mF, _, _, hv2⟩
  have kf := kf_all mF
  have hrv : regValue view (run (frame7YLin1Prog g yReg view pool) m s).basis =
      regValue view (run (foldWindowedPad false 0 226 g (sAB.take 32 ++ sABC_hi) view car226 cin226) mF s2).basis :=
    regValue_congr _ _ _ (fun u hu => (hv1 u hu).trans (hv2 u hu))
  refine ⟨hp_out, hfr_out, hrv ▸ kf.2.2.1, ?_⟩
  rw [hrv, kf.2.2.2, hs2_v, hs2_reg]; simp; ring

def frame7YLin2Prog (g c7 : Nat) (yReg view pool : List Wire) : Program :=
  let y (k : Nat) := yLimb yReg k
  let vecD := y 5 ++ (y 4 ++ (y 6 ++ y 7))
  let vecE := y 5 ++ (y 7 ++ y 4)
  let work101 := pool.take 101
  let tmp32 := (pool.drop 101).take 32
  let sum42 := (pool.drop 133).take 42
  let z22 := (pool.drop 175).take 22
  let sHi129 := (pool.drop 197).take 129
  let car161 := (pool.drop 326).take (160 + g)
  let cin161 := pool.getD (486 + g) 0
  let m42 := mul977Out32 (y 7) work101
  mul977Oop32Fwd (y 7) work101 ++
  (xorConstBits tmp32 c7 ++
   (addOopPad false tmp32 m42 sum42 ++
    (addOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129 ++
     foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161 ++
     eraseOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129) ++
    eraseOopPad false tmp32 m42 sum42) ++
   xorConstBits tmp32 c7) ++
  mul977Oop32Rev (y 7) work101

theorem frame7YLin2Prog_counts (g c7 : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 487 + g ≤ pool.length) :
    toffoliCount (frame7YLin2Prog g c7 yReg view pool) = 427 + g ∧
    measurementCount (frame7YLin2Prog g c7 yReg view pool) = 427 + g ∧
    gateSlots (frame7YLin2Prog g c7 yReg view pool) ≤ 9000 + 14 * g := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  set vecD := yLimb yReg 5 ++ (yLimb yReg 4 ++ (yLimb yReg 6 ++ yLimb yReg 7))
  set vecE := yLimb yReg 5 ++ (yLimb yReg 7 ++ yLimb yReg 4)
  set work101 := pool.take 101
  set tmp32 := (pool.drop 101).take 32
  set sum42 := (pool.drop 133).take 42
  set z22 := (pool.drop 175).take 22
  set sHi129 := (pool.drop 197).take 129
  set car161 := (pool.drop 326).take (160 + g)
  set cin161 := pool.getD (486 + g) 0
  set m42 := mul977Out32 (yLimb yReg 7) work101
  have hvD : vecD.length = 128 := by simp [vecD, hyL]
  have hvE : vecE.length = 96 := by simp [vecE, hyL]
  have hw101 : work101.length = 101 := by simp [work101]; omega
  have ht32 : tmp32.length = 32 := by simp [tmp32]; omega
  have hs42 : sum42.length = 42 := by simp [sum42]; omega
  have hz22 : z22.length = 22 := by simp [z22]; omega
  have hsHi : sHi129.length = 129 := by simp [sHi129]; omega
  have hm42 : m42.length = 42 := mul977Out32_len (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101
  have hm1 := mul977Oop32Fwd_counts (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101
  have hm2 := mul977Oop32Rev_counts (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101
  have hx := xorConstBits_counts tmp32 c7
  have hxp := xorConstBits_props tmp32 c7
  have ha1 := addOopPad_counts false tmp32 m42 sum42 (by omega) (by simp [hs42, hm42]) (Or.inl (by omega))
  have he1 := eraseOopPad_counts false tmp32 m42 sum42 (by omega) (by simp [hs42, hm42]) (Or.inl (by omega))
  have ha2 := addOopPad_counts true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129
    (by simp [hs42, hz22, hvE, hvD]) (by simp [hsHi, hvD]) (Or.inr rfl)
  have he2 := eraseOopPad_counts true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129
    (by simp [hs42, hz22, hvE, hvD]) (by simp [hsHi, hvD]) (Or.inr rfl)
  have hf := foldWindowedPad_counts false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161
    (by simp [hs42, hsHi]) (by omega) hv (by omega) (by simp [car161]; omega)
  have ha1t := ha1.1; have ha1m := ha1.2.1; have ha1s := ha1.2.2
  have he1t := he1.1; have he1m := he1.2.1; have he1s := he1.2.2
  have ha2t := ha2.1; have ha2m := ha2.2.1; have ha2s := ha2.2.2
  have he2t := he2.1; have he2m := he2.2.1; have he2s := he2.2.2
  simp only [hm42, hvD, Bool.false_eq_true, ↓reduceIte] at ha1t ha1m ha1s he1t he1m he1s ha2t ha2m ha2s he2t he2m he2s
  rw [show frame7YLin2Prog g c7 yReg view pool =
      mul977Oop32Fwd (yLimb yReg 7) work101 ++
      (xorConstBits tmp32 c7 ++
       (addOopPad false tmp32 m42 sum42 ++
        (addOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129 ++
         foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161 ++
         eraseOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129) ++
        eraseOopPad false tmp32 m42 sum42) ++
       xorConstBits tmp32 c7) ++
      mul977Oop32Rev (yLimb yReg 7) work101 from rfl]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    hm1.1, hm1.2.1, hm2.1, hm2.2.1, hx.1, hx.2, ha1t, ha1m, he1t, he1m, ha2t, ha2m, he2t, he2m, hf.1, hf.2.1]
  have := hm1.2.2; have := hm2.2.2; have := hxp.2.2; have := hf.2.2
  exact ⟨by omega, by omega, by omega⟩

theorem frame7YLin2Prog_props (g c7 : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 487 + g ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (frame7YLin2Prog g c7 yReg view pool) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (frame7YLin2Prog g c7 yReg view pool) ∧
    gateSlots (frame7YLin2Prog g c7 yReg view pool) ≤ 9000 + 14 * g := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hcnt_all := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt_all u; simp only [List.count_append] at this; omega
  have hdisj_yp : ∀ u ∈ yReg, u ∉ pool := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  set vecD := yLimb yReg 5 ++ (yLimb yReg 4 ++ (yLimb yReg 6 ++ yLimb yReg 7))
  set vecE := yLimb yReg 5 ++ (yLimb yReg 7 ++ yLimb yReg 4)
  set work101 := pool.take 101
  set tmp32 := (pool.drop 101).take 32
  set sum42 := (pool.drop 133).take 42
  set z22 := (pool.drop 175).take 22
  set sHi129 := (pool.drop 197).take 129
  set car161 := (pool.drop 326).take (160 + g)
  set cin161 := pool.getD (486 + g) 0
  set m42 := mul977Out32 (yLimb yReg 7) work101
  have hvD : vecD.length = 128 := by simp [vecD, hyL]
  have hvE : vecE.length = 96 := by simp [vecE, hyL]
  have hw101 : work101.length = 101 := by simp [work101]; omega
  have ht32 : tmp32.length = 32 := by simp [tmp32]; omega
  have hs42 : sum42.length = 42 := by simp [sum42]; omega
  have hz22 : z22.length = 22 := by simp [z22]; omega
  have hsHi : sHi129.length = 129 := by simp [sHi129]; omega
  have hm42 : m42.length = 42 := mul977Out32_len (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101
  have hcin_eq : cin161 = pool[486 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = work101 ++ tmp32 ++ sum42 ++ z22 ++ sHi129 ++ car161 ++ [cin161] ++ pool.drop (487 + g) := by
    have a1 := (List.take_append_drop 101 pool).symm
    have a2 : pool.drop 101 = tmp32 ++ pool.drop 133 := by simpa [tmp32, List.drop_drop] using (List.take_append_drop 32 (pool.drop 101)).symm
    have a3 : pool.drop 133 = sum42 ++ pool.drop 175 := by simpa [sum42, List.drop_drop] using (List.take_append_drop 42 (pool.drop 133)).symm
    have a4 : pool.drop 175 = z22 ++ pool.drop 197 := by simpa [z22, List.drop_drop] using (List.take_append_drop 22 (pool.drop 175)).symm
    have a5 : pool.drop 197 = sHi129 ++ pool.drop 326 := by simpa [sHi129, List.drop_drop] using (List.take_append_drop 129 (pool.drop 197)).symm
    have a6 : pool.drop 326 = car161 ++ pool.drop (486 + g) := by
      simpa [car161, List.drop_drop, show 326 + (160 + g) = 486 + g by omega] using (List.take_append_drop (160 + g) (pool.drop 326)).symm
    have a7 : pool.drop (486 + g) = [cin161] ++ pool.drop (487 + g) := by
      simpa [← hcin_eq, show (486 + g) + 1 = 487 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 486 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4, a5, a6, a7]
    simp only [List.append_assoc, work101]
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hnd)
  have hvD_sub : ∀ u ∈ vecD, u ∈ yReg := fun u hu => by
    simp only [vecD, List.mem_append] at hu
    rcases hu with h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hvE_sub : ∀ u ∈ vecE, u ∈ yReg := fun u hu => by
    simp only [vecE, List.mem_append] at hu
    rcases hu with h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hnd_mul : (yLimb yReg 7 ++ work101).Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, fun a ha b hb hab => hdisj_yp a (yLimb_sub_mem yReg 7 a ha) (hab ▸ List.mem_of_mem_take hb)⟩
    · have h1 := (List.take_append_drop (32 * 7) yReg).symm
      have h2 := (List.take_append_drop 32 (yReg.drop (32 * 7))).symm
      apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp hy_nd u
      (conv at hu => lhs; rw [h1, List.count_append, h2, List.count_append])
      simp only [yLimb] at hu ⊢; omega
    · apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hm42_nd : m42.Nodup := (mul977_32_conds (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101 hnd_mul).2.2.2.2.2
  have hm42_sub : ∀ u ∈ m42, u ∈ yLimb yReg 7 ++ work101 := fun u hu => by
    simp only [m42, mul977Out32, List.mem_append] at hu
    rcases hu with (h | h) | h
    · exact List.mem_append_left _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop h)
  have hnd_a1 : (tmp32 ++ m42 ++ sum42).Nodup := by
    have ht_nd : tmp32.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
    have hs_nd : sum42.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
    have htm_nd : (tmp32 ++ m42).Nodup := by
      refine List.nodup_append.mpr ⟨ht_nd, hm42_nd, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_append.mp (hm42_sub a hb) with hy7 | hw'
      · exact hdisj_yp a (yLimb_sub_mem yReg 7 a hy7) (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · have := hcnt a; have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hw'
        simp only [List.count_append] at this; omega
    refine List.nodup_append.mpr ⟨htm_nd, hs_nd, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_append.mp ha with ht' | hm'
    · have := hcnt a; have p1 := List.count_pos_iff.mpr ht'; have p2 := List.count_pos_iff.mpr hb
      simp only [List.count_append] at this; omega
    · rcases List.mem_append.mp (hm42_sub a hm') with hy7 | hw'
      · exact hdisj_yp a (yLimb_sub_mem yReg 7 a hy7) (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      · have := hcnt a; have p1 := List.count_pos_iff.mpr hw'; have p2 := List.count_pos_iff.mpr hb
        simp only [List.count_append] at this; omega
  have ho1 := oop_conds_of_nodup (by omega) hnd_a1
  have hsHi_nd : sHi129.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have ha2_d : ∀ u ∈ (sum42.drop 32 ++ z22) ++ vecE, u ∉ sHi129 := fun u hu hm => by
    rcases List.mem_append.mp hu with hpz | he'
    · rcases List.mem_append.mp hpz with hs' | hz'
      · have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hs'); have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega
      · have := hcnt u; have p1 := List.count_pos_iff.mpr hz'; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega
    · exact hdisj_yp u (hvE_sub u he') (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hb2_d : ∀ u ∈ vecD, u ∉ sHi129 := fun u hu hm => hdisj_yp u (hvD_sub u hu) (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hab_ne2 : ∀ i (hi : i < ((sum42.drop 32 ++ z22) ++ vecE).length),
      ((sum42.drop 32 ++ z22) ++ vecE)[i] ≠ vecD[i]'(by simp [hs42, hz22, hvE, hvD] at hi ⊢; omega) := by
    dsimp only [vecD, vecE]
    refine pack_ne_at' (by simp [hs42, hz22, hyL]) (by simp [hyL]) (fun i hi heq => ?_)
      (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 5 4 (by decide) (by decide) (by decide))
        (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 7 6 (by decide) (by decide) (by decide))
          (yLimb_ne_at yReg hy hy_nd 4 7 (by decide) (by decide) (by decide))))
    have hm_l := List.getElem_mem hi
    have hm_p : (sum42.drop 32 ++ z22)[i] ∈ pool := by
      rcases List.mem_append.mp hm_l with h1 | h2
      · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h1))
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
    have hm_y : (yLimb yReg 5)[i]'(by simp [hs42, hz22] at hi; rw [hyL 5 (by decide)]; omega) ∈ yReg :=
      yLimb_sub_mem yReg 5 _ (List.getElem_mem _)
    exact hdisj_yp _ hm_y (heq ▸ hm_p)
  have hnd_f : (cin161 :: ((sum42.take 32 ++ sHi129) ++ view ++ car161)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 sum42).symm
    (conv at hu => lhs; rw [hsp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have pm1 := mul977Oop32Fwd_props (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101 hnd_mul
  have pm2 := mul977Oop32Rev_props (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101 hnd_mul
  have px := xorConstBits_props tmp32 c7
  have pa1 := addOopPad_props false tmp32 m42 sum42 (by omega) (by simp [hs42, hm42]) (Or.inl (by omega)) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2
  have pe1 := eraseOopPad_props false tmp32 m42 sum42 (by omega) (by simp [hs42, hm42]) (Or.inl (by omega)) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2
  have pa2 := addOopPad_props true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129
    (by simp [hs42, hz22, hvE, hvD]) (by simp [hsHi, hvD]) (Or.inr rfl) ha2_d hb2_d hsHi_nd hab_ne2
  have pe2 := eraseOopPad_props true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129
    (by simp [hs42, hz22, hvE, hvD]) (by simp [hsHi, hvD]) (Or.inr rfl) ha2_d hb2_d hsHi_nd hab_ne2
  have pf := foldWindowedPad_props false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161
    (by simp [hs42, hsHi]) (by omega) hv (by omega) (by simp [car161]; omega) hnd_f
  let sup := (yReg ++ view ++ pool).toFinset
  have sm_sub : (yLimb yReg 7 ++ work101).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (yLimb_sub_mem yReg 7 u h))
    · exact List.mem_append_right _ (List.mem_of_mem_take h))
  have sx_sub : tmp32.toFinset ⊆ sup := list_sub_toFinset (fun u hu => List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have sa1_sub : (tmp32 ++ m42 ++ sum42).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · rcases List.mem_append.mp (hm42_sub u h') with hy7 | hw'
        · exact List.mem_append_left _ (List.mem_append_left _ (yLimb_sub_mem yReg 7 u hy7))
        · exact List.mem_append_right _ (List.mem_of_mem_take hw')
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have sa2_sub : (((sum42.drop 32 ++ z22) ++ vecE) ++ vecD ++ sHi129).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h3)))
          · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h3))
        · exact List.mem_append_left _ (List.mem_append_left _ (hvE_sub u h2))
      · exact List.mem_append_left _ (List.mem_append_left _ (hvD_sub u h1))
    · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have sf_sub : (cin161 :: ((sum42.take 32 ++ sHi129) ++ view ++ car161)).toFinset ⊆ sup := list_sub_toFinset (fun u hu => by
    simp only [List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | (((h | h) | h) | h)
    · exact Or.inr (hcin_eq ▸ List.getElem_mem _)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h)))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have pr := conj_props _ _ _ sup ⟨pm1.1.trans sm_sub, pm1.2⟩
    (conj_props _ _ _ sup ⟨px.1.trans sx_sub, px.2.1⟩
      (conj_props _ _ _ sup ⟨pa1.1.trans sa1_sub, pa1.2⟩
        (conj_props _ _ _ sup ⟨pa2.1.trans sa2_sub, pa2.2⟩ ⟨pf.1.trans sf_sub, pf.2⟩ ⟨pe2.1.trans sa2_sub, pe2.2⟩)
        ⟨pe1.1.trans sa1_sub, pe1.2⟩)
      ⟨px.1.trans sx_sub, px.2.1⟩)
    ⟨pm2.1.trans sm_sub, pm2.2⟩
  exact ⟨pr.1, pr.2, (frame7YLin2Prog_counts g c7 hg hg26 yReg view pool hy hv hp).2.2⟩

theorem frame7YLin2Prog_correct (g c7 : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (hc7 : c7 < 2 ^ 31)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 487 + g ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup)
    (s : State) (m : List Bool) (hp0 : ∀ u ∈ pool, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold false 0 161 g (frame7YLin2Val c7 (regValue yReg s.basis)) (regValue view s.basis)) :
    let out := run (frame7YLin2Prog g c7 yReg view pool) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) - ((frame7YLin2Val c7 (regValue yReg s.basis) : Nat) : ECDSAAdd.Fp) := by
  have hyL : ∀ k < 8, (yLimb yReg k).length = 32 := fun k hk => yLimb_len yReg hy k hk
  have hcnt_all := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt_all u; simp only [List.count_append] at this; omega
  have hdisj_yp : ∀ u ∈ yReg, u ∉ pool := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_vy : ∀ u ∈ view, u ∉ yReg := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  have hdisj_vp : ∀ u ∈ view, u ∉ pool := fun u hu hm => by
    have := hcnt_all u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_append] at this; omega
  set vecD := yLimb yReg 5 ++ (yLimb yReg 4 ++ (yLimb yReg 6 ++ yLimb yReg 7))
  set vecE := yLimb yReg 5 ++ (yLimb yReg 7 ++ yLimb yReg 4)
  set work101 := pool.take 101
  set tmp32 := (pool.drop 101).take 32
  set sum42 := (pool.drop 133).take 42
  set z22 := (pool.drop 175).take 22
  set sHi129 := (pool.drop 197).take 129
  set car161 := (pool.drop 326).take (160 + g)
  set cin161 := pool.getD (486 + g) 0
  set m42 := mul977Out32 (yLimb yReg 7) work101
  have hvD : vecD.length = 128 := by simp [vecD, hyL]
  have hvE : vecE.length = 96 := by simp [vecE, hyL]
  have hw101 : work101.length = 101 := by simp [work101]; omega
  have ht32 : tmp32.length = 32 := by simp [tmp32]; omega
  have hs42 : sum42.length = 42 := by simp [sum42]; omega
  have hz22 : z22.length = 22 := by simp [z22]; omega
  have hsHi : sHi129.length = 129 := by simp [sHi129]; omega
  have hm42 : m42.length = 42 := mul977Out32_len (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101
  have hcin_eq : cin161 = pool[486 + g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hp_sp : pool = work101 ++ tmp32 ++ sum42 ++ z22 ++ sHi129 ++ car161 ++ [cin161] ++ pool.drop (487 + g) := by
    have a1 := (List.take_append_drop 101 pool).symm
    have a2 : pool.drop 101 = tmp32 ++ pool.drop 133 := by simpa [tmp32, List.drop_drop] using (List.take_append_drop 32 (pool.drop 101)).symm
    have a3 : pool.drop 133 = sum42 ++ pool.drop 175 := by simpa [sum42, List.drop_drop] using (List.take_append_drop 42 (pool.drop 133)).symm
    have a4 : pool.drop 175 = z22 ++ pool.drop 197 := by simpa [z22, List.drop_drop] using (List.take_append_drop 22 (pool.drop 175)).symm
    have a5 : pool.drop 197 = sHi129 ++ pool.drop 326 := by simpa [sHi129, List.drop_drop] using (List.take_append_drop 129 (pool.drop 197)).symm
    have a6 : pool.drop 326 = car161 ++ pool.drop (486 + g) := by
      simpa [car161, List.drop_drop, show 326 + (160 + g) = 486 + g by omega] using (List.take_append_drop (160 + g) (pool.drop 326)).symm
    have a7 : pool.drop (486 + g) = [cin161] ++ pool.drop (487 + g) := by
      simpa [← hcin_eq, show (486 + g) + 1 = 487 + g by omega] using List.drop_eq_getElem_cons (l := pool) (i := 486 + g) (by omega)
    conv_lhs => rw [a1, a2, a3, a4, a5, a6, a7]
    simp only [List.append_assoc, work101]
  have hcnt := List.nodup_iff_count.mp (hp_sp ▸ hnd)
  have hvD_sub : ∀ u ∈ vecD, u ∈ yReg := fun u hu => by
    simp only [vecD, List.mem_append] at hu
    rcases hu with h | h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hvE_sub : ∀ u ∈ vecE, u ∈ yReg := fun u hu => by
    simp only [vecE, List.mem_append] at hu
    rcases hu with h | h | h <;> exact yLimb_sub_mem yReg _ u h
  have hnd_mul : (yLimb yReg 7 ++ work101).Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, fun a ha b hb hab => hdisj_yp a (yLimb_sub_mem yReg 7 a ha) (hab ▸ List.mem_of_mem_take hb)⟩
    · have h1 := (List.take_append_drop (32 * 7) yReg).symm
      have h2 := (List.take_append_drop 32 (yReg.drop (32 * 7))).symm
      apply List.nodup_iff_count.mpr; intro u; have hu := List.nodup_iff_count.mp hy_nd u
      (conv at hu => lhs; rw [h1, List.count_append, h2, List.count_append])
      simp only [yLimb] at hu ⊢; omega
    · apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hm42_nd : m42.Nodup := (mul977_32_conds (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101 hnd_mul).2.2.2.2.2
  have hm42_sub : ∀ u ∈ m42, u ∈ yLimb yReg 7 ++ work101 := fun u hu => by
    simp only [m42, mul977Out32, List.mem_append] at hu
    rcases hu with (h | h) | h
    · exact List.mem_append_left _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
    · exact List.mem_append_right _ (List.mem_of_mem_drop h)
  have ht_nd : tmp32.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hs_nd : sum42.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hnd_a1 : (tmp32 ++ m42 ++ sum42).Nodup := by
    have htm_nd : (tmp32 ++ m42).Nodup := by
      refine List.nodup_append.mpr ⟨ht_nd, hm42_nd, fun a ha b hb hab => ?_⟩
      subst hab
      rcases List.mem_append.mp (hm42_sub a hb) with hy7 | hw'
      · exact hdisj_yp a (yLimb_sub_mem yReg 7 a hy7) (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · have := hcnt a; have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hw'
        simp only [List.count_append] at this; omega
    refine List.nodup_append.mpr ⟨htm_nd, hs_nd, fun a ha b hb hab => ?_⟩
    subst hab
    rcases List.mem_append.mp ha with ht' | hm'
    · have := hcnt a; have p1 := List.count_pos_iff.mpr ht'; have p2 := List.count_pos_iff.mpr hb
      simp only [List.count_append] at this; omega
    · rcases List.mem_append.mp (hm42_sub a hm') with hy7 | hw'
      · exact hdisj_yp a (yLimb_sub_mem yReg 7 a hy7) (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      · have := hcnt a; have p1 := List.count_pos_iff.mpr hw'; have p2 := List.count_pos_iff.mpr hb
        simp only [List.count_append] at this; omega
  have ho1 := oop_conds_of_nodup (by omega) hnd_a1
  have hsHi_nd : sHi129.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have ha2_d : ∀ u ∈ (sum42.drop 32 ++ z22) ++ vecE, u ∉ sHi129 := fun u hu hm => by
    rcases List.mem_append.mp hu with hpz | he'
    · rcases List.mem_append.mp hpz with hs' | hz'
      · have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hs'); have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega
      · have := hcnt u; have p1 := List.count_pos_iff.mpr hz'; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega
    · exact hdisj_yp u (hvE_sub u he') (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hb2_d : ∀ u ∈ vecD, u ∉ sHi129 := fun u hu hm => hdisj_yp u (hvD_sub u hu) (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hab_ne2 : ∀ i (hi : i < ((sum42.drop 32 ++ z22) ++ vecE).length),
      ((sum42.drop 32 ++ z22) ++ vecE)[i] ≠ vecD[i]'(by simp [hs42, hz22, hvE, hvD] at hi ⊢; omega) := by
    dsimp only [vecD, vecE]
    refine pack_ne_at' (by simp [hs42, hz22, hyL]) (by simp [hyL]) (fun i hi heq => ?_)
      (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 5 4 (by decide) (by decide) (by decide))
        (pack_ne_at' (by simp [hyL]) (by simp [hyL]) (yLimb_ne_at yReg hy hy_nd 7 6 (by decide) (by decide) (by decide))
          (yLimb_ne_at yReg hy hy_nd 4 7 (by decide) (by decide) (by decide))))
    have hm_l := List.getElem_mem hi
    have hm_p : (sum42.drop 32 ++ z22)[i] ∈ pool := by
      rcases List.mem_append.mp hm_l with h1 | h2
      · exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h1))
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
    have hm_y : (yLimb yReg 5)[i]'(by simp [hs42, hz22] at hi; rw [hyL 5 (by decide)]; omega) ∈ yReg :=
      yLimb_sub_mem yReg 5 _ (List.getElem_mem _)
    exact hdisj_yp _ hm_y (heq ▸ hm_p)
  have hnd_f : (cin161 :: ((sum42.take 32 ++ sHi129) ++ view ++ car161)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 sum42).symm
    (conv at hu => lhs; rw [hsp])
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hdisj_vm : ∀ u ∈ view, u ∉ yLimb yReg 7 ++ work101 := fun u hu hm => by
    rcases List.mem_append.mp hm with h | h
    · exact hdisj_vy u hu (yLimb_sub_mem yReg 7 u h)
    · exact hdisj_vp u hu (List.mem_of_mem_take h)
  have hdisj_vx : ∀ u ∈ view, u ∉ tmp32 := fun u hu hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))
  have hdisj_va1 : ∀ u ∈ view, u ∉ tmp32 ++ m42 ++ sum42 := fun u hu hm => by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hdisj_vx u hu h'
      · exact hdisj_vm u hu (hm42_sub u h')
    · exact hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have hdisj_va2 : ∀ u ∈ view, u ∉ ((sum42.drop 32 ++ z22) ++ vecE) ++ vecD ++ sHi129 := fun u hu hm => by
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h3)))
          · exact hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take h3))
        · exact hdisj_vy u hu (hvE_sub u h2)
      · exact hdisj_vy u hu (hvD_sub u h1)
    · exact hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take h))
  set s1 := run (mul977Oop32Fwd (yLimb yReg 7) work101) [] s
  have cm1 := mul977Oop32Fwd_correct (yLimb yReg 7) work101 (hyL 7 (by decide)) hw101 hnd_mul s [] (fun u hu => hp0 u (List.mem_of_mem_take hu))
  set s2 := run (xorConstBits tmp32 c7) [] s1
  have cx := xorConstBits_run tmp32 c7 ht_nd s1 []
  have hs1_t32 : ∀ u ∈ tmp32, s1.basis u = false := fun u hu =>
    (cm1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have cx_val := xorConstBits_set tmp32 c7 ht_nd s1 [] hs1_t32
  set s3 := run (addOopPad false tmp32 m42 sum42) [] s2
  have hs2_s42 : ∀ u ∈ sum42, s2.basis u = false := fun u hu =>
    (cx.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    ((cm1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
     (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
  have ca1 := addOopPad_correct false tmp32 m42 sum42 (by omega) (by simp [hs42, hm42]) (Or.inl (by omega))
    ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2 s2 [] (fun u hu => hs2_s42 u (List.mem_of_mem_drop hu))
  set s4 := run (addOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129) [] s3
  have hs3_hi0 : ∀ u ∈ sHi129, s3.basis u = false := fun u hu =>
    (ca1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
    ((cx.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
     ((cm1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
      (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))))
  have ca2 := addOopPad_correct true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129
    (by simp [hs42, hz22, hvE, hvD]) (by simp [hsHi, hvD]) (Or.inr rfl)
    ha2_d hb2_d hsHi_nd hab_ne2 s3 [] (fun u hu => hs3_hi0 u (List.mem_of_mem_drop hu))
  have hs4_reg : regValue (sum42.take 32 ++ sHi129) s4.basis = frame7YLin2Val c7 (regValue yReg s.basis) := by
    have hs42_hd : s2.basis (sum42.headD 0) = false := by
      cases h : sum42 with | nil => simp [h] at hs42 | cons y _ => exact hs2_s42 y (h ▸ List.mem_cons_self)
    have hsHi_hd : s3.basis (sHi129.headD 0) = false := by
      cases h : sHi129 with | nil => simp [h] at hsHi | cons y _ => exact hs3_hi0 y (h ▸ List.mem_cons_self)
    have hy7_lt : regValue (yLimb yReg 7) s.basis < 2 ^ 32 := hyL 7 (by decide) ▸ regValue_lt (yLimb yReg 7) s.basis
    have hs2_t32 : regValue tmp32 s2.basis = c7 := by
      rw [cx_val, ht32, Nat.mod_eq_of_lt (by omega)]
    have hs2_m42 : regValue m42 s2.basis = 977 * regValue (yLimb yReg 7) s.basis := by
      have heq : regValue m42 s2.basis = regValue m42 s1.basis :=
        regValue_congr _ _ _ (fun u hu => cx.2.1 u (fun hm => by
          rcases List.mem_append.mp (hm42_sub u hu) with hy7 | hw'
          · exact hdisj_yp u (yLimb_sub_mem yReg 7 u hy7) (List.mem_of_mem_drop (List.mem_of_mem_take hm))
          · have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hw'
            simp only [List.count_append] at this; omega))
      exact heq.trans cm1.2.2
    have hs3_sum42 : regValue sum42 s3.basis = 977 * regValue (yLimb yReg 7) s.basis + c7 := by
      have hr : regValue sum42 s3.basis =
          (regValue tmp32 s2.basis + regValue m42 s2.basis + (s2.basis (sum42.headD 0)).toNat) % 2 ^ sum42.length := ca1.2.2
      have hlt42 : c7 + 977 * regValue (yLimb yReg 7) s.basis < 2 ^ 42 := by omega
      rw [hs2_t32, hs2_m42, hs42_hd, Bool.toNat_false, Nat.add_zero, hs42, Nat.mod_eq_of_lt hlt42] at hr
      omega
    have hs3_z22 : regValue z22 s3.basis = 0 := (regValue_zero _ _).mpr (fun u hu =>
      (ca1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
      ((cx.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
       ((cm1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans
        (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))))
    have hs3_y : ∀ u ∈ yReg, s3.basis u = s.basis u := fun u hu =>
      (ca1.2.1 u (fun hm => hdisj_yp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
      ((cx.2.1 u (fun hm => hdisj_yp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
       (cm1.2.1 u (fun hm => hdisj_yp u hu (List.mem_of_mem_take hm))))
    have hs3_vD : regValue vecD s3.basis = regValue vecD s.basis :=
      regValue_congr _ _ _ (fun u hu => hs3_y u (hvD_sub u hu))
    have hs3_vE : regValue vecE s3.basis = regValue vecE s.basis :=
      regValue_congr _ _ _ (fun u hu => hs3_y u (hvE_sub u hu))
    have hvD_lt : regValue vecD s.basis < 2 ^ 128 := hvD ▸ regValue_lt vecD s.basis
    have hvE_lt : regValue vecE s.basis < 2 ^ 96 := hvE ▸ regValue_lt vecE s.basis
    have hs3_lhs : regValue ((sum42.drop 32 ++ z22) ++ vecE) s3.basis =
        (977 * regValue (yLimb yReg 7) s.basis + c7) / 2 ^ 32 + 2 ^ 32 * regValue vecE s.basis := by
      rw [regValue_append, regValue_append, regValue_drop_eq sum42 32 (by omega), hs3_sum42, hs3_z22, hs3_vE,
          List.length_append, show (sum42.drop 32).length = 10 by simp [hs42], hz22]
      omega
    have hs4_HI : regValue sHi129 s4.basis =
        ((977 * regValue (yLimb yReg 7) s.basis + c7) / 2 ^ 32 + 2 ^ 32 * regValue vecE s.basis) + regValue vecD s.basis := by
      have hr := ca2.2.2
      rw [hs3_lhs, hs3_vD, hsHi_hd, Bool.toNat_false, Nat.add_zero, hsHi] at hr
      rw [Nat.mod_eq_of_lt (by omega)] at hr
      exact hr
    have hs4_LO : regValue (sum42.take 32) s4.basis = (977 * regValue (yLimb yReg 7) s.basis + c7) % 2 ^ 32 := by
      have heq : regValue (sum42.take 32) s4.basis = regValue (sum42.take 32) s3.basis :=
        regValue_congr _ _ _ (fun u hu => ca2.2.1 u (fun hm => by
          have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hu); have p2 := List.count_pos_iff.mpr hm
          simp only [List.count_append] at this; omega))
      rw [heq, regValue_take_eq sum42 32 (by omega), hs3_sum42]
    let y (k : Nat) := (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32
    have hvD_val : regValue vecD s.basis =
        y 5 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 6 + 2 ^ 32 * y 7)) := by
      dsimp only [vecD, y]
      simp only [regValue_append, hyL 5 (by decide), hyL 4 (by decide), hyL 6 (by decide),
        yLimb_val yReg hy 4 (by decide) s.basis, yLimb_val yReg hy 5 (by decide) s.basis,
        yLimb_val yReg hy 6 (by decide) s.basis, yLimb_val yReg hy 7 (by decide) s.basis]
    have hvE_val : regValue vecE s.basis =
        y 5 + 2 ^ 32 * (y 7 + 2 ^ 32 * y 4) := by
      dsimp only [vecE, y]
      simp only [regValue_append, hyL 5 (by decide), hyL 7 (by decide),
        yLimb_val yReg hy 4 (by decide) s.basis, yLimb_val yReg hy 5 (by decide) s.basis,
        yLimb_val yReg hy 7 (by decide) s.basis]
    have hy7_val : regValue (yLimb yReg 7) s.basis = y 7 := yLimb_val yReg hy 7 (by decide) s.basis
    have hf72_def : frame7YLin2Val c7 (regValue yReg s.basis) =
        (977 * y 7 + c7) +
        2 ^ 32 * (y 5 + 2 ^ 32 * (y 4 + 2 ^ 32 * (y 6 + 2 ^ 32 * y 7))) +
        2 ^ 64 * (y 5 + 2 ^ 32 * (y 7 + 2 ^ 32 * y 4)) := rfl
    rw [regValue_append, show (sum42.take 32).length = 32 by simp [hs42], hs4_LO, hs4_HI, hf72_def,
        ← hvD_val, ← hvE_val, ← hy7_val]
    calc (977 * regValue (yLimb yReg 7) s.basis + c7) % 2 ^ 32 +
            2 ^ 32 * (((977 * regValue (yLimb yReg 7) s.basis + c7) / 2 ^ 32 + 2 ^ 32 * regValue vecE s.basis) + regValue vecD s.basis)
        = (2 ^ 32 * ((977 * regValue (yLimb yReg 7) s.basis + c7) / 2 ^ 32) +
            (977 * regValue (yLimb yReg 7) s.basis + c7) % 2 ^ 32) +
            2 ^ 32 * regValue vecD s.basis + 2 ^ 64 * regValue vecE s.basis := by ring
      _ = (977 * regValue (yLimb yReg 7) s.basis + c7) +
            2 ^ 32 * regValue vecD s.basis + 2 ^ 64 * regValue vecE s.basis := by rw [Nat.div_add_mod]
  have hs4_v : regValue view s4.basis = regValue view s.basis :=
    regValue_congr _ _ _ (fun u hu =>
      (ca2.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
      ((ca1.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
       ((cx.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
        (cm1.2.1 u (fun hm => hdisj_vp u hu (List.mem_of_mem_take hm))))))
  have hs4_cin : s4.basis cin161 = false :=
    (ca2.2.1 cin161 (fun hm => by have := hcnt cin161; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
    ((ca1.2.1 cin161 (fun hm => by have := hcnt cin161; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
     ((cx.2.1 cin161 (fun hm => by have := hcnt cin161; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
      ((cm1.2.1 cin161 (fun hm => by have := hcnt cin161; have p1 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans
       (hp0 cin161 (hcin_eq ▸ List.getElem_mem _)))))
  have hs4_car : ∀ u ∈ car161, s4.basis u = false := fun u hu =>
    (ca2.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
    ((ca1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
     ((cx.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
      ((cm1.2.1 u (fun hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; simp only [List.count_append] at this; omega)).trans
       (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))))
  have kf_all : ∀ mF,
      let outF := run (foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161) mF s4
      outF.phase = s4.phase ∧
      (∀ u, u ∉ view → outF.basis u = s4.basis u) ∧
      regValue view outF.basis < ECDSAAdd.p ∧
      ((regValue view outF.basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s4.basis : Nat) : ECDSAAdd.Fp) + (-1 : ECDSAAdd.Fp) * ((2 ^ 0 : Nat) : ECDSAAdd.Fp) * ((regValue (sum42.take 32 ++ sHi129) s4.basis : Nat) : ECDSAAdd.Fp) := by
    intro mF
    exact foldWindowedPad_correct false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161
      (by simp [hs42, hsHi]) (by omega) hv (by omega) (by simp [car161]; omega) hnd_f
      s4 mF hs4_cin hs4_car (hs4_v ▸ hv_lt) (by rw [hs4_reg, hs4_v]; exact hgood)
  have l4 := fun m3 => conj_addOop_bMod true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129
    (foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161) view
    (by simp [hs42, hz22, hvE, hvD]) (by simp [hsHi, hvD]) (Or.inr rfl) ha2_d hb2_d hsHi_nd hab_ne2 hdisj_va2 s3 m3
    (fun u hu => hs3_hi0 u (List.mem_of_mem_drop hu))
    (fun mF => ⟨(kf_all mF).1, (kf_all mF).2.1⟩)
  have l3 := fun m2 => conj_addOop_bMod false tmp32 m42 sum42
    (addOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129 ++
     foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161 ++
     eraseOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129) view
    (by omega) (by simp [hs42, hm42]) (Or.inl (by omega)) ho1.1 ho1.2.1 ho1.2.2.1 ho1.2.2.2 hdisj_va1 s2 m2
    (fun u hu => hs2_s42 u (List.mem_of_mem_drop hu))
    (fun m3 => ⟨(l4 m3).choose_spec.1, (l4 m3).choose_spec.2.1⟩)
  have l2 := fun m1 => conj_xorConst_bMod tmp32 c7
    (addOopPad false tmp32 m42 sum42 ++
     (addOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129 ++
      foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161 ++
      eraseOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129) ++
     eraseOopPad false tmp32 m42 sum42) view
    ht_nd hdisj_vx s1 m1 hs1_t32
    (fun m2 => ⟨(l3 m2).choose_spec.1, (l3 m2).choose_spec.2.1⟩)
  have l1 := conj_mul977_32_bMod (yLimb yReg 7) work101
    (xorConstBits tmp32 c7 ++
     (addOopPad false tmp32 m42 sum42 ++
      (addOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129 ++
       foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161 ++
       eraseOopPad true ((sum42.drop 32 ++ z22) ++ vecE) vecD sHi129) ++
      eraseOopPad false tmp32 m42 sum42) ++
     xorConstBits tmp32 c7) view
    (hyL 7 (by decide)) hw101 hnd_mul hdisj_vm s m
    (fun u hu => hp0 u (List.mem_of_mem_take hu))
    (fun m1 => ⟨(l2 m1).choose_spec.1, (l2 m1).choose_spec.2.1⟩)
  rcases l1 with ⟨m1, hp_out, hfr_out, hv1⟩
  rcases l2 m1 with ⟨m2, _, _, hv2⟩
  rcases l3 m2 with ⟨m3, _, _, hv3⟩
  rcases l4 m3 with ⟨mF, _, _, hv4⟩
  have kf := kf_all mF
  have hrv : regValue view (run (frame7YLin2Prog g c7 yReg view pool) m s).basis =
      regValue view (run (foldWindowedPad false 0 161 g (sum42.take 32 ++ sHi129) view car161 cin161) mF s4).basis :=
    regValue_congr _ _ _ (fun u hu => (((hv1 u hu).trans (hv2 u hu)).trans (hv3 u hu)).trans (hv4 u hu))
  refine ⟨hp_out, hfr_out, hrv ▸ kf.2.2.1, ?_⟩
  rw [hrv, kf.2.2.2, hs4_v, hs4_reg]; simp; ring

attribute [local irreducible] ySumLoHiSubProg frame0Y0ConstProg frame7YLin1Prog frame7YLin2Prog


-- ============================================================================
-- SECTION 5: `SqcActionOpt`, `secpSqcScheduleOpt`, AND `sqcStrkCoreSubOpt`
-- ============================================================================

inductive SqcActionOpt where
  | base (a : SqcAction)
  | redcFwdOpt
  | redcInvOpt
  | leaf1WrapD (i0 : Nat) (wrapPos : Bool)
  | leaf2D (i0 i1 : Nat) (folds : List (Nat × Bool))
  | leaf2WrapOpt (i0 i1 : Nat) (wrapAdd : Bool)
  | leafSeq34 (i0 i1 i2 i3 : Nat) (folds : List (Nat × Bool))
  | leafSeq35
  | ySumLoHiSub
  | frame0Y0Const (c0 : Nat)
  | frame7YLin1
  | frame7YLin2 (c7 : Nat)

def actionValidOpt (g : Nat) : SqcActionOpt → Prop
  | .base a => actionValid g a
  | .redcFwdOpt => 48 + g ≤ 256
  | .redcInvOpt => 48 + g ≤ 256
  | .leaf1WrapD i0 _ => i0 < 8
  | .leaf2D i0 i1 folds => i0 < 8 ∧ i1 < 8 ∧ i0 ≠ i1 ∧ (∀ p ∈ folds, p.1 + 97 + g ≤ 256)
  | .leaf2WrapOpt i0 i1 _ => i0 < 8 ∧ i1 < 8 ∧ i0 ≠ i1
  | .leafSeq34 i0 i1 i2 i3 folds =>
      i0 < 8 ∧ i1 < 8 ∧ i2 < 8 ∧ i3 < 8 ∧
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      (∀ p ∈ folds, p.1 + 67 + g ≤ 256)
  | .leafSeq35 => True
  | .ySumLoHiSub => True
  | .frame0Y0Const c0 => c0 + 2 ^ 32 ≤ 2 ^ 224 ∧ (c0 / 2 ^ 32) % 2 = 0
  | .frame7YLin1 => True
  | .frame7YLin2 c7 => c7 < 2 ^ 31

def actionProgOpt (g : Nat) (yReg view pool : List Wire) : SqcActionOpt → Program
  | .base a => actionProg g yReg view pool a
  | .redcFwdOpt => redc16FwdOpt g view pool
  | .redcInvOpt => redc16InvOpt g view pool
  | .leaf1WrapD i0 wrapPos => leaf1WrapDProg g (yLimb yReg i0) view pool wrapPos
  | .leaf2D i0 i1 folds => leaf2DProg g (yLimb yReg i0) (yLimb yReg i1) view pool folds
  | .leaf2WrapOpt i0 i1 wrapAdd => leaf2WrapOptProg g (yLimb yReg i0) (yLimb yReg i1) view pool wrapAdd
  | .leafSeq34 i0 i1 i2 i3 folds =>
      leafSeq34TreeProg g (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
  | .leafSeq35 => leafSeq35TreeProg g yReg view pool
  | .ySumLoHiSub => ySumLoHiSubProg g yReg view pool
  | .frame0Y0Const c0 => frame0Y0ConstProg g c0 (yLimb yReg 0) view pool
  | .frame7YLin1 => frame7YLin1Prog g yReg view pool
  | .frame7YLin2 c7 => frame7YLin2Prog g c7 yReg view pool

def actionVPOpt (vp : List Wire × List Wire) : SqcActionOpt → List Wire × List Wire
  | .base a => actionVP vp a
  | .redcFwdOpt => lifoFwdState vp
  | .redcInvOpt => lifoInvState vp
  | _ => vp

def actionFpOpt (Yval : Nat) (v : ECDSAAdd.Fp) : SqcActionOpt → ECDSAAdd.Fp
  | .base a => actionFp Yval v a
  | .redcFwdOpt => inv2Pow16Fp * v
  | .redcInvOpt => (2 ^ 16 : ECDSAAdd.Fp) * v
  | .leaf1WrapD i0 wrapPos =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
      v + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) *
        (((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp) + (B - 1) * (pv : ECDSAAdd.Fp))
  | .leaf2D i0 i1 folds =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      v + foldManyDeltaInt (2 * (2 ^ 64 - 1) + (2 ^ 32 - 1) * pv) folds
  | .leaf2WrapOpt i0 i1 wrapAdd =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      v + (if wrapAdd then (1 : ECDSAAdd.Fp) else -1) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * (pv : ECDSAAdd.Fp) +
        (if !wrapAdd then (1 : ECDSAAdd.Fp) else -1) * B ^ 6 * ((2 * (2 ^ 31 - 1) : Nat) : ECDSAAdd.Fp)
  | .leafSeq34 i0 i1 i2 i3 folds =>
      let s4 : Nat := (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 +
        ((Yval / 2 ^ (32 * i2)) % 2 ^ 32 + (Yval / 2 ^ (32 * i3)) % 2 ^ 32)
      v + foldManyDeltaInt (ptriVal 34 (s4 : Int)) folds
  | .leafSeq35 =>
      v - (ptriVal 35 (limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] : Int) : ECDSAAdd.Fp)
  | .ySumLoHiSub =>
      v - (((Yval % 2 ^ 128 : Nat) : ECDSAAdd.Fp) + (((Yval / 2 ^ 128) % 2 ^ 128 : Nat) : ECDSAAdd.Fp))
  | .frame0Y0Const c0 =>
      v + ((Yval % 2 ^ 32 : Nat) : ECDSAAdd.Fp) + ((c0 : Nat) : ECDSAAdd.Fp)
  | .frame7YLin1 =>
      v - ((frame7YLin1Val Yval : Nat) : ECDSAAdd.Fp)
  | .frame7YLin2 c7 =>
      v - ((frame7YLin2Val c7 Yval : Nat) : ECDSAAdd.Fp)

def actionGoodOpt (g Yval : Nat) (v : ECDSAAdd.Fp) : SqcActionOpt → Prop
  | .base a => actionGood g Yval v a
  | .redcFwdOpt => GoodRedc16Fwd g v.val
  | .redcInvOpt => GoodRedc16Inv g v.val
  | .leaf1WrapD i0 wrapPos =>
      let pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
      let dVal := (2 ^ 62 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
      let folds := [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)]
      foldManyGood 94 g dVal v folds ∧ GoodLeaf1ExtraD wrapPos g dVal (v + foldManyDelta dVal folds)
  | .leaf2D i0 i1 folds =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      let dVal := (2 ^ 64 - 1) + (2 ^ 32 - 1) * (pv.toNat / 2)
      foldManyGood 96 g dVal v (folds.map (fun p => (p.1 + 1, p.2)))
  | .leaf2WrapOpt i0 i1 wrapAdd =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      GoodLeaf2WrapOpt wrapAdd g (pv.toNat / 2) v
  | .leafSeq34 i0 i1 i2 i3 folds =>
      let s4 : Nat := (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 +
        ((Yval / 2 ^ (32 * i2)) % 2 ^ 32 + (Yval / 2 ^ (32 * i3)) % 2 ^ 32)
      foldManyGood 66 g ((ptriVal 34 (s4 : Int)).toNat / 2) v (folds.map (fun p => (p.1 + 1, p.2)))
  | .leafSeq35 =>
      GoodFold false 1 68 g ((ptriVal 35 (limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] : Int)).toNat / 2) v.val
  | .ySumLoHiSub =>
      GoodFold false 0 129 g (Yval % 2 ^ 128 + (Yval / 2 ^ 128) % 2 ^ 128) v.val
  | .frame0Y0Const c0 =>
      GoodFold true 0 224 g (Yval % 2 ^ 32 + c0) v.val
  | .frame7YLin1 =>
      GoodFold false 0 226 g (frame7YLin1Val Yval) v.val
  | .frame7YLin2 c7 =>
      GoodFold false 0 161 g (frame7YLin2Val c7 Yval) v.val

def actionTofOpt (g : Nat) : SqcActionOpt → Nat
  | .base a => actionTof g a
  | .redcFwdOpt => 112 + g
  | .redcInvOpt => 101 + g
  | .leaf1WrapD _ _ => 1096 + 7 * g
  | .leaf2D _ _ folds => 591 + folds.length * (95 + g)
  | .leaf2WrapOpt _ _ _ => 846 + 4 * g
  | .leafSeq34 _ _ _ _ folds => 625 + folds.length * (65 + g)
  | .leafSeq35 => 1017 + g
  | .ySumLoHiSub => 256 + g
  | .frame0Y0Const _ => 255 + g
  | .frame7YLin1 => 642 + g
  | .frame7YLin2 _ => 427 + g

def actionMeasOpt (g : Nat) : SqcActionOpt → Nat
  | .base a => actionTof g a
  | .redcFwdOpt => 101 + g
  | .redcInvOpt => 112 + g
  | .leaf1WrapD _ _ => 1096 + 7 * g
  | .leaf2D _ _ folds => 591 + folds.length * (95 + g)
  | .leaf2WrapOpt _ _ _ => 846 + 4 * g
  | .leafSeq34 _ _ _ _ folds => 625 + folds.length * (65 + g)
  | .leafSeq35 => 1017 + g
  | .ySumLoHiSub => 256 + g
  | .frame0Y0Const _ => 255 + g
  | .frame7YLin1 => 642 + g
  | .frame7YLin2 _ => 427 + g

def actionSlotsOpt (g : Nat) : SqcActionOpt → Nat
  | .base a => actionSlots g a
  | .redcFwdOpt => 3400 + 28 * g
  | .redcInvOpt => 3400 + 28 * g
  | .leaf1WrapD _ _ => 46000 + 130 * g
  | .leaf2D _ _ folds => 37000 + folds.length * (14 * (96 + g))
  | .leaf2WrapOpt _ _ _ => 45000 + 80 * g
  | .leafSeq34 _ _ _ _ folds => 39000 + folds.length * (14 * (66 + g))
  | .leafSeq35 => 55000 + 14 * g
  | .ySumLoHiSub => 4000 + 14 * g
  | .frame0Y0Const _ => 5000 + 14 * g
  | .frame7YLin1 => 10000 + 14 * g
  | .frame7YLin2 _ => 9000 + 14 * g

def actionBadMultOpt : SqcActionOpt → Nat
  | .base a => actionBadMult a
  | .redcFwdOpt => 1
  | .redcInvOpt => 1
  | .leaf1WrapD _ _ => 7
  | .leaf2D _ _ folds => foldManyBadMult folds
  | .leaf2WrapOpt _ _ _ => 4
  | .leafSeq34 _ _ _ _ folds => foldManyBadMult folds
  | .leafSeq35 => 1
  | .ySumLoHiSub => 1
  | .frame0Y0Const _ => 1
  | .frame7YLin1 => 1
  | .frame7YLin2 _ => 1

def actionB2UnitsOpt : SqcActionOpt → Nat
  | .base a => actionB2Units a
  | .redcFwdOpt => 0
  | .redcInvOpt => 0
  | .leaf1WrapD _ wrapPos =>
      foldManyB2Units 94 [(1, wrapPos), (65, !wrapPos), (129, !wrapPos)] + (if wrapPos then 10 else 0)
  | .leaf2D _ _ folds => foldManyB2Units 96 (folds.map (fun p => (p.1 + 1, p.2)))
  | .leaf2WrapOpt _ _ wrapAdd => foldManyB2Units 64 [(1, wrapAdd), (65, !wrapAdd)] + if !wrapAdd then 8 else 0
  | .leafSeq34 _ _ _ _ folds => foldManyB2Units 66 (folds.map (fun p => (p.1 + 1, p.2)))
  | .leafSeq35 => 0
  | .ySumLoHiSub => 0
  | .frame0Y0Const _ => 8
  | .frame7YLin1 => 0
  | .frame7YLin2 _ => 0

theorem actionFpOpt_inj (Yval : Nat) (a : SqcActionOpt) : Function.Injective (fun v => actionFpOpt Yval v a) := by
  intro u v heq
  cases a with
  | base b => exact actionFp_inj Yval b heq
  | redcFwdOpt => exact actionFp_inj Yval .redcFwd heq
  | redcInvOpt => exact actionFp_inj Yval .redcInv heq
  | leaf1WrapD _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel heq
  | leaf2D _ _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel heq
  | leaf2WrapOpt _ _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel (add_right_cancel heq)
  | leafSeq34 _ _ _ _ _ => simp only [actionFpOpt] at heq; exact add_right_cancel heq
  | leafSeq35 => simp only [actionFpOpt] at heq; exact sub_left_injective heq
  | ySumLoHiSub => simp only [actionFpOpt] at heq; exact sub_left_injective heq
  | frame0Y0Const _ => simp only [actionFpOpt] at heq; exact add_right_cancel (add_right_cancel heq)
  | frame7YLin1 => simp only [actionFpOpt] at heq; exact sub_left_injective heq
  | frame7YLin2 _ => simp only [actionFpOpt] at heq; exact sub_left_injective heq

theorem actionOpt_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (a : SqcActionOpt) (hval : actionValidOpt g a) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGoodOpt g Yval v a)).card ≤
      actionBadMultOpt a * 2 ^ (256 - g) + actionB2UnitsOpt a * 2 ^ 221 := by
  cases a with
  | base b => exact action_bad_card g Yval hg (by omega) b hval
  | redcFwdOpt => exact action_bad_card g Yval hg (by omega) .redcFwd hval
  | redcInvOpt => exact action_bad_card g Yval hg (by omega) .redcInv hval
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
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodLeaf1ExtraD_bad_card wrapPos g dVal hg hg26 hd_lt)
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
  | leaf2WrapOpt i0 i1 wrapAdd =>
    have ha_lt : (Yval / 2 ^ (32 * i0)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hb_lt : (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _)
      (by exact_mod_cast (show (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 33 by omega))
    have hpa : (ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)).toNat / 2 < 2 ^ 64 := by omega
    exact goodLeaf2WrapOpt_bad_card wrapAdd g _ hg hg26 hpa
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
  | leafSeq35 =>
    have hs8 : limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] < 2 ^ 35 := by
      rcases limbSumVal_lt Yval [0, 4, 2, 6, 1, 5, 3, 7] with hlt | hnil
      · simpa using hlt
      · simp at hnil
    have hpb := ptri_bounds (m := 35) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hs8)
    have hpa : (ptriVal 35 (limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] : Int)).toNat / 2 < 2 ^ 68 := by omega
    have h1 := goodFold_bad_card false 1 68 g _ hpa (by omega)
    dsimp only [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt]
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega
  | ySumLoHiSub =>
    have hlo : Yval % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos 128)
    have hhi : (Yval / 2 ^ 128) % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos 128)
    have h1 := goodFold_bad_card false 0 129 g _ (show Yval % 2 ^ 128 + (Yval / 2 ^ 128) % 2 ^ 128 < 2 ^ 129 by omega) (by omega)
    dsimp only [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt]
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega
  | frame0Y0Const c0 =>
    have hv0 : c0 + 2 ^ 32 ≤ 2 ^ 224 := hval.1
    have hy0 : Yval % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have h1 := goodFold_bad_card true 0 224 g _ (show Yval % 2 ^ 32 + c0 < 2 ^ 224 by omega) (by omega)
    have hp224 : 2 ^ (0 + 224) = 8 * 2 ^ 221 := by rw [Nat.zero_add, show (224 : Nat) = 3 + 221 from rfl, pow_add]; norm_num
    dsimp only [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt]
    simp only [↓reduceIte, hp224] at h1
    omega
  | frame7YLin1 =>
    have h1 := goodFold_bad_card false 0 226 g _ (frame7YLin1Val_lt Yval) (by omega)
    dsimp only [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt]
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega
  | frame7YLin2 c7 =>
    have h1 := goodFold_bad_card false 0 161 g _ (frame7YLin2Val_lt c7 Yval hval) (by omega)
    dsimp only [actionGoodOpt, actionBadMultOpt, actionB2UnitsOpt]
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    omega

theorem actionProgOpt_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 789 ≤ pool.length)
    (a : SqcActionOpt) (hval : actionValidOpt g a) :
    toffoliCount (actionProgOpt g yReg view pool a) = actionTofOpt g a ∧
    measurementCount (actionProgOpt g yReg view pool a) = actionMeasOpt g a := by
  cases a with
  | base b => exact actionProg_counts g hg (by omega) yReg view pool hy hv (by omega) b hval
  | redcFwdOpt =>
    have h := redc16FwdOpt_counts g hg view pool hv (by omega) hval
    exact ⟨h.1, h.2.1⟩
  | redcInvOpt =>
    have h := redc16InvOpt_counts g hg view pool hv (by omega) hval
    exact ⟨h.1, h.2.1⟩
  | leaf1WrapD i0 wrapPos =>
    exact leaf1WrapDProg_counts g hg hg26 (yLimb yReg i0) view pool wrapPos (yLimb_len yReg hy i0 hval) hv (by omega)
  | leaf2D i0 i1 folds =>
    exact leaf2DProg_counts g (by omega) hg26 (yLimb yReg i0) (yLimb yReg i1) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega) hval.2.2.2
  | leaf2WrapOpt i0 i1 wrapAdd =>
    exact leaf2WrapOptProg_counts g hg hg26 (yLimb yReg i0) (yLimb yReg i1) view pool wrapAdd
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega)
  | leafSeq34 i0 i1 i2 i3 folds =>
    exact leafSeq34TreeProg_counts g (by omega) hg26 (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) (yLimb_len yReg hy i2 hval.2.2.1) (yLimb_len yReg hy i3 hval.2.2.2.1)
      hv (by omega) hval.2.2.2.2.2.2.2.2.2.2
  | leafSeq35 =>
    exact leafSeq35TreeProg_counts g hg hg26 yReg view pool hy hv hp
  | ySumLoHiSub =>
    have h := ySumLoHiSubProg_counts g hg hg26 yReg view pool hy hv (by omega)
    exact ⟨h.1, h.2.1⟩
  | frame0Y0Const c0 =>
    have h := frame0Y0ConstProg_counts g c0 hg hg26 (yLimb yReg 0) view pool (yLimb_len yReg hy 0 (by decide)) hv (by omega)
    exact ⟨h.1, h.2.1⟩
  | frame7YLin1 =>
    have h := frame7YLin1Prog_counts g hg hg26 yReg view pool hy hv (by omega)
    exact ⟨h.1, h.2.1⟩
  | frame7YLin2 c7 =>
    have h := frame7YLin2Prog_counts g c7 hg hg26 yReg view pool hy hv (by omega)
    exact ⟨h.1, h.2.1⟩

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

theorem actionProgOpt_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 789 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcActionOpt) (hval : actionValidOpt g a) :
    ECDSAAdd.wires (actionProgOpt g yReg view pool a) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (actionProgOpt g yReg view pool a) ∧
    gateSlots (actionProgOpt g yReg view pool a) ≤ actionSlotsOpt g a := by
  have hcnt := List.nodup_iff_count.mp hnd
  cases a with
  | base b => exact actionProg_props g hg (by omega) yReg view pool hy hv (by omega) hnd b hval
  | redcFwdOpt =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16FwdOpt_props g hg view pool hv (by omega) hval hnd_vp
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | redcInvOpt =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16InvOpt_props g hg view pool hv (by omega) hval hnd_vp
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | leaf1WrapD i0 wrapPos =>
    have h := leaf1WrapDProg_props g hg hg26 (yLimb yReg i0) view pool wrapPos (yLimb_len yReg hy i0 hval) hv (by omega) (nodup_yLimb1 yReg view pool hnd i0)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h' | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i0 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | leaf2D i0 i1 folds =>
    have h := leaf2DProg_props g (by omega) hg26 (yLimb yReg i0) (yLimb yReg i1) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega) hval.2.2.2
      (nodup_yLimb2 yReg view pool hy hnd i0 i1 hval.1 hval.2.1 hval.2.2.1)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with ((h' | h') | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i0 u h'))
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg i1 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | leaf2WrapOpt i0 i1 wrapAdd =>
    have h := leaf2WrapOptProg_props g hg hg26 (yLimb yReg i0) (yLimb yReg i1) view pool wrapAdd
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega)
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
    have h := leafSeq34TreeProg_props g (by omega) hg26 (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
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
  | leafSeq35 =>
    exact leafSeq35TreeProg_props g hg hg26 yReg view pool hy hv hp hnd
  | ySumLoHiSub =>
    exact ySumLoHiSubProg_props g hg hg26 yReg view pool hy hv (by omega) hnd
  | frame0Y0Const c0 =>
    have h := frame0Y0ConstProg_props g c0 hg hg26 (yLimb yReg 0) view pool (yLimb_len yReg hy 0 (by decide)) hv (by omega) (nodup_yLimb1 yReg view pool hnd 0)
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h' | h') | h'
    · exact Or.inl (Or.inl (yLimb_sub_mem yReg 0 u h'))
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  | frame7YLin1 =>
    exact frame7YLin1Prog_props g hg hg26 yReg view pool hy hv (by omega) hnd
  | frame7YLin2 c7 =>
    exact frame7YLin2Prog_props g c7 hg hg26 yReg view pool hy hv (by omega) hnd

theorem actionProgOpt_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 789 ≤ pool.length)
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
  have hcnt := List.nodup_iff_count.mp hnd
  have hdisj_vp : ∀ u ∈ pool, u ∉ view := fun u hu hmv => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hmv
    simp only [List.count_append] at this; omega
  cases a with
  | base b => exact actionProg_correct g hg (by omega) yReg view pool hy hv (by omega) hnd b hval s mBits hp0 hv_lt hgood
  | redcFwdOpt =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16FwdOpt_correct g hg view pool hv (by omega) hval hnd_vp s mBits hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt] using hgood) hp0
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have hfp : (2 ^ 16 : ECDSAAdd.Fp) * ((regValue (lifoFwdState (view, pool)).1 (run (redc16FwdOpt g view pool) mBits s).basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s.basis : Nat) : ECDSAAdd.Fp) := by
      have hd := Nat.div_add_mod (2 ^ 16 * regValue (lifoFwdState (view, pool)).1 (run (redc16FwdOpt g view pool) mBits s).basis) ECDSAAdd.p
      have h1 := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hd
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, zero_mul, zero_add] at h1
      rw [h.2.2.2.2] at h1; exact h1.symm
    have h2 := congrArg (fun z => inv2Pow16Fp * z) hfp
    dsimp only at h2
    rw [← mul_assoc, inv2Pow16Fp_mul, one_mul] at h2
    exact h2
  | redcInvOpt =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16InvOpt_correct g hg view pool hv (by omega) hval hnd_vp s mBits hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt] using hgood) hp0
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    simp only [actionProgOpt, actionVPOpt, actionFpOpt]
    rw [h.2.2.2.2]
    have hd := Nat.div_add_mod (2 ^ 16 * regValue view s.basis) ECDSAAdd.p
    have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, zero_mul, zero_add] at hc
    exact hc
  | leaf1WrapD i0 wrapPos =>
    have hyl := yLimb_val yReg hy i0 hval s.basis
    have h := leaf1WrapDProg_correct g hg hg26 (yLimb yReg i0) view pool wrapPos (yLimb_len yReg hy i0 hval) hv (by omega)
      (nodup_yLimb1 yReg view pool hnd i0) s mBits hp0 hv_lt (by simpa [actionGoodOpt, hyl] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hyl] using h.2.2.2
  | leaf2D i0 i1 folds =>
    have hy0 := yLimb_val yReg hy i0 hval.1 s.basis
    have hy1 := yLimb_val yReg hy i1 hval.2.1 s.basis
    have h := leaf2DProg_correct g (by omega) hg26 (yLimb yReg i0) (yLimb yReg i1) view pool folds
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega) hval.2.2.2
      (nodup_yLimb2 yReg view pool hy hnd i0 i1 hval.1 hval.2.1 hval.2.2.1) s mBits hp0 hv_lt
      (by simpa [actionGoodOpt, hy0, hy1] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hy0, hy1] using h.2.2.2
  | leaf2WrapOpt i0 i1 wrapAdd =>
    have hy0 := yLimb_val yReg hy i0 hval.1 s.basis
    have hy1 := yLimb_val yReg hy i1 hval.2.1 s.basis
    have h := leaf2WrapOptProg_correct g hg hg26 (yLimb yReg i0) (yLimb yReg i1) view pool wrapAdd
      (yLimb_len yReg hy i0 hval.1) (yLimb_len yReg hy i1 hval.2.1) hv (by omega)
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
    have h := leafSeq34TreeProg_correct g (by omega) hg26 (yLimb yReg i0) (yLimb yReg i1) (yLimb yReg i2) (yLimb yReg i3) view pool folds
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (yLimb_len yReg hy i2 h2) (yLimb_len yReg hy i3 h3)
      hv (by omega) hof (nodup_yLimb4 yReg view pool hy hnd i0 i1 i2 i3 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23) s mBits hp0 hv_lt
      (by simpa [actionGoodOpt, hy0, hy1, hy2, hy3] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa [actionFpOpt, hy0, hy1, hy2, hy3] using h.2.2.2
  | leafSeq35 =>
    have h := leafSeq35TreeProg_correct g hg hg26 yReg view pool hy hv hp hnd s mBits hp0 hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, h.2.2.2⟩
  | ySumLoHiSub =>
    have hY_lt : regValue yReg s.basis < 2 ^ 256 := hy ▸ regValue_lt yReg s.basis
    have hdiv_lt : regValue yReg s.basis / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by omega)
    have hdiv_mod : (regValue yReg s.basis / 2 ^ 128) % 2 ^ 128 = regValue yReg s.basis / 2 ^ 128 := Nat.mod_eq_of_lt hdiv_lt
    have h := ySumLoHiSubProg_correct g hg hg26 yReg view pool hy hv (by omega) hnd s mBits hp0 hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt, hdiv_mod] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa only [actionFpOpt, hdiv_mod] using h.2.2.2
  | frame0Y0Const c0 =>
    have hv0 : c0 + 2 ^ 32 ≤ 2 ^ 224 := hval.1
    have hy0 : regValue (yLimb yReg 0) s.basis = regValue yReg s.basis % 2 ^ 32 := by
      simpa using yLimb_val yReg hy 0 (by decide) s.basis
    have h := frame0Y0ConstProg_correct g c0 hg hg26 ⟨by omega, hval.2⟩ (yLimb yReg 0) view pool
      (yLimb_len yReg hy 0 (by decide)) hv (by omega) (nodup_yLimb1 yReg view pool hnd 0) s mBits hp0 hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt, hy0] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, ?_⟩
    simpa only [actionFpOpt, hy0] using h.2.2.2
  | frame7YLin1 =>
    have h := frame7YLin1Prog_correct g hg hg26 yReg view pool hy hv (by omega) hnd s mBits hp0 hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, h.2.2.2⟩
  | frame7YLin2 c7 =>
    have h := frame7YLin2Prog_correct g c7 hg hg26 hval yReg view pool hy hv (by omega) hnd s mBits hp0 hv_lt
      (by simpa only [actionGoodOpt, ZMod.val_natCast_of_lt hv_lt] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (hdisj_vp u hu)).trans (hp0 u hu), h.2.2.1, h.2.2.2⟩

theorem actionVPOpt_preserves (yReg view pool : List Wire) (hv : view.length = 256) (hp : 789 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcActionOpt) :
    let vp1 := actionVPOpt (view, pool) a
    vp1.1.length = 256 ∧ vp1.2.length = pool.length ∧ (yReg ++ vp1.1 ++ vp1.2).Nodup ∧
    (∀ u, u ∈ vp1.1 ++ vp1.2 ↔ u ∈ view ++ pool) := by
  cases a with
  | base b => exact actionVP_preserves yReg view pool hv (by omega) hnd b
  | redcFwdOpt => exact actionVP_preserves yReg view pool hv (by omega) hnd .redcFwd
  | redcInvOpt => exact actionVP_preserves yReg view pool hv (by omega) hnd .redcInv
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

def listActionMeasOpt (g : Nat) : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionMeasOpt g a + listActionMeasOpt g rest

def listActionSlotsOpt (g : Nat) : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionSlotsOpt g a + listActionSlotsOpt g rest

def listActionBadMultOpt : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionBadMultOpt a + listActionBadMultOpt rest

def listActionB2UnitsOpt : List SqcActionOpt → Nat
  | [] => 0
  | a :: rest => actionB2UnitsOpt a + listActionB2UnitsOpt rest

theorem runActionsOpt_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcActionOpt) (vp : List Wire × List Wire),
      vp.1.length = 256 → 789 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValidOpt g a) →
      toffoliCount (runActionsOptProg g yReg vp acts) = listActionTofOpt g acts ∧
      measurementCount (runActionsOptProg g yReg vp acts) = listActionMeasOpt g acts := by
  intro acts; induction acts with
  | nil => intro _ _ _ _ _; simp [runActionsOptProg, listActionTofOpt, listActionMeasOpt, toffoliCount, measurementCount]
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval
    have h1 := actionProgOpt_counts g hg hg26 yReg view pool hy hv hp a (hval a List.mem_cons_self)
    have hpr := actionVPOpt_preserves yReg view pool hv hp hnd a
    have h2 := ih (actionVPOpt (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
    simp only [runActionsOptProg, listActionTofOpt, listActionMeasOpt, toffoliCount_append, measurementCount_append, h1.1, h1.2, h2.1, h2.2]
    exact ⟨trivial, trivial⟩

theorem runActionsOpt_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcActionOpt) (vp : List Wire × List Wire),
      vp.1.length = 256 → 789 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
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
    have h1 := actionProgOpt_props g hg hg26 yReg view pool hy hv hp hnd a (hval a List.mem_cons_self)
    have hpr := actionVPOpt_preserves yReg view pool hv hp hnd a
    have h2 := ih (actionVPOpt (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
    simp only [runActionsOptProg, listActionSlotsOpt, wires_append, gatePhysical_append, gateSlots_append]
    refine ⟨Finset.union_subset h1.1 (fun u hu => ?_), ⟨h1.2.1, h2.2.1⟩, by omega⟩
    have hm := List.mem_toFinset.mp (h2.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (hy' | hv') | hp'
    · exact Or.inl (Or.inl hy')
    · have := (hpr.2.2.2 u).mp (List.mem_append_left _ hv'); rcases List.mem_append.mp this with h' | h' <;> tauto
    · have := (hpr.2.2.2 u).mp (List.mem_append_right _ hp'); rcases List.mem_append.mp this with h' | h' <;> tauto

theorem runActionsOpt_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcActionOpt) (vp : List Wire × List Wire),
      vp.1.length = 256 → 789 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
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
    have h1 := actionProgOpt_correct g hg hg26 yReg view pool hy hv hp hnd a (hval a List.mem_cons_self) s m1 hp0 hlt hgood.1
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

theorem runActionsOpt_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) :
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
    have hB1 := actionOpt_bad_card g Yval hg hg26 a (hval a List.mem_cons_self)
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
-- EXACT 8-FRAME `secp256k1` `SQC_STRK` WAVE 1 SCHEDULE (`29,271 + 141*g`)
-- ============================================================================

def extraDConstInt : Int :=
  let B : Int := 2 ^ 32
  (1 - B - B ^ 2 + B ^ 3 - B ^ 4 + B ^ 5 + B ^ 6 - B ^ 7) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * (2 * (2 ^ 62 - 1)) +
  (B ^ 2 - B ^ 3 - B ^ 6 + B ^ 7) * (1 - B ^ 4) * (2 * (2 ^ 64 - 1)) +
  (B ^ 4 - B ^ 5 - B ^ 6 + B ^ 7) * (1 - B ^ 2) * (2 * (2 ^ 64 - 1))

def extraLeaf2WrapInt : Int :=
  let B : Int := 2 ^ 32
  (B - B ^ 3 - B ^ 5 + B ^ 7) * (B ^ 6) * (2 * (2 ^ 31 - 1))

def secpCPtriOpt : Nat :=
  ((k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt - extraLeaf2WrapInt) % (ECDSAAdd.p : Int)).toNat

theorem secpCPtriOpt_cast : ((secpCPtriOpt : Nat) : ECDSAAdd.Fp) =
    ((k2PtriGenConst (2 ^ 32) 3 32 : Int) : ECDSAAdd.Fp) -
      (extraDConstInt : ECDSAAdd.Fp) - (extraLeaf2WrapInt : ECDSAAdd.Fp) := by
  unfold secpCPtriOpt
  set Z : Int := k2PtriGenConst (2 ^ 32) 3 32 - extraDConstInt - extraLeaf2WrapInt
  have hp : (0 : Int) < (ECDSAAdd.p : Int) := by norm_num [ECDSAAdd.p]
  have hnn := Int.emod_nonneg Z (ne_of_gt hp)
  have heq : (((Z % (ECDSAAdd.p : Int)).toNat : Nat) : Int) = Z % (ECDSAAdd.p : Int) := Int.toNat_of_nonneg hnn
  rw [← Int.cast_natCast, heq]
  have hdiv := Int.mul_ediv_add_emod Z (ECDSAAdd.p : Int)
  have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hdiv
  dsimp only [Z] at hcast
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast

def secpCPtriOptC7 : Nat := ((ECDSAAdd.p - secpCPtriOpt) / 2 ^ 224) + 1
def secpCPtriOptC0 : Nat := secpCPtriOpt + 2 ^ 224 * secpCPtriOptC7 - ECDSAAdd.p

theorem secpCPtriOptC7_lt : secpCPtriOptC7 < 2 ^ 31 := by decide
theorem secpCPtriOptC0_valid : secpCPtriOptC0 + 2 ^ 32 ≤ 2 ^ 224 ∧ (secpCPtriOptC0 / 2 ^ 32) % 2 = 0 := by decide
theorem secpCPtriOpt_c0_c7_nat : secpCPtriOptC0 + ECDSAAdd.p = secpCPtriOpt + 2 ^ 224 * secpCPtriOptC7 := by decide

def frame0Opt : List SqcActionOpt := [
  .leaf1WrapD 0 true,
  .frame0Y0Const secpCPtriOptC0
]
def frame1Opt : List SqcActionOpt := [
  .leaf1WrapD 1 false,
  .leaf2WrapOpt 0 1 false,
  .base (.ySlice false 0 1 0),
  .base (.ySlice false 2 2 64)
]
def frame2Opt : List SqcActionOpt := [
  .leaf1WrapD 2 false,
  .leaf2D 0 2 [(0, true), (128, false)],
  .base (.ySlice false 0 2 0),
  .base (.ySlice false 3 1 96)
]
def frame3Opt : List SqcActionOpt := [
  .leaf1WrapD 3 true,
  .leaf2WrapOpt 2 3 true,
  .leaf2D 1 3 [(0, false), (128, true)],
  .leafSeq34 0 2 1 3 [(0, false), (128, true)],
  .base (.ySlice false 0 3 0)
]
def frame4Opt : List SqcActionOpt := [
  .leaf1WrapD 4 false,
  .leaf2D 0 4 [(0, true), (64, false)],
  .base (.ySlice false 0 4 0)
]
def frame5Opt : List SqcActionOpt := [
  .leaf1WrapD 5 true,
  .leaf2WrapOpt 4 5 true,
  .leaf2D 1 5 [(0, false), (64, true)],
  .leafSeq34 0 4 1 5 [(0, false), (64, true)],
  .ySumLoHiSub
]
def frame6Opt : List SqcActionOpt := [
  .leaf1WrapD 6 true,
  .leaf2D 4 6 [(0, false), (128, true)],
  .leaf2D 2 6 [(0, false), (64, true)],
  .leafSeq34 0 4 2 6 [(0, false), (32, true)],
  .ySumLoHiSub
]
def frame7Opt : List SqcActionOpt := [
  .leaf1WrapD 7 false,
  .leaf2WrapOpt 6 7 false,
  .leaf2D 5 7 [(0, true), (128, false)],
  .leafSeq34 4 6 5 7 [(0, true), (128, false)],
  .leaf2D 3 7 [(0, true), (64, false)],
  .leafSeq34 2 6 3 7 [(0, true), (64, false)],
  .leafSeq34 1 5 3 7 [(0, true), (32, false)],
  .leafSeq35,
  .frame7YLin1,
  .frame7YLin2 secpCPtriOptC7,
  .base (.yWrapSub 6)
]

def secpSqcScheduleOpt : List SqcActionOpt :=
  frame0Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame1Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame2Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame3Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame4Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame5Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame6Opt ++ [.redcFwdOpt, .redcFwdOpt] ++
  frame7Opt ++ List.replicate 14 .redcInvOpt

theorem secpSqcScheduleOpt_valid (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) :
    ∀ a ∈ secpSqcScheduleOpt, actionValidOpt g a := by
  intro a ha
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [actionValidOpt, actionValid, List.mem_cons, List.not_mem_nil, or_false, List.length_cons, List.length_nil]
      try exact trivial
      try exact secpCPtriOptC0_valid
      try exact secpCPtriOptC7_lt
      try exact (by omega)
      try exact ⟨by omega, by omega⟩
      try exact ⟨by omega, by omega, by omega⟩
      try refine ⟨by omega, by omega, by omega, fun p hp => ?_⟩
      try refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun p hp => ?_⟩
      all_goals
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem secpSqcScheduleOpt_tof (g : Nat) (hg : 6 ≤ g) :
    listActionTofOpt g secpSqcScheduleOpt = 29271 + 141 * g := by
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionTofOpt, actionTofOpt, actionTof, List.length_cons, List.length_nil]
  omega

theorem secpSqcScheduleOpt_meas (g : Nat) (hg : 6 ≤ g) :
    listActionMeasOpt g secpSqcScheduleOpt = 29271 + 141 * g := by
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionMeasOpt, actionMeasOpt, actionTof, List.length_cons, List.length_nil]
  omega

theorem secpSqcScheduleOpt_slots (g : Nat) (hg26 : g ≤ 26) :
    listActionSlotsOpt g secpSqcScheduleOpt ≤ 2600000 := by
  simp only [secpSqcScheduleOpt, frame0Opt, frame1Opt, frame2Opt, frame3Opt, frame4Opt, frame5Opt, frame6Opt, frame7Opt,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionSlotsOpt, actionSlotsOpt, actionSlots, List.length_cons, List.length_nil]
  omega

theorem secpSqcScheduleOpt_badMult : listActionBadMultOpt secpSqcScheduleOpt = 141 := by decide
theorem secpSqcScheduleOpt_b2Units : listActionB2UnitsOpt secpSqcScheduleOpt ≤ 512 := by decide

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
    (B C31 C62 C64 y0 y1 y2 y3 y4 y5 y6 y7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17
      p18 p19 p20 p21 p22 p23 p24 p25 p26 D0 D7 : ECDSAAdd.Fp) :
    let Ylo := y0 + B * y1 + B ^ 2 * y2 + B ^ 3 * y3
    let Yhi := y4 + B * y5 + B ^ 2 * y6 + B ^ 3 * y7
    let Y := Ylo + B ^ 4 * Yhi
    let M := 1 - B ^ 2 - B ^ 4 + B ^ 6
    let f0 := M * (C62 + (B - 1) * p0) + y0 + D0
    let f1 := (-M * (C62 + (B - 1) * p1)) + (-M * p2 + B ^ 6 * C31) + (-y0 - B ^ 2 * (y2 + B * y3))
    let f2 := (-M * (C62 + (B - 1) * p3)) + ((1 - B ^ 4) * (C64 + (B - 1) * p6)) + (-(y0 + B * y1) - B ^ 3 * y3)
    let f3 := (M * (C62 + (B - 1) * p4)) + (M * p5 - B ^ 6 * C31) + (-(1 - B ^ 4) * (C64 + (B - 1) * p7)) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8) + (-(y0 + B * y1 + B ^ 2 * y2))
    let f4 := (-M * (C62 + (B - 1) * p9)) + ((1 - B ^ 2) * (C64 + (B - 1) * p18)) + (-Ylo)
    let f5 := (M * (C62 + (B - 1) * p10)) + (M * p11 - B ^ 6 * C31) + (-(1 - B ^ 2) * (C64 + (B - 1) * p19)) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20) + (-(Ylo + Yhi))
    let f6 := (M * (C62 + (B - 1) * p12)) + (-(1 - B ^ 4) * (C64 + (B - 1) * p15)) + (-(1 - B ^ 2) * (C64 + (B - 1) * p21)) + ((-1) * 1 * p24 + 1 * B * p24) + (-(Ylo + Yhi))
    let f7 := (-M * (C62 + (B - 1) * p13)) + (-M * p14 + B ^ 6 * C31) + ((1 - B ^ 4) * (C64 + (B - 1) * p16)) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) + ((1 - B ^ 2) * (C64 + (B - 1) * p22)) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) + (-p26) + (-Ylo - B * Ylo - Yhi - B ^ 2 * (y5 + B * y6 + B ^ 2 * y7) - B ^ 2 * y4 - B ^ 4 * (y6 + B * y7) - B ^ 3 * (y4 + B * y5) - B ^ 6 * y7 - B ^ 4 * (y4 + B * y5 + B ^ 2 * y6) - B ^ 5 * (y4 + B * y5) - B ^ 7 * y6 - B ^ 8 * y7 - D7)
    let kLo := (1 - B ^ 2) * ((1 - B) * p0 + (B * B - B) * p1 + B * p2) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p3 + (B * B - B) * p4 + B * p5) + B ^ 2 * ((1 - B) * p6 + (B * B - B) * p7 + B * p8)
    let kHi := (1 - B ^ 2) * ((1 - B) * p9 + (B * B - B) * p10 + B * p11) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p12 + (B * B - B) * p13 + B * p14) + B ^ 2 * ((1 - B) * p15 + (B * B - B) * p16 + B * p17)
    let kMd := (1 - B ^ 2) * ((1 - B) * p18 + (B * B - B) * p19 + B * p20) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p21 + (B * B - B) * p22 + B * p23) + B ^ 2 * ((1 - B) * p24 + (B * B - B) * p25 + B * p26)
    let k2 := (1 - B ^ 4) * kLo + (B ^ 4 * B ^ 4 - B ^ 4) * kHi + B ^ 4 * kMd
    let diag := y0 + B ^ 2 * (y1 + B ^ 2 * (y2 + B ^ 2 * (y3 + B ^ 2 * (y4 + B ^ 2 * (y5 + B ^ 2 * (y6 + B ^ 2 * y7))))))
    let geom := 1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B))))))
    let extra := (1 - B - B ^ 2 + B ^ 3 - B ^ 4 + B ^ 5 + B ^ 6 - B ^ 7) * M * C62 +
      (B ^ 2 - B ^ 3 - B ^ 6 + B ^ 7) * (1 - B ^ 4) * C64 +
      (B ^ 4 - B ^ 5 - B ^ 6 + B ^ 7) * (1 - B ^ 2) * C64
    let extraL2 := (B - B ^ 3 - B ^ 5 + B ^ 7) * B ^ 6 * C31
    f0 + B * f1 + B ^ 2 * f2 + B ^ 3 * f3 + B ^ 4 * f4 + B ^ 5 * f5 + B ^ 6 * f6 + B ^ 7 * f7 =
      -k2 + diag - B * geom * Y + (D0 - B ^ 7 * D7) + extra + extraL2 := by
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
  set C31 : ECDSAAdd.Fp := ((2 * (2 ^ 31 - 1) : Nat) : ECDSAAdd.Fp)
  set C62 : ECDSAAdd.Fp := ((2 * (2 ^ 62 - 1) : Nat) : ECDSAAdd.Fp)
  set C64 : ECDSAAdd.Fp := ((2 * (2 ^ 64 - 1) : Nat) : ECDSAAdd.Fp)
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
  set D0 : ECDSAAdd.Fp := ((secpCPtriOptC0 : Nat) : ECDSAAdd.Fp)
  set D7 : ECDSAAdd.Fp := ((secpCPtriOptC7 : Nat) : ECDSAAdd.Fp)
  have hD_fp : D0 - B ^ 7 * D7 =
      ((k2PtriGenConst (2 ^ 32) 3 32 : Int) : ECDSAAdd.Fp) -
        (extraDConstInt : ECDSAAdd.Fp) - (extraLeaf2WrapInt : ECDSAAdd.Fp) := by
    have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) secpCPtriOpt_c0_c7_nat
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero, h224_eq] at hc
    have hsub : D0 - B ^ 7 * D7 = ((secpCPtriOpt : Nat) : ECDSAAdd.Fp) := by
      dsimp only [D0, D7]; linear_combination hc
    rw [hsub, secpCPtriOpt_cast]
  have hextra_fp : (extraDConstInt : ECDSAAdd.Fp) =
      (1 - B - B ^ 2 + B ^ 3 - B ^ 4 + B ^ 5 + B ^ 6 - B ^ 7) * (1 - B ^ 2 - B ^ 4 + B ^ 6) * C62 +
      (B ^ 2 - B ^ 3 - B ^ 6 + B ^ 7) * (1 - B ^ 4) * C64 +
      (B ^ 4 - B ^ 5 - B ^ 6 + B ^ 7) * (1 - B ^ 2) * C64 := by
    unfold extraDConstInt
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast, C62, C64]
    push_cast; ring
  have hextraL2_fp : (extraLeaf2WrapInt : ECDSAAdd.Fp) =
      (B - B ^ 3 - B ^ 5 + B ^ 7) * B ^ 6 * C31 := by
    unfold extraLeaf2WrapInt
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast, C31]
    push_cast; ring
  have h2_16_sq : (2 ^ 16 : ECDSAAdd.Fp) * (2 ^ 16 : ECDSAAdd.Fp) = B := by
    have hnat : (2 ^ 32 : Nat) = 2 ^ 16 * 2 ^ 16 := by rw [← pow_add]
    rw [show B = ((2 ^ 32 : Nat) : ECDSAAdd.Fp) from rfl, hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hredc2 : ∀ x : ECDSAAdd.Fp, listActionFpOpt Yval x [.redcFwdOpt, .redcFwdOpt] = invB * x := fun x => by
    simp only [listActionFpOpt, actionFpOpt, invB, mul_assoc]
  have hredc14 : ∀ x : ECDSAAdd.Fp, listActionFpOpt Yval x (List.replicate 14 .redcInvOpt) = B ^ 7 * x := fun x => by
    simp only [List.replicate, listActionFpOpt, actionFpOpt]; rw [← h2_16_sq]; ring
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
  set M : ECDSAAdd.Fp := 1 - B ^ 2 - B ^ 4 + B ^ 6
  have hsum8 : ((limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] : Int)) =
      (y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) + ((y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int))) := by
    simp only [limbSumVal, y]; push_cast; ring
  have hys01 : ((Yval % 2 ^ 32 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) := by simp [y]
  have hys02 : ((Yval % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) := by simpa using hyslice2 0
  have hys22 : (((Yval / 2 ^ 64) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp) := by simpa using hyslice2 2
  have hys03 : ((Yval % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp) := by simpa using hyslice3 0
  have hls_fp0 : ∀ x, listActionFpOpt Yval x frame0Opt = x + (M * (C62 + (B - 1) * p0) + (y 0 : ECDSAAdd.Fp) + D0) := fun x => by
    simp only [frame0Opt, listActionFpOpt, actionFpOpt, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, pow_zero, Nat.div_one, hys01]
    have hy0 : ((Yval % 2 ^ 32 : Nat) : Int) = (y 0 : Int) := by simp [y]
    rw [hy0]; change _ = _; ring
  have hls_fp1 : ∀ x, listActionFpOpt Yval x frame1Opt =
      x + ((-M * (C62 + (B - 1) * p1)) + (-M * p2 + B ^ 6 * C31) + (-(y 0 : ECDSAAdd.Fp) - B ^ 2 * ((y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp)))) := fun x => by
    simp only [frame1Opt, listActionFpOpt, actionFpOpt, actionFp, Bool.false_eq_true, Bool.not_false, ↓reduceIte, h0_eq, h64_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys01, hys22]
    have h2' : (((Yval % 2 ^ 32 + (Yval / 2 ^ 32) % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 1 : Int) := by simp [y]
    rw [h2']; change _ = _; ring
  have hls_fp2 : ∀ x, listActionFpOpt Yval x frame2Opt =
      x + ((-M * (C62 + (B - 1) * p3)) + ((1 - B ^ 4) * (C64 + (B - 1) * p6)) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp)) - B ^ 3 * (y 3 : ECDSAAdd.Fp))) := fun x => by
    simp only [frame2Opt, listActionFpOpt, actionFpOpt, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h96_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys02, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h6' : (((Yval % 2 ^ 32 + (Yval / 2 ^ 64) % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 2 : Int) := by simp [y]
    rw [h6']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp3 : ∀ x, listActionFpOpt Yval x frame3Opt =
      x + ((M * (C62 + (B - 1) * p4)) + (M * p5 - B ^ 6 * C31) + (-(1 - B ^ 4) * (C64 + (B - 1) * p7)) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp)))) := fun x => by
    simp only [frame3Opt, listActionFpOpt, actionFpOpt, actionFp, foldManyDeltaInt, Bool.false_eq_true, Bool.not_true, ↓reduceIte, add_zero, h0_eq, h64_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys03, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h5' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 : Nat) : Int)) = (y 2 : Int) + (y 3 : Int) := by simp [y]
    have h7' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 : Nat) : Int)) = (y 1 : Int) + (y 3 : Int) := by simp [y]
    have h8' : (((Yval % 2 ^ 32 + Yval / 2 ^ 64 % 2 ^ 32 + (Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32) : Nat) : Int)) = (y 0 : Int) + (y 2 : Int) + ((y 1 : Int) + (y 3 : Int)) := by simp [y]
    rw [h5', h7', h8']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp4 : ∀ x, listActionFpOpt Yval x frame4Opt =
      x + ((-M * (C62 + (B - 1) * p9)) + ((1 - B ^ 2) * (C64 + (B - 1) * p18)) + (-Ylo)) := fun x => by
    simp only [frame4Opt, listActionFpOpt, actionFpOpt, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h64_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYlo, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h18' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) := by simp [y]
    rw [h18']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp5 : ∀ x, listActionFpOpt Yval x frame5Opt =
      x + ((M * (C62 + (B - 1) * p10)) + (M * p11 - B ^ 6 * C31) + (-(1 - B ^ 2) * (C64 + (B - 1) * p19)) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20) + (-(Ylo + Yhi))) := fun x => by
    simp only [frame5Opt, listActionFpOpt, actionFpOpt, foldManyDeltaInt, Bool.false_eq_true, Bool.not_true, ↓reduceIte, add_zero, h0_eq, h64_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYlo, hYhi, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h11' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 : Nat) : Int)) = (y 4 : Int) + (y 5 : Int) := by simp [y]
    have h19' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 : Nat) : Int)) = (y 1 : Int) + (y 5 : Int) := by simp [y]
    have h20' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 + (Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32) : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) + ((y 1 : Int) + (y 5 : Int)) := by simp [y]
    rw [h11', h19', h20']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hls_fp6 : ∀ x, listActionFpOpt Yval x frame6Opt =
      x + ((M * (C62 + (B - 1) * p12)) + (-(1 - B ^ 4) * (C64 + (B - 1) * p15)) + (-(1 - B ^ 2) * (C64 + (B - 1) * p21)) + ((-1) * 1 * p24 + 1 * B * p24) + (-(Ylo + Yhi))) := fun x => by
    simp only [frame6Opt, listActionFpOpt, actionFpOpt, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h128_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYlo, hYhi, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h15' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 : Nat) : Int)) = (y 4 : Int) + (y 6 : Int) := by simp [y]
    have h21' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 : Nat) : Int)) = (y 2 : Int) + (y 6 : Int) := by simp [y]
    have h24' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 + (Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32) : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) := by simp [y]
    rw [h15', h21', h24']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    rw [hc]; ring
  have hylin1_fp : ((frame7YLin1Val Yval : Nat) : ECDSAAdd.Fp) =
      ((y 0 : ECDSAAdd.Fp) + B * ((y 1 : ECDSAAdd.Fp) + B * ((y 2 : ECDSAAdd.Fp) + B * ((y 4 : ECDSAAdd.Fp) + B * ((y 5 : ECDSAAdd.Fp) + B * ((y 7 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp))))))) +
      ((y 4 : ECDSAAdd.Fp) + B * ((y 0 : ECDSAAdd.Fp) + B * ((y 1 : ECDSAAdd.Fp) + B * ((y 3 : ECDSAAdd.Fp) + B * ((y 6 : ECDSAAdd.Fp) + B * ((y 5 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp))))))) +
      B * ((y 7 : ECDSAAdd.Fp) + B * ((y 6 : ECDSAAdd.Fp) + B * ((y 2 : ECDSAAdd.Fp) + B * ((y 3 : ECDSAAdd.Fp) + B * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)))))) := by
    unfold frame7YLin1Val
    dsimp only
    simp only [Nat.cast_add, Nat.cast_mul, h32_eq, y]
  have hylin2_fp : ((frame7YLin2Val secpCPtriOptC7 Yval : Nat) : ECDSAAdd.Fp) =
      ((977 : ECDSAAdd.Fp) * (y 7 : ECDSAAdd.Fp) + D7) +
      B * ((y 5 : ECDSAAdd.Fp) + B * ((y 4 : ECDSAAdd.Fp) + B * ((y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp)))) +
      B ^ 2 * ((y 5 : ECDSAAdd.Fp) + B * ((y 7 : ECDSAAdd.Fp) + B * (y 4 : ECDSAAdd.Fp))) := by
    unfold frame7YLin2Val
    dsimp only
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h32_eq, h64_eq, y, D7]
  have hls_fp7 : ∀ x, listActionFpOpt Yval x frame7Opt =
      x + ((-M * (C62 + (B - 1) * p13)) + (-M * p14 + B ^ 6 * C31) + ((1 - B ^ 4) * (C64 + (B - 1) * p16)) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) + ((1 - B ^ 2) * (C64 + (B - 1) * p22)) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) + (-p26) + (-Ylo - B * Ylo - Yhi - B ^ 2 * ((y 5 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp) + B ^ 2 * (y 7 : ECDSAAdd.Fp)) - B ^ 2 * (y 4 : ECDSAAdd.Fp) - B ^ 4 * ((y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp)) - B ^ 3 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 6 * (y 7 : ECDSAAdd.Fp) - B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp)) - B ^ 5 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 7 * (y 6 : ECDSAAdd.Fp) - B ^ 8 * (y 7 : ECDSAAdd.Fp) - D7)) := fun x => by
    simp only [frame7Opt, listActionFpOpt, actionFpOpt, actionFp, foldManyDeltaInt, Bool.false_eq_true, Bool.not_false, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h128_eq, h224_eq, hsum8, hylin1_fp, hylin2_fp, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one, hB_cast]
    have h14' : (((Yval / 2 ^ 192 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 6 : Int) + (y 7 : Int) := by simp [y]
    have h16' : (((Yval / 2 ^ 160 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 5 : Int) + (y 7 : Int) := by simp [y]
    have h17' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 + (Yval / 2 ^ 160 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32) : Nat) : Int)) = (y 4 : Int) + (y 6 : Int) + ((y 5 : Int) + (y 7 : Int)) := by simp [y]
    have h22' : (((Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 3 : Int) + (y 7 : Int) := by simp [y]
    have h23' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 + (Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32) : Nat) : Int)) = (y 2 : Int) + (y 6 : Int) + ((y 3 : Int) + (y 7 : Int)) := by simp [y]
    have h25' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 + (Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32) : Nat) : Int)) = (y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int)) := by simp [y]
    rw [h14', h16', h17', h22', h23', h25']; change _ = _
    have hc : (2 * ((2 : ECDSAAdd.Fp) ^ 64 - 1)) = C64 := by dsimp only [C64]; push_cast; ring
    have hy6_eq : (((Yval / 2 ^ (32 * 6)) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) = (y 6 : ECDSAAdd.Fp) := rfl
    rw [hc, hy6_eq]
    dsimp only [Ylo, Yhi]
    linear_combination -(y 7 : ECDSAAdd.Fp) * hB8_eq
  have hsched : listActionFpOpt Yval v0 secpSqcScheduleOpt =
      v0 + (
        (M * (C62 + (B - 1) * p0) + (y 0 : ECDSAAdd.Fp) + D0) +
        B * ((-M * (C62 + (B - 1) * p1)) + (-M * p2 + B ^ 6 * C31) + (-(y 0 : ECDSAAdd.Fp) - B ^ 2 * ((y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp)))) +
        B ^ 2 * ((-M * (C62 + (B - 1) * p3)) + ((1 - B ^ 4) * (C64 + (B - 1) * p6)) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp)) - B ^ 3 * (y 3 : ECDSAAdd.Fp))) +
        B ^ 3 * ((M * (C62 + (B - 1) * p4)) + (M * p5 - B ^ 6 * C31) + (-(1 - B ^ 4) * (C64 + (B - 1) * p7)) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp)))) +
        B ^ 4 * ((-M * (C62 + (B - 1) * p9)) + ((1 - B ^ 2) * (C64 + (B - 1) * p18)) + (-Ylo)) +
        B ^ 5 * ((M * (C62 + (B - 1) * p10)) + (M * p11 - B ^ 6 * C31) + (-(1 - B ^ 2) * (C64 + (B - 1) * p19)) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20) + (-(Ylo + Yhi))) +
        B ^ 6 * ((M * (C62 + (B - 1) * p12)) + (-(1 - B ^ 4) * (C64 + (B - 1) * p15)) + (-(1 - B ^ 2) * (C64 + (B - 1) * p21)) + ((-1) * 1 * p24 + 1 * B * p24) + (-(Ylo + Yhi))) +
        B ^ 7 * ((-M * (C62 + (B - 1) * p13)) + (-M * p14 + B ^ 6 * C31) + ((1 - B ^ 4) * (C64 + (B - 1) * p16)) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) + ((1 - B ^ 2) * (C64 + (B - 1) * p22)) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) + (-p26) + (-Ylo - B * Ylo - Yhi - B ^ 2 * ((y 5 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp) + B ^ 2 * (y 7 : ECDSAAdd.Fp)) - B ^ 2 * (y 4 : ECDSAAdd.Fp) - B ^ 4 * ((y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp)) - B ^ 3 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 6 * (y 7 : ECDSAAdd.Fp) - B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp)) - B ^ 5 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 7 * (y 6 : ECDSAAdd.Fp) - B ^ 8 * (y 7 : ECDSAAdd.Fp) - D7))) := by
    unfold secpSqcScheduleOpt
    simp only [listActionFpOpt_append, hls_fp0, hls_fp1, hls_fp2, hls_fp3, hls_fp4, hls_fp5, hls_fp6, hls_fp7, hredc2, hredc14]
    exact hscale _ _ _ _ _ _ _ _
  rw [hsched, secp_poly_identity_opt B C31 C62 C64 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)
      p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 D0 D7]
  simp only [k2PtriGen, diagLimbs, geomSum0, List.take, List.drop, List.zipWith,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero, Int.cast_one] at hkar_fp
  have hY_eq : Ylo + B ^ 4 * Yhi = (Yval : ECDSAAdd.Fp) := by rw [hY_full, hYlo, hYhi]
  rw [hB_cast] at hkar_fp
  rw [hY_eq, hD_fp, hextra_fp, hextraL2_fp]
  linear_combination -hkar_fp

/-- Top-level Wave 1 `SQC_STRK` squarer: computes `view ← (view - yReg^2) mod p` using `pool` (`≥ 790` clean wires)
    in `29,271 + 141 * g` Toffolis (`32,937` at `g = 26`, `-719` Tof/win vs `33,656`) with `badMult = 142 ≤ 158`. -/
def sqcStrkCoreSubOpt (g : Nat) (yReg view pool : List Wire) : Program :=
  runActionsOptProg g yReg (view, pool) secpSqcScheduleOpt

def GoodSqcStrkOpt (g Yval : Nat) (v : ECDSAAdd.Fp) : Prop :=
  listActionGoodOpt g Yval v secpSqcScheduleOpt

theorem sqcStrkCoreSubOpt_counts (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 789 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    toffoliCount (sqcStrkCoreSubOpt g yReg view pool) = 29271 + 141 * g ∧
    measurementCount (sqcStrkCoreSubOpt g yReg view pool) = 29271 + 141 * g := by
  have h := runActionsOpt_counts g hg hg26 yReg hy secpSqcScheduleOpt (view, pool) hv hp hnd (secpSqcScheduleOpt_valid g hg hg26)
  rw [secpSqcScheduleOpt_tof g hg, secpSqcScheduleOpt_meas g hg] at h; exact h

theorem sqcStrkCoreSubOpt_props (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 789 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (sqcStrkCoreSubOpt g yReg view pool) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (sqcStrkCoreSubOpt g yReg view pool) ∧
    gateSlots (sqcStrkCoreSubOpt g yReg view pool) ≤ 2600000 := by
  have h := runActionsOpt_props g hg hg26 yReg hy secpSqcScheduleOpt (view, pool) hv hp hnd (secpSqcScheduleOpt_valid g hg hg26)
  exact ⟨h.1, h.2.1, h.2.2.trans (secpSqcScheduleOpt_slots g hg26)⟩

theorem sqcStrkCoreSubOpt_correct (g : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 789 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup)
    (s : State) (mBits : List Bool)
    (hp0 : ∀ u ∈ pool, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodSqcStrkOpt g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (sqcStrkCoreSubOpt g yReg view pool) mBits s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis =
      (((regValue view s.basis : Nat) : ECDSAAdd.Fp) - ((regValue yReg s.basis : Nat) : ECDSAAdd.Fp) * ((regValue yReg s.basis : Nat) : ECDSAAdd.Fp)).val := by
  have h := runActionsOpt_correct g hg hg26 yReg hy secpSqcScheduleOpt (view, pool) hv hp hnd (secpSqcScheduleOpt_valid g hg hg26) s mBits hp0 hv_lt hgood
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

theorem goodSqcStrkOpt_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg26 : g ≤ 26) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodSqcStrkOpt g Yval v)).card ≤ 142 * 2 ^ (256 - g) := by
  unfold GoodSqcStrkOpt
  have h := runActionsOpt_bad_card g Yval hg hg26 secpSqcScheduleOpt (secpSqcScheduleOpt_valid g hg hg26)
  have hb := secpSqcScheduleOpt_b2Units
  have hpow : 512 * 2 ^ 221 ≤ 2 ^ (256 - g) := by
    rw [show (512 : Nat) = 2 ^ 9 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : listActionB2UnitsOpt secpSqcScheduleOpt * 2 ^ 221 ≤ 2 ^ (256 - g) :=
    (Nat.mul_le_mul_right _ hb).trans hpow
  rw [secpSqcScheduleOpt_badMult] at h
  omega

end
end ShorECDLP.Entrant.SQCSTRKOpt
