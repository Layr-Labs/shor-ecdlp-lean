import ShorECDLP.Submission.Entrant.PMFusedWalk

set_option Elab.async false

namespace ShorECDLP.Entrant.PMFusedWalk
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines ECDSAAdd.Frontier
open MappedCompressed ECDSAAdd.Secp256k1 DirectSkywalk
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
open ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.Env460Walk
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-!
WR 2A Part 1: Hybrid Cuccaro + Gidney Exact Adders (`addInPlaceHybrid`, `receiverAddHybrid`)
for `narrowSignedRecordHybrid` / `narrowReceiverHybrid` and `envTickFHybrid` / `envTickRHybrid`.

Saves `d` carry wires at a cost of `+d` Toffolis and `-d` measurements, with ZERO extra failure
probability and BIT-FOR-BIT IDENTICAL action on all non-carry wires!
-/

namespace WR2AHybrid
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Cuccaro MAJ gate: `(cin, b, a) ↦ (cin ^^ a, b ^^ a, MAJ(a, b, cin))` (`1` Toffoli, `0` Meas, `0` ancillas). -/
def cuccaroMAJ (cin b a : Wire) : Program :=
  [Instr.CX a b, Instr.CX a cin, Instr.CCX cin b a]

/-- Cuccaro UMA gate: `(cin ^^ a, b ^^ a, MAJ(a, b, cin)) ↦ (cin, a ^^ b ^^ cin, a)` (`1` Toffoli, `0` Meas, `0` ancillas). -/
def cuccaroUMA (cin b a : Wire) : Program :=
  [Instr.CCX cin b a, Instr.CX a cin, Instr.CX cin b]

theorem cuccaroMAJ_counts (cin b a : Wire) :
    toffoliCount (cuccaroMAJ cin b a) = 1 ∧ measurementCount (cuccaroMAJ cin b a) = 0 := ⟨rfl, rfl⟩

theorem cuccaroUMA_counts (cin b a : Wire) :
    toffoliCount (cuccaroUMA cin b a) = 1 ∧ measurementCount (cuccaroUMA cin b a) = 0 := ⟨rfl, rfl⟩

theorem cuccaroMAJ_slots (cin b a : Wire) :
    ECDSAAdd.Challenge.gateSlots (cuccaroMAJ cin b a) = 3 := rfl

theorem cuccaroUMA_slots (cin b a : Wire) :
    ECDSAAdd.Challenge.gateSlots (cuccaroUMA cin b a) = 3 := rfl

theorem cuccaroMAJ_wires (cin b a : Wire) :
    ECDSAAdd.wires (cuccaroMAJ cin b a) ⊆ ({cin, b, a} : Finset Wire) := by
  intro w hw; simp [cuccaroMAJ, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto

theorem cuccaroUMA_wires (cin b a : Wire) :
    ECDSAAdd.wires (cuccaroUMA cin b a) ⊆ ({cin, b, a} : Finset Wire) := by
  intro w hw; simp [cuccaroUMA, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto

theorem cuccaroMAJ_physical (cin b a : Wire) (hnd : [cin, b, a].Nodup) :
    GatePhysical (cuccaroMAJ cin b a) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hcb, hca⟩, hba⟩ := hnd
  simp [cuccaroMAJ, GatePhysical, RecordedQuantum.PhysicalInstr, ProperGate, hcb, hca, hba, Ne.symm hcb, Ne.symm hca, Ne.symm hba]

theorem cuccaroUMA_physical (cin b a : Wire) (hnd : [cin, b, a].Nodup) :
    GatePhysical (cuccaroUMA cin b a) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hcb, hca⟩, hba⟩ := hnd
  simp [cuccaroUMA, GatePhysical, RecordedQuantum.PhysicalInstr, ProperGate, hcb, hca, hba, Ne.symm hcb, Ne.symm hca, Ne.symm hba]

theorem cuccaroMAJ_correct (cin b a : Wire) (hnd : [cin, b, a].Nodup) (s : State) (m : List Bool) :
    run (cuccaroMAJ cin b a) m s =
      ⟨s.phase,
        writeBit (writeBit (writeBit s.basis b (s.basis b ^^ s.basis a))
          cin (s.basis cin ^^ s.basis a))
          a (carryBit (s.basis a) (s.basis b) (s.basis cin))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hcb, hca⟩, hba⟩ := hnd
  have hbc : b ≠ cin := Ne.symm hcb
  have hac : a ≠ cin := Ne.symm hca
  have hab : a ≠ b := Ne.symm hba
  simp only [cuccaroMAJ, run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases hwc : w = cin <;> by_cases hwb : w = b <;> by_cases hwa : w = a <;>
    simp_all [writeBit, Function.update, carryBit]
  all_goals cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> simp_all

theorem cuccaroUMA_correct (cin b a : Wire) (hnd : [cin, b, a].Nodup)
    (vA vB vC : Bool) (s : State) (m : List Bool)
    (hc : s.basis cin = (vC ^^ vA)) (hb : s.basis b = (vB ^^ vA))
    (ha : s.basis a = carryBit vA vB vC) :
    run (cuccaroUMA cin b a) m s =
      ⟨s.phase,
        writeBit (writeBit (writeBit s.basis a vA) cin vC) b (vA ^^ vB ^^ vC)⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hcb, hca⟩, hba⟩ := hnd
  have hbc : b ≠ cin := Ne.symm hcb
  have hac : a ≠ cin := Ne.symm hca
  have hab : a ≠ b := Ne.symm hba
  simp only [cuccaroUMA, run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases hwc : w = cin <;> by_cases hwb : w = b <;> by_cases hwa : w = a <;>
    simp_all [writeBit, Function.update, carryBit]
  all_goals cases vA <;> cases vB <;> cases vC <;> simp_all

/-- Hybrid Cuccaro (bottom `d` bits, `0` carries, `+d` Tof) + Gidney (`n - d` top bits, `n - 1 - d` carries)
    in-place adder: `y ← (x + y + cin) mod 2^n`, restoring `x`, `cin`, and `carry` (`0`)! -/
def addInPlaceHybrid : Nat → List Wire → List Wire → List Wire → Wire → Program
  | 0, x, y, carry, cin => addInPlace x y carry cin
  | d + 1, a :: (a' :: as), b :: (b' :: bs), carry, cin =>
      cuccaroMAJ cin b a ++ addInPlaceHybrid d (a' :: as) (b' :: bs) carry a ++ cuccaroUMA cin b a
  | _ + 1, x, y, carry, cin => addInPlace x y carry cin

/-- Hybrid Cuccaro + `receiverAdd` reverse adder (`d` fewer carry wires, `+d` Tof, exact round-trip!). -/
def receiverAddHybrid : Nat → List Wire → List Wire → List Wire → Wire → Program
  | 0, x, y, carry, cin => receiverAdd x y carry cin
  | d + 1, a :: (a' :: as), b :: (b' :: bs), carry, cin =>
      cuccaroMAJ cin b a ++ receiverAddHybrid d (a' :: as) (b' :: bs) carry a ++ cuccaroUMA cin b a
  | _ + 1, x, y, carry, cin => receiverAdd x y carry cin

theorem addInPlaceHybrid_counts (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      x.length = y.length → d + 1 ≤ y.length → carry.length + 1 + d = y.length →
      toffoliCount (addInPlaceHybrid d x y carry cin) = (y.length - 1) + d ∧
      measurementCount (addInPlaceHybrid d x y carry cin) = (y.length - 1) - d := by
  induction d with
  | zero =>
    intro x y carry cin hx _ hc
    simpa [addInPlaceHybrid] using addInPlace_counts x y carry cin hx (by omega)
  | succ d ih =>
    intro x y carry cin hx hd hc
    cases x with
    | nil => simp at hx; omega
    | cons a xs =>
      cases xs with
      | nil => simp at hx; omega
      | cons a' as =>
        cases y with
        | nil => simp at hd
        | cons b ys =>
          cases ys with
          | nil => simp at hd
          | cons b' bs =>
            have hrec := ih (a' :: as) (b' :: bs) carry a (by simpa using hx) (by simp at hd ⊢; omega) (by simp at hc ⊢; omega)
            simp only [addInPlaceHybrid, toffoliCount_append, measurementCount_append,
              (cuccaroMAJ_counts _ _ _).1, (cuccaroMAJ_counts _ _ _).2,
              (cuccaroUMA_counts _ _ _).1, (cuccaroUMA_counts _ _ _).2, hrec.1, hrec.2, List.length_cons]
            omega

theorem receiverAddHybrid_counts (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      x.length = y.length → d + 2 ≤ y.length → carry.length + 1 + d = y.length →
      toffoliCount (receiverAddHybrid d x y carry cin) = (y.length - 2) + d ∧
      measurementCount (receiverAddHybrid d x y carry cin) = (y.length - 1) - d := by
  induction d with
  | zero =>
    intro x y carry cin hx hd hc
    simpa [receiverAddHybrid] using receiverAdd_counts x y carry cin hx (by omega)
  | succ d ih =>
    intro x y carry cin hx hd hc
    cases x with
    | nil => simp at hx; omega
    | cons a xs =>
      cases xs with
      | nil => simp at hx; omega
      | cons a' as =>
        cases y with
        | nil => simp at hd
        | cons b ys =>
          cases ys with
          | nil => simp at hd
          | cons b' bs =>
            have hrec := ih (a' :: as) (b' :: bs) carry a (by simpa using hx) (by simp at hd ⊢; omega) (by simp at hc ⊢; omega)
            simp only [receiverAddHybrid, toffoliCount_append, measurementCount_append,
              (cuccaroMAJ_counts _ _ _).1, (cuccaroMAJ_counts _ _ _).2,
              (cuccaroUMA_counts _ _ _).1, (cuccaroUMA_counts _ _ _).2, hrec.1, hrec.2, List.length_cons] at hd ⊢
            omega

/-- Exact bit-for-bit functional correctness of `addInPlaceHybrid d`:
    `y ← (x + y + cin) mod 2^n`, phase unchanged, every wire outside `y` unchanged (including `carry` = 0!). -/
theorem addInPlaceHybrid_correct (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      (cin :: (x ++ y ++ carry)).Nodup → x.length = y.length → d + 1 ≤ y.length →
      carry.length + 1 + d = y.length →
      ∀ (s : State) (m : List Bool), (∀ w ∈ carry, s.basis w = false) →
      let res := run (addInPlaceHybrid d x y carry cin) m s
      res.phase = s.phase ∧
      ECDSAAdd.regValue y res.basis = (ECDSAAdd.regValue x s.basis + ECDSAAdd.regValue y s.basis + (s.basis cin).toNat) % 2 ^ y.length ∧
      ∀ q, q ∉ y → res.basis q = s.basis q := by
  induction d with
  | zero =>
    intro x y carry cin hnd hx _ hc s m hcl
    have h0 := addInPlace_correct x y carry cin hnd hx (by omega) s m hcl
    exact ⟨h0.1, h0.2.2, h0.2.1⟩
  | succ d ih =>
    intro x y carry cin hnd hx hd hc s m hcl
    cases x with
    | nil => simp at hx; omega
    | cons a xs =>
      cases xs with
      | nil => simp at hx; omega
      | cons a' as =>
        cases y with
        | nil => simp at hd
        | cons b ys =>
          cases ys with
          | nil => simp at hd
          | cons b' bs =>
            have hcnt := List.nodup_iff_count.mp hnd
            have hnd3 : [cin, b, a].Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.count_cons, List.count_nil, List.count_append] at this ⊢; omega
            have hnd_rec : (a :: ((a' :: as) ++ (b' :: bs) ++ carry)).Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.count_cons, List.count_append] at this ⊢; omega
            have hcb : cin ≠ b := by
              intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
            have hca : cin ≠ a := by
              intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
            have hba : b ≠ a := by
              intro e; subst e; have := hcnt b; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
            have ha_not_ys : a ∉ b' :: bs := fun hm => by
              have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt a
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
            have hb_not_ys : b ∉ b' :: bs := fun hm => by
              have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt b
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
            have hc_not_ys : cin ∉ b' :: bs := fun hm => by
              have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cin
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
            -- Execute cuccaroMAJ, then recursive addInPlaceHybrid, then cuccaroUMA!
            simp only [addInPlaceHybrid, run_append, (cuccaroMAJ_counts _ _ _).2, List.take_zero, List.drop_zero]
            have hmaj := cuccaroMAJ_correct cin b a hnd3 s List.nil
            set s1 := run (cuccaroMAJ cin b a) List.nil s
            have hs1_out (w : Wire) (hwc : w ≠ cin) (hwb : w ≠ b) (hwa : w ≠ a) : s1.basis w = s.basis w := by
              rw [hmaj]; simp [writeBit, hwc, hwb, hwa]
            have hs1_cl : ∀ w ∈ carry, s1.basis w = false := fun w hw => by
              have h1 := List.count_pos_iff.mpr hw
              have hwc : w ≠ cin := fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
              have hwb : w ≠ b := fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
              have hwa : w ≠ a := fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
              rw [hs1_out w hwc hwb hwa, hcl w hw]
            let mc := measurementCount (cuccaroMAJ cin b a ++ addInPlaceHybrid d (a' :: as) (b' :: bs) carry a)
            have hrec := ih (a' :: as) (b' :: bs) carry a hnd_rec (by simpa using hx) (by simp at hd ⊢; omega) (by simp at hc ⊢; omega) s1 (m.take mc) hs1_cl
            set s2 := run (addInPlaceHybrid d (a' :: as) (b' :: bs) carry a) (m.take mc) s1
            have hs1_c : s1.basis cin = (s.basis cin ^^ s.basis a) := by rw [hmaj]; simp [writeBit, hca, hcb]
            have hs1_b : s1.basis b = (s.basis b ^^ s.basis a) := by rw [hmaj]; simp [writeBit, hba, Ne.symm hcb]
            have hs1_a : s1.basis a = carryBit (s.basis a) (s.basis b) (s.basis cin) := by rw [hmaj]; simp [writeBit]
            have hs2_c : s2.basis cin = (s.basis cin ^^ s.basis a) := (hrec.2.2 cin hc_not_ys).trans hs1_c
            have hs2_b : s2.basis b = (s.basis b ^^ s.basis a) := (hrec.2.2 b hb_not_ys).trans hs1_b
            have hs2_a : s2.basis a = carryBit (s.basis a) (s.basis b) (s.basis cin) := (hrec.2.2 a ha_not_ys).trans hs1_a
            have huma := cuccaroUMA_correct cin b a hnd3 (s.basis a) (s.basis b) (s.basis cin) s2 (m.drop mc) hs2_c hs2_b hs2_a
            have hs1_ph : s1.phase = s.phase := by rw [hmaj]
            refine ⟨by rw [huma, hrec.1, hs1_ph], ?_, ?_⟩
            · -- Value arithmetic: bit 0 is (a ^^ b ^^ cin), upper bits are (x' + y' + carryBit a b cin) mod 2^n'
              have hrx' : ECDSAAdd.regValue (a' :: as) s1.basis = ECDSAAdd.regValue (a' :: as) s.basis := by
                apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
                have h1 := List.count_pos_iff.mpr hw
                exact hs1_out w
                  (fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 this; omega)
                  (fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 this; omega)
                  (fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 this; omega)
              have hry' : ECDSAAdd.regValue (b' :: bs) s1.basis = ECDSAAdd.regValue (b' :: bs) s.basis := by
                apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
                have h1 := List.count_pos_iff.mpr hw
                exact hs1_out w
                  (fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 this; omega)
                  (fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 this; omega)
                  (fun e => by subst e; have := hcnt w; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 this; omega)
              have hry_res : ECDSAAdd.regValue (b' :: bs) (run (cuccaroUMA cin b a) (m.drop mc) s2).basis = ECDSAAdd.regValue (b' :: bs) s2.basis := by
                apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
                rw [huma]; simp [writeBit, show w ≠ b from fun e => hb_not_ys (e ▸ hw),
                  show w ≠ cin from fun e => hc_not_ys (e ▸ hw), show w ≠ a from fun e => ha_not_ys (e ▸ hw)]
              have hb_res : (run (cuccaroUMA cin b a) (m.drop mc) s2).basis b = (s.basis a ^^ s.basis b ^^ s.basis cin) := by
                rw [huma]; simp [writeBit]
              have hrv : ∀ (w : Wire) (ws : List Wire) (st : BasisState),
                  ECDSAAdd.regValue (w :: ws) st = (st w).toNat + 2 * ECDSAAdd.regValue ws st := fun w ws st => by
                cases h : st w <;> simp [ECDSAAdd.regValue, h]
              rw [hrv b (b' :: bs), hrv a (a' :: as), hrv b (b' :: bs), hb_res, hry_res, hrec.2.1, hrx', hry', hs1_a]
              have hbit : (s.basis a ^^ s.basis b ^^ s.basis cin).toNat + 2 * (carryBit (s.basis a) (s.basis b) (s.basis cin)).toNat =
                  (s.basis a).toNat + (s.basis b).toNat + (s.basis cin).toNat := by
                cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
              have hmod : ∀ (lo hi N : Nat), lo < 2 → lo + 2 * (hi % N) = (lo + 2 * hi) % (2 * N) := by
                intro lo hi N hlo
                have h1 := Nat.div_add_mod (lo + 2 * hi) (2 * N)
                have h2 := Nat.div_add_mod hi N
                have hdiv : (lo + 2 * hi) / (2 * N) = hi / N := by
                  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt hlo, Nat.zero_add]
                rw [hdiv, Nat.mul_assoc] at h1; omega
              have hlo_lt : (s.basis a ^^ s.basis b ^^ s.basis cin).toNat < 2 := by cases (s.basis a ^^ s.basis b ^^ s.basis cin) <;> decide
              rw [hmod _ _ _ hlo_lt]
              congr 1
              · omega
              · simp [List.length_cons, pow_succ']
            · -- Frame outside `b :: b' :: bs`:
              intro q hq
              have hqb : q ≠ b := fun e => hq (e ▸ List.mem_cons_self)
              have hqys : q ∉ b' :: bs := fun hm => hq (List.mem_cons_of_mem _ hm)
              rw [huma]
              by_cases hqc : q = cin
              · subst q; simp [writeBit, hcb]
              · by_cases hqa : q = a
                · subst q; simp [writeBit, Ne.symm hba, Ne.symm hca]
                · simp only [writeBit, Function.update, dif_neg hqb, dif_neg hqc, dif_neg hqa]
                  exact (hrec.2.2 q hqys).trans (hs1_out q hqc hqb hqa)

end WR2AHybrid

/-! ### Reverse hybrid adder `receiverAddHybrid_eq` and `narrowSignedRecordHybrid` / `narrowReceiverHybrid` -/

namespace WR2AHybrid
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem receiverAddHybrid_eq (d : Nat) :
    ∀ (xlo ylo carry : List Wire) (sx sy cin : Wire),
      (cin :: ((xlo ++ [sx]) ++ (ylo ++ [sy]) ++ carry)).Nodup →
      xlo.length = ylo.length → d + 1 ≤ ylo.length → carry.length + d = ylo.length →
      ∀ (s : State) (m : List Bool), (∀ w ∈ carry, s.basis w = false) →
      (run (addInPlaceHybrid d (xlo ++ [sx]) (ylo ++ [sy]) carry cin) m s).basis sy = s.basis sx →
      run (receiverAddHybrid d (xlo ++ [sx]) (ylo ++ [sy]) carry cin) m s =
        run (addInPlaceHybrid d (xlo ++ [sx]) (ylo ++ [sy]) carry cin) m s := by
  induction d with
  | zero =>
    intro xlo ylo carry sx sy cin hnd hx _ hc s m hcl hs
    exact receiver_eq xlo ylo carry sx sy cin hnd hx (by omega) s m hcl hs
  | succ d ih =>
    intro xlo ylo carry sx sy cin hnd hx hd hc s m hcl hs
    cases ylo with
    | nil => simp at hd
    | cons b ys =>
      cases xlo with
      | nil => simp at hx
      | cons a xs =>
        have hxs_ne : xs ++ [sx] ≠ [] := by simp
        have hys_ne : ys ++ [sy] ≠ [] := by simp
        cases hxs_eq : xs ++ [sx] with
        | nil => exact absurd hxs_eq hxs_ne
        | cons a' as =>
          cases hys_eq : ys ++ [sy] with
          | nil => exact absurd hys_eq hys_ne
          | cons b' bs =>
            have hcnt := List.nodup_iff_count.mp hnd
            have hnd3 : [cin, b, a].Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.cons_append, List.count_cons, List.count_nil, List.count_append] at this ⊢; omega
            have hnd_rec : (a :: ((xs ++ [sx]) ++ (ys ++ [sy]) ++ carry)).Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.cons_append, List.count_cons, List.count_append] at this ⊢; omega
            have hmaj := cuccaroMAJ_correct cin b a hnd3 s List.nil
            set s1 := run (cuccaroMAJ cin b a) List.nil s
            have hs1_out (w : Wire) (hwc : w ≠ cin) (hwb : w ≠ b) (hwa : w ≠ a) : s1.basis w = s.basis w := by
              rw [hmaj]; simp [writeBit, hwc, hwb, hwa]
            have hs1_cl : ∀ w ∈ carry, s1.basis w = false := fun w hw => by
              have h1 := List.count_pos_iff.mpr hw
              exact (hs1_out w
                (fun e => by subst e; have := hcnt w; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
                (fun e => by subst e; have := hcnt w; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
                (fun e => by subst e; have := hcnt w; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)).trans (hcl w hw)
            have hsx_out : s1.basis sx = s.basis sx := by
              have h1 : 0 < (xs ++ [sx]).count sx := List.count_pos_iff.mpr (by simp)
              exact hs1_out sx
                (fun e => by subst e; have := hcnt sx; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
                (fun e => by subst e; have := hcnt sx; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
                (fun e => by subst e; have := hcnt sx; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega)
            have hsy_not3 : sy ≠ cin ∧ sy ≠ b ∧ sy ≠ a := by
              have h1 : 0 < (ys ++ [sy]).count sy := List.count_pos_iff.mpr (by simp)
              refine ⟨fun e => by subst e; have := hcnt sy; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega,
                fun e => by subst e; have := hcnt sy; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega,
                fun e => by subst e; have := hcnt sy; simp only [List.cons_append, List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega⟩
            -- Both programs peel off `cuccaroMAJ cin b a` in front and `cuccaroUMA cin b a` in back!
            simp only [List.cons_append, hxs_eq, hys_eq, receiverAddHybrid, addInPlaceHybrid,
              run_append, measurementCount_append, (cuccaroMAJ_counts _ _ _).2, Nat.zero_add, List.take_zero, List.drop_zero] at hs ⊢
            -- `cuccaroUMA cin b a` preserves `sy`, so `(run addInPlaceHybrid ... s1).basis sy = s.basis sx = s1.basis sx`!
            have hs_rec : (run (addInPlaceHybrid d (xs ++ [sx]) (ys ++ [sy]) carry a)
                (m.take (measurementCount (addInPlaceHybrid d (a' :: as) (b' :: bs) carry a))) s1).basis sy = s1.basis sx := by
              have huma_pres : ∀ st' m', (run (cuccaroUMA cin b a) m' st').basis sy = st'.basis sy := fun st' m' => by
                apply run_preserves_outside; intro hm
                have hw := cuccaroUMA_wires cin b a hm
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact hsy_not3.1 rfl
                · exact hsy_not3.2.1 rfl
                · exact hsy_not3.2.2 rfl
              rw [huma_pres] at hs
              rw [hxs_eq, hys_eq, hsx_out]; exact hs
            have hmc_eq : measurementCount (receiverAddHybrid d (a' :: as) (b' :: bs) carry a) =
                measurementCount (addInPlaceHybrid d (a' :: as) (b' :: bs) carry a) := by
              have h1 := receiverAddHybrid_counts d (a' :: as) (b' :: bs) carry a
                (by rw [← hxs_eq, ← hys_eq]; simp at hx ⊢; omega) (by rw [← hys_eq]; simp at hd ⊢; omega) (by rw [← hys_eq]; simp at hc ⊢; omega)
              have h2 := addInPlaceHybrid_counts d (a' :: as) (b' :: bs) carry a
                (by rw [← hxs_eq, ← hys_eq]; simp at hx ⊢; omega) (by rw [← hys_eq]; simp at hd ⊢; omega) (by rw [← hys_eq]; simp at hc ⊢; omega)
              omega
            rw [hmc_eq]
            have hrec := ih xs ys carry sx sy a hnd_rec (by simp at hx; omega) (by simp at hd; omega) (by simp at hc; omega)
              s1 (m.take (measurementCount (addInPlaceHybrid d (a' :: as) (b' :: bs) carry a))) hs1_cl hs_rec
            rw [hxs_eq, hys_eq] at hrec
            rw [hrec]

/-- Hybrid `signedAdd` with `d` Cuccaro bits (`d` fewer carry wires, `+d` Toffolis). -/
def signedAddHybrid (d : Nat) (q : Wire) (x y carry : List Wire) : Program :=
  signComplement q x ++ addInPlaceHybrid d x y carry q ++ signComplement q x

/-- Hybrid `signedRecord` with `d` Cuccaro bits (`d` fewer carry wires, `+d` Toffolis). -/
def signedRecordHybrid (d : Nat) (sx sy q : Wire) (x y carry : List Wire) : Program :=
  skywalkSignToggle sx sy q ++ signedAddHybrid d q x y carry ++ skywalkSignToggle sx sy q

/-- Hybrid `narrowSignedRecord` with explicit carry list `c` of length `n - 1 - d`. -/
def narrowSignedRecordHybrid (d : Nat) (L : NarrowSignedRecordLayout) (c : List Wire) (n : Nat) : Program :=
  signedRecordHybrid d L.sx L.sy L.q (L.x.take n) (L.y.take n) c ++
    signComplement L.q (L.y.drop n)

/-- Hybrid `receiverSub` with `d` Cuccaro bits (`d` fewer carry wires, `+d` Toffolis). -/
def receiverSubHybrid (d : Nat) (q : Wire) (x y carry : List Wire) : Program :=
  notRegister y ++ signComplement q x ++ receiverAddHybrid d x y carry q ++ signComplement q x ++ notRegister y

/-- Hybrid `receiverUnrecord` with `d` Cuccaro bits (`d` fewer carry wires, `+d` Toffolis). -/
def receiverUnrecordHybrid (d : Nat) (sx sy q : Wire) (x y carry : List Wire) : Program :=
  skywalkSignToggle sx sy q ++ receiverSubHybrid d q x y carry ++ skywalkSignToggle sx sy q

/-- Hybrid `narrowReceiver` with explicit carry list `c` of length `n - 1 - d`. -/
def narrowReceiverHybrid (d : Nat) (L : NarrowSignedRecordLayout) (c : List Wire) (n : Nat) : Program :=
  signComplement L.q (L.y.drop n) ++
    receiverUnrecordHybrid d L.sx L.sy L.q (L.x.take n) (L.y.take n) c

end WR2AHybrid


/-! ### Slots, physicality, and wire support for `addInPlaceHybrid` and `receiverAddHybrid` -/

namespace WR2AHybrid
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem addInPlaceHybrid_slots (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      ECDSAAdd.Challenge.gateSlots (addInPlaceHybrid d x y carry cin) ≤ 12 * x.length := by
  induction d with
  | zero =>
    intro x y carry cin
    simpa [addInPlaceHybrid] using ECDSAAdd.Baselines.addInPlace_gateSlots_le x y carry cin
  | succ d ih =>
    intro x y carry cin
    cases x with
    | nil => simpa [addInPlaceHybrid] using ECDSAAdd.Baselines.addInPlace_gateSlots_le [] y carry cin
    | cons a xs =>
      cases xs with
      | nil => simpa [addInPlaceHybrid] using ECDSAAdd.Baselines.addInPlace_gateSlots_le [a] y carry cin
      | cons a' as =>
        cases y with
        | nil => simpa [addInPlaceHybrid] using ECDSAAdd.Baselines.addInPlace_gateSlots_le (a :: a' :: as) List.nil carry cin
        | cons b ys =>
          cases ys with
          | nil => simpa [addInPlaceHybrid] using ECDSAAdd.Baselines.addInPlace_gateSlots_le (a :: a' :: as) (b :: List.nil) carry cin
          | cons b' bs =>
            have hrec := ih (a' :: as) (b' :: bs) carry a
            simp only [addInPlaceHybrid, ECDSAAdd.Challenge.gateSlots_append, cuccaroMAJ_slots, cuccaroUMA_slots,
              List.length_cons] at hrec ⊢
            omega

theorem receiverAddHybrid_slots (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      x.length = y.length → d + 1 ≤ y.length → carry.length + 1 + d = y.length →
      ECDSAAdd.Challenge.gateSlots (receiverAddHybrid d x y carry cin) ≤ 12 * x.length := by
  induction d with
  | zero =>
    intro x y carry cin hx _ hc
    have h1 := receiverAdd_slots x y carry cin hx (by omega)
    have h2 := ECDSAAdd.Baselines.addInPlace_gateSlots_le x y carry cin
    simpa [receiverAddHybrid] using h1.trans h2
  | succ d ih =>
    intro x y carry cin hx hd hc
    cases x with
    | nil => simp at hx; omega
    | cons a xs =>
      cases xs with
      | nil => simp at hx; omega
      | cons a' as =>
        cases y with
        | nil => simp at hd
        | cons b ys =>
          cases ys with
          | nil => simp at hd
          | cons b' bs =>
            have hrec := ih (a' :: as) (b' :: bs) carry a (by simpa using hx) (by simp at hd ⊢; omega) (by simp at hc ⊢; omega)
            simp only [receiverAddHybrid, ECDSAAdd.Challenge.gateSlots_append, cuccaroMAJ_slots, cuccaroUMA_slots,
              List.length_cons] at hrec ⊢
            omega

theorem addInPlaceHybrid_physical (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      (cin :: (x ++ y ++ carry)).Nodup →
      GatePhysical (addInPlaceHybrid d x y carry cin) := by
  induction d with
  | zero =>
    intro x y carry cin hnd
    simpa [addInPlaceHybrid] using addInPlace_physical x y carry cin hnd
  | succ d ih =>
    intro x y carry cin hnd
    cases x with
    | nil => simpa [addInPlaceHybrid] using addInPlace_physical [] y carry cin hnd
    | cons a xs =>
      cases xs with
      | nil => simpa [addInPlaceHybrid] using addInPlace_physical [a] y carry cin hnd
      | cons a' as =>
        cases y with
        | nil => simpa [addInPlaceHybrid] using addInPlace_physical (a :: a' :: as) List.nil carry cin hnd
        | cons b ys =>
          cases ys with
          | nil => simpa [addInPlaceHybrid] using addInPlace_physical (a :: a' :: as) (b :: List.nil) carry cin hnd
          | cons b' bs =>
            have hcnt := List.nodup_iff_count.mp hnd
            have hnd3 : [cin, b, a].Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.count_cons, List.count_nil, List.count_append] at this ⊢; omega
            have hnd_rec : (a :: ((a' :: as) ++ (b' :: bs) ++ carry)).Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.count_cons, List.count_append] at this ⊢; omega
            simp only [addInPlaceHybrid, gatePhysical_append]
            exact ⟨⟨cuccaroMAJ_physical cin b a hnd3, ih _ _ _ _ hnd_rec⟩, cuccaroUMA_physical cin b a hnd3⟩

theorem receiverAddHybrid_physical (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      (cin :: (x ++ y ++ carry)).Nodup →
      GatePhysical (receiverAddHybrid d x y carry cin) := by
  induction d with
  | zero =>
    intro x y carry cin hnd
    simpa [receiverAddHybrid] using receiverAdd_physical x y carry cin hnd
  | succ d ih =>
    intro x y carry cin hnd
    cases x with
    | nil => simpa [receiverAddHybrid] using receiverAdd_physical [] y carry cin hnd
    | cons a xs =>
      cases xs with
      | nil => simpa [receiverAddHybrid] using receiverAdd_physical [a] y carry cin hnd
      | cons a' as =>
        cases y with
        | nil => simpa [receiverAddHybrid] using receiverAdd_physical (a :: a' :: as) List.nil carry cin hnd
        | cons b ys =>
          cases ys with
          | nil => simpa [receiverAddHybrid] using receiverAdd_physical (a :: a' :: as) (b :: List.nil) carry cin hnd
          | cons b' bs =>
            have hcnt := List.nodup_iff_count.mp hnd
            have hnd3 : [cin, b, a].Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.count_cons, List.count_nil, List.count_append] at this ⊢; omega
            have hnd_rec : (a :: ((a' :: as) ++ (b' :: bs) ++ carry)).Nodup := by
              apply List.nodup_iff_count.mpr; intro w; have := hcnt w
              simp only [List.count_cons, List.count_append] at this ⊢; omega
            simp only [receiverAddHybrid, gatePhysical_append]
            exact ⟨⟨cuccaroMAJ_physical cin b a hnd3, ih _ _ _ _ hnd_rec⟩, cuccaroUMA_physical cin b a hnd3⟩

private theorem addInPlace_wires_subset :
    ∀ (y x carry : List Wire) (cin : Wire),
      ECDSAAdd.wires (addInPlace x y carry cin) ⊆ (cin :: (x ++ y ++ carry)).toFinset
  | [], _, _, _ => by intro w hw; simp [addInPlace, ECDSAAdd.wires] at hw
  | [b], [a], _, cin => by intro w hw; simp [addInPlace, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto
  | [b], [], _, _ => by intro w hw; simp [addInPlace, ECDSAAdd.wires] at hw
  | [b], _ :: _ :: _, _, _ => by intro w hw; simp [addInPlace, ECDSAAdd.wires] at hw
  | b :: b' :: bs, a :: a' :: as, c :: cs, cin => by
    intro w hw
    have ih := addInPlace_wires_subset (b' :: bs) (a' :: as) cs c
    have hm : ECDSAAdd.wires (majority a b cin c) = {a, b, cin, c} := by
      ext u; simp [majority, ECDSAAdd.wires, Instr.wires]; tauto
    simp only [addInPlace, ECDSAAdd.wires_append, hm, eraseCarry_wires, Finset.mem_union] at hw
    rcases hw with (((h | h) | h) | h)
    · simp at h ⊢; tauto
    · have := ih h; simp at this ⊢; tauto
    · simp at h ⊢; tauto
    · simp [ECDSAAdd.wires, Instr.wires] at h ⊢; tauto
  | _ :: _ :: _, [], _, _ => by intro w hw; simp [addInPlace, ECDSAAdd.wires] at hw
  | _ :: _ :: _, [_], _, _ => by intro w hw; simp [addInPlace, ECDSAAdd.wires] at hw
  | _ :: _ :: _, _ :: _ :: _, [], _ => by intro w hw; simp [addInPlace, ECDSAAdd.wires] at hw

theorem addInPlaceHybrid_wires (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      ECDSAAdd.wires (addInPlaceHybrid d x y carry cin) ⊆ (cin :: (x ++ y ++ carry)).toFinset := by
  induction d with
  | zero =>
    intro x y carry cin
    simpa [addInPlaceHybrid] using addInPlace_wires_subset y x carry cin
  | succ d ih =>
    intro x y carry cin
    cases x with
    | nil => simpa [addInPlaceHybrid] using addInPlace_wires_subset y List.nil carry cin
    | cons a xs =>
      cases xs with
      | nil => simpa [addInPlaceHybrid] using addInPlace_wires_subset y (a :: List.nil) carry cin
      | cons a' as =>
        cases y with
        | nil => simpa [addInPlaceHybrid] using addInPlace_wires_subset List.nil (a :: a' :: as) carry cin
        | cons b ys =>
          cases ys with
          | nil => simpa [addInPlaceHybrid] using addInPlace_wires_subset (b :: List.nil) (a :: a' :: as) carry cin
          | cons b' bs =>
            intro w hw
            simp only [addInPlaceHybrid, ECDSAAdd.wires_append, Finset.mem_union] at hw
            rcases hw with (h | h) | h
            · have hm := cuccaroMAJ_wires cin b a h; simp at hm ⊢; tauto
            · have hm := ih (a' :: as) (b' :: bs) carry a h; simp at hm ⊢; tauto
            · have hm := cuccaroUMA_wires cin b a h; simp at hm ⊢; tauto

theorem receiverAddHybrid_wires (d : Nat) :
    ∀ (x y carry : List Wire) (cin : Wire),
      x.length = y.length → d + 1 ≤ y.length → carry.length + 1 + d = y.length →
      ECDSAAdd.wires (receiverAddHybrid d x y carry cin) ⊆ (cin :: (x ++ y ++ carry)).toFinset := by
  induction d with
  | zero =>
    intro x y carry cin hx _ hc
    simpa [receiverAddHybrid] using receiverAdd_support x y carry cin hx (by omega)
  | succ d ih =>
    intro x y carry cin hx hd hc
    cases x with
    | nil => simp at hx; omega
    | cons a xs =>
      cases xs with
      | nil => simp at hx; omega
      | cons a' as =>
        cases y with
        | nil => simp at hd
        | cons b ys =>
          cases ys with
          | nil => simp at hd
          | cons b' bs =>
            intro w hw
            simp only [receiverAddHybrid, ECDSAAdd.wires_append, Finset.mem_union] at hw
            rcases hw with (h | h) | h
            · have hm := cuccaroMAJ_wires cin b a h; simp at hm ⊢; tauto
            · have hm := ih (a' :: as) (b' :: bs) carry a (by simpa using hx) (by simp at hd ⊢; omega) (by simp at hc ⊢; omega) h
              simp at hm ⊢; tauto
            · have hm := cuccaroUMA_wires cin b a h; simp at hm ⊢; tauto

end WR2AHybrid

end
end ShorECDLP.Entrant.PMFusedWalk
