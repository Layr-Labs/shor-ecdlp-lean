import ShorECDLP.Submission.Entrant.First20Signed
import ShorECDLP.Submission.Entrant.SkyMath
import ShorECDLP.Submission.Entrant.CornerWire

set_option Elab.async false

section MainPreSection
/-! Final assembly and top-level entrant certificate for `ShorECDLP.Entrant`:
- First window (`First20Signed.program`): signed 20-bit 4-pass SelectSwap loader with
  `added (program start) = 194,136 + ECDSAAdd.toffoliCount negYNorm ≤ 194,391` Toffolis
  (`First20Signed.program_added_eq`, `First20Signed.program_added`) and `194,405` measurement records,
  plus `56` T-model gates for the window prefix (`4 * 194,391 + 56` in `leftTCountMeta25Cat`),
  compiled inside `List.range 1604`.
- Body windows (`leftWins25Cat`, `rightWins25Cat`): dynamically enveloped schedules compiled via
  `GenericW` (`compact1608` / `compact1607Low` wire compaction inside `List.range 1604`) with
  `exact_trimmed_tCount25Cat = 208,127,464` (`leftTCountMeta25Cat` + `rightTCountMeta25Cat`).
- Exported readout layout (`rawLayout25Cat`): `offsets14` pairing `Readout5.wordAt5` on the left axis
  and `Readout6.wordAt6` on the right axis.
- Exported certificate (`ShorECDLP.Entrant.certificate`):
  `bounds := ⟨1604, 208127465, 99000000⟩` (`Q × T = 333,836,453,860`). -/


namespace ShorECDLP.Entrant.Mixed
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section

theorem branchCoeff_amplitude' (dir : PhaseDir) (ws : List Wire)
    (hws : ws.Nodup) (prior bs : List Bool) (s : BasisState) :
    fourierBranchCoeff dir ws prior bs s = fourierBitAmplitude dir (ws.map s) prior bs := by
  induction ws generalizing prior bs s with
  | nil => cases bs <;> rfl
  | cons w ws ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [fourierBranchCoeff, List.map_cons, fourierBitAmplitude]
      rw [ih (List.nodup_cons.mp hws).2]
      have hm : ws.map (s[w ↦ false]) = ws.map s := by
        apply List.map_congr_left
        intro v hv
        have hvw : v ≠ w := by intro he; subst v; exact (List.nodup_cons.mp hws).1 hv
        simp [upd, hvw]
      rw [hm]

theorem lmap_ket' (f : BasisState → BasisState) (s : BasisState) :
    Finsupp.lmapDomain ℂ ℂ f (ket s) = ket (f s) := by
  simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end
end ShorECDLP.Entrant.Mixed

namespace ShorECDLP.Entrant.Width16Schedule
open Quantum Challenge Secp256k1 Single Single.Distribution
open Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem odd_scalar_ne_zero (P : Point) (hr : order • P = 0) (hp : P ≠ 0)
    (exponent a : Nat) (ha : 2*a+1 < order) : oddScalar exponent a • P ≠ 0 := by
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have ho : addOrderOf P = order := addOrderOf_eq_prime hr hp
  have hs : 0 < 2*a+1 := by omega
  have horder : 2 < order := by norm_num [order]
  have hh : 0 < halfOrder ∧ halfOrder < order := by dsimp [Single.halfOrder]; omega
  have hodd : ¬ order ∣ 2*a+1 := fun h => (Nat.le_of_dvd hs h).not_gt ha
  have hhalf : ¬ order ∣ halfOrder := fun h => (Nat.le_of_dvd hh.1 h).not_gt hh.2
  have htwo : ¬ order ∣ 2 := by
    intro h
    have hl : 2 < order := by norm_num [order]
    exact (Nat.le_of_dvd (by decide +kernel : 0 < 2) h).not_gt hl
  intro hz
  have he : ((2*a+1)*2^exponent*halfOrder) • P = 0 := by simpa only [oddScalar] using hz
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [ho] at hd
  rcases order_prime.dvd_mul.mp hd with hd | hd
  · rcases order_prime.dvd_mul.mp hd with hd | hd
    · exact hodd hd
    · exact htwo (order_prime.dvd_of_dvd_pow hd)
  · exact hhalf hd


def increment (P : Point) (width exponent v : Nat) : Point :=
  ((2*(v:Int)-(2:Int)^width+1):Int) • ((halfOrder*2^exponent) • P)

theorem increment_offset (P : Point) (hr : order • P = 0)
    (width exponent v : Nat) (hw : width = 16 ∨ width = 17) :
    increment P width exponent v + offsetScalar width exponent • P = (v*2^exponent) • P := by
  have hh : halfOrder ≤ 2^(width-1)+order := by
    have hl : halfOrder ≤ order := by
      have horder : 0 < order := by norm_num [order]
      dsimp [Single.halfOrder]
      omega
    exact hl.trans (Nat.le_add_left _ _)
  have he : (2^(width-1)+order-halfOrder) • P + halfOrder • P = 2^(width-1) • P := by
    rw [← add_nsmul, Nat.sub_add_cancel hh, add_nsmul, hr, add_zero]
  have hoff : offsetScalar width exponent • P =
      2^(width-1) • (2^exponent • P) - (halfOrder*2^exponent) • P := by
    unfold offsetScalar
    rw [mul_smul, smul_comm (2^(width-1)+order-halfOrder) (2^exponent),
      eq_sub_iff_add_eq.mpr he, nsmul_sub]
    simp only [mul_smul]
    rw [smul_comm (2^exponent) (2^(width-1)), smul_comm (2^exponent) halfOrder]
  let H := (halfOrder*2^exponent) • P
  have hd : H+H = 2^exponent • P := by
    change (halfOrder*2^exponent) • P + (halfOrder*2^exponent) • P = _
    rw [mul_smul, smul_comm halfOrder (2^exponent), ← nsmul_add]
    exact congrArg (fun R : Point => 2^exponent • R)
      (signedWindowHalfPoint_double P order (by decide +kernel) hr)
  have hp : (2:Int)^width = 2*(2^(width-1):Nat) := by rcases hw with rfl | rfl <;> norm_num
  have hcalc : ((2*(v:Int)-(2:Int)^width+1) • H) +
      (2^(width-1) • (H+H)-H) = v • (H+H) := by rw [hp]; module
  change ((2*(v:Int)-(2:Int)^width+1) • H) + _ = _
  rw [hoff]
  simp only [hd] at hcalc
  exact hcalc.trans (mul_smul v (2^exponent) P).symm

theorem increment_offset_ge1 (P : Point) (hr : order • P = 0)
    (width exponent v : Nat) (hw : 1 ≤ width) :
    increment P width exponent v + offsetScalar width exponent • P = (v * 2 ^ exponent) • P := by
  have hh : halfOrder ≤ 2 ^ (width - 1) + order := by
    have hl : halfOrder ≤ order := by
      have horder : 0 < order := by norm_num [order]
      dsimp [Single.halfOrder]
      omega
    exact hl.trans (Nat.le_add_left _ _)
  have he : (2 ^ (width - 1) + order - halfOrder) • P + halfOrder • P = 2 ^ (width - 1) • P := by
    rw [← add_nsmul, Nat.sub_add_cancel hh, add_nsmul, hr, add_zero]
  have hoff : offsetScalar width exponent • P =
      2 ^ (width - 1) • (2 ^ exponent • P) - (halfOrder * 2 ^ exponent) • P := by
    unfold offsetScalar
    rw [mul_smul, smul_comm (2 ^ (width - 1) + order - halfOrder) (2 ^ exponent),
      eq_sub_iff_add_eq.mpr he, nsmul_sub]
    simp only [mul_smul]
    rw [smul_comm (2 ^ exponent) (2 ^ (width - 1)), smul_comm (2 ^ exponent) halfOrder]
  let H := (halfOrder * 2 ^ exponent) • P
  have hd : H + H = 2 ^ exponent • P := by
    change (halfOrder * 2 ^ exponent) • P + (halfOrder * 2 ^ exponent) • P = _
    rw [mul_smul, smul_comm halfOrder (2 ^ exponent), ← nsmul_add]
    exact congrArg (fun R : Point => 2 ^ exponent • R)
      (signedWindowHalfPoint_double P order (by decide +kernel) hr)
  have hp_nat : 2 ^ width = 2 * 2 ^ (width - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hw]
  have hp : (2 : Int) ^ width = 2 * (2 ^ (width - 1) : Nat) := by
    exact_mod_cast hp_nat
  have hcalc : ((2 * (v : Int) - (2 : Int) ^ width + 1) • H) +
      (2 ^ (width - 1) • (H + H) - H) = v • (H + H) := by rw [hp]; module
  change ((2 * (v : Int) - (2 : Int) ^ width + 1) • H) + _ = _
  rw [hoff]
  simp only [hd] at hcalc
  exact hcalc.trans (mul_smul v (2 ^ exponent) P).symm

end
end ShorECDLP.Entrant.Width16Schedule

namespace ShorECDLP.Entrant.Width16Schedule.Specialization
open ShorECDLP.Challenge ShorECDLP.Quantum ShorECDLP.Secp256k1

def specializeGate {n m : Nat} (classify : ConstantBit n → Bool ⊕ ConstantBit m)
    (zero : ConstantBit m) : TemplateGate n → TemplateGate m
  | .literal g => .literal g
  | .whenBit r v g =>
      match classify r with
      | .inl b => if b = v then .literal g else .whenBit zero true g
      | .inr r' => .whenBit r' v g

def specialize {n m s e : Nat} (classify : ConstantBit n → Bool ⊕ ConstantBit m)
    (zero : ConstantBit m) : Straight n s e → Straight m s e
  | .done => .done
  | .gate g p => .gate (specializeGate classify zero g) (specialize classify zero p)
  | .recordGate i v g p => .recordGate i v g (specialize classify zero p)
  | .measure w p => .measure w (specialize classify zero p)

theorem specializeGate_instantiate {n m : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (old : ConstantBit n → Bool) (fresh : ConstantBit m → Bool)
    (hz : fresh zero = false)
    (agree : ∀ r, old r = (classify r).elim id fresh) (g : TemplateGate n) :
    (specializeGate classify zero g).instantiate fresh = g.instantiate old := by
  cases g with
  | literal g => rfl
  | whenBit r v g =>
    have hr := agree r
    cases hc : classify r with
    | inl b =>
      simp only [hc, Sum.elim_inl, id_eq] at hr
      by_cases h : b = v <;> simp [specializeGate, hc, TemplateGate.instantiate, hr, hz, h]
    | inr r' =>
      simp only [hc, Sum.elim_inr] at hr
      simp [specializeGate, hc, TemplateGate.instantiate, hr]

theorem specialize_instantiate {n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (old : ConstantBit n → Bool) (fresh : ConstantBit m → Bool)
    (hz : fresh zero = false)
    (agree : ∀ r, old r = (classify r).elim id fresh)
    (p : Straight n s e) (history : Fin s → Bool) :
    (specialize classify zero p).instantiate fresh history = p.instantiate old history := by
  induction p with
  | done => rfl
  | gate g p ih =>
    simp only [specialize, Straight.instantiate,
      specializeGate_instantiate classify zero old fresh hz agree, ih]
  | recordGate i v g p ih => simp only [specialize, Straight.instantiate, ih]
  | measure w p ih => simp only [specialize, Straight.instantiate, ih]

theorem specializeGate_wellFormed {n m : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (g : TemplateGate n) :
    (specializeGate classify zero g).WellFormed = g.WellFormed := by
  cases g with
  | literal g => rfl
  | whenBit r v g =>
    cases hc : classify r with
    | inl b => simp only [specializeGate, hc]; split <;> rfl
    | inr r' => simp only [specializeGate, hc, TemplateGate.WellFormed]

theorem specialize_wellFormed {n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) :
    (specialize classify zero p).WellFormed = p.WellFormed := by
  induction p with
  | done => rfl
  | gate g p ih => simp only [specialize, Straight.WellFormed, specializeGate_wellFormed, ih]
  | recordGate i v g p ih => simp only [specialize, Straight.WellFormed, ih]
  | measure w p ih => exact ih

theorem specialize_slots {n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) : (specialize classify zero p).gateSlots = p.gateSlots := by
  induction p with
  | done => rfl
  | gate g p ih => simp only [specialize, Straight.gateSlots, ih]
  | recordGate i v g p ih => simp only [specialize, Straight.gateSlots, ih]
  | measure w p ih => exact ih

theorem generator_only_constantPoint (c : PointCoeff) (hb : c.b.val = 0) (Q R : Point) :
    constantPoint Q c = constantPoint R c := by
  simp [constantPoint, hb]

theorem generator_only_readConstant {n : Nat} (coeffs : Fin n → PointCoeff)
    (r : ConstantBit n) (hb : (coeffs r.point).b.val = 0) (Q R : Point) :
    readConstant coeffs Q r = readConstant coeffs R r := by
  unfold readConstant
  rw [generator_only_constantPoint (coeffs r.point) hb Q R]




-- Entry-level statements keep the very large program abstract during elaboration.


end ShorECDLP.Entrant.Width16Schedule.Specialization


namespace ShorECDLP.Entrant.Width16Schedule
open Quantum Challenge Secp256k1 Single Single.Distribution Specialization
open Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
attribute [local irreducible] List.ofFn Straight.instantiate StraightEntry.instantiate
  Straight.gateSlots Straight.WellFormed AdaptiveCircuit.run ShorECDLP.Challenge.resources
local instance bodyInst : Single.WindowBody := PathShare.bodyCF
local instance : Single.ProducerResources bodyInst :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; decide)
    (by change (1 : Wire) ∈ resetWires; decide)

theorem tableLength {n : Nat} (f : Fin n → PointCoeff) (l : List PointCoeff)
    (h : l=List.ofFn f) : l.length=n := by
  subst l
  exact List.length_ofFn

theorem table_get {n : Nat} (f : Fin n → PointCoeff) (l : List PointCoeff)
    (h : l=List.ofFn f) (hl : l.length=n) (i : Fin l.length) : l.get i=f (Fin.cast hl i) := by
  subst l
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rfl


def canonicalProgram {n : Nat} (f : Fin n → PointCoeff) (e : StraightEntry)
    (he : e.coefficients=List.ofFn f) : Straight n 0 e.finalCursor :=
  reindexStraight (Fin.cast (tableLength f e.coefficients he)) e.program

def canonicalEntry {n : Nat} (f : Fin n → PointCoeff) (e : StraightEntry)
    (he : e.coefficients=List.ofFn f) : StraightEntry := Single.fixedEntry f (canonicalProgram f e he)

theorem canonical_read {n : Nat} (f : Fin n → PointCoeff) (e : StraightEntry)
    (he : e.coefficients=List.ofFn f) (Q : Point) :
    readConstant f Q ∘ reindexBit (Fin.cast (tableLength f e.coefficients he)) =
      readConstant e.coefficients.get Q := by
  funext r
  simp only [Function.comp_def,reindexBit,readConstant]
  rw [table_get f e.coefficients he (tableLength f e.coefficients he) r.point]

theorem canonical_instantiate {n : Nat} (f : Fin n → PointCoeff) (e : StraightEntry)
    (he : e.coefficients=List.ofFn f) (Q : Point) :
    (canonicalEntry f e he).instantiate Q=e.instantiate Q := by
  rw [canonicalEntry,Single.fixedEntry_instantiate,canonicalProgram,reindexStraight_instantiate,
    canonical_read f e he Q]
  unfold StraightEntry.instantiate
  rfl

theorem canonical_certificate {n : Nat} (f : Fin n → PointCoeff) (e : StraightEntry)
    (he : e.coefficients=List.ofFn f) (limits : Limits) (layout : DecodeLayout) (bounds : Bounds)
    (h : Certificate limits layout e bounds) : Certificate limits layout (canonicalEntry f e he) bounds := by
  refine ⟨?_,h.recordBudget,?_,h.candidateBudget,?_,?_,?_⟩
  · simpa only [canonicalEntry,Single.fixedEntry_slots,canonicalProgram,reindexStraight_gateSlots] using h.gateBudget
  · rw [canonicalEntry,Single.fixedEntry_rows]
    have ht := h.tableBudget
    rw [tableLength f e.coefficients he] at ht
    exact ht
  · rw [canonicalEntry,Single.fixedEntry_wellFormed,canonicalProgram,reindexStraight_wellFormed]
    exact h.wellFormed
  · intro Q
    rw [canonical_instantiate]
    exact h.resources Q
  · intro Q d hn hd
    rw [canonical_instantiate]
    exact h.success Q d hn hd

theorem fixed_specialize_certificate {n m e : Nat} (f : Fin n → PointCoeff) (fresh : Fin m → PointCoeff)
    (classifier : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (hz : ∀ Q,readConstant fresh Q zero=false)
    (agree : ∀ Q r,readConstant f Q r=(classifier r).elim id (readConstant fresh Q))
    (p : Straight n 0 e) (limits : Limits) (layout : DecodeLayout) (bounds : Bounds)
    (h : Certificate { limits with coefficientRows:=n } layout (Single.fixedEntry f p) bounds)
    (ht : m ≤ limits.coefficientRows) :
    Certificate limits layout (Single.fixedEntry fresh (specialize classifier zero p)) bounds := by
  have hi (Q : Point) :
      (Single.fixedEntry fresh (specialize classifier zero p)).instantiate Q=(Single.fixedEntry f p).instantiate Q := by
    rw [Single.fixedEntry_instantiate,Single.fixedEntry_instantiate]
    exact specialize_instantiate classifier zero _ _ (hz Q) (agree Q) p Fin.elim0
  refine ⟨?_,h.recordBudget,?_,h.candidateBudget,?_,?_,?_⟩
  · rw [Single.fixedEntry_slots,specialize_slots]
    simpa only [Single.fixedEntry_slots] using h.gateBudget
  · rw [Single.fixedEntry_rows]
    exact ht
  · rw [Single.fixedEntry_wellFormed,specialize_wellFormed]
    exact (Single.fixedEntry_wellFormed f p).mp h.wellFormed
  · intro Q
    rw [hi Q]
    exact h.resources Q
  · intro Q d hn hd
    rw [hi Q]
    exact h.success Q d hn hd









end
end ShorECDLP.Entrant.Width16Schedule

namespace ShorECDLP.Entrant.Width16Actual
open Quantum Challenge Secp256k1 AndGadget WEXCredit ConditionalCatalyst Single Single.Distribution Width16Schedule
open Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
attribute [local irreducible] fourierOutcomes




def relabelModel {n : Nat} {read : ConstantBit n → Bool} (e : Wire ≃ Wire)
    (m : WindowModel read) : WindowModel read where
  physical := ⟨m.physical.wires.map e,m.physical.count,
    fun start => relabelStraight e (m.physical.program start)⟩
  point := m.point
  bias := m.bias
  ideal := (relabelState e).comp (m.ideal.comp (relabelState e.symm))
  valid := fun s => m.valid (relabelBasis e.symm s)
  nodup := m.nodup.map e.injective
  coherent := by
    intro start history
    rw [relabelStraight_instantiate]
    exact (m.coherent start history).relabel e








theorem signed_magnitude (P : Point) (half v : Nat) (_hh : 0<half) (hv : v<2*half) :
    (if v<half then -((2*((half-1-v)%half)+1) • P)
      else (2*((v-half)%half)+1) • P) =
      (2*(v:Int)-2*(half:Int)+1) • P := by
  rw [← signedTableOdd_value half v]
  unfold signedTableOdd signedTableAddress
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [neg_smul,natCast_zsmul]
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [natCast_zsmul]




theorem reset_range : resetWires ⊆ List.range 1610 := by
  intro w hw
  simp only [resetWires, List.mem_append, List.mem_range, List.mem_singleton,
    List.mem_range'_1] at hw ⊢
  dsimp only [Wire] at *
  omega

theorem within_reindex {n m s e} (p : Straight n s e) (f : Fin n→Fin m)
    (ws : List Wire) (hp : Within ws p) : Within ws (reindexStraight f p) := by
  induction p with
  | done => trivial
  | gate g p ih => cases g <;> exact ⟨hp.1,ih hp.2⟩
  | recordGate i v g p ih => exact ⟨hp.1,ih hp.2⟩
  | measure w p ih => exact ⟨hp.1,ih hp.2⟩


theorem primitive_t_bound (g : Gate) : tCost g ≤ 7 := by cases g <;> simp only [tCost] <;> norm_num

theorem straight_t_bound {n s e} (p : Straight n s e) (read : ConstantBit n→Bool) (history : Fin s→Bool) :
    (p.instantiate read history).tCount ≤ 7*p.gateSlots := by
  induction p with
  | done => simp [Straight.instantiate,AdaptiveCircuit.tCount,Straight.gateSlots]
  | gate g p ih =>
    cases g with
    | literal g =>
      have hg := primitive_t_bound g
      simpa only [Straight.instantiate,TemplateGate.instantiate,AdaptiveCircuit.tCount,
        ShorECDLP.tCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Straight.gateSlots,Nat.mul_add,Nat.mul_one] using Nat.add_le_add hg (ih history)
    | whenBit r v g =>
      have hg := primitive_t_bound g
      simp only [Straight.instantiate,TemplateGate.instantiate,AdaptiveCircuit.tCount,
        Straight.gateSlots]
      split
      · simpa only [ShorECDLP.tCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
          Nat.mul_add,Nat.mul_one] using Nat.add_le_add hg (ih history)
      · simpa only [ShorECDLP.tCount,List.map_nil,List.sum_nil,Nat.zero_add] using
          (ih history).trans (by omega)
  | recordGate i v g p ih =>
    have hg := primitive_t_bound g
    simp only [Straight.instantiate,AdaptiveCircuit.tCount,Straight.gateSlots]
    split
    · simpa only [ShorECDLP.tCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Nat.mul_add,Nat.mul_one] using Nat.add_le_add hg (ih history)
    · simpa only [ShorECDLP.tCount,List.map_nil,List.sum_nil,Nat.zero_add] using
        (ih history).trans (by omega)
  | measure w p ih =>
    simp only [Straight.instantiate,AdaptiveCircuit.tCount,Straight.gateSlots]
    exact max_le (ih _) (ih _)


end
end ShorECDLP.Entrant.Width16Actual

/-! ### Part 1: Cutoff-18 affine phase trimming (`Trim18`) -/

namespace ShorECDLP.Entrant.Trim18
open Quantum Challenge AndGadget ApproximatePhase34 WeightedPhase28 ComplementLoss
open Paper2607_13816 Paper2607_13816.ChallengeMigration Single Single.Distribution
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
attribute [local irreducible] List.ofFn

def charge18 : Gate → ℝ
  | .P _ k _ => if 21 < k then (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) else 0
  | _ => 0

def cost18 {n s e} : Straight n s e → ℝ
  | .done => 0
  | .gate (.literal g) p => charge18 g + cost18 p
  | .gate (.whenBit _ _ g) p => charge18 g + cost18 p
  | .recordGate _ _ g p => charge18 g + cost18 p
  | .measure _ p => cost18 p

theorem charge18_nonneg (g : Gate) : 0 ≤ charge18 g := by
  cases g <;> simp only [charge18] <;> positivity

theorem cost18_nonneg {n s e} (p : Straight n s e) : 0 ≤ cost18 p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> exact add_nonneg (charge18_nonneg _) ih
  | recordGate i v g p ih => exact add_nonneg (charge18_nonneg _) ih
  | measure w p ih => exact ih

theorem charge18_false (g : Gate) (h : largePhase 21 g = false) : charge18 g = 0 := by
  cases g <;> simp_all [largePhase, charge18]




def potential18 (k : Nat) : ℝ := (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ (max 22 k)
def unit18 : ℝ := (6283186 / 1000000 : ℝ) / 2 ^ 22

theorem cost18_zero_of_residue {n s e} (p : Straight n s e) (h : residue p = 0) : cost18 p = 0 := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih h
  | recordGate i v g p ih =>
    have ht : residue p = 0 := by simp only [residue] at h; omega
    have hg : charge18 g = 0 := by cases g <;> simp_all [residue, tCost, charge18]
    simp [cost18, hg, ih ht]
  | gate g p ih =>
    have ht : residue p = 0 := by cases g <;> simp only [residue] at h <;> omega
    cases g with
    | literal g =>
      have hg : charge18 g = 0 := by cases g <;> simp_all [residue, primitivePhaseCost, charge18]
      simp [cost18, hg, ih ht]
    | whenBit r v g =>
      have hg : charge18 g = 0 := by cases g <;> simp_all [residue, tCost, charge18]
      simp [cost18, hg, ih ht]

theorem cost18_literal_zero {n s} (c : Circuit) (h : ∀ g ∈ c, largePhase 21 g = false) :
    cost18 (literalProgram (n := n) (s := s) c) = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change charge18 g + cost18 (literalProgram gs) = 0
    rw [charge18_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem cost18_append {n s m e} (p : Straight n s m) (q : Straight n m e) :
    cost18 (p.append q) = cost18 p + cost18 q := by
  induction p with
  | done => simp [Straight.append, cost18]
  | gate g p ih => cases g <;> simp [Straight.append, cost18, ih, add_assoc]
  | recordGate => simp_all [Straight.append, cost18, add_assoc]
  | measure => simp_all [Straight.append, cost18]

theorem cost18_cast {n s e f} (p : Straight n s e) (h : e = f) : cost18 (castFinish h p) = cost18 p := by
  subst f; rfl

theorem cost18_prepare {n s e} (ws : List Wire) (p : Straight n s e) :
    cost18 (prepareOuterBank ws p) = cost18 p := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [prepareOuterBank, cost18, charge18] using ih

theorem cost18_reindex {n m s e} (p : Straight n s e) (f : Fin n → Fin m) :
    cost18 (reindexStraight f p) = cost18 p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp_all [reindexStraight, reindexGate, cost18]
  | recordGate => simp_all [reindexStraight, cost18]
  | measure => simp_all [reindexStraight, cost18]

theorem charge18_balance (dir : PhaseDir) (w : Wire) (k : Nat) :
    charge18 (.P dir k w) + potential18 (k + 1) = potential18 k := by
  by_cases hk : 21 < k
  · have h1 : max 22 k = k := max_eq_right (by omega)
    have h2 : max 22 (k + 1) = k + 1 := max_eq_right (by omega)
    simp only [charge18, hk, if_true, potential18, h1, h2, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  · have h1 : max 22 k = 22 := max_eq_left (by omega)
    have h2 : max 22 (k + 1) = 22 := max_eq_left (by omega)
    simp [charge18, hk, potential18, h1, h2]

theorem cost18_feedback_balance {n s e} (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (p : Straight n s e) :
    cost18 (feedbackProgram dir w indices k p) + potential18 (k + indices.length) =
      potential18 k + cost18 p := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram, add_comm]
  | cons i is ih =>
    have hi := ih (k + 1)
    have hc := charge18_balance dir w k
    have he : k + (i :: is).length = (k + 1) + is.length := by simp; omega
    simp only [feedbackProgram, cost18, he]
    linarith

def account18 : Nat → Nat → ℝ
  | 0, _ => 0
  | n + 1, p => unit18 - potential18 (p + 2) + account18 n (p + 1)

theorem account18_append (a b p : Nat) :
    account18 (a + b) p = account18 a p + account18 b (p + a) := by
  induction a generalizing p with
  | zero => simp [account18]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [account18, ih]
    have he : p + (a + 1) = (p + 1) + a := by omega
    rw [he]; ring

theorem cost18_fourier_exact (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    cost18 (fourierProgram n dir ws start prior) = account18 ws.length prior.length := by
  induction ws generalizing start with
  | nil => simp [fourierProgram, cost18, account18]
  | cons w ws ih =>
    simp only [fourierProgram, cost18_cast]
    have hi := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
    have hf := cost18_feedback_balance dir w prior 2 (.measure w
      (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))
    have he : potential18 2 = unit18 := by norm_num [potential18, unit18]
    simp only [cost18, hi, he, List.length_cons, List.length_map] at hf hi
    rw [List.length_cons, account18]
    have hn : 2 + prior.length = prior.length + 2 := by omega
    rw [hn] at hf
    linarith

theorem potential18_half (k : Nat) (hk : 22 ≤ k) :
    2 * potential18 (k + 1) = potential18 k := by
  have h1 : max 22 k = k := max_eq_right hk
  have h2 : max 22 (k + 1) = k + 1 := max_eq_right (by omega)
  simp only [potential18, h1, h2, pow_succ]; ring

theorem account18_geometric (n p : Nat) (hp : 20 ≤ p) :
    account18 n p + 2 * potential18 (p + 2) = (n : ℝ) * unit18 + 2 * potential18 (p + n + 2) := by
  induction n generalizing p with
  | zero => simp [account18]
  | succ n ih =>
    have hi := ih (p + 1) (by omega)
    have hh := potential18_half (p + 2) (by omega)
    have he : p + 2 + 1 = p + 1 + 2 := by omega
    rw [he] at hh
    have he2 : p + (n + 1) + 2 = (p + 1) + n + 2 := by omega
    simp only [account18, Nat.cast_add, Nat.cast_one, he2]
    linarith

/-! ### Wave 11 Minkowski `ℓ^2` phase-trimming lemmas (`Trim18`) -/

theorem sqrt_le_add_of_eps (C A B : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ eps : ℝ, 0 < eps → eps * C ≤ (eps + eps ^ 2) * A + (1 + eps) * B) :
    Real.sqrt C ≤ Real.sqrt A + Real.sqrt B := by
  by_cases hA0 : A = 0
  · subst hA0
    have hCB : C ≤ B := by
      by_contra hlt
      push_neg at hlt
      have hpos : 0 < C - B := by linarith
      have heps : 0 < (B + 1) / (C - B) := by positivity
      have h1 := h ((B + 1) / (C - B)) heps
      have hmul : (B + 1) / (C - B) * (C - B) = B + 1 := div_mul_cancel₀ (B + 1) hpos.ne'
      nlinarith
    simpa only [Real.sqrt_zero, zero_add] using Real.sqrt_le_sqrt hCB
  · by_cases hB0 : B = 0
    · subst hB0
      have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hCA : C ≤ A := by
        by_contra hlt
        push_neg at hlt
        have hCA_pos : 0 < C - A := by linarith
        have heps : 0 < (C - A) / (2 * A) := by positivity
        have h1 := h ((C - A) / (2 * A)) heps
        have h2 : (C - A) / (2 * A) * C ≤ (C - A) / (2 * A) * ((1 + (C - A) / (2 * A)) * A) := by
          linarith
        have h3 : C ≤ (1 + (C - A) / (2 * A)) * A := le_of_mul_le_mul_left h2 heps
        have h4 : (1 + (C - A) / (2 * A)) * A = (C + A) / 2 := by field_simp [hApos.ne']; ring
        linarith
      simpa only [Real.sqrt_zero, add_zero] using Real.sqrt_le_sqrt hCA
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set eps : ℝ := Real.sqrt B / Real.sqrt A
      have hAs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
      have hBs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      have heps : 0 < eps := div_pos hBs hAs
      have h1 := h eps heps
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      have heq : (eps + eps ^ 2) * A + (1 + eps) * B = eps * (Real.sqrt A + Real.sqrt B) ^ 2 := by
        dsimp only [eps]
        field_simp [hAs.ne', hBs.ne']
        nlinarith [hsqA, hsqB]
      rw [heq] at h1
      have h2 : C ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := le_of_mul_le_mul_left h1 heps
      exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity))

theorem sqrt_sum_sq_add_two (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
  have h1 : (a + c) ^ 2 + (b + d) ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 := by
    rw [add_sq (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
      have hsq : (a * c + b * d) ^ 2 ≤ (Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (a * d - b * c)]
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

theorem expectation_sqrt_add {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi phi : State)
    (accept : (Fin e → Bool) → Bool) :
    Real.sqrt (expectation read p history (psi + phi) accept) ≤
      Real.sqrt (expectation read p history psi accept) +
      Real.sqrt (expectation read p history phi accept) :=
  sqrt_le_add_of_eps _ _ _
    (expectation_nonneg read p history (psi + phi) accept)
    (expectation_nonneg read p history psi accept)
    (expectation_nonneg read p history phi accept)
    (fun eps _ => ComplementLoss.expectation_upper read p history psi phi accept eps)

theorem dropped_sqrt18 {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (g : Gate) (hg : largePhase 21 g = true) :
    Real.sqrt (expectation read p history psi accept) ≤
      Real.sqrt (expectation read p history (applyGate g psi) accept) +
        charge18 g * Real.sqrt (normSq psi) := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hc : charge18 (.P dir k t) = (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) := by
      simp [charge18, hg]
    have ha : (phaseAngle dir k / 2) ^ 2 ≤ (charge18 (.P dir k t)) ^ 2 := by
      rw [hc]
      have hpi := Real.pi_lt_d6
      have hb : 2 * Real.pi / (2 : ℝ) ^ k / 2 ≤ (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ, div_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have hz : 0 ≤ 2 * Real.pi / (2 : ℝ) ^ k / 2 := by positivity
      cases dir <;> simp only [phaseAngle, neg_div, neg_sq] <;> nlinarith
    have hw : Complex.normSq (Complex.exp (Complex.I * ((-(phaseAngle dir k / 2) : ℝ) : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
    let phi := Complex.exp (Complex.I * ((-(phaseAngle dir k / 2) : ℝ) : ℂ)) • applyGate (.P dir k t) psi
    have hphi : expectation read p history phi accept =
        expectation read p history (applyGate (.P dir k t) psi) accept := by
      simp only [phi, AndGadget.expectation_smul, hw, one_mul]
    have hdiff : normSq (psi - phi) ≤ (charge18 (.P dir k t)) ^ 2 * normSq psi := by
      have hneg : psi - phi = -(phi - psi) := by abel
      rw [hneg, normSq_neg]
      exact (phase_centered_mass dir k t psi).trans (mul_le_mul_of_nonneg_right ha (mass_nonneg psi))
    have hsplit : psi = phi + (psi - phi) := by abel
    have hadd := expectation_sqrt_add read p history phi (psi - phi) accept
    rw [← hsplit, hphi] at hadd
    have hrem : Real.sqrt (expectation read p history (psi - phi) accept) ≤
        charge18 (.P dir k t) * Real.sqrt (normSq psi) := by
      have hle := (expectation_le_mass read p history (psi - phi) accept hp).trans hdiff
      have hs := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (charge18_nonneg _)] at hs
      exact hs
    linarith

theorem trim18_expectation_sqrt {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    Real.sqrt (expectation read (trim 21 p) history psi accept) ≤
      Real.sqrt (expectation read p history psi accept) + cost18 p * Real.sqrt (normSq psi) := by
  induction p generalizing psi with
  | done => simp [trim, cost18, expectation]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    have hc := cost18_nonneg p
    set E0' := expectation read (trim 21 p) (Fin.lastCases false history) (xResetKraus w false psi) accept
    set E1' := expectation read (trim 21 p) (Fin.lastCases true history) (xResetKraus w true psi) accept
    set E0 := expectation read p (Fin.lastCases false history) (xResetKraus w false psi) accept
    set E1 := expectation read p (Fin.lastCases true history) (xResetKraus w true psi) accept
    set M0 := normSq (xResetKraus w false psi)
    set M1 := normSq (xResetKraus w true psi)
    have hE0' : 0 ≤ E0' := expectation_nonneg _ _ _ _ _
    have hE1' : 0 ≤ E1' := expectation_nonneg _ _ _ _ _
    have hE0 : 0 ≤ E0 := expectation_nonneg _ _ _ _ _
    have hE1 : 0 ≤ E1 := expectation_nonneg _ _ _ _ _
    have hM0 : 0 ≤ M0 := mass_nonneg _
    have hM1 : 0 ≤ M1 := mass_nonneg _
    have hsq0 : E0' ≤ (Real.sqrt E0 + cost18 p * Real.sqrt M0) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
      rwa [Real.sq_sqrt hE0'] at this
    have hsq1 : E1' ≤ (Real.sqrt E1 + cost18 p * Real.sqrt M1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt hE1'] at this
    simp only [trim, cost18, expectation]
    have hsum : Real.sqrt (E0' + E1') ≤
        Real.sqrt ((Real.sqrt E0 + cost18 p * Real.sqrt M0) ^ 2 + (Real.sqrt E1 + cost18 p * Real.sqrt M1) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add hsq0 hsq1)
    have hmink := sqrt_sum_sq_add_two (Real.sqrt E0) (Real.sqrt E1)
      (cost18 p * Real.sqrt M0) (cost18 p * Real.sqrt M1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) (by positivity)
    have heq1 : Real.sqrt E0 ^ 2 + Real.sqrt E1 ^ 2 = E0 + E1 := by
      rw [Real.sq_sqrt hE0, Real.sq_sqrt hE1]
    have heq2 : Real.sqrt ((cost18 p * Real.sqrt M0) ^ 2 + (cost18 p * Real.sqrt M1) ^ 2) =
        cost18 p * Real.sqrt (normSq psi) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt hM1, ← mul_add, hm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    rw [heq1, heq2] at hmink
    exact hsum.trans hmink
  | recordGate i v g p ih =>
    by_cases hg : largePhase 21 g = true
    · have hi := ih history psi accept hp.2
      have hs := dropped_sqrt18 read p history psi accept hp.2 g hg
      have hc := charge18_nonneg g
      simp only [trim, hg, if_true, cost18, expectation]
      by_cases hr : history i = v
      · simp only [hr, if_true, run_singleton]; linarith
      · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
        have : 0 ≤ charge18 g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
        linarith
    · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
      have hz := charge18_false g hgf
      have hi := ih history (Quantum.run (if history i = v then [g] else []) psi) accept hp.2
      have hn : normSq (Quantum.run (if history i = v then [g] else []) psi) = normSq psi := by
        apply normSq_run
        split_ifs
        · simpa [CircuitWellFormed] using hp.1
        · simp [CircuitWellFormed]
      rw [hn] at hi
      simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation] using hi
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 21 g = true
      · have hi := ih history psi accept hp.2
        have hs := dropped_sqrt18 read p history psi accept hp.2 g hg
        simp only [trim, hg, if_true, cost18, expectation, TemplateGate.instantiate, run_singleton]
        linarith
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge18_false g hgf
        have hi := ih history (Quantum.run [g] psi) accept hp.2
        have hn : normSq (Quantum.run [g] psi) = normSq psi := by
          apply normSq_run; simpa [CircuitWellFormed] using hp.1
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi
    | whenBit r v g =>
      by_cases hg : largePhase 21 g = true
      · have hi := ih history psi accept hp.2
        have hs := dropped_sqrt18 read p history psi accept hp.2 g hg
        have hc := charge18_nonneg g
        simp only [trim, hg, if_true, cost18, expectation, TemplateGate.instantiate]
        by_cases hr : read r = v
        · simp only [hr, if_true, run_singleton]; linarith
        · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
          have : 0 ≤ charge18 g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
          linarith
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge18_false g hgf
        have hi := ih history (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) accept hp.2
        have hn : normSq (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) = normSq psi :=
          normSq_template read (.whenBit r v g) hp.1 psi
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi

theorem joint_error18_256_206_tight : account18 256 0 + account18 206 0 ≤ 626551 / 1000000000 := by
  have hz : account18 20 0 = 0 := by norm_num [account18, potential18, unit18]
  rw [show 256 = 20 + 236 from rfl, show 206 = 20 + 186 from rfl,
    account18_append, account18_append, hz]
  norm_num only [zero_add]
  have h1 := account18_geometric 236 20 (by decide)
  have h2 := account18_geometric 186 20 (by decide)
  have hp1 : potential18 (20 + 236 + 2) ≤ unit18 / 16 := by
    unfold potential18 unit18
    rw [show max 22 (20 + 236 + 2) = 258 by decide]
    have h26 : (2 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 258 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 22 / 16 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 26 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h26
  have hp2 : potential18 (20 + 186 + 2) ≤ unit18 / 16 := by
    unfold potential18 unit18
    rw [show max 22 (20 + 186 + 2) = 208 by decide]
    have h26 : (2 : ℝ) ^ 26 ≤ (2 : ℝ) ^ 208 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 22 / 16 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 26 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h26
  have hp22 : potential18 (20 + 2) = unit18 := by norm_num [potential18, unit18]
  rw [hp22] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  have hu : (418 + 1 / 4 : ℝ) * unit18 ≤ 626551 / 1000000000 := by norm_num [unit18]
  linarith


def droppedSlots18 : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, prior => (prior - 20) + droppedSlots18 width (prior + 1)

def metadataDropped18 : List Nat → Nat → Nat
  | [], _ => 0
  | width :: ws, prior => droppedSlots18 width prior + metadataDropped18 ws (prior + width)


theorem removed18_cast {n s e f} (p : Straight n s e) (h : e = f) :
    removed 21 (castFinish h p) = removed 21 p := by subst f; rfl

theorem removed18_reindex {n m s e} (p : Straight n s e) (f : Fin n → Fin m) :
    removed 21 (reindexStraight f p) = removed 21 p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => cases g <;> simp_all [reindexStraight, reindexGate, removed, ih]
    | whenBit r v g => simp_all [reindexStraight, reindexGate, removed, ih]
  | recordGate => simp_all [reindexStraight, removed]
  | measure => simp_all [reindexStraight, removed]

theorem removed18_feedback {n s e} (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (p : Straight n s e) :
    removed 21 (feedbackProgram dir w indices k p) =
      (indices.length - min indices.length (22 - k)) + removed 21 p := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, removed, largePhase, ih, List.length_cons]
    by_cases hk : 21 < k
    · simp only [hk, decide_true, Bool.toNat_true]; omega
    · simp only [hk, decide_false, Bool.toNat_false]; omega


theorem removed_fourier18 (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    removed 21 (fourierProgram n dir ws start prior) = droppedSlots18 ws.length prior.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp [fourierProgram, removed18_cast, removed18_feedback, removed, ih, droppedSlots18]; omega



theorem dropped_weight18 (g : Gate) (hg : largePhase 21 g = true) :
    ConditionalCatalyst.weightedGate g = 1 ∧ ConditionalCatalyst.weightedLiteral g = 1 := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hk : k ≠ 2 := by omega
    simp [ConditionalCatalyst.weightedGate, ConditionalCatalyst.weightedLiteral,
      ConditionalCatalyst.phaseTwoGate_P, hk, tCost]


theorem trim18_t {n s e} (p : Straight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((trim 21 p).instantiate read history).tCount ≤ (p.instantiate read history).tCount := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g <;> simp only [trim] <;> split_ifs <;>
      simp only [Straight.instantiate, AdaptiveCircuit.tCount] <;> (have h := ih history; omega)
  | recordGate i v g p ih =>
    simp only [trim]; split_ifs <;>
      simp only [Straight.instantiate, AdaptiveCircuit.tCount] <;> (have h := ih history; omega)
  | measure w p ih =>
    simp only [trim, Straight.instantiate, AdaptiveCircuit.tCount]
    exact max_le_max (ih _) (ih _)


theorem trim18_slots {n s e} (p : Straight n s e) : (trim 21 p).gateSlots ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
    | whenBit r v g => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | recordGate i v g p ih => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | measure w p ih => exact ih

theorem trim18_wellFormed {n s e} (p : Straight n s e) (hp : p.WellFormed) :
    (trim 21 p).WellFormed := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
    | whenBit r v g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | recordGate i v g p ih => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | measure w p ih => exact ih hp

theorem trim18_within {n s e} (p : Straight n s e) (ws : List Wire) (hp : Within ws p) :
    Within ws (trim 21 p) := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
    | whenBit r v g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | recordGate i v g p ih => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | measure w p ih => exact ⟨hp.1, ih hp.2⟩

end
end ShorECDLP.Entrant.Trim18


/-! ### Part 1b: Tight 2-mode sine-windowed ideal recovery (`SineBoundsTight`, `≥ 998288 / 1000000`) -/

namespace ShorECDLP.Entrant.SineBoundsTight

open Finset Classical Quantum Quantum.PhaseEstimation Secp256k1 Challenge
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open SineCircuit SineBounds RoundedReadout WindowMassSharpProof
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Part 1: Elementary alternating Taylor bounds on `[0, π/2]` and closed-form 1024-bin sum -/

theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h1 := Real.abs_sin_sub_sin_le x 0
  rw [Real.sin_zero, sub_zero, sub_zero, abs_of_nonneg hx] at h1
  exact (abs_le.mp h1).2

theorem cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (t - Real.sin t) t := by
    intro t _
    have h1 := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_pow 2 t).div_const 2)))
    convert h1 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [sin_le_self_of_nonneg (interior_subset ht).1])
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
  linarith

theorem sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
      (((hasDerivAt_pow 3 t).div_const 6)))
    convert h1 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [cos_ge_one_sub_sq_div_two (interior_subset ht).1])
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero, sub_self] at h0
  linarith

theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t _
    have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
    convert h1 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [sin_ge_sub_cube (interior_subset ht).1])
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, Real.cos_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t _
    have h1 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
    convert h1 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [cos_le_quartic (interior_subset ht).1])
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

theorem cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t _
    have h1 := (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))
    convert h1 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [sin_le_quintic (interior_subset ht).1])
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, Real.cos_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 6 ≠ 0), zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

theorem sin_ge_septic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))
    convert h1 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [cos_ge_sextic (interior_subset ht).1])
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [f, Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 5 ≠ 0),
    zero_pow (by decide : 7 ≠ 0), zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [← Real.sin_pi_div_two_sub a, ← Real.sin_pi_div_two_sub b]
  have h := Real.abs_sin_sub_sin_le (Real.pi / 2 - a) (Real.pi / 2 - b)
  have heq : (Real.pi / 2 - a) - (Real.pi / 2 - b) = -(a - b) := by ring
  rwa [heq, abs_neg] at h

theorem sum_sin_arith_telescope (M : ℕ) (α β : ℝ) :
    2 * Real.sin (α / 2) * ∑ u ∈ range M, Real.sin (α * (u : ℝ) + β) =
      Real.cos (β - α / 2) - Real.cos (α * (M : ℝ) + β - α / 2) := by
  rw [Finset.mul_sum]
  have hterm : ∀ u : ℕ, 2 * Real.sin (α / 2) * Real.sin (α * (u : ℝ) + β) =
      Real.cos (α * (u : ℝ) + β - α / 2) - Real.cos (α * ((u + 1 : ℕ) : ℝ) + β - α / 2) := by
    intro u
    set θ : ℝ := α * (u : ℝ) + β
    have h2 : α * ((u + 1 : ℕ) : ℝ) + β - α / 2 = θ + α / 2 := by dsimp [θ]; push_cast; ring
    rw [h2, Real.cos_sub θ (α / 2), Real.cos_add θ (α / 2)]; ring
  simp_rw [hterm]
  have htel := Finset.sum_range_sub' (fun u : ℕ => Real.cos (α * (u : ℝ) + β - α / 2)) M
  simpa only [Nat.cast_zero, mul_zero, zero_add] using htel

theorem sum_sin_1024_le : ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) ≤ 652 := by
  have htel := sum_sin_arith_telescope 1024 (Real.pi / 1024) 0
  have harg : ∀ u ∈ range 1024, Real.sin (Real.pi / 1024 * (u : ℝ) + 0) = Real.sin (Real.pi * (u : ℝ) / 1024) :=
    fun u _ => by congr 1; ring
  rw [Finset.sum_congr rfl harg] at htel
  set a : ℝ := Real.pi / 1024 / 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < Real.pi / 2 := by dsimp [a]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos])
  have hrhs : Real.cos (0 - a) - Real.cos (Real.pi / 1024 * ((1024 : ℕ) : ℝ) + 0 - a) = 2 * Real.cos a := by
    push_cast
    rw [show (0 : ℝ) - a = -a by ring, Real.cos_neg,
      show Real.pi / 1024 * (1024 : ℝ) + 0 - a = Real.pi - a by ring, Real.cos_pi_sub]
    ring
  rw [hrhs] at htel
  have hcos_le : Real.cos a ≤ 1 := Real.cos_le_one a
  have hsin_ge : a - a ^ 3 / 6 ≤ Real.sin a := sin_ge_sub_cube ha_pos.le
  have hpi_lo : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d6]
  have hnum : (1 : ℝ) ≤ 652 * (a - a ^ 3 / 6) := by
    have ha_lo : (314159 / 204800000 : ℝ) ≤ a := by dsimp [a]; linarith
    have ha_hi : a ≤ 31416 / 20480000 := by dsimp [a]; linarith
    have ha2 : a ^ 2 ≤ (31416 / 20480000 : ℝ) ^ 2 := by nlinarith
    have ha3 : a ^ 3 ≤ (31416 / 20480000 : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hprod : 2 * Real.sin a * ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) ≤
      2 * Real.sin a * 652 := by nlinarith
  exact le_of_mul_le_mul_left hprod (by positivity)

theorem sum_sin_cos_1024_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    (2048 / Real.pi) * Real.cos (Real.pi * t) / (1 - 4 * t ^ 2) - Real.pi / 4096 ≤
      ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2)) := by
  set α1 : ℝ := Real.pi * (1 + 2 * t) / 1024
  set α2 : ℝ := Real.pi * (1 - 2 * t) / 1024
  have hsplit : ∀ u : ℕ,
      2 * (Real.sin (Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2))) =
      Real.sin (α1 * (u : ℝ) + (-Real.pi * t)) + Real.sin (α2 * (u : ℝ) + (Real.pi * t)) := by
    intro u
    have h1 : α1 * (u : ℝ) + (-Real.pi * t) =
        Real.pi * (u : ℝ) / 1024 + 2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2) := by
      dsimp only [α1]; ring
    have h2 : α2 * (u : ℝ) + (Real.pi * t) =
        Real.pi * (u : ℝ) / 1024 - 2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2) := by
      dsimp only [α2]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htel1 := sum_sin_arith_telescope 1024 α1 (-Real.pi * t)
  have htel2 := sum_sin_arith_telescope 1024 α2 (Real.pi * t)
  simp only [Nat.cast_ofNat] at htel1 htel2
  have ha1_pos : 0 < α1 / 2 := by dsimp [α1]; have := Real.pi_pos; positivity
  have ha2_pos : 0 < α2 / 2 := by dsimp [α2]; have := Real.pi_pos; nlinarith
  have ha1_lt : α1 / 2 < Real.pi := by dsimp [α1]; nlinarith [Real.pi_pos]
  have ha2_lt : α2 / 2 < Real.pi := by dsimp [α2]; nlinarith [Real.pi_pos]
  have hs1_pos : 0 < Real.sin (α1 / 2) := Real.sin_pos_of_pos_of_lt_pi ha1_pos ha1_lt
  have hs2_pos : 0 < Real.sin (α2 / 2) := Real.sin_pos_of_pos_of_lt_pi ha2_pos ha2_lt
  have hr1 : Real.cos (-Real.pi * t - α1 / 2) - Real.cos (α1 * 1024 + -Real.pi * t - α1 / 2) =
      2 * Real.cos (Real.pi * t) * Real.cos (α1 / 2) := by
    have he1 : -Real.pi * t - α1 / 2 = -(Real.pi * t + α1 / 2) := by ring
    have he2 : α1 * 1024 + -Real.pi * t - α1 / 2 = (Real.pi * t - α1 / 2) + Real.pi := by
      dsimp only [α1]; ring
    rw [he1, Real.cos_neg, he2, Real.cos_add_pi, Real.cos_add, Real.cos_sub]; ring
  have hr2 : Real.cos (Real.pi * t - α2 / 2) - Real.cos (α2 * 1024 + Real.pi * t - α2 / 2) =
      2 * Real.cos (Real.pi * t) * Real.cos (α2 / 2) := by
    have he2 : α2 * 1024 + Real.pi * t - α2 / 2 = Real.pi - (Real.pi * t + α2 / 2) := by
      dsimp only [α2]; ring
    rw [he2, Real.cos_pi_sub, Real.cos_sub, Real.cos_add]; ring
  rw [hr1] at htel1
  rw [hr2] at htel2
  have hS1 : ∑ u ∈ range 1024, Real.sin (α1 * (u : ℝ) + (-Real.pi * t)) =
      Real.cos (Real.pi * t) * (Real.cos (α1 / 2) / Real.sin (α1 / 2)) := by
    have h : (2 * Real.sin (α1 / 2) * ∑ u ∈ range 1024, Real.sin (α1 * (u : ℝ) + (-Real.pi * t))) / (2 * Real.sin (α1 / 2)) =
        (2 * Real.cos (Real.pi * t) * Real.cos (α1 / 2)) / (2 * Real.sin (α1 / 2)) :=
      congrArg (· / (2 * Real.sin (α1 / 2))) htel1
    have hne : (2 : ℝ) * Real.sin (α1 / 2) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne] at h
    exact h.trans (by field_simp [hs1_pos.ne'])
  have hS2 : ∑ u ∈ range 1024, Real.sin (α2 * (u : ℝ) + (Real.pi * t)) =
      Real.cos (Real.pi * t) * (Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
    have h : (2 * Real.sin (α2 / 2) * ∑ u ∈ range 1024, Real.sin (α2 * (u : ℝ) + (Real.pi * t))) / (2 * Real.sin (α2 / 2)) =
        (2 * Real.cos (Real.pi * t) * Real.cos (α2 / 2)) / (2 * Real.sin (α2 / 2)) :=
      congrArg (· / (2 * Real.sin (α2 / 2))) htel2
    have hne : (2 : ℝ) * Real.sin (α2 / 2) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne] at h
    exact h.trans (by field_simp [hs2_pos.ne'])
  have hsum_eq : ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2)) =
      (1 / 2) * Real.cos (Real.pi * t) *
        (Real.cos (α1 / 2) / Real.sin (α1 / 2) + Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
    have h2 : 2 * ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2)) =
        Real.cos (Real.pi * t) *
          (Real.cos (α1 / 2) / Real.sin (α1 / 2) + Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib, hS1, hS2]
      ring
    linarith
  rw [hsum_eq]
  have hcot_lb : ∀ x : ℝ, 0 < x → x ≤ 1 → 1 / x - x / 2 ≤ Real.cos x / Real.sin x := by
    intro x hx0 hx1
    have hxpi : x < Real.pi := lt_of_le_of_lt hx1 (by linarith [Real.pi_gt_three])
    have hspos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have hsle : Real.sin x ≤ x := sin_le_self_of_nonneg hx0.le
    have hcge : 1 - x ^ 2 / 2 ≤ Real.cos x := cos_ge_one_sub_sq_div_two hx0.le
    have h1 : (1 - x ^ 2 / 2) / x ≤ Real.cos x / Real.sin x := by
      rw [div_le_div_iff₀ hx0 hspos]
      have hpos : 0 ≤ 1 - x ^ 2 / 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hsle hpos).trans (mul_le_mul_of_nonneg_right hcge hx0.le)
    have heq : (1 - x ^ 2 / 2) / x = 1 / x - x / 2 := by field_simp [hx0.ne']
    linarith
  have hc1 := hcot_lb (α1 / 2) ha1_pos (by dsimp [α1]; nlinarith [Real.pi_lt_four, Real.pi_pos])
  have hc2 := hcot_lb (α2 / 2) ha2_pos (by dsimp [α2]; nlinarith [Real.pi_lt_four, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_le1 : Real.cos (Real.pi * t) ≤ 1 := Real.cos_le_one _
  have hsum_alg : 1 / (α1 / 2) - (α1 / 2) / 2 + (1 / (α2 / 2) - (α2 / 2) / 2) =
      (4096 / Real.pi) / (1 - 4 * t ^ 2) - Real.pi / 2048 := by
    dsimp only [α1, α2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1p : 1 + 2 * t ≠ 0 := by linarith
    have h1m : 1 - 2 * t ≠ 0 := by linarith
    rw [show 1 - 4 * t ^ 2 = (1 - 2 * t) * (1 + 2 * t) by ring]
    field_simp [hpi, h1p, h1m]; ring
  have hstep : (1 / 2) * Real.cos (Real.pi * t) * ((4096 / Real.pi) / (1 - 4 * t ^ 2) - Real.pi / 2048) ≤
      (1 / 2) * Real.cos (Real.pi * t) *
        (Real.cos (α1 / 2) / Real.sin (α1 / 2) + Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hpi_nn : 0 ≤ Real.pi / 4096 := by positivity
  nlinarith [show (1 / 2) * Real.cos (Real.pi * t) * ((4096 / Real.pi) / (1 - 4 * t ^ 2) - Real.pi / 2048) =
      (2048 / Real.pi) * Real.cos (Real.pi * t) / (1 - 4 * t ^ 2) - (Real.pi / 4096) * Real.cos (Real.pi * t) by ring]


theorem sum_sin3_1024_nonneg : 0 ≤ ∑ u ∈ range 1024, Real.sin (3 * Real.pi * (u : ℝ) / 1024) := by
  have htel := sum_sin_arith_telescope 1024 (3 * Real.pi / 1024) 0
  have harg : ∀ u ∈ range 1024, Real.sin (3 * Real.pi / 1024 * (u : ℝ) + 0) = Real.sin (3 * Real.pi * (u : ℝ) / 1024) :=
    fun u _ => by congr 1; ring
  rw [Finset.sum_congr rfl harg] at htel
  set a : ℝ := 3 * Real.pi / 1024 / 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < Real.pi / 2 := by dsimp [a]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha_lt.le⟩
  have hrhs : Real.cos (0 - a) - Real.cos (3 * Real.pi / 1024 * ((1024 : ℕ) : ℝ) + 0 - a) = 2 * Real.cos a := by
    push_cast
    rw [show (0 : ℝ) - a = -a by ring, Real.cos_neg,
      show 3 * Real.pi / 1024 * (1024 : ℝ) + 0 - a = (Real.pi - a) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
    ring
  rw [hrhs] at htel
  nlinarith

theorem sum_sin3_cos_1024_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    ∑ u ∈ range 1024, Real.sin (3 * Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2)) ≤
      (6144 / Real.pi) * Real.cos (Real.pi * t) / (9 - 4 * t ^ 2) := by
  set α1 : ℝ := Real.pi * (3 + 2 * t) / 1024
  set α2 : ℝ := Real.pi * (3 - 2 * t) / 1024
  have hsplit : ∀ u : ℕ,
      2 * (Real.sin (3 * Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2))) =
      Real.sin (α1 * (u : ℝ) + (-Real.pi * t)) + Real.sin (α2 * (u : ℝ) + (Real.pi * t)) := by
    intro u
    have h1 : α1 * (u : ℝ) + (-Real.pi * t) =
        3 * Real.pi * (u : ℝ) / 1024 + 2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2) := by
      dsimp only [α1]; ring
    have h2 : α2 * (u : ℝ) + (Real.pi * t) =
        3 * Real.pi * (u : ℝ) / 1024 - 2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2) := by
      dsimp only [α2]; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htel1 := sum_sin_arith_telescope 1024 α1 (-Real.pi * t)
  have htel2 := sum_sin_arith_telescope 1024 α2 (Real.pi * t)
  simp only [Nat.cast_ofNat] at htel1 htel2
  have ha1_pos : 0 < α1 / 2 := by dsimp [α1]; have := Real.pi_pos; positivity
  have ha2_pos : 0 < α2 / 2 := by dsimp [α2]; have := Real.pi_pos; nlinarith
  have ha1_lt : α1 / 2 < Real.pi := by dsimp [α1]; nlinarith [Real.pi_pos]
  have ha2_lt : α2 / 2 < Real.pi := by dsimp [α2]; nlinarith [Real.pi_pos]
  have hs1_pos : 0 < Real.sin (α1 / 2) := Real.sin_pos_of_pos_of_lt_pi ha1_pos ha1_lt
  have hs2_pos : 0 < Real.sin (α2 / 2) := Real.sin_pos_of_pos_of_lt_pi ha2_pos ha2_lt
  have hr1 : Real.cos (-Real.pi * t - α1 / 2) - Real.cos (α1 * 1024 + -Real.pi * t - α1 / 2) =
      2 * Real.cos (Real.pi * t) * Real.cos (α1 / 2) := by
    have he1 : -Real.pi * t - α1 / 2 = -(Real.pi * t + α1 / 2) := by ring
    have he2 : α1 * 1024 + -Real.pi * t - α1 / 2 = ((Real.pi * t - α1 / 2) + Real.pi) + (1 : ℤ) * (2 * Real.pi) := by
      dsimp only [α1]; push_cast; ring
    rw [he1, Real.cos_neg, he2, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_add, Real.cos_sub]; ring
  have hr2 : Real.cos (Real.pi * t - α2 / 2) - Real.cos (α2 * 1024 + Real.pi * t - α2 / 2) =
      2 * Real.cos (Real.pi * t) * Real.cos (α2 / 2) := by
    have he2 : α2 * 1024 + Real.pi * t - α2 / 2 = (Real.pi - (Real.pi * t + α2 / 2)) + (1 : ℤ) * (2 * Real.pi) := by
      dsimp only [α2]; push_cast; ring
    rw [he2, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub, Real.cos_sub, Real.cos_add]; ring
  rw [hr1] at htel1
  rw [hr2] at htel2
  have hS1 : ∑ u ∈ range 1024, Real.sin (α1 * (u : ℝ) + (-Real.pi * t)) =
      Real.cos (Real.pi * t) * (Real.cos (α1 / 2) / Real.sin (α1 / 2)) := by
    have h := congrArg (· / (2 * Real.sin (α1 / 2))) htel1
    dsimp only at h
    have hne : (2 : ℝ) * Real.sin (α1 / 2) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne] at h
    exact h.trans (by field_simp [hs1_pos.ne'])
  have hS2 : ∑ u ∈ range 1024, Real.sin (α2 * (u : ℝ) + (Real.pi * t)) =
      Real.cos (Real.pi * t) * (Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
    have h := congrArg (· / (2 * Real.sin (α2 / 2))) htel2
    dsimp only at h
    have hne : (2 : ℝ) * Real.sin (α2 / 2) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hne] at h
    exact h.trans (by field_simp [hs2_pos.ne'])
  have hsum_eq : ∑ u ∈ range 1024, Real.sin (3 * Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2)) =
      (1 / 2) * Real.cos (Real.pi * t) *
        (Real.cos (α1 / 2) / Real.sin (α1 / 2) + Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
    have h2 : 2 * ∑ u ∈ range 1024, Real.sin (3 * Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * t * ((u : ℝ) / 1024 - 1 / 2)) =
        Real.cos (Real.pi * t) *
          (Real.cos (α1 / 2) / Real.sin (α1 / 2) + Real.cos (α2 / 2) / Real.sin (α2 / 2)) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib, hS1, hS2]
      ring
    linarith
  rw [hsum_eq]
  have hcot_ub : ∀ x : ℝ, 0 < x → x ≤ 1 → Real.cos x / Real.sin x ≤ 1 / x := by
    intro x hx0 hx1
    have hxpi : x < Real.pi := lt_of_le_of_lt hx1 (by linarith [Real.pi_gt_three])
    have hspos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    rw [div_le_div_iff₀ hspos hx0, one_mul]
    have hc := cos_le_quartic hx0.le
    have hs := sin_ge_sub_cube hx0.le
    have hxc : x * Real.cos x ≤ x * (1 - x ^ 2 / 2 + x ^ 4 / 24) := mul_le_mul_of_nonneg_left hc hx0.le
    have hx3 : x ^ 5 / 24 ≤ x ^ 3 / 3 := by
      have : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_nonneg hx0.le 3]
    nlinarith
  have hc1 := hcot_ub (α1 / 2) ha1_pos (by dsimp [α1]; nlinarith [Real.pi_lt_four, Real.pi_pos])
  have hc2 := hcot_ub (α2 / 2) ha2_pos (by dsimp [α2]; nlinarith [Real.pi_lt_four, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsum_alg : 1 / (α1 / 2) + 1 / (α2 / 2) = (12288 / Real.pi) / (9 - 4 * t ^ 2) := by
    dsimp only [α1, α2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3p : 3 + 2 * t ≠ 0 := by linarith
    have h3m : 3 - 2 * t ≠ 0 := by linarith
    rw [show 9 - 4 * t ^ 2 = (3 - 2 * t) * (3 + 2 * t) by ring]
    field_simp [hpi, h3p, h3m]; ring
  have hstep : (1 / 2) * Real.cos (Real.pi * t) *
        (Real.cos (α1 / 2) / Real.sin (α1 / 2) + Real.cos (α2 / 2) / Real.sin (α2 / 2)) ≤
      (1 / 2) * Real.cos (Real.pi * t) * ((12288 / Real.pi) / (9 - 4 * t ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  exact hstep.trans_eq (by ring)

theorem sum_sin3_mul_sin_1024_eq_zero :
    ∑ u ∈ range 1024, Real.sin (3 * Real.pi * (u : ℝ) / 1024) * Real.sin (Real.pi * (u : ℝ) / 1024) = 0 := by
  have he : ∀ u ∈ range 1024,
      Real.sin (3 * Real.pi * (u : ℝ) / 1024) * Real.sin (Real.pi * (u : ℝ) / 1024) =
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ)) -
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ)) := by
    intro u _
    set x : ℝ := Real.pi * (u : ℝ) / 1024
    have hsub := Real.cos_sub (3 * x) x
    have hadd := Real.cos_add (3 * x) x
    rw [show 3 * x - x = 2 * x by ring] at hsub
    rw [show 3 * x + x = 4 * x by ring] at hadd
    have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ) = 2 * x := by dsimp [x]; push_cast; ring
    have h2 : 2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ) = 4 * x := by dsimp [x]; ring
    have h3 : 3 * Real.pi * (u : ℝ) / 1024 = 3 * x := by dsimp [x]; ring
    rw [h1, h2, h3]; linarith
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_cos_eq_zero 1024 1 (by decide) (by decide), sum_cos_eq_zero 1024 2 (by decide) (by decide)]
  ring

theorem sum_sin_sq_1024 :
    ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) ^ 2 = 512 := by
  have he : ∀ u ∈ range 1024,
      Real.sin (Real.pi * (u : ℝ) / 1024) ^ 2 =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ)) := by
    intro u _
    rw [Real.sin_sq_eq_half_sub]
    have : 2 * (Real.pi * (u : ℝ) / 1024) = 2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ) := by push_cast; ring
    rw [this]; ring
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_cos_eq_zero 1024 1 (by decide) (by decide)]
  norm_num

theorem win2_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    0 ≤ Real.cos alpha2 * Real.sin x - Real.sin alpha2 * Real.sin (3 * x) := by
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have hs_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  have h3x : Real.sin (3 * x) = 3 * Real.sin x - 4 * Real.sin x ^ 3 := by
    rw [show 3 * x = 2 * x + x by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq x
    nlinarith
  have hle : Real.sin (3 * x) ≤ 3 * Real.sin x := by nlinarith [pow_nonneg hs_nn 3]
  nlinarith

theorem sum_win2_1024_le :
    ∑ u ∈ range 1024,
      (Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / 1024) -
       Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / 1024)) ≤ 652 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have h1 := sum_sin_1024_le
  have h1_nn : 0 ≤ ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) :=
    Finset.sum_nonneg (fun u hu => Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by have : (u : ℝ) ≤ 1024 := by exact_mod_cast (mem_range.mp hu).le
          nlinarith [Real.pi_pos]))
  have h3 := sum_sin3_1024_nonneg
  nlinarith

/-! ### Part 2: Rational 512-subinterval evaluator and tight 2-mode bounds (`U3`, `U5`, `L6`, `P2`) -/

def piLoQ : ℚ := 314159 / 100000
def piHiQ : ℚ := 31416 / 10000
def sqrt2LoQ : ℚ := 141421 / 100000
def cosAlphaLoQ : ℚ := 995184 / 1000000
def cosAlphaHiQ : ℚ := 995185 / 1000000
def sinAlphaLoQ : ℚ := 98017 / 1000000
def sinAlphaHiQ : ℚ := 98018 / 1000000

def cosLoQ (t : ℚ) : ℚ :=
  if t ≤ 1 / 4 then
    let x := piHiQ * t
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
  else
    let y := piLoQ * (1 / 2 - t)
    y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040

def cosHiQ (t : ℚ) : ℚ :=
  if t ≤ 1 / 4 then
    let x := piLoQ * t
    1 - x ^ 2 / 2 + x ^ 4 / 24
  else
    let y := piHiQ * (1 / 2 - t)
    y - y ^ 3 / 6 + y ^ 5 / 120

def sincLoQ (u : ℚ) : ℚ :=
  let x := piHiQ * u
  piLoQ * (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040)

def sincHiQ (u : ℚ) : ℚ :=
  let x := piLoQ * u
  piHiQ * (1 - x ^ 2 / 6 + x ^ 4 / 120)

def reLoQ (t : ℚ) : ℚ :=
  if t = 1 / 2 then
    sqrt2LoQ * (cosAlphaLoQ / 2 - piHiQ * (652 / 1048576))
  else
    sqrt2LoQ * cosLoQ t *
      (2 * cosAlphaLoQ / (piHiQ * (1 - 4 * t ^ 2)) - 6 * sinAlphaHiQ / (piLoQ * (9 - 4 * t ^ 2))) -
      (15 / 10) * piHiQ / 4194304 - (15 / 10) * (2 * piHiQ * t) * (652 / 1048576)

theorem cosLoQ_le_cos (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((cosLoQ t : ℚ) : ℝ) ≤ Real.cos (Real.pi * (t : ℝ)) := by
  have hpi_lo : ((piLoQ : ℚ) : ℝ) ≤ Real.pi := by
    unfold piLoQ; push_cast; linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi ≤ ((piHiQ : ℚ) : ℝ) := by
    unfold piHiQ; push_cast; linarith [Real.pi_lt_d6]
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht0
  have ht1R : (t : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht1
  unfold cosLoQ
  split_ifs with hq
  · have hqR : (t : ℝ) ≤ 1 / 4 := by simpa using Rat.cast_le (K := ℝ).mpr hq
    set x : ℝ := ((piHiQ : ℚ) : ℝ) * (t : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; unfold piHiQ; push_cast; positivity
    have hx_le : Real.pi * (t : ℝ) ≤ x := mul_le_mul_of_nonneg_right hpi_hi ht0R
    have hx_pi : x ≤ Real.pi := by
      dsimp [x]; unfold piHiQ; push_cast; linarith [Real.pi_gt_d6]
    have hanti : Real.cos x ≤ Real.cos (Real.pi * (t : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hx_le.trans hx_pi⟩ ⟨hx0, hx_pi⟩ hx_le
    have htay := cos_ge_sextic hx0
    push_cast; exact htay.trans hanti
  · have hqR : 1 / 4 < (t : ℝ) := by simpa using Rat.cast_lt (K := ℝ).mpr (lt_of_not_ge hq)
    set y : ℝ := ((piLoQ : ℚ) : ℝ) * (1 / 2 - (t : ℝ))
    have hy0 : 0 ≤ y := by dsimp [y]; unfold piLoQ; push_cast; nlinarith
    have hy_le : y ≤ Real.pi * (1 / 2 - (t : ℝ)) := mul_le_mul_of_nonneg_right hpi_lo (by linarith)
    have hy_pi2 : Real.pi * (1 / 2 - (t : ℝ)) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hmono : Real.sin y ≤ Real.sin (Real.pi * (1 / 2 - (t : ℝ))) :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hy_le.trans hy_pi2⟩
        ⟨by linarith [Real.pi_pos], hy_pi2⟩ hy_le
    have hcos_eq : Real.sin (Real.pi * (1 / 2 - (t : ℝ))) = Real.cos (Real.pi * (t : ℝ)) := by
      rw [show Real.pi * (1 / 2 - (t : ℝ)) = Real.pi / 2 - Real.pi * (t : ℝ) by ring, Real.sin_pi_div_two_sub]
    have htay := sin_ge_septic hy0
    push_cast; rw [← hcos_eq]; exact htay.trans hmono

theorem cos_le_cosHiQ (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.cos (Real.pi * (t : ℝ)) ≤ ((cosHiQ t : ℚ) : ℝ) := by
  have hpi_lo : ((piLoQ : ℚ) : ℝ) ≤ Real.pi := by
    unfold piLoQ; push_cast; linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi ≤ ((piHiQ : ℚ) : ℝ) := by
    unfold piHiQ; push_cast; linarith [Real.pi_lt_d6]
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht0
  have ht1R : (t : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht1
  unfold cosHiQ
  split_ifs with hq
  · set x : ℝ := ((piLoQ : ℚ) : ℝ) * (t : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; unfold piLoQ; push_cast; positivity
    have hx_le : x ≤ Real.pi * (t : ℝ) := mul_le_mul_of_nonneg_right hpi_lo ht0R
    have hx_pi : Real.pi * (t : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hanti : Real.cos (Real.pi * (t : ℝ)) ≤ Real.cos x :=
      Real.strictAntiOn_cos.antitoneOn ⟨hx0, hx_le.trans hx_pi⟩ ⟨by positivity, hx_pi⟩ hx_le
    have htay := cos_le_quartic hx0
    push_cast; exact hanti.trans htay
  · have hqR : 1 / 4 < (t : ℝ) := by simpa using Rat.cast_lt (K := ℝ).mpr (lt_of_not_ge hq)
    set y : ℝ := ((piHiQ : ℚ) : ℝ) * (1 / 2 - (t : ℝ))
    have hy0 : 0 ≤ y := by dsimp [y]; unfold piHiQ; push_cast; nlinarith
    have hy_le : Real.pi * (1 / 2 - (t : ℝ)) ≤ y := mul_le_mul_of_nonneg_right hpi_hi (by linarith)
    have hy_pi2 : y ≤ Real.pi / 2 := by
      dsimp [y]; unfold piHiQ; push_cast; linarith [Real.pi_gt_d6]
    have hmono : Real.sin (Real.pi * (1 / 2 - (t : ℝ))) ≤ Real.sin y :=
      Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith [Real.pi_pos], hy_le.trans hy_pi2⟩
        ⟨by linarith [Real.pi_pos], hy_pi2⟩ hy_le
    have hcos_eq : Real.sin (Real.pi * (1 / 2 - (t : ℝ))) = Real.cos (Real.pi * (t : ℝ)) := by
      rw [show Real.pi * (1 / 2 - (t : ℝ)) = Real.pi / 2 - Real.pi * (t : ℝ) by ring, Real.sin_pi_div_two_sub]
    have htay := sin_le_quintic hy0
    push_cast; rw [← hcos_eq]; exact hmono.trans htay

theorem cos_add_int_mul_pi_sq (x : ℝ) (k : ℤ) :
    Real.cos (x + (k : ℝ) * Real.pi) ^ 2 = Real.cos x ^ 2 := by
  rw [Real.cos_add_int_mul_pi, mul_pow]
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [h1, one_mul]

/-! ### Part 3: Exact `d`-disjoint cosine Fourier average and `497519 / 500000` theorem -/

theorem sum_cos_int_eval (r : ℕ) (hr : 0 < r) (M : ℤ) :
    ∑ k ∈ range r, Real.cos (2 * Real.pi * (M : ℝ) * (k : ℝ) / r) =
      if (r : ℤ) ∣ M then (r : ℝ) else 0 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have h1 : ∀ k ∈ range r, Real.cos (2 * Real.pi * ((r * q : ℤ) : ℝ) * (k : ℝ) / r) = 1 := by
      intro k _
      have heq : 2 * Real.pi * ((r * q : ℤ) : ℝ) * (k : ℝ) / r = ((q * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hrR.ne']
      rw [heq, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl h1]; simp
  · set m : ℕ := (M % (r : ℤ)).toNat
    have hm_mod : (m : ℤ) = M % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg M (by omega))
    have hm_ndvd : ¬ r ∣ m := by
      intro ⟨q, hq⟩
      have h1 : (r : ℤ) ∣ (m : ℤ) := ⟨q, by exact_mod_cast hq⟩
      rw [hm_mod] at h1
      have h2 := Int.emod_eq_zero_of_dvd h1
      rw [Int.emod_emod] at h2
      exact hdvd (Int.dvd_of_emod_eq_zero h2)
    have hterm : ∀ k ∈ range r,
        Real.cos (2 * Real.pi * (M : ℝ) * (k : ℝ) / r) =
          Real.cos (2 * Real.pi * (m : ℝ) * (k : ℝ) / r) := by
      intro k _
      have hdiv : (M : ℝ) = (m : ℝ) + (r : ℝ) * ((M / (r : ℤ) : ℤ) : ℝ) := by
        have h : (m : ℤ) + (r : ℤ) * (M / (r : ℤ)) = M := by rw [hm_mod]; exact Int.emod_add_mul_ediv M (r : ℤ)
        have h' : (((m : ℤ) + (r : ℤ) * (M / (r : ℤ)) : ℤ) : ℝ) = (M : ℝ) := by exact_mod_cast h
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h'
        exact h'.symm
      have heq : 2 * Real.pi * (M : ℝ) * (k : ℝ) / r =
          2 * Real.pi * (m : ℝ) * (k : ℝ) / r + (((M / (r : ℤ)) * (k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hdiv]; push_cast; field_simp [hrR.ne']
      rw [heq, Real.cos_add_int_mul_two_pi]
    rw [Finset.sum_congr rfl hterm]
    exact sum_cos_eq_zero r m hr hm_ndvd

theorem sum_cos_mul_cos_eq (r : ℕ) (hr : 0 < r) (A B : ℤ) :
    ∑ k ∈ range r, Real.cos (2 * Real.pi * (A : ℝ) * (k : ℝ) / r) *
        Real.cos (2 * Real.pi * (B : ℝ) * (k : ℝ) / r) =
      ((if (r : ℤ) ∣ (A + B) then (r : ℝ) else 0) +
       (if (r : ℤ) ∣ (A - B) then (r : ℝ) else 0)) / 2 := by
  have hterm : ∀ k ∈ range r,
      Real.cos (2 * Real.pi * (A : ℝ) * (k : ℝ) / r) *
        Real.cos (2 * Real.pi * (B : ℝ) * (k : ℝ) / r) =
      (Real.cos (2 * Real.pi * ((A + B : ℤ) : ℝ) * (k : ℝ) / r) +
       Real.cos (2 * Real.pi * ((A - B : ℤ) : ℝ) * (k : ℝ) / r)) / 2 := by
    intro k _
    have h1 : 2 * Real.pi * ((A + B : ℤ) : ℝ) * (k : ℝ) / r =
        2 * Real.pi * (A : ℝ) * (k : ℝ) / r + 2 * Real.pi * (B : ℝ) * (k : ℝ) / r := by push_cast; ring
    have h2 : 2 * Real.pi * ((A - B : ℤ) : ℝ) * (k : ℝ) / r =
        2 * Real.pi * (A : ℝ) * (k : ℝ) / r - 2 * Real.pi * (B : ℝ) * (k : ℝ) / r := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_cos_int_eval r hr (A + B), sum_cos_int_eval r hr (A - B)]

theorem cross13_tight_pointwise (p1 p3 p5 q1 q3 q5 u3L u5L l1L u3R u5R l1R : ℝ)
    (hp1_le : p1 ≤ p3) (hp3_le : p3 ≤ p5) (hq1_le : q1 ≤ q3) (hq3_le : q3 ≤ q5)
    (hp3 : 1 - u3L ≤ p3) (hp5 : 1 - u5L ≤ p5) (hp1 : l1L ≤ p1)
    (hq3 : 1 - u3R ≤ q3) (hq5 : 1 - u5R ≤ q5) (hq1 : l1R ≤ q1)
    (hl1L : 0 ≤ l1L ∧ l1L + u3L ≤ 1) (hl1R : 0 ≤ l1R ∧ l1R + u3R ≤ 1) :
    (1 - u3L) * (1 - u3R) + (u3L - u5L) * l1R + l1L * (u3R - u5R) ≤
      p3 * q3 + (p5 - p3) * q1 + p1 * (q5 - q3) := by
  have h2 : (p5 - p3) * l1R ≤ (p5 - p3) * q1 := mul_le_mul_of_nonneg_left hq1 (by linarith)
  have h3 : l1L * (q5 - q3) ≤ p1 * (q5 - q3) := mul_le_mul_of_nonneg_right hp1 (by linarith)
  have h4 : (1 - u3L - l1L) * (1 - u3R - l1R) ≤ (p3 - l1L) * (q3 - l1R) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h5 : (1 - u5L) * l1R ≤ p5 * l1R := mul_le_mul_of_nonneg_right hp5 hl1R.1
  have h6 : l1L * (1 - u5R) ≤ l1L * q5 := mul_le_mul_of_nonneg_left hq5 hl1L.1
  have hid1 : (1 - u3L - l1L) * (1 - u3R - l1R) + (1 - u5L) * l1R + l1L * (1 - u5R) - l1L * l1R =
      (1 - u3L) * (1 - u3R) + (u3L - u5L) * l1R + l1L * (u3R - u5R) := by ring
  have hid2 : (p3 - l1L) * (q3 - l1R) + p5 * l1R + l1L * q5 - l1L * l1R =
      p3 * q3 + (p5 - p3) * l1R + l1L * (q5 - q3) := by ring
  linarith


theorem sincLoQ_le {u : ℝ} {u1 : ℚ} (hu0 : 0 < u) (hu : u ≤ (u1 : ℝ)) (hu1 : u1 ≤ 1 / 2) :
    ((sincLoQ u1 : ℚ) : ℝ) ≤ Real.sin (Real.pi * u) / u := by
  have hpi_lo : ((piLoQ : ℚ) : ℝ) ≤ Real.pi := by unfold piLoQ; push_cast; linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi ≤ ((piHiQ : ℚ) : ℝ) := by unfold piHiQ; push_cast; linarith [Real.pi_lt_d6]
  have hu1R : (u1 : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr hu1
  set a : ℝ := Real.pi * u
  set b : ℝ := ((piHiQ : ℚ) : ℝ) * (u1 : ℝ)
  have ha0 : 0 < a := mul_pos Real.pi_pos hu0
  have hab : a ≤ b := mul_le_mul hpi_hi hu hu0.le (by unfold piHiQ; push_cast; positivity)
  have hb2 : b ≤ 2 := by dsimp [b]; unfold piHiQ; push_cast; linarith
  have hsep := sin_ge_septic ha0.le
  have hdiv : 1 - a ^ 2 / 6 + a ^ 4 / 120 - a ^ 6 / 5040 ≤ Real.sin a / a := by
    rw [le_div_iff₀ ha0]
    nlinarith
  have hanti : 1 - b ^ 2 / 6 + b ^ 4 / 120 - b ^ 6 / 5040 ≤ 1 - a ^ 2 / 6 + a ^ 4 / 120 - a ^ 6 / 5040 := by
    have hfac : (1 - a ^ 2 / 6 + a ^ 4 / 120 - a ^ 6 / 5040) - (1 - b ^ 2 / 6 + b ^ 4 / 120 - b ^ 6 / 5040) =
        (b - a) * (b + a) * (1 / 6 - (a ^ 2 + b ^ 2) / 120 + (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) / 5040) := by ring
    have hpos1 : 0 ≤ (b - a) * (b + a) := mul_nonneg (by linarith) (by linarith)
    have ha2 : a ^ 2 ≤ 4 := by nlinarith
    have hb2' : b ^ 2 ≤ 4 := by nlinarith
    have hpos2 : 0 ≤ 1 / 6 - (a ^ 2 + b ^ 2) / 120 + (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) / 5040 := by
      have : 0 ≤ a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4 := by positivity
      linarith
    have := mul_nonneg hpos1 hpos2
    linarith
  have hpoly_nn : 0 ≤ 1 - b ^ 2 / 6 + b ^ 4 / 120 - b ^ 6 / 5040 := by
    have hb2' : b ^ 2 ≤ 4 := by nlinarith
    have hb4 : b ^ 4 ≤ 16 := by nlinarith
    have hb6 : b ^ 6 ≤ 64 := by nlinarith
    nlinarith
  have hmul := mul_le_mul hpi_lo (hanti.trans hdiv) hpoly_nn Real.pi_pos.le
  have heq : Real.pi * (Real.sin a / a) = Real.sin (Real.pi * u) / u := by
    dsimp only [a]; field_simp [Real.pi_pos.ne', hu0.ne']
  rw [heq] at hmul
  unfold sincLoQ; push_cast; exact hmul

theorem le_sincHiQ {u : ℝ} {u0 : ℚ} (hu0 : 0 ≤ u0) (hu : (u0 : ℝ) ≤ u) (hu_pos : 0 < u) (hu_hi : u ≤ 1 / 2) :
    Real.sin (Real.pi * u) / u ≤ ((sincHiQ u0 : ℚ) : ℝ) := by
  have hpi_lo : ((piLoQ : ℚ) : ℝ) ≤ Real.pi := by unfold piLoQ; push_cast; linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi ≤ ((piHiQ : ℚ) : ℝ) := by unfold piHiQ; push_cast; linarith [Real.pi_lt_d6]
  have hu0R : (0 : ℝ) ≤ (u0 : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hu0
  set a : ℝ := ((piLoQ : ℚ) : ℝ) * (u0 : ℝ)
  set b : ℝ := Real.pi * u
  have ha0 : 0 ≤ a := by dsimp [a]; unfold piLoQ; push_cast; positivity
  have hb0 : 0 < b := mul_pos Real.pi_pos hu_pos
  have hab : a ≤ b := mul_le_mul hpi_lo hu hu0R Real.pi_pos.le
  have hb2 : b ≤ 2 := by dsimp [b]; nlinarith [Real.pi_lt_four]
  have hq := sin_le_quintic hb0.le
  have hdiv : Real.sin b / b ≤ 1 - b ^ 2 / 6 + b ^ 4 / 120 := by
    rw [div_le_iff₀ hb0]
    nlinarith
  have hanti : 1 - b ^ 2 / 6 + b ^ 4 / 120 ≤ 1 - a ^ 2 / 6 + a ^ 4 / 120 := by
    have hfac : (1 - a ^ 2 / 6 + a ^ 4 / 120) - (1 - b ^ 2 / 6 + b ^ 4 / 120) =
        (b - a) * (b + a) * (1 / 6 - (a ^ 2 + b ^ 2) / 120) := by ring
    have hpos1 : 0 ≤ (b - a) * (b + a) := mul_nonneg (by linarith) (by linarith)
    have ha2 : a ^ 2 ≤ 4 := by nlinarith
    have hb2' : b ^ 2 ≤ 4 := by nlinarith
    have hpos2 : 0 ≤ 1 / 6 - (a ^ 2 + b ^ 2) / 120 := by linarith
    have := mul_nonneg hpos1 hpos2
    linarith
  have hsin_nn : 0 ≤ Real.sin b / b :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hb0.le (by dsimp [b]; nlinarith [Real.pi_pos])) hb0.le
  have hmul := mul_le_mul hpi_hi (hdiv.trans hanti) hsin_nn (by unfold piHiQ; push_cast; positivity)
  have heq : Real.pi * (Real.sin b / b) = Real.sin (Real.pi * u) / u := by
    dsimp only [b]; field_simp [Real.pi_pos.ne', hu_pos.ne']
  rw [heq] at hmul
  unfold sincHiQ; push_cast; exact hmul

def g2HiQ_iv (Rlo Rhi : ℚ) : ℚ :=
  (9962 / 10000) / (Rlo ^ 2 - 1 / 4) - (2940 / 10000) / (Rhi ^ 2 - 9 / 4)

def g2SumQ_iv (K : ℕ) (Rlo Rhi : ℚ) : ℚ :=
  match K with
  | 0 => 0
  | n + 1 => g2SumQ_iv n Rlo Rhi + (g2HiQ_iv (Rlo + (n : ℚ)) (Rhi + (n : ℚ))) ^ 2

def g2LoQ_iv (Rlo Rhi : ℚ) : ℚ :=
  (9951 / 10000) / (Rhi ^ 2 - 1 / 4) - (2941 / 10000) / (Rlo ^ 2 - 9 / 4)

def edge15HiQ (j : Fin 512) : ℚ :=
  if j.val = 511 then
    4806 / 1000000
  else
    let t0 : ℚ := (j.val : ℚ) / 1024
    let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
    let u0 : ℚ := 1 / 2 - t1
    let u1 : ℚ := 1 / 2 - t0
    let phi_lo : ℚ := 2 - t1
    let phi_hi : ℚ := 2 - t0
    let clo : ℚ := cosLoQ t1
    let chi : ℚ := cosHiQ t0
    let Alo : ℚ := (31677 / 100000) * clo / (phi_hi ^ 2 - 1 / 4)
    let Ahi : ℚ := (31680 / 100000) * chi / (phi_lo ^ 2 - 1 / 4)
    let Blo : ℚ := (9359 / 100000) * sincLoQ u1 / (3 + u1)
    let Bhi : ℚ := (9361 / 100000) * sincHiQ u0 / (3 + u0)
    let m : ℚ := max |Ahi - Blo| |Bhi - Alo|
    (50001 / 100000) * m ^ 2

def U3c0SplitQ : ℚ := (81 / 250 : ℚ)
def U3Q (c : ℚ) : ℚ := (60171 / 12500000 : ℚ) + (-3689443273491901484445369249 / 38146972656250000000000000000 : ℚ) * c + (62583013 / 50000000 : ℚ) * c ^ 2 + (-59883073 / 6250000 : ℚ) * c ^ 3 + (4464640979 / 100000000 : ℚ) * c ^ 4 + (-13133317039 / 100000000 : ℚ) * c ^ 5 + (4980325879 / 20000000 : ℚ) * c ^ 6 + (-30345161211 / 100000000 : ℚ) * c ^ 7 + (22944867769 / 100000000 : ℚ) * c ^ 8 + (-2448217731 / 25000000 : ℚ) * c ^ 9 + (1802550369 / 100000000 : ℚ) * c ^ 10
def U3R (c : ℝ) : ℝ := (60171 / 12500000 : ℝ) + (-3689443273491901484445369249 / 38146972656250000000000000000 : ℝ) * c + (62583013 / 50000000 : ℝ) * c ^ 2 + (-59883073 / 6250000 : ℝ) * c ^ 3 + (4464640979 / 100000000 : ℝ) * c ^ 4 + (-13133317039 / 100000000 : ℝ) * c ^ 5 + (4980325879 / 20000000 : ℝ) * c ^ 6 + (-30345161211 / 100000000 : ℝ) * c ^ 7 + (22944867769 / 100000000 : ℝ) * c ^ 8 + (-2448217731 / 25000000 : ℝ) * c ^ 9 + (1802550369 / 100000000 : ℝ) * c ^ 10
def U3D (c : ℝ) : ℝ := (-3689443273491901484445369249 / 38146972656250000000000000000 : ℝ) + (62583013 / 25000000 : ℝ) * c + (-179649219 / 6250000 : ℝ) * c ^ 2 + (4464640979 / 25000000 : ℝ) * c ^ 3 + (-13133317039 / 20000000 : ℝ) * c ^ 4 + (14940977637 / 10000000 : ℝ) * c ^ 5 + (-212416128477 / 100000000 : ℝ) * c ^ 6 + (22944867769 / 12500000 : ℝ) * c ^ 7 + (-22033959579 / 25000000 : ℝ) * c ^ 8 + (1802550369 / 10000000 : ℝ) * c ^ 9

theorem U3Q_cast (c : ℚ) : ((U3Q c : ℚ) : ℝ) = U3R (c : ℝ) := by
  unfold U3Q U3R; push_cast; ring

def U5c0Q : ℚ := (183 / 31250000 : ℚ)
def U5c1Q : ℚ := (185849 / 200000000 : ℚ)
def U5c2Q : ℚ := (6851 / 62500000 : ℚ)
def U5c3Q : ℚ := (1677 / 50000000 : ℚ)

def U3cellMinQ (clo chi : ℚ) : ℚ :=
  if chi ≤ U3c0SplitQ then U3Q chi
  else if U3c0SplitQ ≤ clo then U3Q clo
  else U3Q U3c0SplitQ

def subOK512 (j : Fin 512) : Bool :=
  let t0 : ℚ := (j.val : ℚ) / 1024
  let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  let clo : ℚ := (cosLoQ t1) ^ 2
  let chi : ℚ := (cosHiQ t0) ^ 2
  let s_rad1 : ℚ := g2HiQ_iv (2 + t0) (2 + t1) ^ 2 + g2SumQ_iv 14 (3 - t1) (3 - t0) + g2SumQ_iv 13 (3 + t0) (3 + t1)
  let K3r : ℚ := (50662 / 1000000) * s_rad1 + 64 / 10000000
  let s_rad2 : ℚ := g2SumQ_iv 14 (3 - t1) (3 - t0) + g2SumQ_iv 13 (3 + t0) (3 + t1)
  let K5 : ℚ := (50662 / 1000000) * s_rad2 + 64 / 10000000
  decide (0 ≤ cosLoQ t1 ∧ cosHiQ t0 ≤ 1 ∧ 0 ≤ reLoQ t1 ∧
    edge15HiQ j + chi * K3r + 49 / 10000000 ≤ U3cellMinQ clo chi ∧
    K5 * clo + 49 / 10000000 ≤ U5c0Q + U5c1Q * clo - U5c2Q * clo ^ 2 + U5c3Q * clo ^ 3 ∧
    K5 * chi + 49 / 10000000 ≤ U5c0Q + U5c1Q * chi - U5c2Q * chi ^ 2 + U5c3Q * chi ^ 3)

private theorem all_subOK512_c0 : ∀ i : Fin 16, subOK512 ⟨0 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c1 : ∀ i : Fin 16, subOK512 ⟨16 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c2 : ∀ i : Fin 16, subOK512 ⟨32 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c3 : ∀ i : Fin 16, subOK512 ⟨48 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c4 : ∀ i : Fin 16, subOK512 ⟨64 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c5 : ∀ i : Fin 16, subOK512 ⟨80 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c6 : ∀ i : Fin 16, subOK512 ⟨96 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c7 : ∀ i : Fin 16, subOK512 ⟨112 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c8 : ∀ i : Fin 16, subOK512 ⟨128 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c9 : ∀ i : Fin 16, subOK512 ⟨144 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c10 : ∀ i : Fin 16, subOK512 ⟨160 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c11 : ∀ i : Fin 16, subOK512 ⟨176 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c12 : ∀ i : Fin 16, subOK512 ⟨192 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c13 : ∀ i : Fin 16, subOK512 ⟨208 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c14 : ∀ i : Fin 16, subOK512 ⟨224 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c15 : ∀ i : Fin 16, subOK512 ⟨240 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c16 : ∀ i : Fin 16, subOK512 ⟨256 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c17 : ∀ i : Fin 16, subOK512 ⟨272 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c18 : ∀ i : Fin 16, subOK512 ⟨288 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c19 : ∀ i : Fin 16, subOK512 ⟨304 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c20 : ∀ i : Fin 16, subOK512 ⟨320 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c21 : ∀ i : Fin 16, subOK512 ⟨336 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c22 : ∀ i : Fin 16, subOK512 ⟨352 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c23 : ∀ i : Fin 16, subOK512 ⟨368 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c24 : ∀ i : Fin 16, subOK512 ⟨384 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c25 : ∀ i : Fin 16, subOK512 ⟨400 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c26 : ∀ i : Fin 16, subOK512 ⟨416 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c27 : ∀ i : Fin 16, subOK512 ⟨432 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c28 : ∀ i : Fin 16, subOK512 ⟨448 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c29 : ∀ i : Fin 16, subOK512 ⟨464 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c30 : ∀ i : Fin 16, subOK512 ⟨480 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK512_c31 : ∀ i : Fin 16, subOK512 ⟨496 + i.val, by omega⟩ = true := by decide +kernel

theorem all_subOK512 : ∀ j : Fin 512, subOK512 j = true := by
  intro j
  have hq : j.val / 16 < 32 := by omega
  match h : j.val / 16 with
  | 0 => have h0 := all_subOK512_c0 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 1 => have h0 := all_subOK512_c1 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 2 => have h0 := all_subOK512_c2 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 3 => have h0 := all_subOK512_c3 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 4 => have h0 := all_subOK512_c4 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 5 => have h0 := all_subOK512_c5 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 6 => have h0 := all_subOK512_c6 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 7 => have h0 := all_subOK512_c7 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 8 => have h0 := all_subOK512_c8 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 9 => have h0 := all_subOK512_c9 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 10 => have h0 := all_subOK512_c10 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 11 => have h0 := all_subOK512_c11 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 12 => have h0 := all_subOK512_c12 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 13 => have h0 := all_subOK512_c13 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 14 => have h0 := all_subOK512_c14 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 15 => have h0 := all_subOK512_c15 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 16 => have h0 := all_subOK512_c16 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 17 => have h0 := all_subOK512_c17 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 18 => have h0 := all_subOK512_c18 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 19 => have h0 := all_subOK512_c19 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 20 => have h0 := all_subOK512_c20 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 21 => have h0 := all_subOK512_c21 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 22 => have h0 := all_subOK512_c22 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 23 => have h0 := all_subOK512_c23 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 24 => have h0 := all_subOK512_c24 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 25 => have h0 := all_subOK512_c25 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 26 => have h0 := all_subOK512_c26 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 27 => have h0 := all_subOK512_c27 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 28 => have h0 := all_subOK512_c28 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 29 => have h0 := all_subOK512_c29 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 30 => have h0 := all_subOK512_c30 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 31 => have h0 := all_subOK512_c31 ⟨j.val % 16, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | n + 32 => exfalso; omega

theorem concave_cubic_ge_lin {a0 a1 a2 a3 K clo chi c : ℝ} (ha2 : 0 ≤ a2) (ha23 : 3 * a3 ≤ a2)
    (hclo : 0 ≤ clo) (hchi : chi ≤ 1) (hlo : clo ≤ c) (hhi : c ≤ chi)
    (h1 : K * clo ≤ a0 + a1 * clo - a2 * clo ^ 2 + a3 * clo ^ 3)
    (h2 : K * chi ≤ a0 + a1 * chi - a2 * chi ^ 2 + a3 * chi ^ 3) :
    K * c ≤ a0 + a1 * c - a2 * c ^ 2 + a3 * c ^ 3 := by
  by_cases heq : clo = chi
  · have hc : c = clo := by linarith
    subst hc; exact h1
  · have hd : 0 < chi - clo := sub_pos.mpr (lt_of_le_of_ne (by linarith) heq)
    have hid : (chi - clo) * (a0 + a1 * c - a2 * c ^ 2 + a3 * c ^ 3 - K * c) -
        (chi - c) * (a0 + a1 * clo - a2 * clo ^ 2 + a3 * clo ^ 3 - K * clo) -
        (c - clo) * (a0 + a1 * chi - a2 * chi ^ 2 + a3 * chi ^ 3 - K * chi) =
        (chi - clo) * (c - clo) * (chi - c) * (a2 - a3 * (c + clo + chi)) := by ring
    have hfac : 0 ≤ a2 - a3 * (c + clo + chi) := by
      by_cases ha3 : 0 ≤ a3
      · have hs : c + clo + chi ≤ 3 := by linarith
        nlinarith
      · have hs : 0 ≤ c + clo + chi := by linarith
        nlinarith
    have hprod : 0 ≤ (chi - clo) * (c - clo) * (chi - c) * (a2 - a3 * (c + clo + chi)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hd.le (by linarith)) (by linarith)) hfac
    have hA : 0 ≤ (chi - c) * (a0 + a1 * clo - a2 * clo ^ 2 + a3 * clo ^ 3 - K * clo) :=
      mul_nonneg (by linarith) (by linarith)
    have hB : 0 ≤ (c - clo) * (a0 + a1 * chi - a2 * chi ^ 2 + a3 * chi ^ 3 - K * chi) :=
      mul_nonneg (by linarith) (by linarith)
    have hmain : 0 ≤ (chi - clo) * (a0 + a1 * c - a2 * c ^ 2 + a3 * c ^ 3 - K * c) := by linarith
    have := (mul_nonneg_iff_of_pos_left hd).mp hmain
    linarith

theorem cubic_mono {b0 b1 b2 b3 x y : ℝ} (hb3 : 0 < b3) (hdisc : b2 ^ 2 ≤ 3 * b1 * b3) (hxy : x ≤ y) :
    b0 + b1 * x - b2 * x ^ 2 + b3 * x ^ 3 ≤ b0 + b1 * y - b2 * y ^ 2 + b3 * y ^ 3 := by
  have hid : (b0 + b1 * y - b2 * y ^ 2 + b3 * y ^ 3) - (b0 + b1 * x - b2 * x ^ 2 + b3 * x ^ 3) =
      (y - x) * (b1 - b2 * (x + y) + b3 * (x ^ 2 + x * y + y ^ 2)) := by ring
  have hid2 : 12 * b3 * (b1 - b2 * (x + y) + b3 * (x ^ 2 + x * y + y ^ 2)) =
      (3 * b3 * (x + y) - 2 * b2) ^ 2 + 3 * b3 ^ 2 * (x - y) ^ 2 + (12 * b1 * b3 - 4 * b2 ^ 2) := by ring
  have hin : 0 ≤ b1 - b2 * (x + y) + b3 * (x ^ 2 + x * y + y ^ 2) := by
    have h12 : 0 ≤ 12 * b3 * (b1 - b2 * (x + y) + b3 * (x ^ 2 + x * y + y ^ 2)) := by
      rw [hid2]; nlinarith [sq_nonneg (3 * b3 * (x + y) - 2 * b2), sq_nonneg (x - y), sq_nonneg b3]
    have h12b : (0 : ℝ) < 12 * b3 := by linarith
    exact (mul_nonneg_iff_of_pos_left h12b).mp h12
  have := mul_nonneg (sub_nonneg.mpr hxy) hin
  linarith

theorem exists_sub512 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∃ j : Fin 512, (((j.val : ℚ) / 1024 : ℚ) : ℝ) ≤ t ∧ t ≤ ((((j.val + 1 : ℕ) : ℚ) / 1024 : ℚ) : ℝ) := by
  by_cases htop : t = 1 / 2
  · refine ⟨⟨511, by decide⟩, ?_, ?_⟩ <;> (push_cast; linarith)
  · have hlt : t < 1 / 2 := lt_of_le_of_ne ht1 htop
    let n : ℕ := Nat.floor (1024 * t)
    have hn_lt : n < 512 := by
      have h1 : (n : ℝ) ≤ 1024 * t := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) < 512 := by linarith
      exact_mod_cast h2
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have h1 : (n : ℝ) ≤ 1024 * t := Nat.floor_le (by positivity)
      push_cast; linarith
    · have h2 : 1024 * t < (n : ℝ) + 1 := Nat.lt_floor_add_one (1024 * t)
      push_cast; linarith


theorem cos_sq_bounds_sub512 (j : Fin 512) {t : ℝ}
    (ht0 : (((j.val : ℚ) / 1024 : ℚ) : ℝ) ≤ t) (ht1 : t ≤ ((((j.val + 1 : ℕ) : ℚ) / 1024 : ℚ) : ℝ)) :
    (((cosLoQ (((j.val + 1 : ℕ) : ℚ) / 1024) ^ 2 : ℚ) : ℝ)) ≤ Real.cos (Real.pi * t) ^ 2 ∧
    Real.cos (Real.pi * t) ^ 2 ≤ (((cosHiQ ((j.val : ℚ) / 1024) ^ 2 : ℚ) : ℝ)) := by
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht0q_nn : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
  have ht0q_le : t0q ≤ 1 / 2 := by
    dsimp [t0q]; have : (j.val : ℚ) ≤ 512 := by exact_mod_cast j.isLt.le
    linarith
  have ht1q_nn : (0 : ℚ) ≤ t1q := by dsimp [t1q]; positivity
  have ht1q_le : t1q ≤ 1 / 2 := by
    dsimp [t1q]; have : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
    linarith
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_nn
  have ht0R_le : (t0q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_le
  have ht1R_nn : (0 : ℝ) ≤ (t1q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_nn
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_le
  have hlo1 := cosLoQ_le_cos t1q ht1q_nn ht1q_le
  have hhi0 := cos_le_cosHiQ t0q ht0q_nn ht0q_le
  have hcl_nn : (0 : ℝ) ≤ ((cosLoQ t1q : ℚ) : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hj.1
  have ht_nn : 0 ≤ t := ht0R_nn.trans ht0
  have ht_le : t ≤ 1 / 2 := ht1.trans ht1R_le
  have hanti1 : Real.cos (Real.pi * (t1q : ℝ)) ≤ Real.cos (Real.pi * t) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left ht1 Real.pi_pos.le)
  have hanti0 : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * (t0q : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left ht0 Real.pi_pos.le)
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) := hcl_nn.trans (hlo1.trans hanti1)
  constructor
  · rw [Rat.cast_pow]; exact pow_le_pow_left₀ hcl_nn (hlo1.trans hanti1) 2
  · rw [Rat.cast_pow]; exact pow_le_pow_left₀ hcos_nn (hanti0.trans hhi0) 2

theorem chi_le_one512 (j : Fin 512) :
    (((cosHiQ ((j.val : ℚ) / 1024) ^ 2 : ℚ) : ℝ)) ≤ 1 := by
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  have ht0q_nn : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
  have ht0q_le : t0q ≤ 1 / 2 := by
    dsimp [t0q]; have : (j.val : ℚ) ≤ 512 := by exact_mod_cast j.isLt.le
    linarith
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_nn
  have ht0R_le : (t0q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_le
  have h1 : ((cosHiQ t0q : ℚ) : ℝ) ≤ 1 := by simpa using Rat.cast_le (K := ℝ).mpr hj.2.1
  have h0 : 0 ≤ Real.cos (Real.pi * (t0q : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h2 : 0 ≤ ((cosHiQ t0q : ℚ) : ℝ) := h0.trans (cos_le_cosHiQ t0q ht0q_nn ht0q_le)
  rw [Rat.cast_pow]; nlinarith

theorem U3R_hasDerivAt (x : ℝ) : HasDerivAt U3R (U3D x) x := by
  have h := (((((((((((hasDerivAt_const x (60171 / 12500000 : ℝ)).add ((hasDerivAt_id x).const_mul (-3689443273491901484445369249 / 38146972656250000000000000000 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (62583013 / 50000000 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-59883073 / 6250000 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (4464640979 / 100000000 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-13133317039 / 100000000 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (4980325879 / 20000000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (-30345161211 / 100000000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (22944867769 / 100000000 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul (-2448217731 / 25000000 : ℝ))).add ((hasDerivAt_pow 10 x).const_mul (1802550369 / 100000000 : ℝ)))
  have hf : U3R = fun y => (60171 / 12500000 : ℝ) + (-3689443273491901484445369249 / 38146972656250000000000000000 : ℝ) * id y + (62583013 / 50000000 : ℝ) * y ^ 2 + (-59883073 / 6250000 : ℝ) * y ^ 3 + (4464640979 / 100000000 : ℝ) * y ^ 4 + (-13133317039 / 100000000 : ℝ) * y ^ 5 + (4980325879 / 20000000 : ℝ) * y ^ 6 + (-30345161211 / 100000000 : ℝ) * y ^ 7 + (22944867769 / 100000000 : ℝ) * y ^ 8 + (-2448217731 / 25000000 : ℝ) * y ^ 9 + (1802550369 / 100000000 : ℝ) * y ^ 10 := by
    funext y; unfold U3R; simp only [id]
  rw [hf]
  convert h using 1
  unfold U3D; simp only [id, Nat.cast_ofNat]; ring

theorem U3D_nonpos_left (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ (81 / 250 : ℝ)) : U3D c ≤ 0 := by
  have hu : 0 ≤ c := by linarith
  have hv : 0 ≤ ((81 / 250 : ℝ) - c) := by linarith
  have he : -U3D c = (45548682388788907215374929 / 18530201888518410000000 : ℝ) * c ^ 0 * ((81 / 250 : ℝ) - c) ^ 9 + (27961743794022039938374361 / 18530201888518410000000 : ℝ) * c ^ 1 * ((81 / 250 : ℝ) - c) ^ 8 + (1248694209061102438374361 / 4632550472129602500000 : ℝ) * c ^ 2 * ((81 / 250 : ℝ) - c) ^ 7 + (54381826252970371835373509 / 4632550472129602500000 : ℝ) * c ^ 3 * ((81 / 250 : ℝ) - c) ^ 6 + (217498384160790754177995527 / 9265100944259205000000 : ℝ) * c ^ 4 * ((81 / 250 : ℝ) - c) ^ 5 + (178179623428654470974870527 / 9265100944259205000000 : ℝ) * c ^ 5 * ((81 / 250 : ℝ) - c) ^ 4 + (18528873704623289878038317 / 2316275236064801250000 : ℝ) * c ^ 6 * ((81 / 250 : ℝ) - c) ^ 3 + (1955889418674306004374059 / 1158137618032400625000 : ℝ) * c ^ 7 * ((81 / 250 : ℝ) - c) ^ 2 + (2711471403579556631303761 / 18530201888518410000000 : ℝ) * c ^ 8 * ((81 / 250 : ℝ) - c) ^ 1 + (0 : ℝ) * c ^ 9 * ((81 / 250 : ℝ) - c) ^ 0 := by unfold U3D; ring
  suffices hneg : 0 ≤ -U3D c by linarith
  rw [he]
  have t0 : 0 ≤ (45548682388788907215374929 / 18530201888518410000000 : ℝ) * c ^ 0 * ((81 / 250 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
  have t1 : 0 ≤ (27961743794022039938374361 / 18530201888518410000000 : ℝ) * c ^ 1 * ((81 / 250 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
  have t2 : 0 ≤ (1248694209061102438374361 / 4632550472129602500000 : ℝ) * c ^ 2 * ((81 / 250 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
  have t3 : 0 ≤ (54381826252970371835373509 / 4632550472129602500000 : ℝ) * c ^ 3 * ((81 / 250 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
  have t4 : 0 ≤ (217498384160790754177995527 / 9265100944259205000000 : ℝ) * c ^ 4 * ((81 / 250 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
  have t5 : 0 ≤ (178179623428654470974870527 / 9265100944259205000000 : ℝ) * c ^ 5 * ((81 / 250 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
  have t6 : 0 ≤ (18528873704623289878038317 / 2316275236064801250000 : ℝ) * c ^ 6 * ((81 / 250 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
  have t7 : 0 ≤ (1955889418674306004374059 / 1158137618032400625000 : ℝ) * c ^ 7 * ((81 / 250 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
  have t8 : 0 ≤ (2711471403579556631303761 / 18530201888518410000000 : ℝ) * c ^ 8 * ((81 / 250 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
  have t9 : 0 ≤ (0 : ℝ) * c ^ 9 * ((81 / 250 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
  linarith

theorem U3D_nonneg_right (c : ℝ) (h0 : (81 / 250 : ℝ) ≤ c) (h1 : c ≤ 1) : 0 ≤ U3D c := by
  by_cases hc0 : c ≤ (206 / 375 : ℝ)
  · have hu : 0 ≤ (c - (81 / 250 : ℝ)) := by linarith
    have hv : 0 ≤ ((206 / 375 : ℝ) - c) := by linarith
    have he : U3D c = (0 : ℝ) * (c - (81 / 250 : ℝ)) ^ 0 * ((206 / 375 : ℝ) - c) ^ 9 + (17789963878885471057983975921 / 6654166091831798410000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 1 * ((206 / 375 : ℝ) - c) ^ 8 + (1231296105859727137070537493 / 83177076147897480125000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 2 * ((206 / 375 : ℝ) - c) ^ 7 + (25945978935734510719438252917 / 831770761478974801250000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 3 * ((206 / 375 : ℝ) - c) ^ 6 + (23418114489099627743675381103 / 665416609183179841000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 4 * ((206 / 375 : ℝ) - c) ^ 5 + (107733992255906163843375832707 / 3327083045915899205000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 5 * ((206 / 375 : ℝ) - c) ^ 4 + (9935466268110380456664283749 / 332708304591589920500000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 6 * ((206 / 375 : ℝ) - c) ^ 3 + (33129508007906545118142291741 / 1663541522957949602500000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 7 * ((206 / 375 : ℝ) - c) ^ 2 + (9514044361952666529831407673 / 1330833218366359682000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 8 * ((206 / 375 : ℝ) - c) ^ 1 + (6820015577967194823016603509 / 6654166091831798410000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 9 * ((206 / 375 : ℝ) - c) ^ 0 := by unfold U3D; ring
    rw [he]
    have t0 : 0 ≤ (0 : ℝ) * (c - (81 / 250 : ℝ)) ^ 0 * ((206 / 375 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
    have t1 : 0 ≤ (17789963878885471057983975921 / 6654166091831798410000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 1 * ((206 / 375 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
    have t2 : 0 ≤ (1231296105859727137070537493 / 83177076147897480125000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 2 * ((206 / 375 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
    have t3 : 0 ≤ (25945978935734510719438252917 / 831770761478974801250000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 3 * ((206 / 375 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
    have t4 : 0 ≤ (23418114489099627743675381103 / 665416609183179841000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 4 * ((206 / 375 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
    have t5 : 0 ≤ (107733992255906163843375832707 / 3327083045915899205000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 5 * ((206 / 375 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
    have t6 : 0 ≤ (9935466268110380456664283749 / 332708304591589920500000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 6 * ((206 / 375 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
    have t7 : 0 ≤ (33129508007906545118142291741 / 1663541522957949602500000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 7 * ((206 / 375 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
    have t8 : 0 ≤ (9514044361952666529831407673 / 1330833218366359682000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 8 * ((206 / 375 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
    have t9 : 0 ≤ (6820015577967194823016603509 / 6654166091831798410000000 : ℝ) * (c - (81 / 250 : ℝ)) ^ 9 * ((206 / 375 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
    linarith
  · by_cases hc1 : c ≤ (581 / 750 : ℝ)
    · have hu : 0 ≤ (c - (206 / 375 : ℝ)) := by linarith
      have hv : 0 ≤ ((581 / 750 : ℝ) - c) := by linarith
      have he : U3D c = (6820015577967194823016603509 / 6654166091831798410000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 0 * ((581 / 750 : ℝ) - c) ^ 9 + (75190058593646174165141824797 / 6654166091831798410000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 1 * ((581 / 750 : ℝ) - c) ^ 8 + (17673836315134445630022372921 / 332708304591589920500000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 2 * ((581 / 750 : ℝ) - c) ^ 7 + (227932187195255145461062980921 / 1663541522957949602500000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 3 * ((581 / 750 : ℝ) - c) ^ 6 + (53852415585761996698548195279 / 255929465070453785000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 4 * ((581 / 750 : ℝ) - c) ^ 5 + (661321265389398971550025736859 / 3327083045915899205000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 5 * ((581 / 750 : ℝ) - c) ^ 4 + (788010196643589838292415369 / 6654166091831798410000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 6 * ((581 / 750 : ℝ) - c) ^ 3 + (19166770156716413923403083311 / 415885380739487400625000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 7 * ((581 / 750 : ℝ) - c) ^ 2 + (75527951330823290839079941041 / 6654166091831798410000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 8 * ((581 / 750 : ℝ) - c) ^ 1 + (4483740689187849222152902689 / 3327083045915899205000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 9 * ((581 / 750 : ℝ) - c) ^ 0 := by unfold U3D; ring
      rw [he]
      have t0 : 0 ≤ (6820015577967194823016603509 / 6654166091831798410000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 0 * ((581 / 750 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
      have t1 : 0 ≤ (75190058593646174165141824797 / 6654166091831798410000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 1 * ((581 / 750 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
      have t2 : 0 ≤ (17673836315134445630022372921 / 332708304591589920500000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 2 * ((581 / 750 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
      have t3 : 0 ≤ (227932187195255145461062980921 / 1663541522957949602500000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 3 * ((581 / 750 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
      have t4 : 0 ≤ (53852415585761996698548195279 / 255929465070453785000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 4 * ((581 / 750 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
      have t5 : 0 ≤ (661321265389398971550025736859 / 3327083045915899205000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 5 * ((581 / 750 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
      have t6 : 0 ≤ (788010196643589838292415369 / 6654166091831798410000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 6 * ((581 / 750 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
      have t7 : 0 ≤ (19166770156716413923403083311 / 415885380739487400625000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 7 * ((581 / 750 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
      have t8 : 0 ≤ (75527951330823290839079941041 / 6654166091831798410000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 8 * ((581 / 750 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
      have t9 : 0 ≤ (4483740689187849222152902689 / 3327083045915899205000000 : ℝ) * (c - (206 / 375 : ℝ)) ^ 9 * ((581 / 750 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
      linarith
    · have hu : 0 ≤ (c - (581 / 750 : ℝ)) := by linarith
      have hv : 0 ≤ ((1 : ℝ) - c) := by linarith
      have he : U3D c = (4483740689187849222152902689 / 3327083045915899205000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 0 * ((1 : ℝ) - c) ^ 9 + (85886713479939281158424555763 / 6654166091831798410000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 1 * ((1 : ℝ) - c) ^ 8 + (3043268903909301135384423834 / 51985672592435925078125 : ℝ) * (c - (581 / 750 : ℝ)) ^ 2 * ((1 : ℝ) - c) ^ 7 + (134045406959643457643302888761 / 831770761478974801250000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 3 * ((1 : ℝ) - c) ^ 6 + (934289762139576982228750535691 / 3327083045915899205000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 4 * ((1 : ℝ) - c) ^ 5 + (989180216560520991905313035691 / 3327083045915899205000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 5 * ((1 : ℝ) - c) ^ 4 + (282961946152888818102552261897 / 1663541522957949602500000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 6 * ((1 : ℝ) - c) ^ 3 + (64780460111246662138817040813 / 1663541522957949602500000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 7 * ((1 : ℝ) - c) ^ 2 + (1394345730273626767589291601 / 511858930140907570000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 8 * ((1 : ℝ) - c) ^ 1 + (22526908694338923560128976757 / 6654166091831798410000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 9 * ((1 : ℝ) - c) ^ 0 := by unfold U3D; ring
      rw [he]
      have t0 : 0 ≤ (4483740689187849222152902689 / 3327083045915899205000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 0 * ((1 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
      have t1 : 0 ≤ (85886713479939281158424555763 / 6654166091831798410000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 1 * ((1 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
      have t2 : 0 ≤ (3043268903909301135384423834 / 51985672592435925078125 : ℝ) * (c - (581 / 750 : ℝ)) ^ 2 * ((1 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
      have t3 : 0 ≤ (134045406959643457643302888761 / 831770761478974801250000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 3 * ((1 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
      have t4 : 0 ≤ (934289762139576982228750535691 / 3327083045915899205000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 4 * ((1 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
      have t5 : 0 ≤ (989180216560520991905313035691 / 3327083045915899205000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 5 * ((1 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
      have t6 : 0 ≤ (282961946152888818102552261897 / 1663541522957949602500000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 6 * ((1 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
      have t7 : 0 ≤ (64780460111246662138817040813 / 1663541522957949602500000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 7 * ((1 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
      have t8 : 0 ≤ (1394345730273626767589291601 / 511858930140907570000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 8 * ((1 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
      have t9 : 0 ≤ (22526908694338923560128976757 / 6654166091831798410000000 : ℝ) * (c - (581 / 750 : ℝ)) ^ 9 * ((1 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
      linarith

theorem U3R_anti_left {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (81 / 250 : ℝ)) : U3R y ≤ U3R x := by
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope U3R U3D h
      (fun z _ => (U3R_hasDerivAt z).continuousAt.continuousWithinAt) (fun z _ => U3R_hasDerivAt z)
    have hd := U3D_nonpos_left ξ (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [hslope] at hd
    have hyx : 0 < y - x := by linarith
    have : (U3R y - U3R x) / (y - x) ≤ 0 := hd
    have := (div_nonpos_iff.mp this)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

theorem U3R_mono_right {x y : ℝ} (hx : (81 / 250 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : U3R x ≤ U3R y := by
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope U3R U3D h
      (fun z _ => (U3R_hasDerivAt z).continuousAt.continuousWithinAt) (fun z _ => U3R_hasDerivAt z)
    have hd := U3D_nonneg_right ξ (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [hslope] at hd
    have hyx : 0 < y - x := by linarith
    have := (div_nonneg_iff.mp hd)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

theorem U3R_nonneg (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ U3R c := by
  have hmin : 0 ≤ U3R (81 / 250 : ℝ) := by unfold U3R; norm_num
  by_cases hc : c ≤ (81 / 250 : ℝ)
  · exact hmin.trans (U3R_anti_left h0 hc le_rfl)
  · exact hmin.trans (U3R_mono_right le_rfl (by linarith) h1)

theorem U3R_cell_ge {clo chi : ℚ} {c : ℝ} (hclo0 : (0 : ℝ) ≤ (clo : ℝ)) (hchi1 : (chi : ℝ) ≤ 1)
    (hc1 : (clo : ℝ) ≤ c) (hc2 : c ≤ (chi : ℝ)) :
    ((U3cellMinQ clo chi : ℚ) : ℝ) ≤ U3R c := by
  unfold U3cellMinQ
  split_ifs with h1 h2
  · rw [U3Q_cast]
    have h1R : (chi : ℝ) ≤ (81 / 250 : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr h1; unfold U3c0SplitQ at this; push_cast at this; exact this
    exact U3R_anti_left (hclo0.trans hc1) hc2 h1R
  · rw [U3Q_cast]
    have h2R : (81 / 250 : ℝ) ≤ (clo : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr h2; unfold U3c0SplitQ at this; push_cast at this; exact this
    exact U3R_mono_right h2R hc1 (hc2.trans hchi1)
  · rw [U3Q_cast]
    have h1R : (81 / 250 : ℝ) = ((U3c0SplitQ : ℚ) : ℝ) := by unfold U3c0SplitQ; push_cast; rfl
    rw [← h1R]
    by_cases hle : c ≤ (81 / 250 : ℝ)
    · exact U3R_anti_left (hclo0.trans hc1) hle le_rfl
    · exact U3R_mono_right le_rfl (by linarith) (hc2.trans hchi1)

theorem g2Hi_sq_le_iv {Rlo Rhi : ℚ} {x : ℝ} (hlo2 : (2 : ℝ) ≤ (Rlo : ℝ))
    (h1 : (Rlo : ℝ) ≤ x) (h2 : x ≤ (Rhi : ℝ)) :
    g2Hi x ^ 2 ≤ ((g2HiQ_iv Rlo Rhi : ℚ) : ℝ) ^ 2 := by
  have hx2 : 2 ≤ x := hlo2.trans h1
  have hRlo_q1 : 0 < (Rlo : ℝ) ^ 2 - 1 / 4 := by nlinarith
  have hx_q1 : 0 < x ^ 2 - 1 / 4 := by nlinarith
  have hx_q3 : 0 < x ^ 2 - 9 / 4 := by nlinarith
  have hRhi_q3 : 0 < (Rhi : ℝ) ^ 2 - 9 / 4 := by nlinarith
  have hA : (9962 / 10000 : ℝ) / (x ^ 2 - 1 / 4) ≤ (9962 / 10000 : ℝ) / ((Rlo : ℝ) ^ 2 - 1 / 4) :=
    div_le_div_of_nonneg_left (by norm_num) hRlo_q1 (by nlinarith)
  have hB : (2940 / 10000 : ℝ) / ((Rhi : ℝ) ^ 2 - 9 / 4) ≤ (2940 / 10000 : ℝ) / (x ^ 2 - 9 / 4) :=
    div_le_div_of_nonneg_left (by norm_num) hx_q3 (by nlinarith)
  have hnn : 0 ≤ g2Hi x := by
    unfold g2Hi
    rw [sub_nonneg, div_le_div_iff₀ hx_q3 hx_q1]; nlinarith
  have hle : g2Hi x ≤ ((g2HiQ_iv Rlo Rhi : ℚ) : ℝ) := by
    unfold g2Hi g2HiQ_iv; push_cast; linarith
  exact pow_le_pow_left₀ hnn hle 2

theorem g2Sum_le_iv (K : ℕ) {Rlo Rhi : ℚ} {x : ℝ} (hlo2 : (2 : ℝ) ≤ (Rlo : ℝ))
    (h1 : (Rlo : ℝ) ≤ x) (h2 : x ≤ (Rhi : ℝ)) :
    ∑ k ∈ range K, g2Hi (x + (k : ℝ)) ^ 2 ≤ ((g2SumQ_iv K Rlo Rhi : ℚ) : ℝ) := by
  induction K with
  | zero => simp [g2SumQ_iv]
  | succ n ih =>
    rw [Finset.sum_range_succ, g2SumQ_iv, Rat.cast_add, Rat.cast_pow]
    have hstep : g2Hi (x + (n : ℝ)) ^ 2 ≤ ((g2HiQ_iv (Rlo + (n : ℚ)) (Rhi + (n : ℚ)) : ℚ) : ℝ) ^ 2 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact g2Hi_sq_le_iv (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    linarith

theorem edge15_cell_le (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (j : Fin 512) (t : ℝ)
    (hjt0 : (((j.val : ℚ) / 1024 : ℚ) : ℝ) ≤ t) (hjt1 : t ≤ ((((j.val + 1 : ℕ) : ℚ) / 1024 : ℚ) : ℝ))
    (hcos_eq : Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * t) ^ 2)
    (hφ : 2 - t = phiR (2 ^ M) (((2 ^ M : ℕ) : ℝ) * β) a ∨ 2 - t = phiL (2 ^ M) (((2 ^ M : ℕ) : ℝ) * β) a) :
    Complex.normSq (sinePhaseAmplitude M β a) ≤ ((edge15HiQ j : ℚ) : ℝ) := by
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht0q_nn : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
  have ht0q_le : t0q ≤ 1 / 2 := by
    dsimp [t0q]; have : (j.val : ℚ) ≤ 512 := by exact_mod_cast j.isLt.le
    linarith
  have ht1q_nn : (0 : ℚ) ≤ t1q := by dsimp [t1q]; positivity
  have ht1q_le : t1q ≤ 1 / 2 := by
    dsimp [t1q]; have : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
    linarith
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_nn
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_le
  have ht_nn : 0 ≤ t := ht0R_nn.trans hjt0
  have ht_le : t ≤ 1 / 2 := hjt1.trans ht1R_le
  have hcos_t_nn : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_abs : |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| = Real.cos (Real.pi * t) := by
    have hsq : |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
      rw [sq_abs, hcos_eq]
    nlinarith [abs_nonneg (Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β))]
  unfold edge15HiQ
  by_cases hj511 : j.val = 511
  · rw [if_pos hj511]
    have hjt0' : (511 / 1024 : ℝ) ≤ t := by
      have : (((j.val : ℚ) / 1024 : ℚ) : ℝ) = 511 / 1024 := by rw [hj511]; push_cast; norm_num
      linarith
    have hc_le : |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| ≤ Real.pi * ((2 - t) - 3 / 2) := by
      rw [hcos_abs, show Real.cos (Real.pi * t) = Real.sin (Real.pi * ((2 - t) - 3 / 2)) by
        rw [show Real.pi * ((2 - t) - 3 / 2) = Real.pi / 2 - Real.pi * t by ring, Real.sin_pi_div_two_sub]]
      exact Real.sin_le (by nlinarith [Real.pi_pos])
    push_cast
    exact sinePhaseAmplitude_edge15_end M hM β a (2 - t) (by linarith) (by linarith) hc_le hφ
  · rw [if_neg hj511]
    have hj_lt : j.val + 1 < 512 := by omega
    have ht1q_lt : t1q < 1 / 2 := by
      dsimp [t1q]; have : ((j.val + 1 : ℕ) : ℚ) < 512 := by exact_mod_cast hj_lt
      linarith
    have ht1R_lt : (t1q : ℝ) < 1 / 2 := by simpa using Rat.cast_lt (K := ℝ).mpr ht1q_lt
    have hphi_gt : 3 / 2 < 2 - t := by linarith
    obtain ⟨A, B, hAlo, hAhi, hBlo, hBhi, hns⟩ :=
      sinePhaseAmplitude_edge15_interval M hM β a (2 - t) hphi_gt (by linarith) hφ
    rw [hcos_abs] at hAlo hAhi hBlo hBhi
    have hlo1 := cosLoQ_le_cos t1q ht1q_nn ht1q_le
    have hhi0 := cos_le_cosHiQ t0q ht0q_nn ht0q_le
    have hanti1 : Real.cos (Real.pi * (t1q : ℝ)) ≤ Real.cos (Real.pi * t) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left hjt1 Real.pi_pos.le)
    have hanti0 : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * (t0q : ℝ)) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left hjt0 Real.pi_pos.le)
    have hcl_nn : (0 : ℝ) ≤ ((cosLoQ t1q : ℚ) : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hj.1
    set u : ℝ := 1 / 2 - t
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_le : u ≤ 1 / 2 := by dsimp [u]; linarith
    have hu_lo : (((1 / 2 - t1q : ℚ) : ℝ)) ≤ u := by dsimp [u]; push_cast; linarith
    have hu_hi : u ≤ (((1 / 2 - t0q : ℚ) : ℝ)) := by dsimp [u]; push_cast; linarith
    have hsin_eq : Real.cos (Real.pi * t) / ((2 - t) ^ 2 - 9 / 4) = (Real.sin (Real.pi * u) / u) / (3 + u) := by
      have hcs : Real.cos (Real.pi * t) = Real.sin (Real.pi * u) := by
        dsimp only [u]; rw [show Real.pi * (1 / 2 - t) = Real.pi / 2 - Real.pi * t by ring, Real.sin_pi_div_two_sub]
      have hden : (2 - t) ^ 2 - 9 / 4 = u * (3 + u) := by dsimp only [u]; ring
      rw [hcs, hden, div_div]
    have hsinc_lo := sincLoQ_le hu_pos hu_hi (by have : (0 : ℚ) ≤ (j.val : ℚ) := Nat.cast_nonneg _; dsimp [t0q]; linarith)
    have hsinc_hi := le_sincHiQ (by linarith : (0 : ℚ) ≤ 1 / 2 - t1q) hu_lo hu_pos hu_le
    have hA_lo' : (((31677 / 100000 : ℚ) * cosLoQ t1q / ((2 - t0q) ^ 2 - 1 / 4) : ℚ) : ℝ) ≤ A := by
      refine le_trans ?_ hAlo
      push_cast
      have hnum : (31677 / 100000 : ℝ) * (cosLoQ t1q : ℝ) ≤ (31677 / 100000 : ℝ) * Real.cos (Real.pi * t) :=
        mul_le_mul_of_nonneg_left (hlo1.trans hanti1) (by norm_num)
      have hden_pos : 0 < (2 - t) ^ 2 - 1 / 4 := by nlinarith
      have hden_le : (2 - t) ^ 2 - 1 / 4 ≤ (2 - (t0q : ℝ)) ^ 2 - 1 / 4 := by nlinarith
      exact div_le_div₀ (by positivity) hnum hden_pos hden_le
    have hA_hi' : A ≤ (((31680 / 100000 : ℚ) * cosHiQ t0q / ((2 - t1q) ^ 2 - 1 / 4) : ℚ) : ℝ) := by
      refine hAhi.trans ?_
      push_cast
      have hnum : (31680 / 100000 : ℝ) * Real.cos (Real.pi * t) ≤ (31680 / 100000 : ℝ) * (cosHiQ t0q : ℝ) :=
        mul_le_mul_of_nonneg_left (hanti0.trans hhi0) (by norm_num)
      have hden_pos : 0 < (2 - (t1q : ℝ)) ^ 2 - 1 / 4 := by nlinarith
      have hden_le : (2 - (t1q : ℝ)) ^ 2 - 1 / 4 ≤ (2 - t) ^ 2 - 1 / 4 := by nlinarith
      have hcos_nn : 0 ≤ Real.cos (Real.pi * t) := hcl_nn.trans (hlo1.trans hanti1)
      exact div_le_div₀ (le_trans (by positivity) hnum) hnum hden_pos hden_le
    have hB_lo' : (((9359 / 100000 : ℚ) * sincLoQ (1 / 2 - t0q) / (3 + (1 / 2 - t0q)) : ℚ) : ℝ) ≤ B := by
      refine le_trans ?_ hBlo
      rw [show (9359 / 100000 : ℝ) * Real.cos (Real.pi * t) / ((2 - t) ^ 2 - 9 / 4) =
          (9359 / 100000 : ℝ) * (Real.cos (Real.pi * t) / ((2 - t) ^ 2 - 9 / 4)) by ring, hsin_eq]
      push_cast
      have hsin_nn : 0 ≤ Real.sin (Real.pi * u) / u :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])) hu_pos.le
      have hnum : (9359 / 100000 : ℝ) * (sincLoQ (1 / 2 - t0q) : ℝ) ≤ (9359 / 100000 : ℝ) * (Real.sin (Real.pi * u) / u) :=
        mul_le_mul_of_nonneg_left hsinc_lo (by norm_num)
      have hden_pos : 0 < 3 + u := by linarith
      have hden_le : 3 + u ≤ 3 + (1 / 2 - (t0q : ℝ)) := by push_cast at hu_hi; linarith
      have h1 := div_le_div₀ (by positivity) hnum hden_pos hden_le
      have heq1 : (9359 / 100000 : ℝ) * (Real.sin (Real.pi * u) / u) / (3 + u) =
          (9359 / 100000 : ℝ) * ((Real.sin (Real.pi * u) / u) / (3 + u)) := by ring
      linarith
    have hB_hi' : B ≤ (((9361 / 100000 : ℚ) * sincHiQ (1 / 2 - t1q) / (3 + (1 / 2 - t1q)) : ℚ) : ℝ) := by
      refine hBhi.trans ?_
      rw [show (9361 / 100000 : ℝ) * Real.cos (Real.pi * t) / ((2 - t) ^ 2 - 9 / 4) =
          (9361 / 100000 : ℝ) * (Real.cos (Real.pi * t) / ((2 - t) ^ 2 - 9 / 4)) by ring, hsin_eq]
      push_cast
      have hsin_nn : 0 ≤ Real.sin (Real.pi * u) / u :=
        div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])) hu_pos.le
      have hnum : (9361 / 100000 : ℝ) * (Real.sin (Real.pi * u) / u) ≤ (9361 / 100000 : ℝ) * (sincHiQ (1 / 2 - t1q) : ℝ) :=
        mul_le_mul_of_nonneg_left hsinc_hi (by norm_num)
      have hden_pos : 0 < 3 + (1 / 2 - (t1q : ℝ)) := by linarith
      have hden_le : 3 + (1 / 2 - (t1q : ℝ)) ≤ 3 + u := by push_cast at hu_lo; linarith
      have h1 := div_le_div₀ (le_trans (by positivity) hnum) hnum hden_pos hden_le
      have heq1 : (9361 / 100000 : ℝ) * (Real.sin (Real.pi * u) / u) / (3 + u) =
          (9361 / 100000 : ℝ) * ((Real.sin (Real.pi * u) / u) / (3 + u)) := by ring
      linarith
    set AloQ : ℚ := (31677 / 100000) * cosLoQ t1q / ((2 - t0q) ^ 2 - 1 / 4)
    set AhiQ : ℚ := (31680 / 100000) * cosHiQ t0q / ((2 - t1q) ^ 2 - 1 / 4)
    set BloQ : ℚ := (9359 / 100000) * sincLoQ (1 / 2 - t0q) / (3 + (1 / 2 - t0q))
    set BhiQ : ℚ := (9361 / 100000) * sincHiQ (1 / 2 - t1q) / (3 + (1 / 2 - t1q))
    set mQ : ℚ := max |AhiQ - BloQ| |BhiQ - AloQ|
    have habs_le : |A - B| ≤ (mQ : ℝ) := by
      have hm1 : |(AhiQ : ℝ) - (BloQ : ℝ)| ≤ (mQ : ℝ) := by
        have := le_max_left |AhiQ - BloQ| |BhiQ - AloQ|
        exact_mod_cast this
      have hm2 : |(BhiQ : ℝ) - (AloQ : ℝ)| ≤ (mQ : ℝ) := by
        have := le_max_right |AhiQ - BloQ| |BhiQ - AloQ|
        exact_mod_cast this
      rw [abs_le]
      constructor
      · linarith [(abs_le.mp hm2).2, le_abs_self ((BhiQ : ℝ) - (AloQ : ℝ))]
      · linarith [(abs_le.mp hm1).2, le_abs_self ((AhiQ : ℝ) - (BloQ : ℝ))]
    have hsq : (A - B) ^ 2 ≤ (mQ : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hfin : (50001 / 100000 : ℝ) * (A - B) ^ 2 ≤ (((50001 / 100000 : ℚ) * mQ ^ 2 : ℚ) : ℝ) := by
      push_cast; nlinarith
    exact hns.trans hfin

theorem box5_tight_2mode (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.cos (Real.pi * t) ^ 2 *
      ((50662 / 1000000 : ℝ) *
        ((∑ k ∈ range 14, g2Hi (3 - t + k) ^ 2) +
         (∑ k ∈ range 13, g2Hi (3 + t + k) ^ 2)) +
        64 / 10000000) + 49 / 10000000 ≤
    (183 / 31250000 : ℝ) + (185849 / 200000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 -
      (6851 / 62500000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2 +
      (1677 / 50000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 := by
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by
    have : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
    have ht1_le : t1q ≤ 1 / 2 := by dsimp [t1q]; linarith
    simpa using Rat.cast_le (K := ℝ).mpr ht1_le
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by
    have : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
    simpa using Rat.cast_le (K := ℝ).mpr this
  have hA := g2Sum_le_iv 14 (Rlo := 3 - t1q) (Rhi := 3 - t0q) (x := 3 - t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hB := g2Sum_le_iv 13 (Rlo := 3 + t0q) (Rhi := 3 + t1q) (x := 3 + t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  set K5q : ℚ := (50662 / 1000000) * (g2SumQ_iv 14 (3 - t1q) (3 - t0q) + g2SumQ_iv 13 (3 + t0q) (3 + t1q)) + 64 / 10000000
  have hKle : (50662 / 1000000 : ℝ) *
      ((∑ k ∈ range 14, g2Hi (3 - t + k) ^ 2) + (∑ k ∈ range 13, g2Hi (3 + t + k) ^ 2)) + 64 / 10000000 ≤ (K5q : ℝ) := by
    dsimp only [K5q]; push_cast; linarith
  have h1 : (K5q : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ≤
      ((183 / 31250000 : ℝ) - 49 / 10000000) + (185849 / 200000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) -
        (6851 / 62500000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 2 + (1677 / 50000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.1
    dsimp only [U5c0Q, U5c1Q, U5c2Q, U5c3Q] at h; push_cast at h ⊢; linarith
  have h2 : (K5q : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ≤
      ((183 / 31250000 : ℝ) - 49 / 10000000) + (185849 / 200000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) -
        (6851 / 62500000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (1677 / 50000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.2
    dsimp only [U5c0Q, U5c1Q, U5c2Q, U5c3Q] at h; push_cast at h ⊢; linarith
  have hq := concave_cubic_ge_lin (by norm_num : (0 : ℝ) ≤ (6851 / 62500000 : ℝ))
    (by norm_num : 3 * (1677 / 50000000 : ℝ) ≤ (6851 / 62500000 : ℝ))
    (by rw [Rat.cast_pow]; positivity) (chi_le_one512 j) hcs.1 hcs.2 h1 h2
  have hmul := mul_le_mul_of_nonneg_left hKle (sq_nonneg (Real.cos (Real.pi * t)))
  linarith

theorem sine_neighbor_mass3_c3 (m : ℕ) (hm : 204 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    let c := Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
    1 - U3R c ≤ sineNeighborMass m r 1 k := by
  classical
  dsimp only
  set β : ℝ := (k.val : ℝ) / r
  set x : ℝ := ((2 ^ m : ℕ) : ℝ) * β
  set σ : ℝ := x - round x
  have hσ := abs_le.mp (abs_sub_round x)
  have hcos_eq : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * |σ|) ^ 2 := by
    rw [mul_assoc]; exact cos_sq_eq_abs_round x
  set t : ℝ := |σ|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := abs_le.mpr hσ
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by
    have : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
    have ht1_le : t1q ≤ 1 / 2 := by dsimp [t1q]; linarith
    simpa using Rat.cast_le (K := ℝ).mpr ht1_le
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by
    have : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
    simpa using Rat.cast_le (K := ℝ).mpr this
  have hrad1_le :
      ((edge15HiQ j : ℚ) : ℝ) + Real.cos (Real.pi * t) ^ 2 *
        ((50662 / 1000000 : ℝ) *
          (g2Hi (2 + t) ^ 2 + (∑ j0 ∈ range 14, g2Hi (3 - t + j0) ^ 2) + (∑ j0 ∈ range 13, g2Hi (3 + t + j0) ^ 2)) +
          64 / 10000000) + 49 / 10000000 ≤ U3R (Real.cos (Real.pi * t) ^ 2) := by
    have hg0 := g2Hi_sq_le_iv (Rlo := 2 + t0q) (Rhi := 2 + t1q) (x := 2 + t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    have hgA := g2Sum_le_iv 14 (Rlo := 3 - t1q) (Rhi := 3 - t0q) (x := 3 - t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    have hgB := g2Sum_le_iv 13 (Rlo := 3 + t0q) (Rhi := 3 + t1q) (x := 3 + t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    have hK_nn : 0 ≤ (50662 / 1000000 : ℝ) *
        (g2Hi (2 + t) ^ 2 + (∑ j0 ∈ range 14, g2Hi (3 - t + j0) ^ 2) + (∑ j0 ∈ range 13, g2Hi (3 + t + j0) ^ 2)) + 64 / 10000000 := by
      have h1 : 0 ≤ ∑ j0 ∈ range 14, g2Hi (3 - t + j0) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h2 : 0 ≤ ∑ j0 ∈ range 13, g2Hi (3 + t + j0) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      positivity
    set K3q : ℚ := (50662 / 1000000) * (g2HiQ_iv (2 + t0q) (2 + t1q) ^ 2 + g2SumQ_iv 14 (3 - t1q) (3 - t0q) + g2SumQ_iv 13 (3 + t0q) (3 + t1q)) + 64 / 10000000
    have hKle : (50662 / 1000000 : ℝ) *
        (g2Hi (2 + t) ^ 2 + (∑ j0 ∈ range 14, g2Hi (3 - t + j0) ^ 2) + (∑ j0 ∈ range 13, g2Hi (3 + t + j0) ^ 2)) + 64 / 10000000 ≤ (K3q : ℝ) := by
      dsimp only [K3q]; push_cast; linarith
    have hprod : Real.cos (Real.pi * t) ^ 2 *
        ((50662 / 1000000 : ℝ) *
          (g2Hi (2 + t) ^ 2 + (∑ j0 ∈ range 14, g2Hi (3 - t + j0) ^ 2) + (∑ j0 ∈ range 13, g2Hi (3 + t + j0) ^ 2)) + 64 / 10000000) ≤
        (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) * (K3q : ℝ) :=
      mul_le_mul hcs.2 hKle hK_nn (by rw [Rat.cast_pow]; positivity)
    have hcell : ((edge15HiQ j : ℚ) : ℝ) + (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) * (K3q : ℝ) + 49 / 10000000 ≤
        ((U3cellMinQ (cosLoQ t1q ^ 2) (cosHiQ t0q ^ 2) : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.1
      dsimp only [K3q] at h ⊢; push_cast at h ⊢; exact h
    have hmin := U3R_cell_ge (by rw [Rat.cast_pow]; positivity) (chi_le_one512 j) hcs.1 hcs.2
    linarith
  have hE_nn : 0 ≤ ((edge15HiQ j : ℚ) : ℝ) := by
    unfold edge15HiQ; split_ifs <;> (push_cast; positivity)
  have hσ_def : ((2 ^ m : ℕ) : ℝ) * β - ↑(round (((2 ^ m : ℕ) : ℝ) * β)) = σ := rfl
  have hσ_cast : (2 : ℝ) ^ m * β - ↑(round ((2 : ℝ) ^ m * β)) = σ := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hσ_def
  have hσ_b : -(1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 / 2 := hσ
  have hstep : 1 - U3R (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ≤
      ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 := by
    by_cases hs : 0 ≤ σ
    · have ht_eq : t = σ := abs_of_nonneg hs
      have hcirc := sine_circular_mass_two_2mode m hm β 2 2 15 14
        ((edge15HiQ j : ℚ) : ℝ)
        ((50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 * g2Hi (2 + σ) ^ 2)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by decide) (by decide)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        hE_nn (by positivity)
        (fun a _ ha => edge15_cell_le m hm β a j t hjt0 hjt1 hcos_eq (Or.inl (by rw [ht_eq]; exact ha.symm)))
        (fun a _ ha => sinePhaseAmplitude_small2_bound m hm β a (2 + σ) (by linarith) (by linarith) (Or.inr ha.symm))
      rw [hcos_eq] at hcirc ⊢
      have h1 : ∀ j0 : ℕ, (2 : ℝ) - σ + 1 + (j0 : ℝ) = 3 - t + (j0 : ℝ) := fun j0 => by rw [ht_eq]; ring
      have h2 : ∀ j0 : ℕ, (2 : ℝ) + σ + 1 + (j0 : ℝ) = 3 + t + (j0 : ℝ) := fun j0 => by rw [ht_eq]; ring
      simp only [Nat.cast_ofNat, show (15 : ℕ) - 1 = 14 from rfl, show (14 : ℕ) - 1 = 13 from rfl, hσ_def] at hcirc
      simp_rw [h1, h2] at hcirc
      rw [show g2Hi (2 + σ) = g2Hi (2 + t) by rw [ht_eq]] at hcirc
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      have hfact :
          ((edge15HiQ j : ℚ) : ℝ) + (50662 / 1000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 * g2Hi (2 + t) ^ 2 +
            Real.cos (Real.pi * t) ^ 2 *
              ((50662 / 1000000 : ℝ) * ((∑ j0 ∈ range 14, g2Hi (3 - t + (j0 : ℝ)) ^ 2) +
                (∑ j0 ∈ range 13, g2Hi (3 + t + (j0 : ℝ)) ^ 2)) + 64 / 10000000) + 49 / 10000000 =
          ((edge15HiQ j : ℚ) : ℝ) + Real.cos (Real.pi * t) ^ 2 *
            ((50662 / 1000000 : ℝ) * (g2Hi (2 + t) ^ 2 + (∑ j0 ∈ range 14, g2Hi (3 - t + (j0 : ℝ)) ^ 2) +
              (∑ j0 ∈ range 13, g2Hi (3 + t + (j0 : ℝ)) ^ 2)) + 64 / 10000000) + 49 / 10000000 := by ring
      linarith [hcirc, hrad1_le, hfact]
    · have ht_eq : t = -σ := abs_of_neg (lt_of_not_ge hs)
      have hcirc := sine_circular_mass_two_2mode m hm β 2 2 14 15
        ((50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 * g2Hi (2 - σ) ^ 2)
        ((edge15HiQ j : ℚ) : ℝ)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by decide) (by decide)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by positivity) hE_nn
        (fun a _ ha => sinePhaseAmplitude_small2_bound m hm β a (2 - σ) (by linarith) (by linarith) (Or.inl ha.symm))
        (fun a _ ha => edge15_cell_le m hm β a j t hjt0 hjt1 hcos_eq (Or.inr (by rw [ht_eq, ha, hσ_def]; simp only [Nat.cast_ofNat]; ring)))
      rw [hcos_eq] at hcirc ⊢
      have h1 : ∀ j0 : ℕ, (2 : ℝ) - σ + 1 + (j0 : ℝ) = 3 + t + (j0 : ℝ) := fun j0 => by rw [ht_eq]; ring
      have h2 : ∀ j0 : ℕ, (2 : ℝ) + σ + 1 + (j0 : ℝ) = 3 - t + (j0 : ℝ) := fun j0 => by rw [ht_eq]; ring
      simp only [Nat.cast_ofNat, show (15 : ℕ) - 1 = 14 from rfl, show (14 : ℕ) - 1 = 13 from rfl, hσ_def] at hcirc
      simp_rw [h1, h2] at hcirc
      rw [show g2Hi (2 - σ) = g2Hi (2 + t) by congr 1; rw [ht_eq]; ring] at hcirc
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      have hfact :
          (50662 / 1000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 * g2Hi (2 + t) ^ 2 + ((edge15HiQ j : ℚ) : ℝ) +
            Real.cos (Real.pi * t) ^ 2 *
              ((50662 / 1000000 : ℝ) * ((∑ j0 ∈ range 13, g2Hi (3 + t + (j0 : ℝ)) ^ 2) +
                (∑ j0 ∈ range 14, g2Hi (3 - t + (j0 : ℝ)) ^ 2)) + 64 / 10000000) + 49 / 10000000 =
          ((edge15HiQ j : ℚ) : ℝ) + Real.cos (Real.pi * t) ^ 2 *
            ((50662 / 1000000 : ℝ) * (g2Hi (2 + t) ^ 2 + (∑ j0 ∈ range 14, g2Hi (3 - t + (j0 : ℝ)) ^ 2) +
              (∑ j0 ∈ range 13, g2Hi (3 + t + (j0 : ℝ)) ^ 2)) + 64 / 10000000) + 49 / 10000000 := by ring
      linarith [hcirc, hrad1_le, hfact]
  have hfin :
      ∑ b ∈ range (2 ^ m),
        (if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0) =
      ∑ b : Fin (2 ^ m),
        if phiR (2 ^ m) x b.val < 2 - σ ∨ phiL (2 ^ m) x b.val < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b.val) else 0 :=
    (Fin.sum_univ_eq_sum_range _ (2 ^ m)).symm
  rw [hfin] at hstep
  refine hstep.trans (Finset.sum_le_sum (fun b _ => ?_))
  dsimp only [sineNeighborMass]
  split_ifs with hnear hgood
  · exact le_rfl
  · exact (hgood (neighbor_coverage_gen m r 1 hr k b (by
      rcases hnear with h | h
      · dsimp only [x, σ, β] at h; push_cast at h; exact Or.inl (by norm_num; linarith)
      · dsimp only [x, σ, β] at h; push_cast at h; exact Or.inr (by norm_num; linarith)))).elim
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem sine_neighbor_mass5_c3 (m : ℕ) (hm : 204 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    let c := Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
    1 - ((183 / 31250000 : ℝ) + (185849 / 200000000 : ℝ) * c - (6851 / 62500000 : ℝ) * c ^ 2 + (1677 / 50000000 : ℝ) * c ^ 3) ≤
      sineNeighborMass m r 2 k := by
  classical
  dsimp only
  set β : ℝ := (k.val : ℝ) / r
  set x : ℝ := ((2 ^ m : ℕ) : ℝ) * β
  set σ : ℝ := x - round x
  have hσ := abs_le.mp (abs_sub_round x)
  have hcos_eq : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * |σ|) ^ 2 := by
    rw [mul_assoc]; exact cos_sq_eq_abs_round x
  have hshift : ∀ (R : ℝ) (K : ℕ),
      g2Hi R ^ 2 + ∑ j0 ∈ range K, g2Hi (R + 1 + (j0 : ℝ)) ^ 2 = ∑ j0 ∈ range (K + 1), g2Hi (R + (j0 : ℝ)) ^ 2 := by
    intro R K
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have hcongr : ∀ j0 ∈ range K, g2Hi (R + ((j0 : ℝ) + 1)) ^ 2 = g2Hi (R + 1 + (j0 : ℝ)) ^ 2 := fun j0 _ => by ring_nf
    rw [Finset.sum_congr rfl hcongr]; ring
  have hσ_def : ((2 ^ m : ℕ) : ℝ) * β - ↑(round (((2 ^ m : ℕ) : ℝ) * β)) = σ := rfl
  have hσ_cast : (2 : ℝ) ^ m * β - ↑(round ((2 : ℝ) ^ m * β)) = σ := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hσ_def
  have hσ_b : -(1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 / 2 := hσ
  have hstep :
      1 - ((183 / 31250000 : ℝ) + (185849 / 200000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 -
        (6851 / 62500000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 2 +
        (1677 / 50000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 3) ≤
      ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 := by
    by_cases hs : 0 ≤ σ
    · have hcirc := sine_circular_mass_two_2mode m hm β 3 3 14 13
        ((50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 * g2Hi (3 - σ) ^ 2)
        ((50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 * g2Hi (3 + σ) ^ 2)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by decide) (by decide)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by positivity) (by positivity)
        (fun a _ ha => sinePhaseAmplitude_small2_bound m hm β a (3 - σ) (by linarith) (by linarith) (Or.inl ha.symm))
        (fun a _ ha => sinePhaseAmplitude_small2_bound m hm β a (3 + σ) (by linarith) (by linarith) (Or.inr ha.symm))
      have hbox := box5_tight_2mode σ hs hσ.2
      rw [hcos_eq, abs_of_nonneg hs] at hcirc ⊢
      have hs1 := hshift (3 - σ) 13
      have hs2 := hshift (3 + σ) 12
      simp only [Nat.cast_ofNat, show (14 : ℕ) - 1 = 13 from rfl, show (13 : ℕ) - 1 = 12 from rfl, hσ_def] at hcirc
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      nlinarith
    · have hcirc := sine_circular_mass_two_2mode m hm β 3 3 13 14
        ((50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 * g2Hi (3 - σ) ^ 2)
        ((50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 * g2Hi (3 + σ) ^ 2)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by decide) (by decide)
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2]) (by push_cast; rw [hσ_cast]; linarith [hσ_b.1, hσ_b.2])
        (by positivity) (by positivity)
        (fun a _ ha => sinePhaseAmplitude_small2_bound m hm β a (3 - σ) (by linarith) (by linarith) (Or.inl ha.symm))
        (fun a _ ha => sinePhaseAmplitude_small2_bound m hm β a (3 + σ) (by linarith) (by linarith) (Or.inr ha.symm))
      have hbox := box5_tight_2mode (-σ) (by linarith) (by linarith)
      rw [hcos_eq, abs_of_neg (lt_of_not_ge hs)] at hcirc ⊢
      have he1 : 3 - -σ = 3 + σ := by ring
      have he2 : 3 + -σ = 3 - σ := by ring
      rw [he1, he2] at hbox
      have hs1 := hshift (3 - σ) 12
      have hs2 := hshift (3 + σ) 13
      simp only [Nat.cast_ofNat, show (14 : ℕ) - 1 = 13 from rfl, show (13 : ℕ) - 1 = 12 from rfl, hσ_def] at hcirc
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      nlinarith
  have hfin :
      ∑ b ∈ range (2 ^ m),
        (if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0) =
      ∑ b : Fin (2 ^ m),
        if phiR (2 ^ m) x b.val < 3 - σ ∨ phiL (2 ^ m) x b.val < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b.val) else 0 :=
    (Fin.sum_univ_eq_sum_range _ (2 ^ m)).symm
  rw [hfin] at hstep
  refine hstep.trans (Finset.sum_le_sum (fun b _ => ?_))
  dsimp only [sineNeighborMass]
  split_ifs with hnear hgood
  · exact le_rfl
  · exact (hgood (neighbor_coverage_gen m r 2 hr k b (by
      rcases hnear with h | h
      · dsimp only [x, σ, β] at h; push_cast at h; exact Or.inl (by norm_num; linarith)
      · dsimp only [x, σ, β] at h; push_cast at h; exact Or.inr (by norm_num; linarith)))).elim
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem sinePhaseAmplitude_peak_cell (m : ℕ) (hm : 10 ≤ m) (β : ℝ) (a : ℕ) (z : ℤ)
    (hdist : |((2 ^ m : ℕ) : ℝ) * β - ((a : ℝ) + (z : ℝ) * ((2 ^ m : ℕ) : ℝ))| ≤ 1 / 2) :
    ∃ j : Fin 512, Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 ≤ (((cosHiQ ((j.val : ℚ) / 1024) ^ 2 : ℚ) : ℝ)) ∧
      (((cosHiQ ((j.val : ℚ) / 1024) ^ 2 : ℚ) : ℝ)) ≤ 1 ∧
      ((reLoQ (((j.val + 1 : ℕ) : ℚ) / 1024) : ℚ) : ℝ) ^ 2 ≤ Complex.normSq (sinePhaseAmplitude m β a) := by
  set N := 2 ^ m
  set B := 2 ^ (m - 10)
  have hNpos : 0 < N := pow_pos (by decide) m
  have hBpos : 0 < B := pow_pos (by decide) _
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hNB : N = 1024 * B := by
    have : 2 ^ m = 2 ^ 10 * 2 ^ (m - 10) := by rw [← pow_add, Nat.add_sub_cancel' hm]
    simpa [N, B] using this
  have hNBR : (N : ℝ) = 1024 * (B : ℝ) := by exact_mod_cast hNB
  set δ : ℝ := β - (a : ℝ) / N - (z : ℝ)
  set t : ℝ := |(N : ℝ) * δ|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := by
    have heq : (N : ℝ) * δ = (N : ℝ) * β - ((a : ℝ) + (z : ℝ) * (N : ℝ)) := by
      dsimp only [δ]; field_simp [hNR.ne']; ring
    dsimp only [t]; rw [heq]; exact hdist
  have hcos_eq : Real.cos (Real.pi * (N : ℝ) * β) ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
    have h1 : Real.pi * (N : ℝ) * β = Real.pi * ((N : ℝ) * δ) + (((a : ℤ) + z * (N : ℤ) : ℤ) : ℝ) * Real.pi := by
      dsimp only [δ]; push_cast; field_simp [hNR.ne']; ring
    have h2 : |Real.pi * ((N : ℝ) * δ)| = Real.pi * t := by
      dsimp only [t]; rw [abs_mul, abs_of_pos Real.pi_pos]
    rw [h1, cos_add_int_mul_pi_sq, ← h2, Real.cos_abs]
  have hω_eq : eigenvalue (β - (a : ℝ) / N) = eigenvalue δ := by
    have heq : β - (a : ℝ) / N = δ + (z : ℝ) := by dsimp only [δ]; ring
    rw [heq, eigenvalue_add_int]
  set u₀ : ℂ := (-Complex.exp (-(Complex.I * (alpha2 : ℂ)))) * eigenvalue (-(N : ℝ) * δ / 2)
  have hu₀ : Complex.normSq u₀ = 1 := by
    dsimp only [u₀]
    rw [Complex.normSq_mul, Complex.normSq_neg, eigenvalue_normSq, mul_one,
      Complex.normSq_eq_norm_sq,
      show -(Complex.I * (alpha2 : ℂ)) = ((-alpha2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hre_le : (u₀ * sinePhaseAmplitude m β a).re ^ 2 ≤ Complex.normSq (sinePhaseAmplitude m β a) := by
    have hns : Complex.normSq (u₀ * sinePhaseAmplitude m β a) = Complex.normSq (sinePhaseAmplitude m β a) := by
      rw [Complex.normSq_mul, hu₀, one_mul]
    rw [← hns, Complex.normSq_apply, ← sq]
    nlinarith [sq_nonneg (u₀ * sinePhaseAmplitude m β a).im]
  let w : ℕ → ℝ := fun u => Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / 1024) -
    Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / 1024)
  have hw_nn : ∀ u < 1024, 0 ≤ w u := fun u hu => by
    dsimp only [w]
    rw [show 3 * Real.pi * (u : ℝ) / 1024 = 3 * (Real.pi * (u : ℝ) / 1024) by ring]
    exact win2_nonneg (Real.pi * (u : ℝ) / 1024) (by positivity)
      (by have huR : (u : ℝ) ≤ 1024 := Nat.cast_le.mpr hu.le; nlinarith [Real.pi_pos])
  have hre_expr : (u₀ * sinePhaseAmplitude m β a).re =
      (N : ℝ)⁻¹ * ∑ x ∈ range N,
        Real.sqrt 2 * w (x / B) * Real.cos (2 * Real.pi * t * ((x : ℝ) / N - 1 / 2)) := by
    have hmul : u₀ * sinePhaseAmplitude m β a =
        ((N : ℝ)⁻¹ : ℂ) * ∑ x ∈ range N,
          (((Real.sqrt 2 * w (x / B) : ℝ) : ℂ) * eigenvalue (δ * ((x : ℝ) - (N : ℝ) / 2))) := by
      unfold sinePhaseAmplitude
      change u₀ * (((N : ℕ) : ℂ)⁻¹ * ∑ x ∈ range N, sineWeight 10 (x / B) * eigenvalue (β - (a : ℝ) / N) ^ x) = _
      rw [← mul_assoc, mul_comm u₀ ((N : ℕ) : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
      simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      apply Finset.sum_congr rfl; intro x _
      rw [hω_eq, sineWeight_eq_sin, eigenvalue_pow_eq_eigenvalue_mul]
      have harg1 : Real.pi * ((x / B : ℕ) : ℝ) / (2 : ℝ) ^ 10 = Real.pi * ((x / B : ℕ) : ℝ) / 1024 := by norm_num
      have harg3 : 3 * Real.pi * ((x / B : ℕ) : ℝ) / (2 : ℝ) ^ 10 = 3 * Real.pi * ((x / B : ℕ) : ℝ) / 1024 := by norm_num
      rw [harg1, harg3]
      have heig : eigenvalue (-(N : ℝ) * δ / 2) * eigenvalue ((x : ℝ) * δ) =
          eigenvalue (δ * ((x : ℝ) - (N : ℝ) / 2)) := by
        unfold eigenvalue; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hphase : (-Complex.exp (-(Complex.I * (alpha2 : ℂ)))) * (win2GPhase * Complex.I) = 1 := by
        unfold win2GPhase
        have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        have hex : Complex.exp (-(Complex.I * (alpha2 : ℂ))) * Complex.exp (Complex.I * (alpha2 : ℂ)) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        calc (-Complex.exp (-(Complex.I * (alpha2 : ℂ)))) * (Complex.I * Complex.exp (Complex.I * (alpha2 : ℂ)) * Complex.I)
            = -(Complex.I * Complex.I) * (Complex.exp (-(Complex.I * (alpha2 : ℂ))) * Complex.exp (Complex.I * (alpha2 : ℂ))) := by ring
          _ = 1 := by rw [hI2, hex]; ring
      dsimp only [u₀, w]
      calc (-Complex.exp (-(Complex.I * (alpha2 : ℂ)))) * eigenvalue (-(N : ℝ) * δ / 2) *
            (win2GPhase * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * ((w (x / B) : ℝ) : ℂ) * eigenvalue ((x : ℝ) * δ))
          = ((-Complex.exp (-(Complex.I * (alpha2 : ℂ)))) * (win2GPhase * Complex.I)) *
            (((Real.sqrt 2 : ℝ) : ℂ) * ((w (x / B) : ℝ) : ℂ)) *
            (eigenvalue (-(N : ℝ) * δ / 2) * eigenvalue ((x : ℝ) * δ)) := by ring
        _ = _ := by rw [hphase, one_mul, heig, Complex.ofReal_mul]
    rw [hmul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    rw [Complex.re_ofReal_mul]
    congr 1
    unfold eigenvalue
    rw [show Complex.I * ((2 * Real.pi * (δ * ((x : ℝ) - (N : ℝ) / 2)) : ℝ) : ℂ) =
      ((2 * Real.pi * (δ * ((x : ℝ) - (N : ℝ) / 2)) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
    have harg : 2 * Real.pi * (δ * ((x : ℝ) - (N : ℝ) / 2)) =
        2 * Real.pi * ((N : ℝ) * δ) * ((x : ℝ) / N - 1 / 2) := by
      field_simp [hNR.ne']
    rw [harg]
    by_cases hs : 0 ≤ (N : ℝ) * δ
    · dsimp only [t]; rw [abs_of_nonneg hs]
    · dsimp only [t]; rw [abs_of_neg (lt_of_not_ge hs)]
      rw [show 2 * Real.pi * -((N : ℝ) * δ) * ((x : ℝ) / N - 1 / 2) =
        -(2 * Real.pi * ((N : ℝ) * δ) * ((x : ℝ) / N - 1 / 2)) by ring, Real.cos_neg]
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht1q_nn : (0 : ℚ) ≤ t1q := by dsimp [t1q]; positivity
  have ht1q_le : t1q ≤ 1 / 2 := by
    dsimp [t1q]; have : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
    linarith
  have ht1R_nn : (0 : ℝ) ≤ (t1q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_nn
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_le
  have ht_le_t1 : t ≤ (t1q : ℝ) := hjt1
  have hre_ge_t1 : (N : ℝ)⁻¹ * ∑ x ∈ range N,
      Real.sqrt 2 * w (x / B) * Real.cos (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)) ≤
      (u₀ * sinePhaseAmplitude m β a).re := by
    rw [hre_expr]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro x hx
    have hxlt : (x : ℝ) < N := by exact_mod_cast mem_range.mp hx
    have hdivlt : x / B < 1024 := by
      have hxN := mem_range.mp hx; rw [hNB] at hxN
      exact (Nat.div_lt_iff_lt_mul hBpos).mpr (by linarith)
    have hwnn : 0 ≤ w (x / B) := hw_nn (x / B) hdivlt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hy_le : |(x : ℝ) / N - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : 0 ≤ (x : ℝ) / N := by positivity
      have h2 : (x : ℝ) / N ≤ 1 := (div_le_one hNR).mpr hxlt.le
      constructor <;> linarith
    have hle1 : |2 * Real.pi * t * ((x : ℝ) / N - 1 / 2)| ≤ |2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)| := by
      have h1 : 0 ≤ 2 * Real.pi * t := by have := Real.pi_pos; positivity
      have h2 : 0 ≤ 2 * Real.pi * (t1q : ℝ) := by have := Real.pi_pos; positivity
      rw [abs_mul (2 * Real.pi * t), abs_mul (2 * Real.pi * (t1q : ℝ)), abs_of_nonneg h1, abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_t1 (by have := Real.pi_pos; positivity)) (abs_nonneg _)
    have hle2 : |2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)| ≤ Real.pi := by
      have h2 : 0 ≤ 2 * Real.pi * (t1q : ℝ) := by have := Real.pi_pos; positivity
      rw [abs_mul (2 * Real.pi * (t1q : ℝ)), abs_of_nonneg h2]
      have h3 : 2 * Real.pi * (t1q : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
      have h4 := mul_le_mul h3 hy_le (abs_nonneg _) Real.pi_pos.le
      linarith [Real.pi_pos]
    rw [← Real.cos_abs (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)),
        ← Real.cos_abs (2 * Real.pi * t * ((x : ℝ) / N - 1 / 2))]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hle1.trans hle2⟩ ⟨abs_nonneg _, hle2⟩ hle1
  have hre_t1_ge : ((reLoQ t1q : ℚ) : ℝ) ≤
      (N : ℝ)⁻¹ * ∑ x ∈ range N,
        Real.sqrt 2 * w (x / B) * Real.cos (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)) := by
    have hreidx :
        (∑ x ∈ range N, Real.sqrt 2 * w (x / B) * Real.cos (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2))) =
        ∑ u ∈ range 1024, ∑ k0 ∈ range B,
          Real.sqrt 2 * w ((u * B + k0) / B) * Real.cos (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2)) := by
      rw [congrArg range hNB]; exact range_mul_sum 1024 B _
    rw [hreidx]
    have hinner (u : ℕ) (hu : u ∈ range 1024) :
        (B : ℝ) * (Real.sqrt 2 * w u *
          (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024)) ≤
        ∑ k0 ∈ range B,
          Real.sqrt 2 * w ((u * B + k0) / B) * Real.cos (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2)) := by
      have hwnn : 0 ≤ w u := hw_nn u (mem_range.mp hu)
      have hterm (k0 : ℕ) (hk0 : k0 ∈ range B) :
          Real.sqrt 2 * w u *
            (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024) ≤
          Real.sqrt 2 * w ((u * B + k0) / B) * Real.cos (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2)) := by
        have hk0lt : k0 < B := mem_range.mp hk0
        have hdiv : (u * B + k0) / B = u := by
          rw [Nat.mul_comm u B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hk0lt, Nat.add_zero]
        rw [hdiv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlip := abs_cos_sub_cos_le
          (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2))
          (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))
        have hdiff : 2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2) -
            2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2) =
            2 * Real.pi * (t1q : ℝ) * (k0 : ℝ) / (1024 * (B : ℝ)) := by
          rw [hNBR]; push_cast; field_simp [hBR.ne']; ring
        have hdiff_nn : 0 ≤ 2 * Real.pi * (t1q : ℝ) * (k0 : ℝ) / (1024 * (B : ℝ)) := by
          have := Real.pi_pos; positivity
        rw [hdiff, abs_of_nonneg hdiff_nn] at hlip
        have hle_step : 2 * Real.pi * (t1q : ℝ) * (k0 : ℝ) / (1024 * (B : ℝ)) ≤ 2 * Real.pi * (t1q : ℝ) / 1024 := by
          have hkB : (k0 : ℝ) ≤ B := by exact_mod_cast hk0lt.le
          have hcoef_nn : 0 ≤ 2 * Real.pi * (t1q : ℝ) := by have := Real.pi_pos; positivity
          have hmul := mul_le_mul_of_nonneg_left hkB hcoef_nn
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [(abs_le.mp hlip).1]
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hsum1 := Finset.sum_le_sum hinner
    rw [← Finset.mul_sum] at hsum1
    have hscale := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hNR.le)
    have hcancel : (N : ℝ)⁻¹ * ((B : ℝ) * ∑ u ∈ range 1024,
        Real.sqrt 2 * w u * (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024)) =
        (Real.sqrt 2 / 1024) * (∑ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) -
        Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ)) * (∑ u ∈ range 1024, w u) / 1048576 := by
      have hdist : ∑ u ∈ range 1024,
          Real.sqrt 2 * w u * (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024) =
          Real.sqrt 2 * (∑ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) -
          Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ) / 1024) * (∑ u ∈ range 1024, w u) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hdist, hNBR]
      generalize (∑ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) = S1
      generalize (∑ u ∈ range 1024, w u) = S2
      field_simp [hBR.ne']; ring
    rw [hcancel] at hscale
    refine le_trans ?_ hscale
    have hsq2_lo : ((sqrt2LoQ : ℚ) : ℝ) ≤ Real.sqrt 2 := by
      unfold sqrt2LoQ; push_cast; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq2_hi : Real.sqrt 2 ≤ 15 / 10 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpi_lo : ((piLoQ : ℚ) : ℝ) ≤ Real.pi := by unfold piLoQ; push_cast; linarith [Real.pi_gt_d6]
    have hpi_hi : Real.pi ≤ ((piHiQ : ℚ) : ℝ) := by unfold piHiQ; push_cast; linarith [Real.pi_lt_d6]
    have hca := cos_alpha2_bounds
    have hsa := sin_alpha2_bounds
    have hsum_w : ∑ u ∈ range 1024, w u ≤ 652 := sum_win2_1024_le
    have hsum_w_nn : 0 ≤ ∑ u ∈ range 1024, w u := Finset.sum_nonneg (fun u hu => hw_nn u (mem_range.mp hu))
    unfold reLoQ
    split_ifs with hhalf
    · have ht1_half : (t1q : ℝ) = 1 / 2 := by simpa using congrArg (Rat.cast (K := ℝ)) hhalf
      have hcos_sin : ∀ u ∈ range 1024,
          Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) = Real.sin (Real.pi * (u : ℝ) / 1024) := by
        intro u _
        rw [ht1_half, show 2 * Real.pi * (1 / 2 : ℝ) * ((u : ℝ) / 1024 - 1 / 2) = Real.pi * (u : ℝ) / 1024 - Real.pi / 2 by ring,
          Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have heq_main : ∑ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) =
          512 * Real.cos alpha2 := by
        have h1 : ∀ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) =
            Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / 1024) ^ 2 -
            Real.sin alpha2 * (Real.sin (3 * Real.pi * (u : ℝ) / 1024) * Real.sin (Real.pi * (u : ℝ) / 1024)) := by
          intro u hu; rw [hcos_sin u hu]; dsimp [w]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_sin_sq_1024, sum_sin3_mul_sin_1024_eq_zero]; ring
      rw [heq_main, ht1_half]
      have hterm2 : Real.pi * (∑ u ∈ range 1024, w u) / 1048576 ≤ ((piHiQ : ℚ) : ℝ) * (652 / 1048576) := by
        have h1 := mul_le_mul hpi_hi hsum_w hsum_w_nn (by unfold piHiQ; push_cast; positivity)
        linarith
      have hbracket_nn : 0 ≤ ((cosAlphaLoQ : ℚ) : ℝ) / 2 - ((piHiQ : ℚ) : ℝ) * (652 / 1048576) := by
        unfold cosAlphaLoQ piHiQ; push_cast; norm_num
      have hfact : Real.sqrt 2 / 1024 * (512 * Real.cos alpha2) -
          Real.sqrt 2 * (2 * Real.pi * (1 / 2)) * (∑ u ∈ range 1024, w u) / 1048576 =
          Real.sqrt 2 * (Real.cos alpha2 / 2 - Real.pi * (∑ u ∈ range 1024, w u) / 1048576) := by ring
      rw [hfact]; push_cast
      have hca_q : ((cosAlphaLoQ : ℚ) : ℝ) ≤ Real.cos alpha2 := by unfold cosAlphaLoQ; push_cast; exact hca.1
      exact mul_le_mul hsq2_lo (by linarith) hbracket_nn (Real.sqrt_nonneg 2)
    · have ht1_lt : (t1q : ℝ) < 1 / 2 := lt_of_le_of_ne ht1R_le (by
        intro h; apply hhalf; exact Rat.cast_injective (α := ℝ) (by simpa using h))
      have hmain1 := sum_sin_cos_1024_ge (t1q : ℝ) ht1R_nn ht1_lt
      have hmain3 := sum_sin3_cos_1024_le (t1q : ℝ) ht1R_nn ht1_lt
      have hsum_split : ∑ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) =
          Real.cos alpha2 * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) -
          Real.sin alpha2 * (∑ u ∈ range 1024, Real.sin (3 * Real.pi * (u : ℝ) / 1024) * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; dsimp [w]; ring
      have hmain_w : Real.cos (Real.pi * (t1q : ℝ)) *
          (Real.cos alpha2 * (2048 / Real.pi) / (1 - 4 * (t1q : ℝ) ^ 2) -
           Real.sin alpha2 * (6144 / Real.pi) / (9 - 4 * (t1q : ℝ) ^ 2)) - Real.pi / 4096 ≤
          ∑ u ∈ range 1024, w u * Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) := by
        rw [hsum_split]
        have hm1 := mul_le_mul_of_nonneg_left hmain1 (show 0 ≤ Real.cos alpha2 by linarith [hca.1])
        have hm3 := mul_le_mul_of_nonneg_left hmain3 (show 0 ≤ Real.sin alpha2 by linarith [hsa.1])
        have hpi_err : Real.cos alpha2 * (Real.pi / 4096) ≤ Real.pi / 4096 := by nlinarith [hca.2, Real.pi_pos]
        have halg : Real.cos (Real.pi * (t1q : ℝ)) *
            (Real.cos alpha2 * (2048 / Real.pi) / (1 - 4 * (t1q : ℝ) ^ 2) -
             Real.sin alpha2 * (6144 / Real.pi) / (9 - 4 * (t1q : ℝ) ^ 2)) =
            Real.cos alpha2 * (2048 / Real.pi * Real.cos (Real.pi * (t1q : ℝ)) / (1 - 4 * (t1q : ℝ) ^ 2)) -
            Real.sin alpha2 * (6144 / Real.pi * Real.cos (Real.pi * (t1q : ℝ)) / (9 - 4 * (t1q : ℝ) ^ 2)) := by ring
        linarith [hm1, hm3, hpi_err, halg]
      have hcos_lb := cosLoQ_le_cos t1q ht1q_nn ht1q_le
      have hcos_nn : 0 ≤ ((cosLoQ t1q : ℚ) : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hj.1
      have h1m4_pos : 0 < 1 - 4 * (t1q : ℝ) ^ 2 := by nlinarith
      have h9m4_pos : 0 < 9 - 4 * (t1q : ℝ) ^ 2 := by nlinarith
      have hbr_le :
          (2 * ((cosAlphaLoQ : ℚ) : ℝ) / (((piHiQ : ℚ) : ℝ) * (1 - 4 * (t1q : ℝ) ^ 2)) -
           6 * ((sinAlphaHiQ : ℚ) : ℝ) / (((piLoQ : ℚ) : ℝ) * (9 - 4 * (t1q : ℝ) ^ 2))) ≤
          (Real.cos alpha2 * (2048 / Real.pi) / (1 - 4 * (t1q : ℝ) ^ 2) -
           Real.sin alpha2 * (6144 / Real.pi) / (9 - 4 * (t1q : ℝ) ^ 2)) / 1024 := by
        have htA : 2 * ((cosAlphaLoQ : ℚ) : ℝ) / (((piHiQ : ℚ) : ℝ) * (1 - 4 * (t1q : ℝ) ^ 2)) ≤
            2 * Real.cos alpha2 / (Real.pi * (1 - 4 * (t1q : ℝ) ^ 2)) := by
          have hnum : 2 * ((cosAlphaLoQ : ℚ) : ℝ) ≤ 2 * Real.cos alpha2 := by unfold cosAlphaLoQ; push_cast; linarith [hca.1]
          have hden : Real.pi * (1 - 4 * (t1q : ℝ) ^ 2) ≤ ((piHiQ : ℚ) : ℝ) * (1 - 4 * (t1q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpi_hi h1m4_pos.le
          exact div_le_div₀ (by linarith [hca.1]) hnum (mul_pos Real.pi_pos h1m4_pos) hden
        have htB : 6 * Real.sin alpha2 / (Real.pi * (9 - 4 * (t1q : ℝ) ^ 2)) ≤
            6 * ((sinAlphaHiQ : ℚ) : ℝ) / (((piLoQ : ℚ) : ℝ) * (9 - 4 * (t1q : ℝ) ^ 2)) := by
          have hnum : 6 * Real.sin alpha2 ≤ 6 * ((sinAlphaHiQ : ℚ) : ℝ) := by unfold sinAlphaHiQ; push_cast; linarith [hsa.2]
          have hden : ((piLoQ : ℚ) : ℝ) * (9 - 4 * (t1q : ℝ) ^ 2) ≤ Real.pi * (9 - 4 * (t1q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpi_lo h9m4_pos.le
          exact div_le_div₀ (by unfold sinAlphaHiQ; push_cast; positivity) hnum (mul_pos (by unfold piLoQ; push_cast; positivity) h9m4_pos) hden
        have halg : (Real.cos alpha2 * (2048 / Real.pi) / (1 - 4 * (t1q : ℝ) ^ 2) -
            Real.sin alpha2 * (6144 / Real.pi) / (9 - 4 * (t1q : ℝ) ^ 2)) / 1024 =
            2 * Real.cos alpha2 / (Real.pi * (1 - 4 * (t1q : ℝ) ^ 2)) -
            6 * Real.sin alpha2 / (Real.pi * (9 - 4 * (t1q : ℝ) ^ 2)) := by
          field_simp [Real.pi_pos.ne', h1m4_pos.ne', h9m4_pos.ne']; ring
        rw [halg]; linarith
      have hbr_nn : 0 ≤ 2 * ((cosAlphaLoQ : ℚ) : ℝ) / (((piHiQ : ℚ) : ℝ) * (1 - 4 * (t1q : ℝ) ^ 2)) -
          6 * ((sinAlphaHiQ : ℚ) : ℝ) / (((piLoQ : ℚ) : ℝ) * (9 - 4 * (t1q : ℝ) ^ 2)) := by
        rw [sub_nonneg, div_le_div_iff₀ (mul_pos (by unfold piLoQ; push_cast; positivity) h9m4_pos)
          (mul_pos (by unfold piHiQ; push_cast; positivity) h1m4_pos)]
        unfold cosAlphaLoQ sinAlphaHiQ piLoQ piHiQ; push_cast; nlinarith
      have hcoef : ((sqrt2LoQ : ℚ) : ℝ) * ((cosLoQ t1q : ℚ) : ℝ) *
          (2 * ((cosAlphaLoQ : ℚ) : ℝ) / (((piHiQ : ℚ) : ℝ) * (1 - 4 * (t1q : ℝ) ^ 2)) -
           6 * ((sinAlphaHiQ : ℚ) : ℝ) / (((piLoQ : ℚ) : ℝ) * (9 - 4 * (t1q : ℝ) ^ 2))) ≤
          (Real.sqrt 2 / 1024) * (Real.cos (Real.pi * (t1q : ℝ)) *
            (Real.cos alpha2 * (2048 / Real.pi) / (1 - 4 * (t1q : ℝ) ^ 2) -
             Real.sin alpha2 * (6144 / Real.pi) / (9 - 4 * (t1q : ℝ) ^ 2))) := by
        have h1 := mul_le_mul hsq2_lo hcos_lb hcos_nn (Real.sqrt_nonneg 2)
        have h2 := mul_le_mul h1 hbr_le hbr_nn (mul_nonneg (Real.sqrt_nonneg 2) (hcos_nn.trans hcos_lb))
        exact h2.trans_eq (by ring)
      have herr1 : (Real.sqrt 2 / 1024) * (Real.pi / 4096) ≤ (15 / 10 : ℝ) * ((piHiQ : ℚ) : ℝ) / 4194304 := by
        have h1 := mul_le_mul hsq2_hi hpi_hi Real.pi_pos.le (by norm_num)
        linarith
      have herr2 : Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ)) * (∑ u ∈ range 1024, w u) / 1048576 ≤
          (15 / 10 : ℝ) * (2 * ((piHiQ : ℚ) : ℝ) * (t1q : ℝ)) * (652 / 1048576) := by
        have h1 := mul_le_mul hsq2_hi (by nlinarith : 2 * Real.pi * (t1q : ℝ) ≤ 2 * ((piHiQ : ℚ) : ℝ) * (t1q : ℝ)) (by positivity) (by norm_num)
        have h2 := mul_le_mul h1 hsum_w hsum_w_nn (by unfold piHiQ; push_cast; positivity)
        linarith
      have hscale_m := mul_le_mul_of_nonneg_left hmain_w (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 1024)
      push_cast; linarith
  have hrlo_nn : (0 : ℝ) ≤ ((reLoQ t1q : ℚ) : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hj.2.2.1
  have hsq : ((reLoQ t1q : ℚ) : ℝ) ^ 2 ≤ (u₀ * sinePhaseAmplitude m β a).re ^ 2 :=
    pow_le_pow_left₀ hrlo_nn (hre_t1_ge.trans hre_ge_t1) 2
  refine ⟨j, ?_, chi_le_one512 j, hsq.trans hre_le⟩
  rw [hcos_eq]; exact hcs.2

/-! ### Degree-10 lower bound for the peak-bin mass (512-cell certificate + Bernstein monotonicity) -/
def L6Q (c : ℚ) : ℚ := (9825909 / 20000000 : ℚ) + (91144817 / 50000000 : ℚ) * c + (-478224753 / 25000000 : ℚ) * c ^ 2 + (434207893 / 3125000 : ℚ) * c ^ 3 + (-62227177427 / 100000000 : ℚ) * c ^ 4 + (88518188829 / 50000000 : ℚ) * c ^ 5 + (-163067471081 / 50000000 : ℚ) * c ^ 6 + (387566922893 / 100000000 : ℚ) * c ^ 7 + (-143329861173 / 50000000 : ℚ) * c ^ 8 + (29996718743 / 25000000 : ℚ) * c ^ 9 + (-21706457933 / 100000000 : ℚ) * c ^ 10
def L6R (c : ℝ) : ℝ := (9825909 / 20000000 : ℝ) + (91144817 / 50000000 : ℝ) * c + (-478224753 / 25000000 : ℝ) * c ^ 2 + (434207893 / 3125000 : ℝ) * c ^ 3 + (-62227177427 / 100000000 : ℝ) * c ^ 4 + (88518188829 / 50000000 : ℝ) * c ^ 5 + (-163067471081 / 50000000 : ℝ) * c ^ 6 + (387566922893 / 100000000 : ℝ) * c ^ 7 + (-143329861173 / 50000000 : ℝ) * c ^ 8 + (29996718743 / 25000000 : ℝ) * c ^ 9 + (-21706457933 / 100000000 : ℝ) * c ^ 10
def L6D (c : ℝ) : ℝ := (91144817 / 50000000 : ℝ) + (-478224753 / 12500000 : ℝ) * c + (1302623679 / 3125000 : ℝ) * c ^ 2 + (-62227177427 / 25000000 : ℝ) * c ^ 3 + (88518188829 / 10000000 : ℝ) * c ^ 4 + (-489202413243 / 25000000 : ℝ) * c ^ 5 + (2712968460251 / 100000000 : ℝ) * c ^ 6 + (-143329861173 / 6250000 : ℝ) * c ^ 7 + (269970468687 / 25000000 : ℝ) * c ^ 8 + (-21706457933 / 10000000 : ℝ) * c ^ 9
theorem L6Q_cast (c : ℚ) : ((L6Q c : ℚ) : ℝ) = L6R (c : ℝ) := by
  unfold L6Q L6R; push_cast; ring

def subL6 (j : Fin 512) : Bool :=
  let t0 : ℚ := (j.val : ℚ) / 1024
  let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  decide (L6Q ((cosHiQ t0) ^ 2) ≤ (reLoQ t1) ^ 2)

private theorem all_subL6_c0 : ∀ i : Fin 32, subL6 ⟨0 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c1 : ∀ i : Fin 32, subL6 ⟨32 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c2 : ∀ i : Fin 32, subL6 ⟨64 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c3 : ∀ i : Fin 32, subL6 ⟨96 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c4 : ∀ i : Fin 32, subL6 ⟨128 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c5 : ∀ i : Fin 32, subL6 ⟨160 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c6 : ∀ i : Fin 32, subL6 ⟨192 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c7 : ∀ i : Fin 32, subL6 ⟨224 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c8 : ∀ i : Fin 32, subL6 ⟨256 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c9 : ∀ i : Fin 32, subL6 ⟨288 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c10 : ∀ i : Fin 32, subL6 ⟨320 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c11 : ∀ i : Fin 32, subL6 ⟨352 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c12 : ∀ i : Fin 32, subL6 ⟨384 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c13 : ∀ i : Fin 32, subL6 ⟨416 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c14 : ∀ i : Fin 32, subL6 ⟨448 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subL6_c15 : ∀ i : Fin 32, subL6 ⟨480 + i.val, by omega⟩ = true := by decide +kernel

theorem all_subL6 : ∀ j : Fin 512, subL6 j = true := by
  intro j
  have hq : j.val / 32 < 16 := by omega
  match h : j.val / 32 with
  | 0 => have h0 := all_subL6_c0 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 1 => have h0 := all_subL6_c1 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 2 => have h0 := all_subL6_c2 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 3 => have h0 := all_subL6_c3 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 4 => have h0 := all_subL6_c4 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 5 => have h0 := all_subL6_c5 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 6 => have h0 := all_subL6_c6 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 7 => have h0 := all_subL6_c7 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 8 => have h0 := all_subL6_c8 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 9 => have h0 := all_subL6_c9 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 10 => have h0 := all_subL6_c10 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 11 => have h0 := all_subL6_c11 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 12 => have h0 := all_subL6_c12 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 13 => have h0 := all_subL6_c13 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 14 => have h0 := all_subL6_c14 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 15 => have h0 := all_subL6_c15 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | n + 16 => exfalso; omega

theorem L6R_hasDerivAt (x : ℝ) : HasDerivAt L6R (L6D x) x := by
  have h := (((((((((((hasDerivAt_const x (9825909 / 20000000 : ℝ)).add ((hasDerivAt_id x).const_mul (91144817 / 50000000 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-478224753 / 25000000 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (434207893 / 3125000 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-62227177427 / 100000000 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (88518188829 / 50000000 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-163067471081 / 50000000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (387566922893 / 100000000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (-143329861173 / 50000000 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul (29996718743 / 25000000 : ℝ))).add ((hasDerivAt_pow 10 x).const_mul (-21706457933 / 100000000 : ℝ)))
  have hf : L6R = fun y => (9825909 / 20000000 : ℝ) + (91144817 / 50000000 : ℝ) * id y + (-478224753 / 25000000 : ℝ) * y ^ 2 + (434207893 / 3125000 : ℝ) * y ^ 3 + (-62227177427 / 100000000 : ℝ) * y ^ 4 + (88518188829 / 50000000 : ℝ) * y ^ 5 + (-163067471081 / 50000000 : ℝ) * y ^ 6 + (387566922893 / 100000000 : ℝ) * y ^ 7 + (-143329861173 / 50000000 : ℝ) * y ^ 8 + (29996718743 / 25000000 : ℝ) * y ^ 9 + (-21706457933 / 100000000 : ℝ) * y ^ 10 := by
    funext y; unfold L6R; simp only [id]
  rw [hf]
  convert h using 1
  unfold L6D; simp only [id, Nat.cast_ofNat]; ring

theorem L6D_nonneg (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ L6D c := by
  by_cases hc0 : c ≤ (1 / 3 : ℝ)
  · have hu : 0 ≤ c := by linarith
    have hv : 0 ≤ ((1 / 3 : ℝ) - c) := by linarith
    have he : L6D c = (1794003433011 / 50000000 : ℝ) * c ^ 0 * ((1 / 3 : ℝ) - c) ^ 9 + (3595500479367 / 50000000 : ℝ) * c ^ 1 * ((1 / 3 : ℝ) - c) ^ 8 + (2440322005527 / 12500000 : ℝ) * c ^ 2 * ((1 / 3 : ℝ) - c) ^ 7 + (13812033208419 / 25000000 : ℝ) * c ^ 3 * ((1 / 3 : ℝ) - c) ^ 6 + (43610543749161 / 50000000 : ℝ) * c ^ 4 * ((1 / 3 : ℝ) - c) ^ 5 + (8089082265069 / 10000000 : ℝ) * c ^ 5 * ((1 / 3 : ℝ) - c) ^ 4 + (47578536115533 / 100000000 : ℝ) * c ^ 6 * ((1 / 3 : ℝ) - c) ^ 3 + (18034372172403 / 100000000 : ℝ) * c ^ 7 * ((1 / 3 : ℝ) - c) ^ 2 + (4097345301819 / 100000000 : ℝ) * c ^ 8 * ((1 / 3 : ℝ) - c) ^ 1 + (426158631079 / 100000000 : ℝ) * c ^ 9 * ((1 / 3 : ℝ) - c) ^ 0 := by unfold L6D; ring
    rw [he]
    have t0 : 0 ≤ (1794003433011 / 50000000 : ℝ) * c ^ 0 * ((1 / 3 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
    have t1 : 0 ≤ (3595500479367 / 50000000 : ℝ) * c ^ 1 * ((1 / 3 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
    have t2 : 0 ≤ (2440322005527 / 12500000 : ℝ) * c ^ 2 * ((1 / 3 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
    have t3 : 0 ≤ (13812033208419 / 25000000 : ℝ) * c ^ 3 * ((1 / 3 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
    have t4 : 0 ≤ (43610543749161 / 50000000 : ℝ) * c ^ 4 * ((1 / 3 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
    have t5 : 0 ≤ (8089082265069 / 10000000 : ℝ) * c ^ 5 * ((1 / 3 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
    have t6 : 0 ≤ (47578536115533 / 100000000 : ℝ) * c ^ 6 * ((1 / 3 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
    have t7 : 0 ≤ (18034372172403 / 100000000 : ℝ) * c ^ 7 * ((1 / 3 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
    have t8 : 0 ≤ (4097345301819 / 100000000 : ℝ) * c ^ 8 * ((1 / 3 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
    have t9 : 0 ≤ (426158631079 / 100000000 : ℝ) * c ^ 9 * ((1 / 3 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
    linarith
  · by_cases hc1 : c ≤ (2 / 3 : ℝ)
    · have hu : 0 ≤ (c - (1 / 3 : ℝ)) := by linarith
      have hv : 0 ≤ ((2 / 3 : ℝ) - c) := by linarith
      have he : L6D c = (426158631079 / 100000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 0 * ((2 / 3 : ℝ) - c) ^ 9 + (3573510057603 / 100000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 1 * ((2 / 3 : ℝ) - c) ^ 8 + (553747608747 / 4000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 2 * ((2 / 3 : ℝ) - c) ^ 7 + (32378600579469 / 100000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 3 * ((2 / 3 : ℝ) - c) ^ 6 + (24180378393249 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 4 * ((2 / 3 : ℝ) - c) ^ 5 + (22922021411343 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 5 * ((2 / 3 : ℝ) - c) ^ 4 + (7095249189039 / 25000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 6 * ((2 / 3 : ℝ) - c) ^ 3 + (716972270787 / 6250000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 7 * ((2 / 3 : ℝ) - c) ^ 2 + (1388499446223 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 8 * ((2 / 3 : ℝ) - c) ^ 1 + (151913456587 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 9 * ((2 / 3 : ℝ) - c) ^ 0 := by unfold L6D; ring
      rw [he]
      have t0 : 0 ≤ (426158631079 / 100000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 0 * ((2 / 3 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
      have t1 : 0 ≤ (3573510057603 / 100000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 1 * ((2 / 3 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
      have t2 : 0 ≤ (553747608747 / 4000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 2 * ((2 / 3 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
      have t3 : 0 ≤ (32378600579469 / 100000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 3 * ((2 / 3 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
      have t4 : 0 ≤ (24180378393249 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 4 * ((2 / 3 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
      have t5 : 0 ≤ (22922021411343 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 5 * ((2 / 3 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
      have t6 : 0 ≤ (7095249189039 / 25000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 6 * ((2 / 3 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
      have t7 : 0 ≤ (716972270787 / 6250000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 7 * ((2 / 3 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
      have t8 : 0 ≤ (1388499446223 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 8 * ((2 / 3 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
      have t9 : 0 ≤ (151913456587 / 50000000 : ℝ) * (c - (1 / 3 : ℝ)) ^ 9 * ((2 / 3 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
      linarith
    · have hu : 0 ≤ (c - (2 / 3 : ℝ)) := by linarith
      have hv : 0 ≤ ((1 : ℝ) - c) := by linarith
      have he : L6D c = (151913456587 / 50000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 0 * ((1 : ℝ) - c) ^ 9 + (1345942772343 / 50000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 1 * ((1 : ℝ) - c) ^ 8 + (674415596907 / 6250000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 2 * ((1 : ℝ) - c) ^ 7 + (6342150399777 / 25000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 3 * ((1 : ℝ) - c) ^ 6 + (18651183414759 / 50000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 4 * ((1 : ℝ) - c) ^ 5 + (3404699357481 / 10000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 5 * ((1 : ℝ) - c) ^ 4 + (19357794421677 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 6 * ((1 : ℝ) - c) ^ 3 + (8392210864011 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 7 * ((1 : ℝ) - c) ^ 2 + (3197366690931 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 8 * ((1 : ℝ) - c) ^ 1 + (235248243867 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 9 * ((1 : ℝ) - c) ^ 0 := by unfold L6D; ring
      rw [he]
      have t0 : 0 ≤ (151913456587 / 50000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 0 * ((1 : ℝ) - c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
      have t1 : 0 ≤ (1345942772343 / 50000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 1 * ((1 : ℝ) - c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
      have t2 : 0 ≤ (674415596907 / 6250000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 2 * ((1 : ℝ) - c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
      have t3 : 0 ≤ (6342150399777 / 25000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 3 * ((1 : ℝ) - c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
      have t4 : 0 ≤ (18651183414759 / 50000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 4 * ((1 : ℝ) - c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
      have t5 : 0 ≤ (3404699357481 / 10000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 5 * ((1 : ℝ) - c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
      have t6 : 0 ≤ (19357794421677 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 6 * ((1 : ℝ) - c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
      have t7 : 0 ≤ (8392210864011 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 7 * ((1 : ℝ) - c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
      have t8 : 0 ≤ (3197366690931 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 8 * ((1 : ℝ) - c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
      have t9 : 0 ≤ (235248243867 / 100000000 : ℝ) * (c - (2 / 3 : ℝ)) ^ 9 * ((1 : ℝ) - c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
      linarith

theorem L6R_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : L6R x ≤ L6R y := by
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope L6R L6D h
      (fun z _ => (L6R_hasDerivAt z).continuousAt.continuousWithinAt) (fun z _ => L6R_hasDerivAt z)
    have hd := L6D_nonneg ξ (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [hslope] at hd
    have hyx : 0 < y - x := by linarith
    have := (div_nonneg_iff.mp hd)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

theorem L6R_range (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ L6R c ∧ L6R c ≤ 1 := by
  have hm0 := L6R_mono (le_refl 0) h0 h1
  have hm1 := L6R_mono h0 h1 (le_refl 1)
  have e0 : (0 : ℝ) ≤ L6R 0 := by unfold L6R; norm_num
  have e1 : L6R 1 ≤ 1 := by unfold L6R; norm_num
  exact ⟨e0.trans hm0, hm1.trans e1⟩

theorem L6R_add_U3R_le_one (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : L6R c + U3R c ≤ 1 := by
  have hL : L6R c ≤ 9 / 10 := (L6R_mono h0 h1 (le_refl 1)).trans (by unfold L6R; norm_num)
  have hU : U3R c ≤ 1 / 100 := by
    by_cases hc : c ≤ (81 / 250 : ℝ)
    · exact (U3R_anti_left (le_refl 0) h0 hc).trans (by unfold U3R; norm_num)
    · exact (U3R_mono_right (by linarith) h1 (le_refl 1)).trans (by unfold U3R; norm_num)
  linarith

theorem sine_neighbor_mass1_L6 (m : ℕ) (hm : 10 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    L6R (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2) ≤ sineNeighborMass m r 0 k := by
  classical
  set a : Fin (2 ^ m) := reducedPeak r m k
  have hgood_a : goodNeighbor m r 0 k a := by
    refine ⟨0, by omega, by omega, ?_⟩
    simp only [neighborWord, Int.cast_zero, add_zero, ← Int.natCast_mod, Int.toNat_natCast,
      Nat.mod_eq_of_lt a.isLt]
    rfl
  have hsingle : Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) a.val) ≤ sineNeighborMass m r 0 k := by
    unfold sineNeighborMass
    have hle := Finset.single_le_sum (f := fun x : Fin (2 ^ m) =>
        if goodNeighbor m r 0 k x then Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0)
      (fun x _ => by dsimp only; split_ifs; exact Complex.normSq_nonneg _; exact le_rfl) (Finset.mem_univ a)
    simpa only [if_pos hgood_a] using hle
  set z : ℤ := ((reducedPeakRaw r m k / 2 ^ m : ℕ) : ℤ)
  have hdiv : reducedPeakRaw r m k = a.val + (reducedPeakRaw r m k / 2 ^ m) * 2 ^ m := by
    have h := (Nat.div_add_mod (reducedPeakRaw r m k) (2 ^ m)).symm
    dsimp only [a, reducedPeak]
    linarith [Nat.mul_comm (2 ^ m) (reducedPeakRaw r m k / 2 ^ m)]
  have hround : round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) = (reducedPeakRaw r m k : ℤ) := by
    have hc' : ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) = ((2 ^ m * k.val : ℕ) : ℝ) / r := by push_cast; ring
    rw [hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hr]
    simp only [reducedPeakRaw, Nat.mul_assoc]
  have hdist : |((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - ((a.val : ℝ) + (z : ℝ) * ((2 ^ m : ℕ) : ℝ))| ≤ 1 / 2 := by
    have hcast : ((a.val : ℝ) + (z : ℝ) * ((2 ^ m : ℕ) : ℝ)) =
        (round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) : ℝ) := by
      rw [hround]
      have hR : ((reducedPeakRaw r m k : ℕ) : ℝ) =
          (a.val : ℝ) + ((reducedPeakRaw r m k / 2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hdiv
      dsimp only [z]; rw [Int.cast_natCast, Int.cast_natCast]; linarith
    rw [hcast]; exact abs_sub_round _
  obtain ⟨j, hc, hchi1, hrl⟩ := sinePhaseAmplitude_peak_cell m hm ((k.val : ℝ) / r) a.val z hdist
  have hcert := all_subL6 j
  unfold subL6 at hcert
  simp only [decide_eq_true_eq] at hcert
  have hcR : L6R (((cosHiQ ((j.val : ℚ) / 1024) ^ 2 : ℚ) : ℝ)) ≤ ((reLoQ (((j.val + 1 : ℕ) : ℚ) / 1024) : ℚ) : ℝ) ^ 2 := by
    rw [← L6Q_cast, ← Rat.cast_pow]; exact_mod_cast hcert
  exact ((L6R_mono (sq_nonneg _) hc hchi1).trans hcR).trans (hrl.trans hsingle)

/-- 2-mode lower bound envelope for `φ ∈ [5/2, 7/2]`. -/
def g2Lo (φ : ℝ) : ℝ :=
  (9951 / 10000 : ℝ) / (φ ^ 2 - 1 / 4) - (2941 / 10000 : ℝ) / (φ ^ 2 - 9 / 4)

set_option maxHeartbeats 1000000 in
/-- Lower bound for a single neighbour at distance `φ ∈ [5/2, 7/2]` (2-mode). -/
theorem sinePhaseAmplitude_lower_far (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 5 / 2 ≤ φ) (hhi : φ ≤ 7 / 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    (50655 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 * g2Lo φ ^ 2 ≤
      Complex.normSq (sinePhaseAmplitude M β a) := by
  rw [sinePhaseAmplitude_closed_form M hM β a φ (by linarith) (by linarith) hφ]
  set N := (2 ^ M : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have hq1_pos : 0 < φ ^ 2 - 1 / 4 := by nlinarith
  have hq3_pos : 0 < φ ^ 2 - 9 / 4 := by nlinarith
  have hpm1 : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
  have hpm3 : (φ + 3 / 2) * (φ - 3 / 2) = φ ^ 2 - 9 / 4 := by ring
  have hsin_lb (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 5) :
      (99995 / 100000 : ℝ) * (Real.pi * u / 1024) ≤ Real.sin (Real.pi * u / 1024) := by
    have hx0 : 0 ≤ Real.pi * u / 1024 := by positivity
    have hx_le : Real.pi * u / 1024 ≤ (3141593 / 1000000 : ℝ) * 5 / 1024 := by nlinarith
    have hc := sin_ge_sub_cube hx0
    have hsq : (Real.pi * u / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * 5 / 1024) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
    have hfac : (99995 / 100000 : ℝ) ≤ 1 - (Real.pi * u / 1024) ^ 2 / 6 := by
      have : ((3141593 / 1000000 : ℝ) * 5 / 1024) ^ 2 / 6 ≤ 5 / 100000 := by norm_num
      linarith
    nlinarith
  set T1 : ℝ := Real.cos alpha2 * Real.sin (Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024))
  set T3 : ℝ := Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))
  have hT1_lo : (1024 / Real.pi) * ((9951 / 10000 : ℝ) / (φ ^ 2 - 1 / 4)) ≤ T1 := by
    have hs1 := hsin_lb 1 (by norm_num) (by norm_num)
    rw [mul_one] at hs1
    have hnum : (995184 / 1000000 : ℝ) * ((99995 / 100000 : ℝ) * (Real.pi / 1024)) ≤
        Real.cos alpha2 * Real.sin (Real.pi / 1024) := mul_le_mul hca.1 hs1 (by positivity) (by linarith [hca.1])
    have hp1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hm1_pos : 0 < Real.sin (Real.pi * (φ - 1 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hden : Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) ≤
        Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by
      have h12 := mul_le_mul (Real.sin_le (x := Real.pi * (φ + 1 / 2) / 1024) (by positivity))
        (Real.sin_le (x := Real.pi * (φ - 1 / 2) / 1024) (by nlinarith [Real.pi_pos]))
        hm1_pos.le (by positivity)
      calc _ ≤ (Real.pi * (φ + 1 / 2) / 1024) * (Real.pi * (φ - 1 / 2) / 1024) := h12
        _ = Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by rw [← hpm1]; ring
    refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp1_pos hm1_pos) hden)
    rw [show (995184 / 1000000 : ℝ) * ((99995 / 100000 : ℝ) * (Real.pi / 1024)) /
        (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) =
        (1024 / Real.pi) * (((995184 / 1000000 : ℝ) * (99995 / 100000 : ℝ)) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hq1_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) (by positivity)
  have hT3_hi : T3 ≤ (1024 / Real.pi) * ((2941 / 10000 : ℝ) / (φ ^ 2 - 9 / 4)) := by
    have hnum : Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) ≤ (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) :=
      mul_le_mul hsa.2 (Real.sin_le (by positivity))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])) (by norm_num)
    have hsp := hsin_lb (φ + 3 / 2) (by linarith) (by linarith)
    have hsm := hsin_lb (φ - 3 / 2) (by linarith) (by linarith)
    have hden : (99995 / 100000 : ℝ) ^ 2 * Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2 ≤
        Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
      have h12 := mul_le_mul hsp hsm (by nlinarith [Real.pi_pos])
        (by linarith [show 0 < (99995 / 100000 : ℝ) * (Real.pi * (φ + 3 / 2) / 1024) by positivity])
      calc _ = ((99995 / 100000 : ℝ) * (Real.pi * (φ + 3 / 2) / 1024)) *
            ((99995 / 100000 : ℝ) * (Real.pi * (φ - 3 / 2) / 1024)) := by rw [← hpm3]; ring
        _ ≤ _ := h12
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) /
        ((99995 / 100000 : ℝ) ^ 2 * Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2) =
        (1024 / Real.pi) * ((3 * (98018 / 1000000 : ℝ) / (99995 / 100000 : ℝ) ^ 2) / (φ ^ 2 - 9 / 4)) by
      field_simp [Real.pi_pos.ne', hq3_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq3_pos.le) (by positivity)
  have hg2_nn : 0 ≤ g2Lo φ := by
    unfold g2Lo; rw [sub_nonneg, div_le_div_iff₀ hq3_pos hq1_pos]; nlinarith
  have hdiff : (1024 / Real.pi) * g2Lo φ ≤ T1 - T3 := by unfold g2Lo; linarith
  have hsq : ((1024 / Real.pi) * g2Lo φ) ^ 2 ≤ (T1 - T3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hsN0 : 0 < Real.sin (Real.pi * φ / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have h1 : φ / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by nlinarith)
      have h2 : Real.pi * φ / N = Real.pi * (φ / N) := by ring
      nlinarith [Real.pi_pos])
  have hNs : (N : ℝ) * Real.sin (Real.pi * φ / N) ≤ Real.pi * φ := by
    have := mul_le_mul_of_nonneg_left (Real.sin_le (x := Real.pi * φ / N) (by positivity)) hNR.le
    rwa [mul_div_cancel₀ _ hNR.ne'] at this
  have htop : ((99995 / 100000 : ℝ) * (Real.pi * φ / 1024)) ^ 2 ≤ Real.sin (Real.pi * φ / 1024) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hsin_lb φ (by linarith) (by linarith)) 2
  have hbot : 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 ≤ 2 * (Real.pi * φ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hNs 2
    linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
  have houter : (50655 / 1000000 : ℝ) ≤
      Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * (1024 / Real.pi) ^ 2 := by
    have hdiv := div_le_div₀ (by positivity) htop (by positivity) hbot
    have hstep := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ (1024 / Real.pi) ^ 2)
    refine le_trans ?_ hstep
    have hφ_pos : 0 < φ := by linarith
    rw [show ((99995 / 100000 : ℝ) * (Real.pi * φ / 1024)) ^ 2 / (2 * (Real.pi * φ) ^ 2) * (1024 / Real.pi) ^ 2 =
        (99995 / 100000 : ℝ) ^ 2 / (2 * Real.pi ^ 2) by
      field_simp [Real.pi_pos.ne', hφ_pos.ne']]
    rw [le_div_iff₀ (by positivity)]
    have : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc (50655 / 1000000 : ℝ) * Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g2Lo φ ^ 2
      = (50655 / 1000000 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g2Lo φ ^ 2) := by ring
    _ ≤ (Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * (1024 / Real.pi) ^ 2) *
        (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g2Lo φ ^ 2) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * ((1024 / Real.pi) * g2Lo φ) ^ 2 := by ring
    _ ≤ _ := h1

noncomputable def offsetMass (m r : ℕ) (j : ℤ) (k : Fin r) : ℝ := by
  classical
  exact ∑ x : Fin (2 ^ m), if neighborWord m x.val j = (reducedPeak r m k).val then
    Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0

theorem offsetMass_nonneg (m r : ℕ) (j : ℤ) (k : Fin r) : 0 ≤ offsetMass m r j k := by
  classical
  unfold offsetMass
  exact Finset.sum_nonneg (fun x _ => by split_ifs; exact Complex.normSq_nonneg _; exact le_rfl)

set_option maxHeartbeats 1000000 in
theorem offsetMass3_lower (m : ℕ) (hm : 204 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    (50655 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2 *
      g2Lo (3 + (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)))) ^ 2 ≤
      offsetMass m r 3 k := by
  classical
  set N := 2 ^ m with hNdef
  set c : ℝ := ((N : ℕ) : ℝ) * ((k.val : ℝ) / r) with hc
  set R := reducedPeakRaw r m k with hRdef
  have hNpos : 0 < N := pow_pos (by decide) m
  have hN8 : 8 ≤ N := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [hNdef] using this
  have hRle : R ≤ N := reducedPeakRaw_le r m k
  have hround : round c = (R : ℤ) := by
    have hc' : c = ((2 ^ m * k.val : ℕ) : ℝ) / r := by rw [hc, hNdef]; push_cast; ring
    rw [hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hr]
    simp only [hRdef, reducedPeakRaw, Nat.mul_assoc]
  have hσ := abs_le.mp (abs_sub_round c)
  rw [hround] at hσ ⊢
  simp only [Int.cast_natCast] at hσ ⊢
  set a : Fin N := ⟨(R + N - 3) % N, Nat.mod_lt _ hNpos⟩ with ha
  have hnw : neighborWord m a.val 3 = (reducedPeak r m k).val := by
    simp only [neighborWord, reducedPeak, ha]
    have h1 : (((R + N - 3) % N : ℕ) : ℤ) + 3 = ((R + N - 3) % N + 3 : ℕ) := by push_cast; ring
    rw [h1, ← Int.natCast_mod, Int.toNat_natCast, ← hNdef]
    have h2 : (R + N - 3) % N + 3 ≡ (R + N - 3) + 3 [MOD N] := Nat.ModEq.add_right 3 (Nat.mod_modEq _ _)
    have h3 : R + N - 3 + 3 = R + N := by omega
    rw [h3] at h2
    exact h2.trans (by simp [Nat.ModEq, hRdef])
  have hsingle : Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) a.val) ≤ offsetMass m r 3 k := by
    unfold offsetMass
    have hle := Finset.single_le_sum (f := fun x : Fin (2 ^ m) =>
        if neighborWord m x.val 3 = (reducedPeak r m k).val then
          Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0)
      (fun x _ => by dsimp only; split_ifs; exact Complex.normSq_nonneg _; exact le_rfl) (Finset.mem_univ a)
    simpa only [if_pos hnw] using hle
  refine le_trans ?_ hsingle
  have hφ : 3 + (c - (R : ℝ)) = phiL (2 ^ m) (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) a.val := by
    rw [← hc]; unfold phiL
    by_cases h3 : 3 ≤ R
    · have hav : a.val = R - 3 := by
        simp only [ha]; rw [show R + N - 3 = (R - 3) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hav]
      have hle : ((R - 3 : ℕ) : ℝ) ≤ c := by rw [Nat.cast_sub h3]; push_cast; linarith [hσ.1]
      rw [if_pos hle, Nat.cast_sub h3]; push_cast; ring
    · have hav : a.val = R + N - 3 := by simp only [ha]; exact Nat.mod_eq_of_lt (by omega)
      rw [hav]
      have hnle : ¬ (((R + N - 3 : ℕ) : ℝ) ≤ c) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have : (R : ℝ) ≤ 2 := by exact_mod_cast (show R ≤ 2 by omega)
        have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
        linarith [hσ.2]
      rw [if_neg hnle, Nat.cast_sub (by omega)]; push_cast
      have hN2 : (N : ℝ) = 2 ^ m := by rw [hNdef]; push_cast; ring
      rw [hN2]; ring
  exact sinePhaseAmplitude_lower_far m hm ((k.val : ℝ) / r) a.val (3 + (c - (R : ℝ)))
    (by linarith [hσ.1]) (by linarith [hσ.2]) (Or.inr hφ)

def P2c0Q : ℚ := (-121 / 1000000000 : ℚ)
def P2c1Q : ℚ := (27203 / 100000000 : ℚ)
def P2c2Q : ℚ := (2147 / 62500000 : ℚ)
def P2c3Q : ℚ := (223 / 20000000 : ℚ)

def subOK3 (j : Fin 512) : Bool :=
  let t0 : ℚ := (j.val : ℚ) / 1024
  let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  let clo : ℚ := (cosLoQ t1) ^ 2
  let chi : ℚ := (cosHiQ t0) ^ 2
  decide (P2c0Q + P2c1Q * chi - P2c2Q * chi ^ 2 + P2c3Q * chi ^ 3 ≤
    (50655 / 1000000) * clo * (g2LoQ_iv (3 + t0) (3 + t1) ^ 2 + g2LoQ_iv (3 - t1) (3 - t0) ^ 2) / 2)

private theorem all_subOK3_c0 : ∀ i : Fin 32, subOK3 ⟨0 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c1 : ∀ i : Fin 32, subOK3 ⟨32 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c2 : ∀ i : Fin 32, subOK3 ⟨64 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c3 : ∀ i : Fin 32, subOK3 ⟨96 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c4 : ∀ i : Fin 32, subOK3 ⟨128 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c5 : ∀ i : Fin 32, subOK3 ⟨160 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c6 : ∀ i : Fin 32, subOK3 ⟨192 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c7 : ∀ i : Fin 32, subOK3 ⟨224 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c8 : ∀ i : Fin 32, subOK3 ⟨256 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c9 : ∀ i : Fin 32, subOK3 ⟨288 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c10 : ∀ i : Fin 32, subOK3 ⟨320 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c11 : ∀ i : Fin 32, subOK3 ⟨352 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c12 : ∀ i : Fin 32, subOK3 ⟨384 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c13 : ∀ i : Fin 32, subOK3 ⟨416 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c14 : ∀ i : Fin 32, subOK3 ⟨448 + i.val, by omega⟩ = true := by decide +kernel
private theorem all_subOK3_c15 : ∀ i : Fin 32, subOK3 ⟨480 + i.val, by omega⟩ = true := by decide +kernel

theorem all_subOK3 : ∀ j : Fin 512, subOK3 j = true := by
  intro j
  have hq : j.val / 32 < 16 := by omega
  match h : j.val / 32 with
  | 0 => have h0 := all_subOK3_c0 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 1 => have h0 := all_subOK3_c1 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 2 => have h0 := all_subOK3_c2 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 3 => have h0 := all_subOK3_c3 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 4 => have h0 := all_subOK3_c4 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 5 => have h0 := all_subOK3_c5 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 6 => have h0 := all_subOK3_c6 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 7 => have h0 := all_subOK3_c7 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 8 => have h0 := all_subOK3_c8 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 9 => have h0 := all_subOK3_c9 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 10 => have h0 := all_subOK3_c10 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 11 => have h0 := all_subOK3_c11 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 12 => have h0 := all_subOK3_c12 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 13 => have h0 := all_subOK3_c13 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 14 => have h0 := all_subOK3_c14 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | 15 => have h0 := all_subOK3_c15 ⟨j.val % 32, Nat.mod_lt _ (by decide)⟩; convert h0 using 2; ext; dsimp only; omega
  | n + 16 => exfalso; omega

theorem g2Lo_iv_le_sq {Rlo Rhi : ℚ} {x : ℝ} (hlo : (5 / 2 : ℝ) ≤ (Rlo : ℝ))
    (h1 : (Rlo : ℝ) ≤ x) (h2 : x ≤ (Rhi : ℝ)) (hhi : (Rhi : ℝ) ≤ 7 / 2) :
    ((g2LoQ_iv Rlo Rhi : ℚ) : ℝ) ^ 2 ≤ g2Lo x ^ 2 := by
  have hRhi_q1 : 0 < (Rhi : ℝ) ^ 2 - 1 / 4 := by nlinarith
  have hx_q1 : 0 < x ^ 2 - 1 / 4 := by nlinarith
  have hRlo_q3 : 0 < (Rlo : ℝ) ^ 2 - 9 / 4 := by nlinarith
  have hx_q3 : 0 < x ^ 2 - 9 / 4 := by nlinarith
  have hA : (9951 / 10000 : ℝ) / ((Rhi : ℝ) ^ 2 - 1 / 4) ≤ (9951 / 10000 : ℝ) / (x ^ 2 - 1 / 4) :=
    div_le_div_of_nonneg_left (by norm_num) hx_q1 (by nlinarith)
  have hB : (2941 / 10000 : ℝ) / (x ^ 2 - 9 / 4) ≤ (2941 / 10000 : ℝ) / ((Rlo : ℝ) ^ 2 - 9 / 4) :=
    div_le_div_of_nonneg_left (by norm_num) hRlo_q3 (by nlinarith)
  have hnn : 0 ≤ ((g2LoQ_iv Rlo Rhi : ℚ) : ℝ) := by
    unfold g2LoQ_iv; push_cast
    rw [sub_nonneg, div_le_div_iff₀ hRlo_q3 hRhi_q1]; nlinarith
  have hle : ((g2LoQ_iv Rlo Rhi : ℚ) : ℝ) ≤ g2Lo x := by
    unfold g2LoQ_iv g2Lo; push_cast; linarith
  exact pow_le_pow_left₀ hnn hle 2

theorem far_e3_ge_P2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (-121 / 1000000000 : ℝ) + (27203 / 100000000 : ℝ) * Real.cos (Real.pi * t) ^ 2
      - (2147 / 62500000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2
      + (223 / 20000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 ≤
    (50655 / 1000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 *
      (g2Lo (3 + t) ^ 2 + g2Lo (3 - t) ^ 2) / 2 := by
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK3 j
  unfold subOK3 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have hjR := Rat.cast_le (K := ℝ).mpr hj
  simp only [P2c0Q, P2c1Q, P2c2Q, P2c3Q] at hjR
  push_cast at hjR hcs
  set c := Real.cos (Real.pi * t) ^ 2
  set clo := (cosLoQ t1q : ℝ) ^ 2
  set chi := (cosHiQ t0q : ℝ) ^ 2
  have hmono := cubic_mono (b0 := (-121 / 1000000000 : ℝ)) (b1 := (27203 / 100000000 : ℝ))
    (b2 := (2147 / 62500000 : ℝ)) (b3 := (223 / 20000000 : ℝ)) (by norm_num) (by norm_num) hcs.2
  have ht1R : t ≤ (t1q : ℝ) := by simpa [t1q] using hjt1
  have ht0R : (t0q : ℝ) ≤ t := by simpa [t0q] using hjt0
  have ht1le : (t1q : ℝ) ≤ 1 / 2 := by
    have : ((j.val + 1 : ℕ) : ℝ) ≤ 512 := by exact_mod_cast j.isLt
    simp only [t1q]; push_cast at this ⊢; linarith
  have ht0nn : (0 : ℝ) ≤ (t0q : ℝ) := by simp only [t0q]; positivity
  have hA := g2Lo_iv_le_sq (Rlo := 3 + t0q) (Rhi := 3 + t1q) (x := 3 + t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hB := g2Lo_iv_le_sq (Rlo := 3 - t1q) (Rhi := 3 - t0q) (x := 3 - t) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hsum : ((g2LoQ_iv (3 + t0q) (3 + t1q) : ℚ) : ℝ) ^ 2 + ((g2LoQ_iv (3 - t1q) (3 - t0q) : ℚ) : ℝ) ^ 2 ≤
      g2Lo (3 + t) ^ 2 + g2Lo (3 - t) ^ 2 := add_le_add hA hB
  have hfin : (50655 / 1000000 : ℝ) * clo *
      (((g2LoQ_iv (3 + t0q) (3 + t1q) : ℚ) : ℝ) ^ 2 + ((g2LoQ_iv (3 - t1q) (3 - t0q) : ℚ) : ℝ) ^ 2) ≤
      (50655 / 1000000 : ℝ) * c * (g2Lo (3 + t) ^ 2 + g2Lo (3 - t) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcs.1 (by norm_num)) hsum (by positivity) (by positivity)
  have hjR' : (-121 / 1000000000 : ℝ) + (27203 / 100000000 : ℝ) * chi - (2147 / 62500000 : ℝ) * chi ^ 2 + (223 / 20000000 : ℝ) * chi ^ 3 ≤
      (50655 / 1000000 : ℝ) * clo *
        (((g2LoQ_iv (3 + t0q) (3 + t1q) : ℚ) : ℝ) ^ 2 + ((g2LoQ_iv (3 - t1q) (3 - t0q) : ℚ) : ℝ) ^ 2) / 2 := by
    convert hjR using 1
  linarith

/-- Reduced peak of the reflected numerator. -/
theorem reducedPeakRaw_reflect (r m u : ℕ) (hr : 0 < r) (hodd : r % 2 = 1) (hu0 : 0 < u) (hur : u < r) :
    reducedPeakRaw r m ⟨r - u, by omega⟩ = 2 ^ m - reducedPeakRaw r m ⟨u, hur⟩ := by
  unfold reducedPeakRaw
  simp only
  set N := 2 ^ m
  set A := 2 * N * u + r
  have h2r : 0 < 2 * r := by omega
  have hdm := Nat.div_add_mod A (2 * r)
  set q := A / (2 * r)
  set ρ := A % (2 * r)
  have hρ : ρ < 2 * r := Nat.mod_lt _ h2r
  -- parity: A is odd, so ρ is odd
  have hAodd : A % 2 = 1 := by
    have : A = 2 * (N * u) + r := by simp only [A]; ring
    omega
  have hρodd : ρ % 2 = 1 := by
    have : A = 2 * (r * q) + ρ := by rw [← hdm]; ring
    omega
  have hqN : q ≤ N := by
    have : A < 2 * r * (N + 1) := by
      have : N * u < N * r := Nat.mul_lt_mul_of_pos_left hur (by positivity)
      simp only [A]; nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2r).mpr (by linarith))
  have hA' : 2 * N * (r - u) + r = 2 * r * (N - q) + (2 * r - ρ) := by
    have e1 : 2 * N * (r - u) = 2 * N * r - 2 * N * u := Nat.mul_sub _ _ _
    have e2 : 2 * N * u + r = 2 * r * q + ρ := hdm.symm
    have e3 : 2 * r * (N - q) = 2 * r * N - 2 * r * q := Nat.mul_sub _ _ _
    have e4 : 2 * N * u ≤ 2 * N * r := Nat.mul_le_mul_left _ hur.le
    have e5 : 2 * r * q ≤ 2 * r * N := Nat.mul_le_mul_left _ hqN
    have e6 : 2 * N * r = 2 * r * N := by ring
    omega
  rw [hA']
  rw [Nat.mul_comm (2 * r) (N - q), Nat.add_comm, Nat.add_mul_div_right _ _ h2r,
    Nat.div_eq_of_lt (by omega), Nat.zero_add]


def negK {r : ℕ} (hr : 0 < r) (k : Fin r) : Fin r := ⟨(r - k.val) % r, Nat.mod_lt _ hr⟩

theorem negK_invol {r : ℕ} (hr : 0 < r) : Function.Involutive (negK hr) := by
  intro k
  apply Fin.ext
  simp only [negK]
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0]; simp
  · rw [Nat.mod_eq_of_lt (by omega : r - k.val < r), Nat.mod_eq_of_lt (by omega : r - (r - k.val) < r)]
    omega

theorem mul_reflect_mod (r d k : ℕ) (hr : 0 < r) (_hk0 : 0 < k) (hkr : k < r)
    (hu : d * k % r ≠ 0) : d * (r - k) % r = r - d * k % r := by
  have hdm := Nat.div_add_mod (d * k) r
  set q := d * k / r
  set u := d * k % r
  have hu_lt : u < r := Nat.mod_lt _ hr
  have hq : q + 1 ≤ d := by
    have h1 : d * k < d * r := by
      have : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exfalso; apply hu; simp [u, h]
        · exact h
      exact Nat.mul_lt_mul_of_pos_left hkr this
    have h2 : r * q < r * d := by
      have : r * q ≤ d * k := by rw [← hdm]; omega
      calc r * q ≤ d * k := this
        _ < d * r := h1
        _ = r * d := by ring
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  have e1 : d * (r - k) = d * r - d * k := Nat.mul_sub _ _ _
  have e2 : d * (r - k) = r * (d - q - 1) + (r - u) := by
    have e3 : r * (d - q - 1) = r * d - r * q - r := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
    have e4 : r * q + r ≤ r * d := by
      have := Nat.mul_le_mul_left r hq; rw [Nat.mul_add, Nat.mul_one] at this; exact this
    have e5 : d * r = r * d := by ring
    have e6 : d * k ≤ d * r := Nat.mul_le_mul_left _ hkr.le
    omega
  rw [e2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 1000000 in
theorem reflect_sum (r d : ℕ) (hr : r.Prime) (hr2 : 2 < r) (hndvdd : ¬ r ∣ d) (F : ℝ → ℝ → ℝ) :
    ∑ k : Fin r, F (Real.cos (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2)
        (((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r) -
          (reducedPeakRaw r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩ : ℝ)) =
    ∑ k : Fin r, F (Real.cos (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2)
        (-(((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r) -
          (reducedPeakRaw r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩ : ℝ))) := by
  have hrpos := hr.pos
  have hodd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  refine Eq.trans (Equiv.sum_comp (negK_invol hrpos).toPerm _).symm ?_
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.Involutive.coe_toPerm]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  by_cases hk0 : k.val = 0
  · have hn : (negK hrpos k).val = 0 := by simp [negK, hk0]
    simp only [hn, hk0, Nat.mul_zero, Nat.zero_mod]
    have h0 : reducedPeakRaw r 206 ⟨0, hrpos⟩ = 0 := by
      unfold reducedPeakRaw; simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [h0]; simp
  · have hn : (negK hrpos k).val = r - k.val := by
      simp only [negK]; exact Nat.mod_eq_of_lt (by omega)
    have hu : d * k.val % r ≠ 0 := by
      intro h
      have hdvd : r ∣ d * k.val := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.Prime.dvd_mul hr).mp hdvd with h1 | h1
      · exact hndvdd h1
      · exact hk0 (Nat.eq_zero_of_dvd_of_lt h1 k.isLt)
    have hkr := mul_reflect_mod r d k.val hrpos (by omega) k.isLt hu
    congr 1
    · -- cL invariant
      rw [hn]
      have hk : (k.val : ℝ) ≤ r := by exact_mod_cast k.isLt.le
      rw [Nat.cast_sub k.isLt.le]
      have : Real.pi * ((2 ^ 256 : ℕ) : ℝ) * (((r : ℝ) - k.val) / r) =
          -(Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) + ((2 ^ 256 : ℕ) : ℤ) * Real.pi := by
        field_simp; push_cast; ring
      rw [this, cos_add_int_mul_pi_sq, Real.cos_neg]
    · have key : ∀ j : ℕ, j = r - k.val →
          ((2 ^ 206 : ℕ) : ℝ) * (((d * j % r : ℕ) : ℝ) / r) -
            (reducedPeakRaw r 206 ⟨d * j % r, Nat.mod_lt _ hrpos⟩ : ℝ) =
          -(((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r) -
            (reducedPeakRaw r 206 ⟨d * k.val % r, Nat.mod_lt _ hrpos⟩ : ℝ)) := by
        intro j hj
        subst hj
        have hfin : (⟨d * (r - k.val) % r, Nat.mod_lt _ hrpos⟩ : Fin r) = ⟨r - d * k.val % r, by omega⟩ :=
          Fin.ext hkr
        rw [hfin, hkr]
        have hu_lt : d * k.val % r < r := Nat.mod_lt _ hrpos
        rw [reducedPeakRaw_reflect r 206 (d * k.val % r) hrpos hodd (by omega) hu_lt]
        have hle := reducedPeakRaw_le r 206 ⟨d * k.val % r, hu_lt⟩
        rw [Nat.cast_sub hle, Nat.cast_sub hu_lt.le]
        field_simp
        push_cast
        ring
      exact key _ hn



set_option maxHeartbeats 2000000 in
theorem offset03_sum (r d : ℕ) (hr : r.Prime) (hr2 : 2 < r) (hndvdd : ¬ r ∣ d) :
    let kR : Fin r → Fin r := fun k => ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩
    let cL : Fin r → ℝ := fun k => Real.cos (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
    let cR : Fin r → ℝ := fun k => Real.cos (Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r)) ^ 2
    let L1 : ℝ → ℝ := L6R
    let P2 : ℝ → ℝ := fun c => (-121 / 1000000000 : ℝ) + (27203 / 100000000 : ℝ) * c - (2147 / 62500000 : ℝ) * c ^ 2 + (223 / 20000000 : ℝ) * c ^ 3
    ∑ k : Fin r, L1 (cL k) * P2 (cR k) ≤ ∑ k : Fin r, L1 (cL k) * offsetMass 206 r 3 (kR k) := by
  intro kR cL cR L1 P2
  have hrpos := hr.pos
  have hL1nn : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ L1 c := fun c hc0 hc1 => (L6R_range c hc0 hc1).1
  have hcL01 : ∀ k, 0 ≤ cL k ∧ cL k ≤ 1 := fun k =>
    ⟨sq_nonneg _, by dsimp only [cL]; nlinarith [Real.cos_sq_le_one (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r))]⟩
  set σ : Fin r → ℝ := fun k => ((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r) -
    (reducedPeakRaw r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩ : ℝ) with hσdef
  let g : ℝ → ℝ := fun s => (50655 / 1000000 : ℝ) * Real.cos (Real.pi * s) ^ 2 * g2Lo (3 + s) ^ 2
  have hσb : ∀ k, |σ k| ≤ 1 / 2 := by
    intro k
    have h := abs_sub_round (((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r))
    have hround : round (((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r)) =
        ((reducedPeakRaw r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩ : ℕ) : ℤ) := by
      have hc' : ((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r) = ((2 ^ 206 * (d * k.val % r) : ℕ) : ℝ) / r := by
        push_cast; ring
      rw [hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hrpos]
      simp only [reducedPeakRaw, Nat.mul_assoc]
    rw [hround] at h
    simpa [hσdef] using h
  have hstep1 : ∀ k, L1 (cL k) * g (σ k) ≤ L1 (cL k) * offsetMass 206 r 3 (kR k) := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (hL1nn _ (hcL01 k).1 (hcL01 k).2)
    have h := offsetMass3_lower 206 (by norm_num) r hrpos (kR k)
    have hround : round (((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r)) =
        ((reducedPeakRaw r 206 (kR k) : ℕ) : ℤ) := by
      have hc' : ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r) = ((2 ^ 206 * (kR k).val : ℕ) : ℝ) / r := by
        push_cast; ring
      rw [hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hrpos]
      simp only [reducedPeakRaw, Nat.mul_assoc]
    rw [hround] at h
    have hcos : Real.cos (Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r)) ^ 2 =
        Real.cos (Real.pi * σ k) ^ 2 := by
      have : Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r) =
          Real.pi * σ k + (((reducedPeakRaw r 206 (kR k) : ℕ) : ℤ) : ℝ) * Real.pi := by
        simp only [hσdef, kR]; push_cast; ring
      rw [this, cos_add_int_mul_pi_sq]
    rw [hcos] at h
    simpa [g, hσdef, kR] using h
  have hrefl := reflect_sum r d hr hr2 hndvdd (fun c s => L1 c * g s)
  simp only at hrefl
  have hsym : ∑ k : Fin r, L1 (cL k) * g (σ k) =
      ∑ k : Fin r, L1 (cL k) * ((g (σ k) + g (-σ k)) / 2) := by
    have h2 : ∑ k : Fin r, L1 (cL k) * g (σ k) = ∑ k : Fin r, L1 (cL k) * g (-σ k) := hrefl
    rw [show ∑ k : Fin r, L1 (cL k) * ((g (σ k) + g (-σ k)) / 2) =
      (∑ k : Fin r, L1 (cL k) * g (σ k) + ∑ k : Fin r, L1 (cL k) * g (-σ k)) / 2 by
        rw [← Finset.sum_add_distrib, Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring]
    rw [← h2]; ring
  have hstep3 : ∀ k, L1 (cL k) * P2 (cR k) ≤ L1 (cL k) * ((g (σ k) + g (-σ k)) / 2) := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (hL1nn _ (hcL01 k).1 (hcL01 k).2)
    set t := |σ k|
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht1 : t ≤ 1 / 2 := hσb k
    have hP := far_e3_ge_P2 t ht0 ht1
    have hcR : cR k = Real.cos (Real.pi * t) ^ 2 := by
      have : Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r) =
          Real.pi * σ k + (((reducedPeakRaw r 206 (kR k) : ℕ) : ℤ) : ℝ) * Real.pi := by
        simp only [hσdef, kR]; push_cast; ring
      dsimp only [cR]; rw [this, cos_add_int_mul_pi_sq]
      dsimp only [t]; rcases abs_choice (σ k) with h | h <;> rw [h]
      rw [mul_neg, Real.cos_neg]
    have hgg : (g (σ k) + g (-σ k)) / 2 = (50655 / 1000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 *
        (g2Lo (3 + t) ^ 2 + g2Lo (3 - t) ^ 2) / 2 := by
      have hc1 : Real.cos (Real.pi * σ k) ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
        dsimp only [t]; rcases abs_choice (σ k) with h | h <;> rw [h]
        rw [mul_neg, Real.cos_neg]
      have hc2 : Real.cos (Real.pi * -σ k) ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
        rw [mul_neg, Real.cos_neg, hc1]
      dsimp only [g]; rw [hc1, hc2]
      have h3m : 3 + -σ k = 3 - σ k := by ring
      have h3p : 3 - -σ k = 3 + σ k := by ring
      dsimp only [t]; rcases abs_choice (σ k) with h | h <;> rw [h]
      · simp only [h3m, h3p]; ring
      · simp only [h3m, h3p]; ring
    rw [hcR, hgg]; exact hP
  calc ∑ k : Fin r, L1 (cL k) * P2 (cR k)
      ≤ ∑ k : Fin r, L1 (cL k) * ((g (σ k) + g (-σ k)) / 2) := Finset.sum_le_sum (fun k _ => hstep3 k)
    _ = ∑ k : Fin r, L1 (cL k) * g (σ k) := hsym.symm
    _ ≤ _ := Finset.sum_le_sum (fun k _ => hstep1 k)

theorem neighborWord_inj (m b : ℕ) (hm : 3 ≤ m) (j j' : ℤ) (hj : -3 ≤ j ∧ j ≤ 3) (hj' : -3 ≤ j' ∧ j' ≤ 3)
    (h : neighborWord m b j = neighborWord m b j') : j = j' := by
  unfold neighborWord at h
  have hN8 : (8 : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    exact_mod_cast this
  generalize ((2 ^ m : ℕ) : ℤ) = N at hN8 h
  have h1 : 0 ≤ ((b : ℤ) + j) % N := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ ((b : ℤ) + j') % N := Int.emod_nonneg _ (by omega)
  have heq : ((b : ℤ) + j) % N = ((b : ℤ) + j') % N := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using this
  have hd : N ∣ ((b : ℤ) + j') - ((b : ℤ) + j) := Int.ModEq.dvd heq
  obtain ⟨c, hc⟩ := hd
  have hc0 : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with h | h <;> nlinarith
  subst hc0; omega

theorem offsetMass_le_one (m : ℕ) (hm : 10 ≤ m) (r : ℕ) (j : ℤ) (k : Fin r) :
    offsetMass m r j k ≤ 1 := by
  classical
  unfold offsetMass
  calc ∑ x : Fin (2 ^ m), (if neighborWord m x.val j = (reducedPeak r m k).val then
        Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0)
      ≤ ∑ x : Fin (2 ^ m), Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) := by
        apply Finset.sum_le_sum; intro x _
        split_ifs
        · exact le_rfl
        · exact Complex.normSq_nonneg _
    _ = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun a => Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) a))]
        exact sinePhaseAmplitude_parseval m hm _

def offsets14 : List (ℤ × ℤ) := offsets13 ++ [(0, 3)]

theorem offsets14_length : offsets14.length = 14 := rfl

noncomputable def pairRecovered14 (d a b : ℕ) : Bool :=
  decide (∃ p ∈ offsets14, (d : ZMod order) ∈
    fixedCandidates params256 (neighborWord 256 a p.1) (neighborWord 206 b p.2))


/-! ### Part 3: Compact 1D-Chebyshev + single-ray correlation lower bound -/

def u3ChebQ : ℕ → ℚ := fun m => ([(61797664090108800346051022637 / 39062500000000000000000000000000 : ℚ), (-4388785259273666040501404497 / 9765625000000000000000000000000 : ℚ), (28674717673 / 26214400000000 : ℚ), (-1957639291 / 3276800000000 : ℚ), (479677137 / 1310720000000 : ℚ), (-807126119 / 3276800000000 : ℚ), (9124638413 / 52428800000000 : ℚ), (-1633438367 / 13107200000000 : ℚ), (2257873943 / 26214400000000 : ℚ), (-780119079 / 13107200000000 : ℚ), (1802550369 / 52428800000000 : ℚ)]).getD m 0
def dChebQ : ℕ → ℚ := fun m => ([(44615876980733800346051022637 / 39062500000000000000000000000000 : ℚ), (-8544413921383041040501404497 / 9765625000000000000000000000000 : ℚ), (144345257869 / 131072000000000 : ℚ), (-1961073787 / 3276800000000 : ℚ), (479677137 / 1310720000000 : ℚ), (-807126119 / 3276800000000 : ℚ), (9124638413 / 52428800000000 : ℚ), (-1633438367 / 13107200000000 : ℚ), (2257873943 / 26214400000000 : ℚ), (-780119079 / 13107200000000 : ℚ), (1802550369 / 52428800000000 : ℚ)]).getD m 0
def l1ChebQ : ℕ → ℚ := fun m => ([(17181813915543 / 26214400000000 : ℚ), (730406656789 / 6553600000000 : ℚ), (-619804709493 / 26214400000000 : ℚ), (36226228039 / 3276800000000 : ℚ), (-41275466889 / 6553600000000 : ℚ), (13736310803 / 3276800000000 : ℚ), (-147877962441 / 52428800000000 : ℚ), (5299979191 / 2621440000000 : ℚ), (-35863783411 / 26214400000000 : ℚ), (11454585307 / 13107200000000 : ℚ), (-21706457933 / 52428800000000 : ℚ)]).getD m 0
def p2ChebQ : ℕ → ℚ := fun m => ([(1011971 / 8000000000 : ℚ), (1985049 / 16000000000 : ℚ), (-17627 / 8000000000 : ℚ), (223 / 640000000 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)]).getD m 0

def crossQ (i j : ℕ) : ℚ :=
  u3ChebQ i * u3ChebQ j + dChebQ i * l1ChebQ j + l1ChebQ i * dChebQ j + l1ChebQ i * p2ChebQ j

def aux5RayBoundQ : ℚ := (-772016139940247561224930218295824879478834569300558915804337 / 3051757812500000000000000000000000000000000000000000000000000000 : ℚ)

def aux5Pairs : List (ℕ × ℕ) :=
  (List.range 10).flatMap (fun i => (List.range 10).map (fun j => (i + 1, j + 1)))

def rayNegSumQ (i0 j0 : ℕ) : ℚ :=
  aux5Pairs.foldl (fun acc p =>
    if i0 * p.2 = p.1 * j0 ∧ crossQ p.1 p.2 < 0 then acc + crossQ p.1 p.2 else acc) 0

theorem aux5_ray_check : ∀ p ∈ aux5Pairs, aux5RayBoundQ ≤ rayNegSumQ p.1 p.2 := by
  decide +kernel

theorem single_ray_sum_lower (M : ℝ) (hM : 0 ≤ M) (S : ℕ → ℕ → ℝ)
    (hSb : ∀ i j : ℕ, 0 < i → i < 1000 → 0 ≤ S i j ∧ S i j ≤ M)
    (hpair : ∀ (i j i' j' : ℕ), 0 < i → i ≤ 10 → 0 < j → j ≤ 10 → 0 < i' → i' ≤ 10 → 0 < j' → j' ≤ 10 →
      i * j' ≠ i' * j → S i j ≠ 0 → S i' j' ≠ 0 → False) :
    M * ((aux5RayBoundQ : ℚ) : ℝ) ≤
      ∑ i ∈ range 10, ∑ j ∈ range 10, ((crossQ (i + 1) (j + 1) : ℚ) : ℝ) * S (i + 1) (j + 1) := by
  have hsum_eq : ∑ i ∈ range 10, ∑ j ∈ range 10, ((crossQ (i + 1) (j + 1) : ℚ) : ℝ) * S (i + 1) (j + 1) =
      (aux5Pairs.map (fun p => ((crossQ p.1 p.2 : ℚ) : ℝ) * S p.1 p.2)).sum := by
    unfold aux5Pairs
    have hflat : ∀ (xs : List ℕ) (f : ℕ → ℕ → ℝ),
        ((xs.flatMap (fun i => (List.range 10).map (fun j => (i + 1, j + 1)))).map (fun p => f p.1 p.2)).sum =
        (xs.map (fun i => ((List.range 10).map (fun j => f (i + 1) (j + 1))).sum)).sum := by
      intro xs f; induction xs with
      | nil => simp
      | cons a as ih => simp [List.map_append, List.map_map, Function.comp_def, ih]
    rw [hflat (List.range 10) (fun i j => ((crossQ i j : ℚ) : ℝ) * S i j)]
    have hlist_range : ∀ (n : ℕ) (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ k ∈ range n, g k := by
      intro n g; induction n with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    rw [hlist_range]
    apply Finset.sum_congr rfl; intro i _; rw [hlist_range]
  rw [hsum_eq]
  have hmem_rng : ∀ p ∈ aux5Pairs, 0 < p.1 ∧ p.1 ≤ 10 ∧ 0 < p.2 ∧ p.2 ≤ 10 := by decide
  by_cases hall : ∀ p ∈ aux5Pairs, S p.1 p.2 = 0
  · have hz : (aux5Pairs.map (fun p => ((crossQ p.1 p.2 : ℚ) : ℝ) * S p.1 p.2)).sum = 0 := by
      have h0 : ∀ p ∈ aux5Pairs, ((crossQ p.1 p.2 : ℚ) : ℝ) * S p.1 p.2 = 0 := fun p hp => by rw [hall p hp, mul_zero]
      rw [List.map_congr_left h0]
      clear h0 hall; induction aux5Pairs with | nil => rfl | cons _ _ ih => simp [ih]
    rw [hz]
    have hB0 : ((aux5RayBoundQ : ℚ) : ℝ) ≤ 0 := by unfold aux5RayBoundQ; push_cast; norm_num
    nlinarith
  · push_neg at hall
    obtain ⟨p0, hp0, hp0_nz⟩ := hall
    have hp0_r := hmem_rng p0 hp0
    have hray_ge := aux5_ray_check p0 hp0
    have hfold : ∀ (xs : List (ℕ × ℕ)) (acc : ℚ),
        (∀ q ∈ xs, 0 < q.1 ∧ q.1 ≤ 10 ∧ 0 < q.2 ∧ q.2 ≤ 10) →
        M * ((xs.foldl (fun a q => if p0.1 * q.2 = q.1 * p0.2 ∧ crossQ q.1 q.2 < 0 then a + crossQ q.1 q.2 else a) acc : ℚ) : ℝ) -
          M * (acc : ℝ) ≤
        (xs.map (fun q => ((crossQ q.1 q.2 : ℚ) : ℝ) * S q.1 q.2)).sum := by
      intro xs; induction xs with
      | nil => intro acc _; simp
      | cons q qs ih =>
        intro acc hqr
        have hq := hqr q List.mem_cons_self
        have hqs : ∀ x ∈ qs, 0 < x.1 ∧ x.1 ≤ 10 ∧ 0 < x.2 ∧ x.2 ≤ 10 := fun x hx => hqr x (List.mem_cons_of_mem _ hx)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hS := hSb q.1 q.2 hq.1 (by omega)
        split_ifs with hc
        · have hstep := ih (acc + crossQ q.1 q.2) hqs
          have hqneg : ((crossQ q.1 q.2 : ℚ) : ℝ) < 0 := by exact_mod_cast hc.2
          have hqle : M * ((crossQ q.1 q.2 : ℚ) : ℝ) ≤ ((crossQ q.1 q.2 : ℚ) : ℝ) * S q.1 q.2 := by nlinarith
          push_cast at hstep; linarith
        · have hstep := ih acc hqs
          have hqnn : 0 ≤ ((crossQ q.1 q.2 : ℚ) : ℝ) * S q.1 q.2 := by
            by_cases hcol : p0.1 * q.2 = q.1 * p0.2
            · have hge0 : 0 ≤ crossQ q.1 q.2 := by
                by_contra hlt; push_neg at hlt; exact hc ⟨hcol, hlt⟩
              have hge0R : (0 : ℝ) ≤ ((crossQ q.1 q.2 : ℚ) : ℝ) := by exact_mod_cast hge0
              exact mul_nonneg hge0R hS.1
            · have hsz : S q.1 q.2 = 0 := by
                by_contra hnz
                exact hpair p0.1 p0.2 q.1 q.2 hp0_r.1 hp0_r.2.1 hp0_r.2.2.1 hp0_r.2.2.2
                  hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hcol hp0_nz hnz
              rw [hsz, mul_zero]
          linarith
    have hmain := hfold aux5Pairs 0 hmem_rng
    simp only [Rat.cast_zero, mul_zero, sub_zero] at hmain
    have hrayR : ((aux5RayBoundQ : ℚ) : ℝ) ≤ ((rayNegSumQ p0.1 p0.2 : ℚ) : ℝ) := by exact_mod_cast hray_ge
    unfold rayNegSumQ at hrayR
    exact (mul_le_mul_of_nonneg_left hrayR hM).trans hmain

theorem U3R_cheb (x : ℝ) :
    let T : ℕ → ℝ := fun m =>
      match m with
      | 0 => 1 | 1 => x | 2 => 2*x^2 - 1 | 3 => 4*x^3 - 3*x | 4 => 8*x^4 - 8*x^2 + 1
      | 5 => 16*x^5 - 20*x^3 + 5*x | 6 => 32*x^6 - 48*x^4 + 18*x^2 - 1
      | 7 => 64*x^7 - 112*x^5 + 56*x^3 - 7*x | 8 => 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1
      | 9 => 256*x^9 - 576*x^7 + 432*x^5 - 120*x^3 + 9*x
      | _ => 512*x^10 - 1280*x^8 + 1120*x^6 - 400*x^4 + 50*x^2 - 1
    U3R ((1 + x) / 2) = ∑ m ∈ range 11, ((u3ChebQ m : ℚ) : ℝ) * T m := by
  dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold U3R u3ChebQ; simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; push_cast; ring

theorem U3_sub_U5_cheb (x : ℝ) :
    let T : ℕ → ℝ := fun m =>
      match m with
      | 0 => 1 | 1 => x | 2 => 2*x^2 - 1 | 3 => 4*x^3 - 3*x | 4 => 8*x^4 - 8*x^2 + 1
      | 5 => 16*x^5 - 20*x^3 + 5*x | 6 => 32*x^6 - 48*x^4 + 18*x^2 - 1
      | 7 => 64*x^7 - 112*x^5 + 56*x^3 - 7*x | 8 => 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1
      | 9 => 256*x^9 - 576*x^7 + 432*x^5 - 120*x^3 + 9*x
      | _ => 512*x^10 - 1280*x^8 + 1120*x^6 - 400*x^4 + 50*x^2 - 1
    U3R ((1 + x) / 2) - ((183 / 31250000 : ℝ) + (185849 / 200000000 : ℝ) * ((1 + x) / 2) -
      (6851 / 62500000 : ℝ) * ((1 + x) / 2) ^ 2 + (1677 / 50000000 : ℝ) * ((1 + x) / 2) ^ 3) =
      ∑ m ∈ range 11, ((dChebQ m : ℚ) : ℝ) * T m := by
  dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold U3R dChebQ; simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; push_cast; ring

theorem L6R_cheb (x : ℝ) :
    let T : ℕ → ℝ := fun m =>
      match m with
      | 0 => 1 | 1 => x | 2 => 2*x^2 - 1 | 3 => 4*x^3 - 3*x | 4 => 8*x^4 - 8*x^2 + 1
      | 5 => 16*x^5 - 20*x^3 + 5*x | 6 => 32*x^6 - 48*x^4 + 18*x^2 - 1
      | 7 => 64*x^7 - 112*x^5 + 56*x^3 - 7*x | 8 => 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1
      | 9 => 256*x^9 - 576*x^7 + 432*x^5 - 120*x^3 + 9*x
      | _ => 512*x^10 - 1280*x^8 + 1120*x^6 - 400*x^4 + 50*x^2 - 1
    L6R ((1 + x) / 2) = ∑ m ∈ range 11, ((l1ChebQ m : ℚ) : ℝ) * T m := by
  dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold L6R l1ChebQ; simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; push_cast; ring

theorem P2_cheb (x : ℝ) :
    let T : ℕ → ℝ := fun m =>
      match m with
      | 0 => 1 | 1 => x | 2 => 2*x^2 - 1 | 3 => 4*x^3 - 3*x | 4 => 8*x^4 - 8*x^2 + 1
      | 5 => 16*x^5 - 20*x^3 + 5*x | 6 => 32*x^6 - 48*x^4 + 18*x^2 - 1
      | 7 => 64*x^7 - 112*x^5 + 56*x^3 - 7*x | 8 => 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1
      | 9 => 256*x^9 - 576*x^7 + 432*x^5 - 120*x^3 + 9*x
      | _ => 512*x^10 - 1280*x^8 + 1120*x^6 - 400*x^4 + 50*x^2 - 1
    (-121 / 1000000000 : ℝ) + (27203 / 100000000 : ℝ) * ((1 + x) / 2) -
      (2147 / 62500000 : ℝ) * ((1 + x) / 2) ^ 2 + (223 / 20000000 : ℝ) * ((1 + x) / 2) ^ 3 =
      ∑ m ∈ range 11, ((p2ChebQ m : ℚ) : ℝ) * T m := by
  dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold p2ChebQ; simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem sine_pair_success_256_206_aux5 (r d : ℕ) (hr : r.Prime) (hrbig : 1000000000000 ≤ r)
    (hndvdd : ¬ r ∣ d)
    (hrec_pair : ∀ (k : Fin r), k.val ≠ 0 → ∀ (a : Fin (2 ^ 256)) (b : Fin (2 ^ 206)) (i j : ℤ),
      (i, j) ∈ offsets14 →
      neighborWord 256 a.val i = (reducedPeak r 256 k).val →
      neighborWord 206 b.val j = (reducedPeak r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩).val →
      pairRecovered14 d a.val b.val = true) :
    (998292115 / 1000000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
      if pairRecovered14 d a.val b.val then sinePairMass r 256 206 d (a, b) else 0 := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hrinv : (0 : ℝ) ≤ (r : ℝ)⁻¹ := by positivity
  let kR : Fin r → Fin r := fun k => ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩
  let A : Fin r → Fin (2 ^ 256) → ℝ := fun k a =>
    Complex.normSq (sinePhaseAmplitude 256 ((k.val : ℝ) / r) a.val)
  let B : Fin r → Fin (2 ^ 206) → ℝ := fun k b =>
    Complex.normSq (sinePhaseAmplitude 206 (((kR k).val : ℝ) / r) b.val)
  let G1 : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → Prop := fun k a b =>
    goodNeighbor 256 r 1 k a ∧ goodNeighbor 206 r 1 (kR k) b
  let G2 : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → Prop := fun k a b =>
    (goodNeighbor 256 r 2 k a ∧ ¬ goodNeighbor 256 r 1 k a) ∧ goodNeighbor 206 r 0 (kR k) b
  let G3 : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → Prop := fun k a b =>
    goodNeighbor 256 r 0 k a ∧ (goodNeighbor 206 r 2 (kR k) b ∧ ¬ goodNeighbor 206 r 1 (kR k) b)
  let G4 : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → Prop := fun k a b =>
    goodNeighbor 256 r 0 k a ∧ neighborWord 206 b.val 3 = (reducedPeak r 206 (kR k)).val
  let good : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → Prop := fun k a b =>
    k.val ≠ 0 ∧ (G1 k a b ∨ G2 k a b ∨ G3 k a b ∨ G4 k a b)
  let F : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → ℝ := fun k a b =>
    if good k a b then A k a * B k b else 0
  let cL : Fin r → ℝ := fun k => Real.cos (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
  let cR : Fin r → ℝ := fun k => Real.cos (Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r)) ^ 2
  let U3 : ℝ → ℝ := U3R
  let U5 : ℝ → ℝ := fun c => (183 / 31250000 : ℝ) + (185849 / 200000000 : ℝ) * c - (6851 / 62500000 : ℝ) * c ^ 2 + (1677 / 50000000 : ℝ) * c ^ 3
  let L1 : ℝ → ℝ := L6R
  let P2 : ℝ → ℝ := fun c => (-121 / 1000000000 : ℝ) + (27203 / 100000000 : ℝ) * c - (2147 / 62500000 : ℝ) * c ^ 2 + (223 / 20000000 : ℝ) * c ^ 3
  let Old : Fin r → ℝ := fun k => (1 - U3 (cL k)) * (1 - U3 (cR k)) +
      (U3 (cL k) - U5 (cL k)) * L1 (cR k) + L1 (cL k) * (U3 (cR k) - U5 (cR k))
  have hr2 : 2 < r := by omega
  have hrec : ∀ k a b, good k a b → pairRecovered14 d a.val b.val = true := by
    intro k a b ⟨hk, h⟩
    rcases h with ⟨⟨i, hi1, hi2, hi⟩, ⟨j, hj1, hj2, hj⟩⟩ |
      ⟨⟨⟨i, hi1, hi2, hi⟩, _⟩, ⟨j, hj1, hj2, hj⟩⟩ |
      ⟨⟨i, hi1, hi2, hi⟩, ⟨⟨j, hj1, hj2, hj⟩, _⟩⟩ |
      ⟨⟨i, hi1, hi2, hi⟩, hb3⟩
    · have hp : (i, j) ∈ offsets14 := by
        have hi' : i = -1 ∨ i = 0 ∨ i = 1 := by omega
        have hj' : j = -1 ∨ j = 0 ∨ j = 1 := by omega
        rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> decide
      exact hrec_pair k hk a b i j hp hi hj
    · have hp : (i, j) ∈ offsets14 := by
        have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj' : j = 0 := by omega
        subst hj'
        rcases hi' with rfl | rfl | rfl | rfl | rfl <;> decide
      exact hrec_pair k hk a b i j hp hi hj
    · have hp : (i, j) ∈ offsets14 := by
        have hi' : i = 0 := by omega
        have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
        subst hi'
        rcases hj' with rfl | rfl | rfl | rfl | rfl <;> decide
      exact hrec_pair k hk a b i j hp hi hj
    · have hi' : i = 0 := by omega
      subst hi'
      exact hrec_pair k hk a b 0 3 (by decide) hi hb3
  have step1 :
      ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
          if pairRecovered14 d a.val b.val then sinePairMass r 256 206 d (a, b) else 0 := by
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    by_cases hp : pairRecovered14 d a.val b.val = true
    · rw [if_pos hp]; unfold sinePairMass
      apply mul_le_mul_of_nonneg_left _ hrinv
      apply Finset.sum_le_sum; intro k _
      dsimp only [F, A, B, kR]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · rw [if_neg hp]
      have hz : ∀ k, F k a b = 0 := fun k => by dsimp only [F]; rw [if_neg (fun hg => hp (hrec k a b hg))]
      simp [hz]
  have step2 :
      (r : ℝ)⁻¹ * ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b =
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
  have hL1_range : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ L1 c ∧ L1 c ≤ 1 := fun c hc0 hc1 => L6R_range c hc0 hc1
  have hneigh3 : ∀ (k : Fin r) (b : Fin (2 ^ 206)) (rad : ℕ), rad ≤ 2 → goodNeighbor 206 r rad (kR k) b →
      neighborWord 206 b.val 3 = (reducedPeak r 206 (kR k)).val → False := by
    intro k b rad hrad ⟨j, hj1, hj2, hj⟩ h3
    have := neighborWord_inj 206 b.val (by decide) j 3 ⟨by omega, by omega⟩ ⟨by decide, by decide⟩ (hj.trans h3.symm)
    omega
  have hpoint_k (k : Fin r) :
      Old k + L1 (cL k) * offsetMass 206 r 3 (kR k) - (if k.val = 0 then (2 : ℝ) else 0) ≤
      ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b := by
    have hcL0 : 0 ≤ cL k := sq_nonneg _
    have hcL1 : cL k ≤ 1 := by dsimp [cL]; nlinarith [Real.cos_sq_le_one (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r))]
    have hcR0 : 0 ≤ cR k := sq_nonneg _
    have hcR1 : cR k ≤ 1 := by dsimp [cR]; nlinarith [Real.cos_sq_le_one (Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r))]
    have hO0 := offsetMass_nonneg 206 r 3 (kR k)
    have hO1 := offsetMass_le_one 206 (by decide) r 3 (kR k)
    have hL1L := hL1_range (cL k) hcL0 hcL1
    have hL1R := hL1_range (cR k) hcR0 hcR1
    by_cases hk : k.val = 0
    · rw [if_pos hk]
      have h0 : 0 ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b :=
        Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by
          dsimp only [F, A, B]; split_ifs
          · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
          · exact le_rfl))
      have hU3L : 0 ≤ U3 (cL k) := U3R_nonneg (cL k) hcL0 hcL1
      have hU5L : 0 ≤ U5 (cL k) := by
        have hm := cubic_mono (b0 := (183 / 31250000 : ℝ)) (b1 := (185849 / 200000000 : ℝ))
          (b2 := (6851 / 62500000 : ℝ)) (b3 := (1677 / 50000000 : ℝ)) (by norm_num) (by norm_num) hcL0
        dsimp only [U5]; nlinarith [hm]
      have hU3R : 0 ≤ U3 (cR k) := U3R_nonneg (cR k) hcR0 hcR1
      have hU5R : 0 ≤ U5 (cR k) := by
        have hm := cubic_mono (b0 := (183 / 31250000 : ℝ)) (b1 := (185849 / 200000000 : ℝ))
          (b2 := (6851 / 62500000 : ℝ)) (b3 := (1677 / 50000000 : ℝ)) (by norm_num) (by norm_num) hcR0
        dsimp only [U5]; nlinarith [hm]
      have hUL1R : L1 (cR k) + U3 (cR k) ≤ 1 := L6R_add_U3R_le_one (cR k) hcR0 hcR1
      have ha1 := mul_nonneg hU3L (show 0 ≤ 1 - U3 (cR k) - L1 (cR k) by linarith)
      have ha2 := mul_nonneg hU5L hL1R.1
      have ha3 := mul_nonneg hU3R (sub_nonneg.mpr hL1L.2)
      have ha4 := mul_nonneg hU5R hL1L.1
      have hold_id : Old k = 1 - U3 (cL k) * (1 - U3 (cR k) - L1 (cR k)) -
          U3 (cR k) * (1 - L1 (cL k)) - U5 (cL k) * L1 (cR k) - L1 (cL k) * U5 (cR k) := by
        dsimp only [Old]; ring
      have hold : Old k ≤ 1 := by linarith
      have hprod : L1 (cL k) * offsetMass 206 r 3 (kR k) ≤ 1 := mul_le_one₀ hL1L.2 hO0 hO1
      linarith
    · rw [if_neg hk, sub_zero]
      have hsplit : ∀ a b, F k a b =
          (if G1 k a b then A k a * B k b else 0) +
          (if G2 k a b then A k a * B k b else 0) +
          (if G3 k a b then A k a * B k b else 0) +
          (if G4 k a b then A k a * B k b else 0) := by
        intro a b; dsimp only [F, good]
        by_cases h1 : G1 k a b
        · simp [hk, h1, show ¬ G2 k a b from fun h => h.1.2 h1.1, show ¬ G3 k a b from fun h => h.2.2 h1.2,
            show ¬ G4 k a b from fun h => hneigh3 k b 1 (by decide) h1.2 h.2]
        · by_cases h2 : G2 k a b
          · simp [hk, h1, h2, show ¬ G3 k a b from fun h => h2.1.2 (goodNeighbor_mono (by decide) h.1),
              show ¬ G4 k a b from fun h => hneigh3 k b 0 (by decide) h2.2 h.2]
          · by_cases h3 : G3 k a b
            · simp [hk, h1, h2, h3, show ¬ G4 k a b from fun h => hneigh3 k b 2 (by decide) h3.2.1 h.2]
            · by_cases h4 : G4 k a b <;> simp [hk, h1, h2, h3, h4]
      have hsum_eq : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b) =
          sineNeighborMass 256 r 1 k * sineNeighborMass 206 r 1 (kR k) +
          (sineNeighborMass 256 r 2 k - sineNeighborMass 256 r 1 k) * sineNeighborMass 206 r 0 (kR k) +
          sineNeighborMass 256 r 0 k * (sineNeighborMass 206 r 2 (kR k) - sineNeighborMass 206 r 1 (kR k)) +
          sineNeighborMass 256 r 0 k * offsetMass 206 r 3 (kR k) := by
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hS1 : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), if G1 k a b then A k a * B k b else 0) =
            sineNeighborMass 256 r 1 k * sineNeighborMass 206 r 1 (kR k) := by
          rw [sineNeighborMass, sineNeighborMass, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          dsimp only [G1, A, B]; rw [ite_zero_mul_ite_zero]
        have hdiffL : (∑ a : Fin (2 ^ 256), if goodNeighbor 256 r 2 k a ∧ ¬ goodNeighbor 256 r 1 k a then A k a else 0) =
            sineNeighborMass 256 r 2 k - sineNeighborMass 256 r 1 k := by
          rw [sineNeighborMass, sineNeighborMass, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro a _; dsimp only [A]
          by_cases h1 : goodNeighbor 256 r 1 k a
          · simp [h1, goodNeighbor_mono (by decide : 1 ≤ 2) h1]
          · by_cases h2 : goodNeighbor 256 r 2 k a <;> simp [h1, h2]
        have hdiffR : (∑ b : Fin (2 ^ 206), if goodNeighbor 206 r 2 (kR k) b ∧ ¬ goodNeighbor 206 r 1 (kR k) b then B k b else 0) =
            sineNeighborMass 206 r 2 (kR k) - sineNeighborMass 206 r 1 (kR k) := by
          rw [sineNeighborMass, sineNeighborMass, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro b _; dsimp only [B]
          by_cases h1 : goodNeighbor 206 r 1 (kR k) b
          · simp [h1, goodNeighbor_mono (by decide : 1 ≤ 2) h1]
          · by_cases h2 : goodNeighbor 206 r 2 (kR k) b <;> simp [h1, h2]
        have hS2 : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), if G2 k a b then A k a * B k b else 0) =
            (sineNeighborMass 256 r 2 k - sineNeighborMass 256 r 1 k) * sineNeighborMass 206 r 0 (kR k) := by
          rw [← hdiffL, sineNeighborMass, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          dsimp only [G2, A, B]; rw [ite_zero_mul_ite_zero]
        have hS3 : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), if G3 k a b then A k a * B k b else 0) =
            sineNeighborMass 256 r 0 k * (sineNeighborMass 206 r 2 (kR k) - sineNeighborMass 206 r 1 (kR k)) := by
          rw [← hdiffR, sineNeighborMass, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          dsimp only [G3, A, B]; rw [ite_zero_mul_ite_zero]
        have hS4 : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), if G4 k a b then A k a * B k b else 0) =
            sineNeighborMass 256 r 0 k * offsetMass 206 r 3 (kR k) := by
          rw [sineNeighborMass, offsetMass, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          dsimp only [G4, A, B]; rw [ite_zero_mul_ite_zero]
        rw [hS1, hS2, hS3, hS4]
      rw [hsum_eq]
      have hcross := cross13_tight_pointwise
        (sineNeighborMass 256 r 0 k) (sineNeighborMass 256 r 1 k) (sineNeighborMass 256 r 2 k)
        (sineNeighborMass 206 r 0 (kR k)) (sineNeighborMass 206 r 1 (kR k)) (sineNeighborMass 206 r 2 (kR k))
        (U3 (cL k)) (U5 (cL k)) (L1 (cL k)) (U3 (cR k)) (U5 (cR k)) (L1 (cR k))
        (sineNeighborMass_mono 256 r 0 1 (by decide) k) (sineNeighborMass_mono 256 r 1 2 (by decide) k)
        (sineNeighborMass_mono 206 r 0 1 (by decide) (kR k)) (sineNeighborMass_mono 206 r 1 2 (by decide) (kR k))
        (sine_neighbor_mass3_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass5_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass1_L6 256 (by decide) r hr.pos k)
        (sine_neighbor_mass3_c3 206 (by decide) r hr.pos (kR k))
        (sine_neighbor_mass5_c3 206 (by decide) r hr.pos (kR k))
        (sine_neighbor_mass1_L6 206 (by decide) r hr.pos (kR k))
        ⟨hL1L.1, L6R_add_U3R_le_one (cL k) hcL0 hcL1⟩ ⟨hL1R.1, L6R_add_U3R_le_one (cR k) hcR0 hcR1⟩
      have hN0 : L1 (cL k) ≤ sineNeighborMass 256 r 0 k := sine_neighbor_mass1_L6 256 (by decide) r hr.pos k
      have hprod := mul_le_mul_of_nonneg_right hN0 hO0
      dsimp only [Old]; linarith
  let AL : ℤ := ((2 ^ 256 : ℕ) : ℤ)
  let AR : ℤ := ((2 ^ 206 : ℕ) : ℤ) * (d : ℤ)
  let eL : ℕ → ℕ → ℝ := fun i k => Real.cos (2 * Real.pi * (((i : ℤ) * AL : ℤ) : ℝ) * (k : ℝ) / r)
  let eR : ℕ → ℕ → ℝ := fun i k => Real.cos (2 * Real.pi * (((i : ℤ) * AR : ℤ) : ℝ) * (k : ℝ) / r)
  have key : ∀ (Y X : ℝ), Real.cos (Y + X) = 2 * Real.cos X * Real.cos Y - Real.cos (Y - X) := by
    intro Y X; rw [Real.cos_add, Real.cos_sub]; ring
  have hrecE : ∀ (A : ℤ) (n k : ℕ), Real.cos (2 * Real.pi * ((((n + 2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) =
      2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) *
        Real.cos (2 * Real.pi * ((((n + 1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) -
        Real.cos (2 * Real.pi * ((((n : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := by
    intro A n k
    have h := key (2 * Real.pi * ((((n + 1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)
    rw [show 2 * Real.pi * ((((n + 1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r + 2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r =
        2 * Real.pi * ((((n + 2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r by push_cast; ring,
      show 2 * Real.pi * ((((n + 1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r - 2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r =
        2 * Real.pi * ((((n : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r by push_cast; ring] at h
    exact h
  have hcheb : ∀ (A : ℤ) (k : ℕ) (m : ℕ), m < 11 →
      Real.cos (2 * Real.pi * (((m : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) =
      let x := Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)
      match m with
      | 0 => 1 | 1 => x | 2 => 2*x^2 - 1 | 3 => 4*x^3 - 3*x | 4 => 8*x^4 - 8*x^2 + 1
      | 5 => 16*x^5 - 20*x^3 + 5*x | 6 => 32*x^6 - 48*x^4 + 18*x^2 - 1
      | 7 => 64*x^7 - 112*x^5 + 56*x^3 - 7*x | 8 => 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1
      | 9 => 256*x^9 - 576*x^7 + 432*x^5 - 120*x^3 + 9*x
      | _ => 512*x^10 - 1280*x^8 + 1120*x^6 - 400*x^4 + 50*x^2 - 1 := by
    intro A k
    have h0 : Real.cos (2 * Real.pi * ((((0 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 1 := by simp
    have r2 := hrecE A 0 k; rw [h0] at r2
    have r3 := hrecE A 1 k; have r4 := hrecE A 2 k; have r5 := hrecE A 3 k
    have r6 := hrecE A 4 k; have r7 := hrecE A 5 k; have r8 := hrecE A 6 k
    have r9 := hrecE A 7 k; have r10 := hrecE A 8 k
    set x := Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)
    have t2 : Real.cos (2 * Real.pi * ((((2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2*x^2 - 1 := by linear_combination r2
    have t3 : Real.cos (2 * Real.pi * ((((3 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 4*x^3 - 3*x := by linear_combination r3 + 2*x*t2
    have t4 : Real.cos (2 * Real.pi * ((((4 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 8*x^4 - 8*x^2 + 1 := by linear_combination r4 + 2*x*t3 - t2
    have t5 : Real.cos (2 * Real.pi * ((((5 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 16*x^5 - 20*x^3 + 5*x := by linear_combination r5 + 2*x*t4 - t3
    have t6 : Real.cos (2 * Real.pi * ((((6 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 32*x^6 - 48*x^4 + 18*x^2 - 1 := by linear_combination r6 + 2*x*t5 - t4
    have t7 : Real.cos (2 * Real.pi * ((((7 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 64*x^7 - 112*x^5 + 56*x^3 - 7*x := by linear_combination r7 + 2*x*t6 - t5
    have t8 : Real.cos (2 * Real.pi * ((((8 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 128*x^8 - 256*x^6 + 160*x^4 - 32*x^2 + 1 := by linear_combination r8 + 2*x*t7 - t6
    have t9 : Real.cos (2 * Real.pi * ((((9 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 256*x^9 - 576*x^7 + 432*x^5 - 120*x^3 + 9*x := by linear_combination r9 + 2*x*t8 - t7
    have t10 : Real.cos (2 * Real.pi * ((((10 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 512*x^10 - 1280*x^8 + 1120*x^6 - 400*x^4 + 50*x^2 - 1 := by linear_combination r10 + 2*x*t9 - t8
    intro m hm
    match m with
    | 0 => exact h0
    | 1 => rfl
    | 2 => exact t2
    | 3 => exact t3
    | 4 => exact t4
    | 5 => exact t5
    | 6 => exact t6
    | 7 => exact t7
    | 8 => exact t8
    | 9 => exact t9
    | 10 => exact t10
    | n + 11 => omega
  have hcL1 : ∀ k : Fin r, cL k = (1 + eL 1 k.val) / 2 := by
    intro k
    have hX : 2 * Real.pi * ((((1 : ℕ) : ℤ) * AL : ℤ) : ℝ) * ((k.val : ℕ) : ℝ) / r = 2 * (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) := by
      dsimp only [AL]; push_cast; ring
    show Real.cos (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2 = (1 + Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * AL : ℤ) : ℝ) * ((k.val : ℕ) : ℝ) / r)) / 2
    rw [hX, Real.cos_sq]; ring
  have hcR1 : ∀ k : Fin r, cR k = (1 + eR 1 k.val) / 2 := by
    intro k
    have hmod : cR k = Real.cos (Real.pi * ((2 ^ 206 * d : ℕ) : ℝ) * (k.val : ℝ) / r) ^ 2 := by
      dsimp only [cR, kR]
      rw [← mul_div_assoc, cos_sq_mod r (2 ^ 206) (d * k.val) hr.pos]
      congr 2; rw [Nat.cast_mul, Nat.cast_mul]; ring
    have hX : 2 * Real.pi * ((((1 : ℕ) : ℤ) * AR : ℤ) : ℝ) * ((k.val : ℕ) : ℝ) / r = 2 * (Real.pi * ((2 ^ 206 * d : ℕ) : ℝ) * (k.val : ℝ) / r) := by
      dsimp only [AR]; push_cast; ring
    rw [hmod]
    show _ = (1 + Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * AR : ℤ) : ℝ) * ((k.val : ℕ) : ℝ) / r)) / 2
    rw [hX, Real.cos_sq]; ring
  have hndvd_small : ∀ c : ℕ, 0 < c → c < 1000000 → ¬ r ∣ c := fun c hc0 hc h => by
    have := Nat.le_of_dvd hc0 h; omega
  have hndvd_pow : ∀ m : ℕ, ¬ r ∣ 2 ^ m := fun m h => hndvd_small 2 (by decide) (by decide) (hr.dvd_of_dvd_pow h)
  have hndvd_cL : ∀ c : ℕ, 0 < c → c < 1000000 → ¬ (r : ℤ) ∣ ((c : ℤ) * AL) := by
    intro c hc0 hc h
    have heq : (c : ℤ) * AL = ((c * 2 ^ 256 : ℕ) : ℤ) := by dsimp only [AL]; push_cast; ring
    rw [heq] at h
    rcases hr.dvd_mul.mp (Int.ofNat_dvd.mp h) with h1 | h2
    · exact hndvd_small c hc0 hc h1
    · exact hndvd_pow 256 h2
  have hndvd_cR : ∀ c : ℕ, 0 < c → c < 1000000 → ¬ (r : ℤ) ∣ ((c : ℤ) * AR) := by
    intro c hc0 hc h
    have heq : (c : ℤ) * AR = ((c * (2 ^ 206 * d) : ℕ) : ℤ) := by dsimp only [AR]; push_cast; ring
    rw [heq] at h
    rcases hr.dvd_mul.mp (Int.ofNat_dvd.mp h) with h1 | h2
    · exact hndvd_small c hc0 hc h1
    · rcases hr.dvd_mul.mp h2 with h3 | h4
      · exact hndvd_pow 206 h3
      · exact hndvdd h4
  have hndvd_int : ∀ n : ℤ, n ≠ 0 → -1000 < n → n < 1000 → ¬ (r : ℤ) ∣ n * AL := by
    intro n hn h1 h2 h
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hneg.le)
      have he : n * AL = -((m : ℤ) * AL) := by rw [← hm]; ring
      rw [he, dvd_neg] at h; exact hndvd_cL m (by omega) (by omega) h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
      exact hndvd_cL m (by omega) (by omega) h
  have h0L : ∀ i : ℕ, 0 < i → i < 1000000 → ∑ k : Fin r, eL i k.val = 0 := by
    intro i hi0 hi
    rw [Fin.sum_univ_eq_sum_range (fun k => eL i k) r]
    exact (sum_cos_int_eval r hr.pos ((i : ℤ) * AL)).trans (if_neg (hndvd_cL i hi0 hi))
  have h0R : ∀ i : ℕ, 0 < i → i < 1000000 → ∑ k : Fin r, eR i k.val = 0 := by
    intro i hi0 hi
    rw [Fin.sum_univ_eq_sum_range (fun k => eR i k) r]
    exact (sum_cos_int_eval r hr.pos ((i : ℤ) * AR)).trans (if_neg (hndvd_cR i hi0 hi))
  have h0L0 : ∑ k : Fin r, eL 0 k.val = (r : ℝ) := by simp [eL]
  have h0R0 : ∑ k : Fin r, eR 0 k.val = (r : ℝ) := by simp [eR]
  let S : ℕ → ℕ → ℝ := fun i j => ∑ k ∈ range r, eL i k * eR j k
  have hSr : ∀ i j : ℕ, ∑ k : Fin r, eL i k.val * eR j k.val = S i j := fun i j =>
    Fin.sum_univ_eq_sum_range (fun k => eL i k * eR j k) r
  have hbounds : ∀ (X Y : ℤ), ¬ ((r : ℤ) ∣ (X + Y) ∧ (r : ℤ) ∣ (X - Y)) →
      0 ≤ ∑ k ∈ range r, Real.cos (2 * Real.pi * (X : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * (Y : ℝ) * (k : ℝ) / r) ∧
      ∑ k ∈ range r, Real.cos (2 * Real.pi * (X : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * (Y : ℝ) * (k : ℝ) / r) ≤ (r : ℝ) / 2 := by
    intro X Y hnb
    rw [sum_cos_mul_cos_eq r hr.pos X Y]
    by_cases h1 : (r : ℤ) ∣ (X + Y)
    · have h2 : ¬ (r : ℤ) ∣ (X - Y) := fun h2 => hnb ⟨h1, h2⟩
      rw [if_pos h1, if_neg h2]; constructor <;> linarith
    · rw [if_neg h1]; split_ifs <;> constructor <;> linarith
  have hSb : ∀ i j : ℕ, 0 < i → i < 1000 → 0 ≤ S i j ∧ S i j ≤ (r : ℝ) / 2 := by
    intro i j hi0 hi
    refine hbounds ((i : ℤ) * AL) ((j : ℤ) * AR) ?_
    rintro ⟨h1, h2⟩
    apply hndvd_cL (2 * i) (by omega) (by omega)
    have := dvd_add h1 h2
    rwa [show (i : ℤ) * AL + (j : ℤ) * AR + ((i : ℤ) * AL - (j : ℤ) * AR) = ((2 * i : ℕ) : ℤ) * AL by push_cast; ring] at this
  have hnz : ∀ (X Y : ℤ), ∑ k ∈ range r, Real.cos (2 * Real.pi * (X : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * (Y : ℝ) * (k : ℝ) / r) ≠ 0 →
      (r : ℤ) ∣ (X + Y) ∨ (r : ℤ) ∣ (X - Y) := by
    intro X Y h
    by_contra hn; push_neg at hn
    apply h; rw [sum_cos_mul_cos_eq r hr.pos X Y, if_neg hn.1, if_neg hn.2]; norm_num
  have hpair : ∀ (i j i' j' : ℕ), 0 < i → i ≤ 10 → 0 < j → j ≤ 10 → 0 < i' → i' ≤ 10 → 0 < j' → j' ≤ 10 →
      i * j' ≠ i' * j → S i j ≠ 0 → S i' j' ≠ 0 → False := by
    intro i j i' j' hi hi6 hj hj6 hi' hi'6 hj' hj'6 hne h1 h2
    have b1 : (i : ℤ) * j' ≤ 100 := by exact_mod_cast Nat.mul_le_mul hi6 hj'6
    have b2 : (i' : ℤ) * j ≤ 100 := by exact_mod_cast Nat.mul_le_mul hi'6 hj6
    have b3 : (0 : ℤ) < (i : ℤ) * j' := by exact_mod_cast Nat.mul_pos hi hj'
    have b4 : (0 : ℤ) < (i' : ℤ) * j := by exact_mod_cast Nat.mul_pos hi' hj
    have hne' : (i : ℤ) * j' ≠ (i' : ℤ) * j := by exact_mod_cast hne
    have e1 := hnz ((i : ℤ) * AL) ((j : ℤ) * AR) h1
    have e2 := hnz ((i' : ℤ) * AL) ((j' : ℤ) * AR) h2
    rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
    · have hx := dvd_sub (dvd_mul_of_dvd_right h1 (j' : ℤ)) (dvd_mul_of_dvd_right h2 (j : ℤ))
      apply hndvd_int ((i : ℤ) * j' - (i' : ℤ) * j) (sub_ne_zero.mpr hne') (by linarith) (by linarith)
      rwa [show (j' : ℤ) * ((i : ℤ) * AL + (j : ℤ) * AR) - (j : ℤ) * ((i' : ℤ) * AL + (j' : ℤ) * AR) = ((i : ℤ) * j' - (i' : ℤ) * j) * AL by ring] at hx
    · have hx := dvd_add (dvd_mul_of_dvd_right h1 (j' : ℤ)) (dvd_mul_of_dvd_right h2 (j : ℤ))
      apply hndvd_int ((i : ℤ) * j' + (i' : ℤ) * j) (ne_of_gt (by linarith)) (by linarith) (by linarith)
      rwa [show (j' : ℤ) * ((i : ℤ) * AL + (j : ℤ) * AR) + (j : ℤ) * ((i' : ℤ) * AL - (j' : ℤ) * AR) = ((i : ℤ) * j' + (i' : ℤ) * j) * AL by ring] at hx
    · have hx := dvd_add (dvd_mul_of_dvd_right h1 (j' : ℤ)) (dvd_mul_of_dvd_right h2 (j : ℤ))
      apply hndvd_int ((i : ℤ) * j' + (i' : ℤ) * j) (ne_of_gt (by linarith)) (by linarith) (by linarith)
      rwa [show (j' : ℤ) * ((i : ℤ) * AL - (j : ℤ) * AR) + (j : ℤ) * ((i' : ℤ) * AL + (j' : ℤ) * AR) = ((i : ℤ) * j' + (i' : ℤ) * j) * AL by ring] at hx
    · have hx := dvd_sub (dvd_mul_of_dvd_right h1 (j' : ℤ)) (dvd_mul_of_dvd_right h2 (j : ℤ))
      apply hndvd_int ((i : ℤ) * j' - (i' : ℤ) * j) (sub_ne_zero.mpr hne') (by linarith) (by linarith)
      rwa [show (j' : ℤ) * ((i : ℤ) * AL - (j : ℤ) * AR) - (j : ℤ) * ((i' : ℤ) * AL - (j' : ℤ) * AR) = ((i : ℤ) * j' - (i' : ℤ) * j) * AL by ring] at hx
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpoint_k k)
  have h03 : ∑ k : Fin r, L1 (cL k) * P2 (cR k) ≤ ∑ k : Fin r, L1 (cL k) * offsetMass 206 r 3 (kR k) :=
    offset03_sum r d hr hr2 hndvdd
  have hsplitsum : ∑ k : Fin r, (Old k + L1 (cL k) * offsetMass 206 r 3 (kR k) - (if k.val = 0 then (2 : ℝ) else 0)) =
      ∑ k : Fin r, (Old k + L1 (cL k) * P2 (cR k) - (if k.val = 0 then (2 : ℝ) else 0)) +
        (∑ k : Fin r, L1 (cL k) * offsetMass 206 r 3 (kR k) - ∑ k : Fin r, L1 (cL k) * P2 (cR k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hsum2 : ∑ k : Fin r, (Old k + L1 (cL k) * P2 (cR k) - (if k.val = 0 then (2 : ℝ) else 0)) ≤
      ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b := by
    rw [hsplitsum] at hsum; linarith
  -- 1D Chebyshev expansions on left and right axes
  have hU3L : ∀ k : Fin r, U3 (cL k) = ∑ m ∈ range 11, ((u3ChebQ m : ℚ) : ℝ) * eL m k.val := fun k => by
    rw [hcL1 k]; dsimp only [U3]; rw [U3R_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AL k.val m (mem_range.mp hm)).symm
  have hU3R : ∀ k : Fin r, U3 (cR k) = ∑ m ∈ range 11, ((u3ChebQ m : ℚ) : ℝ) * eR m k.val := fun k => by
    rw [hcR1 k]; dsimp only [U3]; rw [U3R_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AR k.val m (mem_range.mp hm)).symm
  have hDL : ∀ k : Fin r, U3 (cL k) - U5 (cL k) = ∑ m ∈ range 11, ((dChebQ m : ℚ) : ℝ) * eL m k.val := fun k => by
    rw [hcL1 k]; dsimp only [U3, U5]; rw [U3_sub_U5_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AL k.val m (mem_range.mp hm)).symm
  have hDR : ∀ k : Fin r, U3 (cR k) - U5 (cR k) = ∑ m ∈ range 11, ((dChebQ m : ℚ) : ℝ) * eR m k.val := fun k => by
    rw [hcR1 k]; dsimp only [U3, U5]; rw [U3_sub_U5_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AR k.val m (mem_range.mp hm)).symm
  have hL1L : ∀ k : Fin r, L1 (cL k) = ∑ m ∈ range 11, ((l1ChebQ m : ℚ) : ℝ) * eL m k.val := fun k => by
    rw [hcL1 k]; dsimp only [L1]; rw [L6R_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AL k.val m (mem_range.mp hm)).symm
  have hL1R : ∀ k : Fin r, L1 (cR k) = ∑ m ∈ range 11, ((l1ChebQ m : ℚ) : ℝ) * eR m k.val := fun k => by
    rw [hcR1 k]; dsimp only [L1]; rw [L6R_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AR k.val m (mem_range.mp hm)).symm
  have hP2R : ∀ k : Fin r, P2 (cR k) = ∑ m ∈ range 11, ((p2ChebQ m : ℚ) : ℝ) * eR m k.val := fun k => by
    rw [hcR1 k]; dsimp only [P2]; rw [P2_cheb]
    apply Finset.sum_congr rfl; intro m hm; congr 1; exact (hcheb AR k.val m (mem_range.mp hm)).symm
  have hsumL1D : ∀ (a : ℕ → ℚ), ∑ k : Fin r, (∑ m ∈ range 11, ((a m : ℚ) : ℝ) * eL m k.val) = (r : ℝ) * ((a 0 : ℚ) : ℝ) := by
    intro a
    rw [Finset.sum_comm, Finset.sum_range_succ']
    have hrest : ∑ m ∈ range 10, ∑ k : Fin r, ((a (m + 1) : ℚ) : ℝ) * eL (m + 1) k.val = 0 := by
      apply Finset.sum_eq_zero; intro m hm
      rw [← Finset.mul_sum, h0L (m + 1) (by omega) (by have := mem_range.mp hm; omega), mul_zero]
    rw [hrest, zero_add, ← Finset.mul_sum, h0L0]; ring
  have hsumR1D : ∀ (b : ℕ → ℚ), ∑ k : Fin r, (∑ m ∈ range 11, ((b m : ℚ) : ℝ) * eR m k.val) = (r : ℝ) * ((b 0 : ℚ) : ℝ) := by
    intro b
    rw [Finset.sum_comm, Finset.sum_range_succ']
    have hrest : ∑ m ∈ range 10, ∑ k : Fin r, ((b (m + 1) : ℚ) : ℝ) * eR (m + 1) k.val = 0 := by
      apply Finset.sum_eq_zero; intro m hm
      rw [← Finset.mul_sum, h0R (m + 1) (by omega) (by have := mem_range.mp hm; omega), mul_zero]
    rw [hrest, zero_add, ← Finset.mul_sum, h0R0]; ring
  have hsumProd : ∀ (a b : ℕ → ℚ),
      ∑ k : Fin r, (∑ i ∈ range 11, ((a i : ℚ) : ℝ) * eL i k.val) * (∑ j ∈ range 11, ((b j : ℚ) : ℝ) * eR j k.val) =
      (r : ℝ) * (((a 0 * b 0 : ℚ) : ℝ)) +
      ∑ i ∈ range 10, ∑ j ∈ range 10, (((a (i + 1) * b (j + 1) : ℚ) : ℝ)) * S (i + 1) (j + 1) := by
    intro a b
    have hexp : ∀ k : Fin r,
        (∑ i ∈ range 11, ((a i : ℚ) : ℝ) * eL i k.val) * (∑ j ∈ range 11, ((b j : ℚ) : ℝ) * eR j k.val) =
        ∑ i ∈ range 11, ∑ j ∈ range 11, ((a i : ℚ) : ℝ) * ((b j : ℚ) : ℝ) * (eL i k.val * eR j k.val) := fun k => by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hcomm2 : ∀ i ∈ range 11,
        (∑ k : Fin r, ∑ j ∈ range 11, ((a i : ℚ) : ℝ) * ((b j : ℚ) : ℝ) * (eL i k.val * eR j k.val)) =
        ∑ j ∈ range 11, ((a i : ℚ) : ℝ) * ((b j : ℚ) : ℝ) * (∑ k : Fin r, eL i k.val * eR j k.val) := fun i _ => by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _; rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hcomm2]
    rw [Finset.sum_range_succ']
    have hi0 : ∑ j ∈ range 11, ((a 0 : ℚ) : ℝ) * ((b j : ℚ) : ℝ) * (∑ k : Fin r, eL 0 k.val * eR j k.val) =
        (r : ℝ) * (((a 0 * b 0 : ℚ) : ℝ)) := by
      rw [Finset.sum_range_succ']
      have h0j : ∑ j ∈ range 10, ((a 0 : ℚ) : ℝ) * ((b (j + 1) : ℚ) : ℝ) * (∑ k : Fin r, eL 0 k.val * eR (j + 1) k.val) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have he0 : ∀ k : Fin r, eL 0 k.val * eR (j + 1) k.val = eR (j + 1) k.val := fun k => by simp [eL]
        simp_rw [he0]; rw [h0R (j + 1) (by omega) (by have := mem_range.mp hj; omega), mul_zero]
      have he00 : ∑ k : Fin r, eL 0 k.val * eR 0 k.val = (r : ℝ) := by simp [eL, eR]
      rw [h0j, zero_add, he00, Rat.cast_mul]; ring
    have hipos : ∀ i ∈ range 10,
        (∑ j ∈ range 11, ((a (i + 1) : ℚ) : ℝ) * ((b j : ℚ) : ℝ) * (∑ k : Fin r, eL (i + 1) k.val * eR j k.val)) =
        ∑ j ∈ range 10, (((a (i + 1) * b (j + 1) : ℚ) : ℝ)) * S (i + 1) (j + 1) := by
      intro i hi
      rw [Finset.sum_range_succ']
      have hj0 : ((a (i + 1) : ℚ) : ℝ) * ((b 0 : ℚ) : ℝ) * (∑ k : Fin r, eL (i + 1) k.val * eR 0 k.val) = 0 := by
        have he0 : ∀ k : Fin r, eL (i + 1) k.val * eR 0 k.val = eL (i + 1) k.val := fun k => by simp [eR]
        simp_rw [he0]; rw [h0L (i + 1) (by omega) (by have := mem_range.mp hi; omega), mul_zero]
      rw [hj0, add_zero]
      apply Finset.sum_congr rfl; intro j _
      rw [hSr (i + 1) (j + 1), Rat.cast_mul]
    rw [hi0, Finset.sum_congr rfl hipos, add_comm]
  have hlhs_eval : ∑ k : Fin r, (Old k + L1 (cL k) * P2 (cR k) - (if k.val = 0 then (2 : ℝ) else 0)) =
      (r : ℝ) * ((1523465884872374349973685673260238868632674843072968052451277519 / 1525878906250000000000000000000000000000000000000000000000000000 : ℝ)) +
      (∑ i ∈ range 10, ∑ j ∈ range 10, ((crossQ (i + 1) (j + 1) : ℚ) : ℝ) * S (i + 1) (j + 1)) - 2 := by
    have hz : (∑ k : Fin r, if k.val = 0 then (2 : ℝ) else 0) = 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 then (2 : ℝ) else 0)]; simp [hr.pos]
    rw [Finset.sum_sub_distrib, hz]
    apply congrArg (· - 2)
    have hsplit_old : ∀ k : Fin r, Old k + L1 (cL k) * P2 (cR k) =
        1 - U3 (cL k) - U3 (cR k) + U3 (cL k) * U3 (cR k) + (U3 (cL k) - U5 (cL k)) * L1 (cR k) +
        L1 (cL k) * (U3 (cR k) - U5 (cR k)) + L1 (cL k) * P2 (cR k) := fun k => by dsimp only [Old]; ring
    simp_rw [hsplit_old, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1s : (∑ _k : Fin r, (1 : ℝ)) = (r : ℝ) := by simp
    have hU3Ls : ∑ k : Fin r, U3 (cL k) = (r : ℝ) * ((u3ChebQ 0 : ℚ) : ℝ) := by simp_rw [hU3L]; exact hsumL1D u3ChebQ
    have hU3Rs : ∑ k : Fin r, U3 (cR k) = (r : ℝ) * ((u3ChebQ 0 : ℚ) : ℝ) := by simp_rw [hU3R]; exact hsumR1D u3ChebQ
    have hP0 := hsumProd u3ChebQ u3ChebQ
    have hP1 := hsumProd dChebQ l1ChebQ
    have hP2 := hsumProd l1ChebQ dChebQ
    have hP3 := hsumProd l1ChebQ p2ChebQ
    rw [h1s, hU3Ls, hU3Rs]
    simp_rw [hDL, hDR, hU3L, hU3R, hL1L, hL1R, hP2R]
    rw [hP0, hP1, hP2, hP3]
    have hcross_sum :
        (∑ i ∈ range 10, ∑ j ∈ range 10, (((u3ChebQ (i + 1) * u3ChebQ (j + 1) : ℚ) : ℝ)) * S (i + 1) (j + 1)) +
        (∑ i ∈ range 10, ∑ j ∈ range 10, (((dChebQ (i + 1) * l1ChebQ (j + 1) : ℚ) : ℝ)) * S (i + 1) (j + 1)) +
        (∑ i ∈ range 10, ∑ j ∈ range 10, (((l1ChebQ (i + 1) * dChebQ (j + 1) : ℚ) : ℝ)) * S (i + 1) (j + 1)) +
        (∑ i ∈ range 10, ∑ j ∈ range 10, (((l1ChebQ (i + 1) * p2ChebQ (j + 1) : ℚ) : ℝ)) * S (i + 1) (j + 1)) =
        ∑ i ∈ range 10, ∑ j ∈ range 10, ((crossQ (i + 1) (j + 1) : ℚ) : ℝ) * S (i + 1) (j + 1) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      unfold crossQ; push_cast; ring
    have hconst_eq :
        (1 : ℝ) - ((u3ChebQ 0 : ℚ) : ℝ) - ((u3ChebQ 0 : ℚ) : ℝ) +
          (((u3ChebQ 0 * u3ChebQ 0 : ℚ) : ℝ)) +
          (((dChebQ 0 * l1ChebQ 0 : ℚ) : ℝ)) + (((l1ChebQ 0 * dChebQ 0 : ℚ) : ℝ)) +
          (((l1ChebQ 0 * p2ChebQ 0 : ℚ) : ℝ)) = (1523465884872374349973685673260238868632674843072968052451277519 / 1525878906250000000000000000000000000000000000000000000000000000 : ℝ) := by
      unfold u3ChebQ dChebQ l1ChebQ p2ChebQ; simp only [List.getD]; push_cast; norm_num
    linear_combination (r : ℝ) * hconst_eq + hcross_sum
  have hr2R : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
  have hcore := single_ray_sum_lower ((r : ℝ) / 2) hr2R S hSb hpair
  rw [hlhs_eval] at hsum2
  have hlower := mul_le_mul_of_nonneg_left hsum2 hrinv
  rw [step2] at hlower
  have hrbigR : (1000000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrbig
  have hinv : (r : ℝ)⁻¹ ≤ (1 : ℝ) / 1000000000000 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hrbigR
  have hcore2 : (r : ℝ) * ((6093091523349557152333517762822659649651220537722571650889305739 / 6103515625000000000000000000000000000000000000000000000000000000 : ℝ)) - 2 ≤
      (r : ℝ) * ((1523465884872374349973685673260238868632674843072968052451277519 / 1525878906250000000000000000000000000000000000000000000000000000 : ℝ)) +
      (∑ i ∈ range 10, ∑ j ∈ range 10, ((crossQ (i + 1) (j + 1) : ℚ) : ℝ) * S (i + 1) (j + 1)) - 2 := by
    have hrb : (r : ℝ) / 2 * ((aux5RayBoundQ : ℚ) : ℝ) = (r : ℝ) * ((-772016139940247561224930218295824879478834569300558915804337 / 6103515625000000000000000000000000000000000000000000000000000000 : ℝ)) := by
      unfold aux5RayBoundQ; push_cast; ring
    linarith [hcore, hrb]
  have hnum : (998292115 / 1000000000 : ℝ) ≤
      (r : ℝ)⁻¹ * ((r : ℝ) * ((6093091523349557152333517762822659649651220537722571650889305739 / 6103515625000000000000000000000000000000000000000000000000000000 : ℝ)) - 2) := by
    have hsimp : (r : ℝ)⁻¹ * ((r : ℝ) * ((6093091523349557152333517762822659649651220537722571650889305739 / 6103515625000000000000000000000000000000000000000000000000000000 : ℝ)) - 2) =
        (6093091523349557152333517762822659649651220537722571650889305739 / 6103515625000000000000000000000000000000000000000000000000000000 : ℝ) - 2 * (r : ℝ)⁻¹ := by
      field_simp [hrR.ne']
    rw [hsimp]; norm_num at hinv ⊢; linarith
  exact hnum.trans ((mul_le_mul_of_nonneg_left hcore2 hrinv).trans (hlower.trans step1))

theorem offsets14_bounds : ∀ p ∈ offsets14, (-2 ≤ p.1 ∧ p.1 ≤ 2) ∧ (-2 ≤ p.2 ∧ p.2 ≤ 3) := by
  decide

theorem pairRecovered14_of_pair (d : ℕ) (k : Fin order) (hk : k.val ≠ 0)
    (a : Fin (2 ^ 256)) (b : Fin (2 ^ 206)) (i j : ℤ)
    (hp : (i, j) ∈ offsets14)
    (ha : neighborWord 256 a.val i = (reducedPeak order 256 k).val)
    (hb : neighborWord 206 b.val j = (reducedPeak order 206 ⟨d * k.val % order, Nat.mod_lt _ order_prime.pos⟩).val) :
    pairRecovered14 d a.val b.val = true := by
  classical
  haveI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have hk0 : ((k.val : ℕ) : ZMod order) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hk (Nat.eq_zero_of_dvd_of_lt h k.isLt)
  apply decide_eq_true
  refine ⟨(i, j), hp, ?_⟩
  unfold fixedCandidates
  apply Finset.mem_image.mpr
  refine ⟨d * k.val % order, ?_, ?_⟩
  · change d * k.val % order ∈ wrappedNumeratorCandidates order 206 (neighborWord 206 b.val j)
    rw [hb]
    exact reducedPeak_mem_candidates order 206 _
  · change ((d * k.val % order : ℕ) : ZMod order) *
        (ShorECDLP.Challenge.nearestNumerator order 256 (neighborWord 256 a.val i) : ZMod order)⁻¹ = d
    rw [ha, nearestNumerator_reducedPeak_256 k]
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    field_simp

theorem decoder_budget14 : 14 * (2 * (order / 2 ^ 206 + 2)) ≤ 56 * (2 ^ 49 + 2) := by
  norm_num [order]


/-- 14-trial ideal recovery lower bound (`≥ 998288 / 1000000`): the 13 trials of `offsets13`
    plus the far right-neighbour trial `(0, 3)` under the 2-mode `α = π/32` QPE window. -/
theorem sine_pair_success_256_206_tight14 (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    (998292115 / 1000000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
      if pairRecovered14 d a.val b.val then sinePairMass order 256 206 d (a, b) else 0 :=
  sine_pair_success_256_206_aux5 order d order_prime (by norm_num [order])
    (order_not_dvd_of_ne_zero Q d hn hd)
    (fun k hk a b i j hp hi hj => pairRecovered14_of_pair d k hk a b i j hp hi hj)

end
end ShorECDLP.Entrant.SineBoundsTight

/-! ### 6-neighbor zero-T readout (`Readout6`): words at offsets `-2..3` -/
section
namespace ShorECDLP.Entrant.Readout6
open Quantum ShorECDLP.Challenge ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Readout5
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def suffix6 (n start width : Nat) (bits : Vector (Fin start) width) :
    Straight n start (start + 2 + 16 * width) :=
  let c := initialCursor bits
  let q := c.lift (3 * (2 * width))
  castFinish (by omega)
    ((constantStep n start).append
      ((positiveWords n 3 (start + 2) width c).append
        ((complementStep n q).append
          (negativeWords n 2 (start + 2 + 3 * (2 * width) + 2 * width) width q.next))))

def wordAt6 {start width : Nat} (bits : Vector (Fin start) width) (j : ℤ) : Vector Nat width :=
  if j = 0 then bits.map Fin.val
  else if j = 1 then sumPositions (start + 2) width
  else if j = 2 then sumPositions (start + 2 + 2 * width) width
  else if j = 3 then sumPositions (start + 2 + 4 * width) width
  else if j = -1 then sumPositions (start + 2 + 10 * width) width
  else if j = -2 then sumPositions (start + 2 + 14 * width) width
  else bits.map Fin.val

theorem wordAt6_lt {start width : Nat} (bits : Vector (Fin start) width) (j : ℤ)
    (x : Nat) (hx : x ∈ (wordAt6 bits j).toList) : x < start + 2 + 16 * width := by
  unfold wordAt6 at hx
  split_ifs at hx
  · simp only [Vector.toList_map, List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    have hk := k.isLt; omega
  · have h := sumPositions_bound (start + 2) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 2 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 4 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 10 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 14 * width) width x hx; omega
  · simp only [Vector.toList_map, List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    have hk := k.isLt; omega

attribute [local irreducible] positiveWords negativeWords incrementStep complementStep

theorem suffix6_wellFormed (n start width : Nat) (bits : Vector (Fin start) width) :
    (suffix6 n start width bits).WellFormed := by
  unfold suffix6
  rw [castFinish_wellFormed]
  apply straight_append_wellFormed _ _ (constantStep_wellFormed _ _)
  apply straight_append_wellFormed _ _ (positiveWords_wellFormed _ _ _ _ _)
  exact straight_append_wellFormed _ _ (complementStep_wellFormed _ _)
    (negativeWords_wellFormed _ _ _ _ _)

theorem suffix6_slots (n start width : Nat) (bits : Vector (Fin start) width) :
    (suffix6 n start width bits).gateSlots = 7 + 56 * width := by
  simp only [suffix6, castFinish_gateSlots, Straight.gateSlots_append,
    constantStep_slots, positiveWords_slots, complementStep_slots, negativeWords_slots]
  ring

theorem suffix6_t (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((suffix6 n start width bits).instantiate read history).tCount = 0 := by
  unfold suffix6
  rw [castFinish_instantiate]
  apply Readout56.append_t_zero _ _ read (constantStep_t _ _ _)
  intro h
  apply Readout56.append_t_zero _ _ read (positiveWords_t _ _ _ _ _ _)
  intro h
  exact Readout56.append_t_zero _ _ read (complementStep_t _ _ _)
    (negativeWords_t _ _ _ _ _ _) h

theorem suffix6_support (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((suffix6 n start width bits).instantiate read history).wires ⊆ [0, 1] := by
  unfold suffix6
  rw [castFinish_instantiate]
  apply outer_append_support _ _ read history ([0, 1] : List Wire) (constantStep_support _ _ _ _)
  intro h
  apply outer_append_support _ _ read h ([0, 1] : List Wire) (positiveWords_support _ _ _ _ _ _ _)
  intro h
  exact outer_append_support _ _ read h ([0, 1] : List Wire) (complementStep_support _ _ _ _)
    (fun hh => negativeWords_support _ _ _ _ _ _ hh)

theorem residue_suffix6 (n start width : Nat) (bits : Vector (Fin start) width) :
    AndGadget.residue (suffix6 n start width bits) = 0 := by
  simp [suffix6, AndGadget.residue_cast, AndGadget.residue_append,
    ApproximatePhase34.residue_positive, ApproximatePhase34.residue_negative,
    ApproximatePhase34.residue_complement]
  rfl

theorem suffix6_branch (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix6 n start width bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) :
    b.kraus ψ = ψ ∧
      (∀ i : Fin 3, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + i.val * (2 * width)) width).toList =
        some ((i.val + 1 + inputValue bits history) % 2 ^ width)) ∧
      (∀ i : Fin 2, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + 8 * width + i.val * (4 * width) + 2 * width) width).toList =
        some (2 ^ width - 1 - ((i.val + 1 + (2 ^ width - 1 - inputValue bits history)) % 2 ^ width))) := by
  unfold suffix6 at hb
  rw [castFinish_instantiate] at hb
  obtain ⟨h₁, a, u, ha, hu, he₁, rfl⟩ := straight_append_branch _ _ read history b hb
  have han : a.kraus ψ ≠ 0 := by
    intro h; apply hn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hc := constantStep_branch n start read history ψ hψ a ha han
  have hun : u.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1] using hn
  have hcarr := initial_carry bits history h₁ (he₁.trans (by rw [hc.2]))
  have hval := initial_value bits history h₁ a.history he₁
  obtain ⟨h₂, p, v, hp, hv, he₂, rfl⟩ := straight_append_branch _ _ read h₁ u hu
  have hpn : p.kraus ψ ≠ 0 := by
    intro h; apply hun; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hpos := positiveWords_branch n 3 (start + 2) width (initialCursor bits)
    read h₁ hcarr ψ hψ p hp hpn
  have hvn : v.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hpos.1] using hun
  let q := (initialCursor bits).lift (3 * (2 * width))
  have hqc : h₂ q.carry = true := (lift_carry (initialCursor bits) _ h₁ h₂ p.history he₂).trans hcarr
  have hqv : cursorValue q h₂ = inputValue bits history :=
    (lift_value (initialCursor bits) _ h₁ h₂ p.history he₂).trans hval
  obtain ⟨h₃, c, t, hc', ht, he₃, rfl⟩ := straight_append_branch _ _ read h₂ v hv
  have hcn : c.kraus ψ ≠ 0 := by
    intro h; apply hvn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hcomp := complementStep_post n q read h₂ hqc ψ hψ c hc' hcn h₃ he₃
  have htn : t.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hcomp.1] using hvn
  have hneg := negativeWords_branch n 2 (start + 2 + 3 * (2 * width) + 2 * width) width q.next
    read h₃ hcomp.2.1 ψ hψ t ht htn
  have hfull₁ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₁ ++ (p.seq (c.seq t)).history := by
    rw [he₁]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₂ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₂ ++ (c.seq t).history := by
    rw [hfull₁, he₂]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₃ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₃ ++ t.history := by
    rw [hfull₂, he₃]; simp only [InstrumentBranch.seq, List.append_assoc]
  refine ⟨by simp only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1, hpos.1, hcomp.1, hneg.1], ?_, ?_⟩
  · intro i
    rw [hfull₂, readWord_append_left (List.ofFn h₂) (c.seq t).history _ (by
      intro j hj
      have hj' := sumPositions_bound (start + 2 + i.val * (2 * width)) width j hj
      have hi := i.isLt
      have hmul : i.val * (2 * width) ≤ 2 * (2 * width) := Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_ofFn]
      omega), he₂]
    simpa only [hval] using hpos.2 i
  · intro i
    rw [hfull₃]
    have hidx : start + 2 + 8 * width + i.val * (4 * width) + 2 * width =
        start + 2 + 3 * (2 * width) + 2 * width + i.val * (4 * width) + 2 * width := by ring
    rw [hidx]
    simpa only [hcomp.2.2, hqv] using hneg.2 i

theorem suffix6_reads (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix6 n start width bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 3) :
    b.kraus ψ = ψ ∧
      readWord (List.ofFn history ++ b.history) (wordAt6 bits j).toList =
        some ((((inputValue bits history : Nat) : ℤ) + j) % (2 ^ width : Nat)).toNat := by
  have hs := suffix6_branch n start width bits read history ψ hψ b hb hn
  refine ⟨hs.1, ?_⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = -1 ∨ j = -2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [wordAt6, ↓reduceIte]
    rw [readWord_append_left (List.ofFn history) b.history _ (by
      intro i hi
      simp only [Vector.toList_map, List.mem_map] at hi
      obtain ⟨k, _, rfl⟩ := hi
      simpa only [List.length_ofFn] using k.isLt), input_read]
    congr 1
    simpa only [Nat.zero_add, Int.natCast_zero, Nat.mod_eq_of_lt (input_lt bits history)] using
      (positive_word_mod_gen width (inputValue bits history) 0)
  · simp only [wordAt6, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨0, by decide⟩
    simp only [Nat.zero_mul, Nat.add_zero] at h
    rw [h, positive_word_mod_gen]
    rfl
  · simp only [wordAt6, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨1, by decide⟩
    simp only [Nat.one_mul] at h
    rw [h, positive_word_mod_gen]
    rfl
  · simp only [wordAt6, show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide,
      show (3 : ℤ) ≠ 2 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨2, by decide⟩
    have hidx : start + 2 + 2 * (2 * width) = start + 2 + 4 * width := by ring
    simp only [hidx] at h
    rw [h, positive_word_mod_gen]
    rfl
  · simp only [wordAt6, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
      show (-1 : ℤ) ≠ 2 by decide, show (-1 : ℤ) ≠ 3 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨0, by decide⟩
    have hidx : start + 2 + 8 * width + 0 * (4 * width) + 2 * width = start + 2 + 10 * width := by ring
    rw [hidx] at h
    rw [h, negative_word_mod_gen width _ 1 (input_lt bits history)]
    rfl
  · simp only [wordAt6, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide,
      show (-2 : ℤ) ≠ 2 by decide, show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨1, by decide⟩
    have hidx : start + 2 + 8 * width + 1 * (4 * width) + 2 * width = start + 2 + 14 * width := by ring
    rw [hidx] at h
    rw [h, negative_word_mod_gen width _ 2 (input_lt bits history)]
    rfl

end
end ShorECDLP.Entrant.Readout6
end

/-! ### Part 2: Arbitrary-bias windowed bridge and `prependCircuit` combinators -/

namespace ShorECDLP.Entrant.Schedule26Bridge
open Classical Quantum Secp256k1 Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution SineCircuit
open scoped Classical
noncomputable section
variable [body : Single.WindowBody] [ledger : Single.ProducerResources body]
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
attribute [local irreducible] fourierOutcomes

/-- Bijective basis permutation translating `pointWrite P root ↦ pointWrite (P + S) root`. -/
def shiftBasis (S : Point) (root : BasisState) (s : BasisState) : BasisState :=
  @dite _ (∃ P : Point, s = pointWrite P root) (Classical.propDecidable _)
    (fun h => pointWrite (Classical.choose h + S) root) (fun _ => s)

theorem shiftBasis_pointWrite (S : Point) (root : BasisState) (P : Point) :
    shiftBasis S root (pointWrite P root) = pointWrite (P + S) root := by
  have hex : ∃ Q : Point, pointWrite P root = pointWrite Q root := ⟨P, rfl⟩
  simp only [shiftBasis, dif_pos hex]
  have hP : Classical.choose hex = P :=
    (pointWrite_injective root (Classical.choose_spec hex)).symm
  rw [hP]

theorem shiftBasis_left_inv (S : Point) (root : BasisState) (s : BasisState) :
    shiftBasis (-S) root (shiftBasis S root s) = s := by
  by_cases h : ∃ P : Point, s = pointWrite P root
  · obtain ⟨P, rfl⟩ := h
    rw [shiftBasis_pointWrite, shiftBasis_pointWrite, add_neg_cancel_right]
  · unfold shiftBasis
    rw [dif_neg h, dif_neg h]

theorem shiftBasis_injective (S : Point) (root : BasisState) :
    Function.Injective (shiftBasis S root) := by
  intro a b hab
  have h := congrArg (shiftBasis (-S) root) hab
  rwa [shiftBasis_left_inv, shiftBasis_left_inv] at h

theorem lmapDomain_inj_normSq {f : BasisState → BasisState} (hf : Function.Injective f) (ψ : State) :
    normSq (Finsupp.lmapDomain ℂ ℂ f ψ) = normSq ψ := by
  unfold normSq Quantum.inner
  rw [Finsupp.lmapDomain_apply]
  congr 1
  rw [Finsupp.sum_mapDomain_index_inj hf]
  apply Finsupp.sum_congr
  intro s _
  rw [Finsupp.mapDomain_apply hf]

theorem windowed_axis_expand26 {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (f : WindowModel read) (fBits : List Bool) (rest : List (WindowModel read × List Bool))
    (hrest : ∀ w ∈ rest, PointRule root w.1) (A : Point)
    (hstep : f.step List.nil fBits (ket (pointWrite A root)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ f.physical.wires.length) •
        ((fourierOutcomes f.physical.wires.length).map (fun input =>
          (sineWeight 10 (boolWordToNat input / 2 ^ (f.physical.wires.length - 10)) *
            fourierBitAmplitude .inverse input.reverse List.nil fBits) •
            ket (pointWrite (A + f.point (boolWordToNat input)) root))).sum) :
    let path := logicalPath modelDigit ((f, fBits) :: rest)
    modelBranch ((f, fBits) :: rest) List.nil (ket (pointWrite A root)) =
      ((inputWords (pathWidths path)).map (fun inputs =>
        (sineWeight 10 (boolWordToNat (inputs.headD []) / 2 ^ (f.physical.wires.length - 10)) *
          inputWeight path List.nil inputs) •
          ket (pointWrite (pathEnd path inputs A) root))).sum := by
  dsimp only
  simp only [modelBranch, LinearMap.comp_apply, hstep, map_smul, stateLinear_list_sum,
    List.map_map, Function.comp_def]
  simp_rw [modelBranch_point modelDigit root rest (fun w hw prior P => hrest w hw prior w.2 P),
    pointKernel_inputs]
  simp only [logicalPath, pathWidths, List.map_cons, modelDigit, inputWords, List.map_flatMap,
    List.map_map, Function.comp_def, flat_sum, List.smul_sum, smul_smul, inputWeight, pathEnd]
  congr 1
  apply List.map_congr_left; intro input _
  apply congrArg List.sum; apply List.map_congr_left; intro inputs _
  congr 1; simp only [List.headD_cons]; ring

/-- Two sine-windowed axes with arbitrary total bias `S` produce `shiftBasis (-S)` applied to
`windowedPointState`, so Born mass is completely invariant to any constant point-register bias! -/
theorem windowed_two_modelBranches_anyBias {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule root ψ fL)
    (hfR : WindowedPointRule root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (lbp : List (WindowModel read × List Bool)) (hlbp : lbp ∈ outputPaths (fL :: restL))
    (rbp : List (WindowModel read × List Bool)) (hrbp : rbp ∈ outputPaths (fR :: restR)) :
    let S := -(((fL :: restL).map WindowModel.bias).sum + ((fR :: restR).map WindowModel.bias).sum)
    modelBranch rbp List.nil (modelBranch lbp List.nil ψ) =
      Finsupp.lmapDomain ℂ ℂ (shiftBasis S root)
        (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR))
          (lbp.map Prod.snd).flatten (rbp.map Prod.snd).flatten) := by
  dsimp only
  set S := -(((fL :: restL).map WindowModel.bias).sum + ((fR :: restR).map WindowModel.bias).sum)
  obtain ⟨bL, hbL, hmL⟩ := List.mem_flatMap.mp hlbp
  obtain ⟨ltail, hltail, rfl⟩ := List.mem_map.mp hmL
  obtain ⟨bR, hbR, hmR⟩ := List.mem_flatMap.mp hrbp
  obtain ⟨rtail, hrtail, rfl⟩ := List.mem_map.mp hmR
  have hruleL : ∀ w ∈ ltail, PointRule root w.1 := fun w hw => by
    apply hrest w.1 (List.mem_append_left _ _)
    rw [← outputPath_models restL ltail hltail]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  have hruleR : ∀ w ∈ rtail, PointRule root w.1 := fun w hw => by
    apply hrest w.1 (List.mem_append_right _ _)
    rw [← outputPath_models restR rtail hrtail]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  let pathL := logicalPath modelDigit ((fL, bL) :: ltail)
  let pathR := logicalPath modelDigit ((fR, bR) :: rtail)
  have hL_exp : modelBranch ((fL, bL) :: ltail) List.nil ψ =
      ((inputWords (pathWidths pathL)).map (fun inputsL =>
        (sineWeight 10 (boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10)) *
          inputWeight pathL List.nil inputsL) •
          ket (pointWrite (pathEnd pathL inputsL 0) root))).sum := by
    simp only [modelBranch, LinearMap.comp_apply, hfL.2, map_smul, stateLinear_list_sum,
      List.map_map, Function.comp_def]
    simp_rw [modelBranch_point modelDigit root ltail (fun w hw prior P => hruleL w hw prior w.2 P),
      pointKernel_inputs]
    simp only [pathL, logicalPath, pathWidths, List.map_cons, modelDigit, inputWords, List.map_flatMap,
      List.map_map, Function.comp_def, flat_sum, List.smul_sum, smul_smul, inputWeight, pathEnd, zero_add]
    congr 1
    apply List.map_congr_left; intro input _
    apply congrArg List.sum; apply List.map_congr_left; intro inputs _
    congr 1; simp only [List.headD_cons]; ring
  rw [hL_exp, stateLinear_list_sum, List.map_map]
  have hR_exp (A : Point) : modelBranch ((fR, bR) :: rtail) List.nil (ket (pointWrite A root)) =
      ((inputWords (pathWidths pathR)).map (fun inputsR =>
        (sineWeight 10 (boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10)) *
          inputWeight pathR List.nil inputsR) •
          ket (pointWrite (pathEnd pathR inputsR A) root))).sum :=
    windowed_axis_expand26 root fR bR rtail hruleR A (hfR.2 List.nil bR A)
  simp only [Function.comp_def, map_smul, hR_exp, List.smul_sum, List.map_map, smul_smul]
  have hlenL := outputPath_lengths (fL :: restL) ((fL, bL) :: ltail) hlbp
  have hlenR := outputPath_lengths (fR :: restR) ((fR, bR) :: rtail) hrbp
  have hdescL := outputPath_weights G (fL :: restL) hwL ((fL, bL) :: ltail) hlbp
  have hdescR := outputPath_weights Q (fR :: restR) hwR ((fR, bR) :: rtail) hrbp
  have hS : S = -(biasSum DigitWindow.bias pathL + biasSum DigitWindow.bias pathR) := by
    have h1 := outputPath_bias (fL :: restL) ((fL, bL) :: ltail) hlbp
    have h2 := outputPath_bias (fR :: restR) ((fR, bR) :: rtail) hrbp
    dsimp only [pathL, pathR, S]
    rw [h1, h2]
  have hwl : (pathWidths pathL).sum = precision (fL :: restL) := by
    rw [outputPath_widths (fL :: restL) _ hlbp]; rfl
  have hwr : (pathWidths pathR).sum = precision (fR :: restR) := by
    rw [outputPath_widths (fR :: restR) _ hrbp]; rfl
  let nL := (pathWidths pathL).sum
  let nR := (pathWidths pathR).sum
  let c : ℂ := ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (nL + nR)
  let F (a b : List Bool) : State :=
    (c * (c * (sineWeight 10 (boolWordToNat a / 2 ^ (nL - 10)) *
              dyadicFourierKernel .inverse nL (boolWordToNat a) (fourierWordLSB (pathL.map Prod.snd).flatten)) *
             (sineWeight 10 (boolWordToNat b / 2 ^ (nR - 10)) *
              dyadicFourierKernel .inverse nR (boolWordToNat b) (fourierWordLSB (pathR.map Prod.snd).flatten)))) •
      ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q + S) root)
  have hhead_divL : ∀ inputsL ∈ inputWords (pathWidths pathL),
      boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10) =
        boolWordToNat (scalarWord inputsL) / 2 ^ (nL - 10) := by
    intro inputsL hinL
    have hm := (inputWords_mem _ _).mp hinL
    cases inputsL with
    | nil => simp [pathL, logicalPath, pathWidths] at hm
    | cons x xs =>
      simp only [pathL, logicalPath, pathWidths, modelDigit, List.map_cons, List.cons.injEq] at hm
      have hxs : xs.flatten.length = (pathWidths (logicalPath modelDigit ltail)).sum := by
        rw [List.length_flatten, hm.2]; rfl
      have hnL : nL = x.length + xs.flatten.length := by
        dsimp only [nL, pathL, logicalPath, pathWidths, modelDigit]
        simp only [List.map_cons, List.sum_cons, ← hm.1]
        rw [hxs]; rfl
      rw [hnL, ← hm.1, List.headD_cons]
      exact (scalarWord_head_div x xs (by rw [hm.1]; exact hfL.1)).symm
  have hhead_divR : ∀ inputsR ∈ inputWords (pathWidths pathR),
      boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10) =
        boolWordToNat (scalarWord inputsR) / 2 ^ (nR - 10) := by
    intro inputsR hinR
    have hm := (inputWords_mem _ _).mp hinR
    cases inputsR with
    | nil => simp [pathR, logicalPath, pathWidths] at hm
    | cons x xs =>
      simp only [pathR, logicalPath, pathWidths, modelDigit, List.map_cons, List.cons.injEq] at hm
      have hxs : xs.flatten.length = (pathWidths (logicalPath modelDigit rtail)).sum := by
        rw [List.length_flatten, hm.2]; rfl
      have hnR : nR = x.length + xs.flatten.length := by
        dsimp only [nR, pathR, logicalPath, pathWidths, modelDigit]
        simp only [List.map_cons, List.sum_cons, ← hm.1]
        rw [hxs]; rfl
      rw [hnR, ← hm.1, List.headD_cons]
      exact (scalarWord_head_div x xs (by rw [hm.1]; exact hfR.1)).symm
  have hmatch : ((inputWords (pathWidths pathL)).map (fun inputsL =>
        ((inputWords (pathWidths pathR)).map (fun inputsR =>
          ((sineWeight 10 (boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10)) *
              inputWeight pathL List.nil inputsL) *
           (sineWeight 10 (boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10)) *
              inputWeight pathR List.nil inputsR)) •
            ket (pointWrite (pathEnd pathR inputsR (pathEnd pathL inputsL 0)) root))).sum)).sum =
      ((inputWords (pathWidths pathL)).map (fun inputsL =>
        ((inputWords (pathWidths pathR)).map (fun inputsR =>
          F (scalarWord inputsL) (scalarWord inputsR))).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro inputsL hinL
    apply congrArg List.sum; apply List.map_congr_left; intro inputsR hinR
    have hl := pathEnd_reconstruct G DigitWindow.bias pathL hdescL inputsL ((inputWords_mem _ _).mp hinL) 0
    have hr := pathEnd_reconstruct Q DigitWindow.bias pathR hdescR inputsR ((inputWords_mem _ _).mp hinR)
      (pathEnd pathL inputsL 0)
    have hrec : pathEnd pathR inputsR (pathEnd pathL inputsL 0) =
        boolWordToNat (scalarWord inputsL) • G + boolWordToNat (scalarWord inputsR) • Q + S := by
      rw [eq_sub_iff_add_eq.mpr hr, eq_sub_iff_add_eq.mpr hl, hS]; abel
    rw [hrec, hhead_divL inputsL hinL, hhead_divR inputsR hinR,
      inputWeight_kernel pathL inputsL hlenL ((inputWords_mem _ _).mp hinL),
      inputWeight_kernel pathR inputsR hlenR ((inputWords_mem _ _).mp hinR)]
    unfold F c
    congr 1
    change _ = (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (nL + nR)) * _
    rw [show 2 * (pathWidths pathL).sum = nL + nL by dsimp [nL]; omega,
      show 2 * (pathWidths pathR).sum = nR + nR by dsimp [nR]; omega]
    simp only [pow_add]; ring
  rw [hmatch]
  have hinner (a : List Bool) :
      ((inputWords (pathWidths pathR)).map (fun inputs => F a (scalarWord inputs))).sum =
        ((fourierOutcomes nR).map (F a)).sum :=
    scalarWords_sum _ (F a)
  simp_rw [hinner]
  rw [scalarWords_sum (pathWidths pathL) (fun a => ((fourierOutcomes nR).map (F a)).sum)]
  have hsl : (pathL.map Prod.snd).flatten = (((fL, bL) :: ltail).map Prod.snd).flatten := by
    simp [pathL, logicalPath, List.map_map, Function.comp_def]
  have hsr : (pathR.map Prod.snd).flatten = (((fR, bR) :: rtail).map Prod.snd).flatten := by
    simp [pathR, logicalPath, List.map_map, Function.comp_def]
  unfold windowedPointState
  simp only [map_smul, stateLinear_list_sum, List.map_map, Function.comp_def, List.smul_sum, smul_smul]
  rw [← hwl, ← hwr, ← hsl, ← hsr]
  apply congrArg List.sum; apply List.map_congr_left; intro a _
  apply congrArg List.sum; apply List.map_congr_left; intro b _
  have hket : Finsupp.lmapDomain ℂ ℂ (shiftBasis S root)
      (ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q) root)) =
      ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q + S) root) := by
    simp only [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, shiftBasis_pointWrite]
  rw [hket]

theorem windowed_idealTwoAxes_event_mass_anyBias {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule root ψ fL)
    (hfR : WindowedPointRule root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (J : Instrument) (hJ : ∀ φ, J.bornMass φ = normSq φ) (accept : Nat → Nat → Bool) :
    (idealTwoAxes (fL :: restL) (fR :: restR) (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass ψ =
      windowedEventMass Q root (precision (fL :: restL)) (precision (fR :: restR)) accept := by
  unfold idealTwoAxes
  rw [idealAxis_paths_mass]
  have h1 : ((outputPaths (fL :: restL)).map (fun lbp =>
      (idealAxis (fR :: restR) List.nil (fun rhs =>
        if accept (fourierWordLSB ((lbp.map Prod.snd).flatten.reverse ++ List.nil).reverse)
            (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass (modelBranch lbp List.nil ψ))).sum =
      ((outputPaths (fL :: restL)).map (fun lbp =>
        ((outputPaths (fR :: restR)).map (fun rbp =>
          if accept (fourierWordLSB (lbp.map Prod.snd).flatten) (fourierWordLSB (rbp.map Prod.snd).flatten) then
            normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR))
              (lbp.map Prod.snd).flatten (rbp.map Prod.snd).flatten) else 0)).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro lbp hlbp
    rw [idealAxis_paths_mass]
    apply congrArg List.sum; apply List.map_congr_left; intro rbp hrbp
    rw [windowed_two_modelBranches_anyBias Q root ψ fL restL fR restR hfL hfR hrest hwL hwR lbp hlbp rbp hrbp]
    simp only [List.append_nil, List.reverse_reverse]
    split_ifs
    · rw [hJ, lmapDomain_inj_normSq (shiftBasis_injective _ _)]
    · simp [Instrument.bornMass]
  rw [h1]
  have hsum_out : ∀ (ws : List (WindowModel read)) (g : List Bool → ℝ),
      ((outputPaths ws).map (fun p => g (p.map Prod.snd).flatten)).sum =
        ((fourierOutcomes (precision ws)).map g).sum := by
    intro ws g
    rw [outputPaths_zip, List.map_map]
    have hflat := inputWords_flatten (ws.map (fun x => x.physical.wires.length))
    change _ = ((fourierOutcomes (ws.map (fun x => x.physical.wires.length)).sum).map g).sum
    rw [← hflat, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro ins hins
    have hl : ins.length = ws.length := by
      have := (inputWords_mem _ _).mp hins
      simpa using congrArg List.length this
    simp only [Function.comp_def]
    rw [List.map_snd_zip (by omega : ins.length ≤ ws.length)]
  have hinner (x : List Bool) :
      ((outputPaths (fR :: restR)).map (fun rbp =>
        if accept (fourierWordLSB x) (fourierWordLSB (rbp.map Prod.snd).flatten) then
          normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR))
            x (rbp.map Prod.snd).flatten) else 0)).sum =
      ((fourierOutcomes (precision (fR :: restR))).map (fun y =>
        if accept (fourierWordLSB x) (fourierWordLSB y) then
          normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)).sum :=
    hsum_out (fR :: restR) (fun y =>
      if accept (fourierWordLSB x) (fourierWordLSB y) then
        normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)
  simp_rw [hinner]
  exact hsum_out (fL :: restL) (fun x =>
    ((fourierOutcomes (precision (fR :: restR))).map (fun y =>
      if accept (fourierWordLSB x) (fourierWordLSB y) then
        normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)).sum)


/-! ### `prependCircuit` and predicate-preservation lemmas -/





theorem literalProgram_straightWires {n s : Nat} (c : Circuit) :
    straightWires (literalProgram (n := n) (s := s) c) ⊆ circuitWires c := by
  induction c with
  | nil => intro w hw; simp [literalProgram, gateProgram, straightWires] at hw
  | cons g gs ih =>
    intro w hw
    change w ∈ straightWires (.gate (.literal g) (literalProgram gs)) at hw
    simp only [straightWires, templateGateWires, List.mem_append] at hw
    simp only [circuitWires, List.flatMap_cons, List.mem_append]
    rcases hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (ih hw)







theorem gate_preserves_pred (g : Gate) (V : BasisState → Prop)
    (hV : ∀ s w b, w ∈ gateWires g → V s → V (s[w ↦ b]))
    (s : BasisState) (hs : V s) : SupportedOn V (applyGate g (ket s)) := by
  cases g with
  | X t =>
    rw [applyGate_X_ket]
    exact supportedOn_ket _ _ (hV s t (!s t) (by simp [gateWires]) hs)
  | H t =>
    rw [applyGate_H_ket]
    apply Support.add
    · exact Support.smul _ (supportedOn_ket _ _ (hV s t false (by simp [gateWires]) hs))
    · exact Support.smul _ (supportedOn_ket _ _ (hV s t true (by simp [gateWires]) hs))
  | P dir k t =>
    rw [applyGate_P_ket]
    exact Support.smul _ (supportedOn_ket _ _ hs)
  | CX c t =>
    rw [applyGate_CX_ket]
    exact supportedOn_ket _ _ (hV s t (s t ^^ s c) (by simp [gateWires]) hs)
  | CCX c1 c2 t =>
    rw [applyGate_CCX_ket]
    exact supportedOn_ket _ _ (hV s t (s t ^^ (s c1 && s c2)) (by simp [gateWires]) hs)

theorem circuit_preserves_pred (c : Circuit) (V : BasisState → Prop)
    (hV : ∀ s w b, w ∈ circuitWires c → V s → V (s[w ↦ b]))
    (s : BasisState) (hs : V s) : SupportedOn V (Quantum.run c (ket s)) := by
  induction c generalizing s with
  | nil => simpa [Quantum.run] using supportedOn_ket _ _ hs
  | cons g gs ih =>
    rw [Quantum.run_cons]
    apply Support.linear V V (Quantum.run gs)
    · intro t ht
      exact ih (fun u w b hw hu => hV u w b (by simp [circuitWires] at hw ⊢; exact Or.inr hw) hu) t ht
    · exact gate_preserves_pred g V (fun u w b hw hu => hV u w b (by simp [circuitWires, hw]) hu) s hs


end
end ShorECDLP.Entrant.Schedule26Bridge
end MainPreSection

/-! ### Consolidated from `Schedule26.lean` -/
section

/-! ### Part 2b: Local-catalyst axis combinators (`CatAxis`) -/

namespace ShorECDLP.Entrant.CatAxis
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution LocalFour Trim18
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
attribute [local irreducible] fourierOutcomes

local instance catAxisBody : Single.WindowBody := PathShare.bodyCF
local instance catAxisRes : Single.ProducerResources catAxisBody :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; decide)
    (by change (1 : Wire) ∈ resetWires; decide)

/-! #### `CatCoherent` combinators -/



theorem catBranch_on_supported {y : Wire} {U : State →ₗ[ℂ] State} {V : BasisState → Prop}
    {b : InstrumentBranch} {c : ℂ}
    (hb : ∀ s, V s → b.kraus (Prep y (ket s)) = c • Prep y (U (ket s)))
    (ψ : State) (hψ : SupportedOn V ψ) :
    b.kraus (Prep y ψ) = c • Prep y (U ψ) := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s a f hsf ha ih =>
    have hs : V s := hψ s (by
      simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hsf, ha])
    have hf : SupportedOn V f := fun t ht => hψ t (by
      have hts : t ≠ s := fun h => hsf (h ▸ Finsupp.mem_support_iff.mpr ht)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hts, zero_add]
      exact ht)
    have hket : Finsupp.single s a = a • ket s := by ext u; simp [ket]
    rw [map_add, map_add, map_add, map_add, smul_add, ih hf, hket,
      map_smul, map_smul, map_smul, map_smul, hb s hs, smul_comm]

private theorem literals_append {n s e : Nat} (c₁ c₂ : Circuit) (p : Straight n s e) :
    AndGadget.literals c₁ (AndGadget.literals c₂ p) = AndGadget.literals (c₁ ++ c₂) p := by
  induction c₁ with
  | nil => rfl
  | cons g gs ih =>
    simp only [AndGadget.literals, List.cons_append, List.foldr_cons]
    exact congrArg (Straight.gate (.literal g)) ih


theorem compile_literalProgram_eq {n s : Nat} (y : Wire) (c : Circuit) :
    ConditionalCatalyst.compile y (literalProgram (n := n) (s := s) c) =
      AndGadget.literals (compileCircuit y c) .done := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change AndGadget.literals (ConditionalCatalyst.replacement y g)
        (ConditionalCatalyst.compile y (literalProgram gs)) =
      AndGadget.literals (ConditionalCatalyst.replacement y g ++ compileCircuit y gs) .done
    rw [ih, literals_append]


/-! #### Compiled semiclassical Fourier block on `Prep y` -/

theorem compile_castFinish {n s e f : Nat} (y : Wire) (h : e = f) (p : Straight n s e) :
    ConditionalCatalyst.compile y (castFinish h p) = castFinish h (ConditionalCatalyst.compile y p) := by
  subst f; rfl

theorem compile_feedbackProgram_run {n s e : Nat} (y : Wire) (dir : PhaseDir) (w : Wire)
    (indices : List (Fin s)) (k : Nat) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((ConditionalCatalyst.compile y (feedbackProgram dir w indices k next)).instantiate read history).run =
      ((ConditionalCatalyst.compile y next).instantiate read history).run.map
        (fun b => ⟨b.history,
          b.kraus.comp (Quantum.run (compileCircuit y (fourierHistoryRotations dir w (indices.map history) k)))⟩) := by
  induction indices generalizing k with
  | nil =>
    simp only [feedbackProgram, List.map_nil, fourierHistoryRotations, compileCircuit, Quantum.run_nil]
    symm
    apply List.map_id'
  | cons i is ih =>
    simp only [feedbackProgram, ConditionalCatalyst.compile, LocalFour.recordLiterals_instantiate_run,
      ih, List.map_map, Function.comp_def, List.map_cons, fourierHistoryRotations, fourierFeedForward]
    apply List.map_congr_left
    intro b _
    cases hi : history i
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact congrArg (InstrumentBranch.mk b.history) (LinearMap.comp_id _)
    · simp only [↓reduceIte, List.cons_append, List.nil_append, compileCircuit]
      exact congrArg (InstrumentBranch.mk b.history) (LinearMap.ext fun ψ => by
        simp only [LinearMap.comp_apply, Quantum.run_append])

def compileFourierBranch (y : Wire) (dir : PhaseDir) : List Wire → List Bool → List Bool → State →ₗ[ℂ] State
  | [], _, [] => LinearMap.id
  | w :: ws, prior, b :: bs =>
      (compileFourierBranch y dir ws (b :: prior) bs).comp
        ((xResetKraus w b).comp (Quantum.run (compileCircuit y (fourierHistoryRotations dir w prior 2))))
  | _, _, _ => 0

theorem compile_fourierProgram_run (y : Wire) (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((ConditionalCatalyst.compile y (fourierProgram n dir ws start prior)).instantiate read history).run =
      (fourierOutcomes ws.length).map (fun bs => ⟨bs, compileFourierBranch y dir ws (prior.map history) bs⟩) := by
  induction ws generalizing start with
  | nil =>
    simp [fourierProgram, ConditionalCatalyst.compile, Straight.instantiate, AdaptiveCircuit.run,
      fourierOutcomes, compileFourierBranch]
  | cons w ws ih =>
    simp only [fourierProgram, compile_castFinish, castFinish_instantiate, compile_feedbackProgram_run,
      ConditionalCatalyst.compile, Straight.instantiate, AdaptiveCircuit.run, ih]
    simp only [List.length_cons, fourierOutcomes, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, Fin.lastCases_last, Fin.lastCases_castSucc]
    congr 1

theorem fourierHistoryRotations_wires (dir : PhaseDir) (w : Wire) (prior : List Bool) (k : Nat) :
    circuitWires (fourierHistoryRotations dir w prior k) ⊆ [w] := by
  induction prior generalizing k with
  | nil => intro u hu; simp [fourierHistoryRotations, circuitWires] at hu
  | cons b bs ih =>
    intro u hu
    simp only [fourierHistoryRotations, fourierFeedForward, circuitWires, List.flatMap_append,
      List.mem_append] at hu
    rcases hu with hu | hu
    · cases b <;> simp [gateWires] at hu; exact List.mem_singleton.mpr hu
    · exact ih (k + 1) hu

theorem compileFourierBranch_prep (y : Wire) (dir : PhaseDir) (ws : List Wire)
    (hy : y ∉ ws) (prior bits : List Bool) (ψ : State) (hψ : SupportedOn (fun s => s y = false) ψ) :
    compileFourierBranch y dir ws prior bits (Prep y ψ) = Prep y (fourierBranch dir ws prior bits ψ) ∧
      SupportedOn (fun s => s y = false) (fourierBranch dir ws prior bits ψ) := by
  induction ws generalizing prior bits ψ with
  | nil =>
    cases bits with
    | nil => exact ⟨rfl, hψ⟩
    | cons _ _ => exact ⟨by simp [compileFourierBranch, fourierBranch], by simp [fourierBranch, SupportedOn]⟩
  | cons w ws ih =>
    have hyw : y ≠ w := fun h => hy (h ▸ List.mem_cons_self)
    have hyws : y ∉ ws := fun h => hy (List.mem_cons_of_mem _ h)
    cases bits with
    | nil => exact ⟨by simp [compileFourierBranch, fourierBranch], by simp [fourierBranch, SupportedOn]⟩
    | cons b bs =>
      have hnw : y ∉ circuitWires (fourierHistoryRotations dir w prior 2) := fun hm =>
        hyw (List.mem_singleton.mp (fourierHistoryRotations_wires dir w prior 2 hm))
      have hrot_sup : SupportedOn (fun s => s y = false)
          (Quantum.run (fourierHistoryRotations dir w prior 2) ψ) :=
        LocalFour.circuit_frame y _ hnw ψ hψ
      have hres_sup : SupportedOn (fun s => s y = false)
          (xResetKraus w b (Quantum.run (fourierHistoryRotations dir w prior 2) ψ)) :=
        ConditionalCatalyst.reset_frame y w hyw b _ hrot_sup
      simp only [compileFourierBranch, fourierBranch, LinearMap.comp_apply]
      rw [compileCircuit_prep y _ hnw ψ hψ, Catalyst.prepare_reset y w hyw]
      exact ih hyws (b :: prior) bs _ hres_sup

/-! #### `CatWindow`, `axisCat`, `selectedAxisCat`, and `selectedTwoAxesCat` -/

structure CatWindow {n : Nat} (y : Wire) (read : ConstantBit n → Bool) where
  model : WindowModel read
  catPhys : Single.Window n
  wires_eq : catPhys.wires = model.physical.wires
  noY : y ∉ model.physical.wires
  catCoherent : ∀ start history,
    CatCoherent y ((catPhys.program start).instantiate read history) model.ideal model.valid
  idealY : ∀ ψ, SupportedOn model.valid ψ → SupportedOn (fun s => s y = false) (model.ideal ψ)

def axisCat {n : Nat} (y : Wire) :
    (ws : List (Single.Window n)) → (start : Nat) → List (Fin start) →
      Straight n start (start + Single.axisCount ws)
  | [], _, _ => .done
  | w :: ws, start, prior =>
    let fourier : Straight n (start + w.count) (start + w.count + w.wires.length) :=
      castFinish (by simp)
        (ConditionalCatalyst.compile y
          (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))
    castFinish (by simp only [Single.axisCount]; omega)
      ((prepareOuterBank w.wires.reverse (w.program start)).append (fourier.append
        (axisCat y ws (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior))))

def taggedAxisCat {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (CatWindow y read) → (start : Nat) → (Fin start → Bool) → List (Fin start) →
      List (List Bool × InstrumentBranch)
  | [], _, history, prior => [(prior.map history, ⟨[], LinearMap.id⟩)]
  | w :: ws, start, history, prior =>
      (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
        (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (taggedAxisCat ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)).map
            (fun b => (b.1, (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq b.2))))

def selectedAxisCat {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (terminal : List Bool → Instrument) : Instrument :=
  (taggedAxisCat ws start history prior).flatMap (fun a => (terminal a.1).map a.2.seq)


theorem taggedAxisCat_transcript {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ taggedAxisCat ws start history prior) :
    ∃ bits, Transcript (ws.map (fun w => (w.catPhys.count, w.catPhys.wires.length)))
        tagged.2.history bits ∧ tagged.1 = bits.reverse ++ prior.map history := by
  induction ws generalizing start tagged with
  | nil =>
    simp only [taggedAxisCat, List.mem_singleton] at ht
    subst tagged
    exact ⟨[], Transcript.nil, rfl⟩
  | cons w ws ih =>
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨bits, hb, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hbt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨out, htrans, htag⟩ := ih _ _ _ b hbt
    have hla : a.history.length = w.catPhys.count := by
      have h := straight_history_length _ read history a ha
      omega
    have hlb := (fourierOutcomes_mem _ _).mp hb
    refine ⟨bits ++ out, ?_, ?_⟩
    · simpa only [List.map_cons, InstrumentBranch.seq, List.append_assoc] using
        Transcript.cons w.catPhys.count w.catPhys.wires.length _ a.history bits b.2.history out hla hlb htrans
    · rw [htag, nextPrior_map _ _ _ _ _ _ hla hlb]
      simp only [List.reverse_append, List.append_assoc]



theorem selectedAxisCat_cons_mass {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (w : CatWindow y read) (ws : List (CatWindow y read)) (start : Nat)
    (history : Fin start → Bool) (prior : List (Fin start))
    (terminal : List Bool → Instrument) (ψ : State) :
    (selectedAxisCat (w :: ws) start history prior terminal).bornMass ψ =
      (((w.catPhys.program start).instantiate read history).run.map (fun a =>
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisCat ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior) terminal).bornMass
            (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Quantum.run (w.catPhys.wires.reverse.map Gate.H) ψ))))).sum)).sum := by
  have hcons : selectedAxisCat (w :: ws) start history prior terminal =
      (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
        (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisCat ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior) terminal).map
            (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) := by
    simp only [selectedAxisCat, taggedAxisCat, List.flatMap_assoc, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro a _
    apply List.flatMap_congr; intro bits _
    apply List.flatMap_congr; intro b _
    apply List.map_congr_left; intro c _
    rcases a with ⟨ah, ak⟩; rcases b with ⟨tag, bh, bk⟩; rcases c with ⟨ch, ck⟩
    simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]
  rw [hcons, prepare_run]
  simp only [flat_mass, prefixed_mass, List.flatMap_map,
    InstrumentBranch.seq, LinearMap.comp_apply, List.nil_append]

private theorem sum_forall2_normSq_mul {α : Type} (xs : List α) (cs : List ℂ) (f : α → ℝ) (R : ℝ)
    {P : α → ℂ → Prop}
    (hal : List.Forall₂ P xs cs)
    (hf : ∀ a ∈ xs, ∀ c, P a c → f a = Complex.normSq c * R)
    (hmass : (cs.map Complex.normSq).sum = 1) :
    (xs.map f).sum = R := by
  have h : (xs.map f).sum = (cs.map Complex.normSq).sum * R := by
    clear hmass
    induction hal with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, hf _ List.mem_cons_self _ hd,
        ih (fun a ha c hp => hf a (List.mem_cons_of_mem _ ha) c hp), add_mul]
  rw [h, hmass, one_mul]


private theorem state_normSq_smul (c : ℂ) (ψ : State) :
    normSq (c • ψ) = Complex.normSq c * normSq ψ := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

private theorem bornMass_smul (I : Instrument) (c : ℂ) (ψ : State) :
    I.bornMass (c • ψ) = Complex.normSq c * I.bornMass ψ := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons b bs ih =>
    change normSq (b.kraus (c • ψ)) + Instrument.bornMass bs (c • ψ) =
      Complex.normSq c * (normSq (b.kraus ψ) + Instrument.bornMass bs ψ)
    rw [map_smul, state_normSq_smul, ih]; ring

private theorem sum_map_mul_left_real {α : Type} (xs : List α) (r : ℝ) (f : α → ℝ) :
    (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem selectedAxisCat_mass {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start))
    (physTerm idealTerm : List Bool → Instrument)
    (hterm : ∀ tag φ, SupportedOn (fun s => s y = false) φ →
      (physTerm tag).bornMass (Prep y φ) = (idealTerm tag).bornMass φ)
    (ψ : State) (hψ : Ready (ws.map CatWindow.model) ψ)
    (hψY : SupportedOn (fun s => s y = false) ψ) :
    (selectedAxisCat ws start history prior physTerm).bornMass (Prep y ψ) =
      (idealAxis (ws.map CatWindow.model) (prior.map history) idealTerm).bornMass ψ := by
  induction ws generalizing start ψ with
  | nil =>
    simp only [selectedAxisCat, taggedAxisCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_nil, idealAxis]
    rw [prefixed_mass ⟨[], LinearMap.id⟩ _ (Prep y ψ)]
    exact hterm (prior.map history) ψ hψY
  | cons w ws ih =>
    rw [selectedAxisCat_cons_mass]
    simp only [List.map_cons, idealAxis_cons_mass]
    have hH_nw : y ∉ circuitWires (w.catPhys.wires.reverse.map Gate.H) := by
      intro hm
      simp only [circuitWires, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨g, ⟨v, hv, rfl⟩, hwg⟩ := hm
      simp only [gateWires, List.mem_singleton] at hwg
      have hv' : y ∈ w.catPhys.wires.reverse := hwg ▸ hv
      rw [List.mem_reverse, w.wires_eq] at hv'
      exact w.noY hv'
    have hH_prep : Quantum.run (w.catPhys.wires.reverse.map Gate.H) (Prep y ψ) =
        Prep y (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ) := by
      rw [prep_circuit y _ hH_nw ψ, w.wires_eq]
    obtain ⟨cs, hal, hmass⟩ := w.catCoherent start history
    apply sum_forall2_normSq_mul _ cs _ _ hal _ hmass
    intro a ha_mem c ha
    have ha_len : a.history.length = w.catPhys.count := by
      have h := straight_history_length _ read history a ha_mem
      omega
    have ha_state : a.kraus (Quantum.run (w.catPhys.wires.reverse.map Gate.H) (Prep y ψ)) =
        c • Prep y (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)) := by
      rw [hH_prep]
      exact catBranch_on_supported ha _ hψ.1
    have hidealY : SupportedOn (fun s => s y = false)
        (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)) :=
      w.idealY _ hψ.1
    rw [w.wires_eq]
    have hinner : ∀ bits ∈ fourierOutcomes w.model.physical.wires.length,
        (selectedAxisCat ws (start + w.catPhys.count + w.model.physical.wires.length)
          (Single.historyAfter (start + w.catPhys.count + w.model.physical.wires.length)
            (Single.historyAfter (start + w.catPhys.count) history a.history) bits)
          (nextPrior w.catPhys.count w.model.physical.wires.length prior) physTerm).bornMass
          (compileFourierBranch y .inverse w.model.physical.wires (prior.map history) bits
            (a.kraus (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (Prep y ψ)))) =
        Complex.normSq c *
          (idealAxis (ws.map CatWindow.model) (bits.reverse ++ prior.map history) idealTerm).bornMass
            (w.model.step (prior.map history) bits ψ) := by
      intro bits hb
      have ha_state' : a.kraus (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (Prep y ψ)) =
          c • Prep y (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)) := by
        simpa only [w.wires_eq] using ha_state
      rw [ha_state', map_smul]
      have hfb := compileFourierBranch_prep y .inverse w.model.physical.wires w.noY (prior.map history) bits _ hidealY
      rw [hfb.1, bornMass_smul]
      have hstep_eq : fourierBranch .inverse w.model.physical.wires (prior.map history) bits
          (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)) =
          w.model.step (prior.map history) bits ψ := rfl
      rw [hstep_eq] at hfb ⊢
      have hih := ih (start + w.catPhys.count + w.model.physical.wires.length)
        (Single.historyAfter (start + w.catPhys.count + w.model.physical.wires.length)
          (Single.historyAfter (start + w.catPhys.count) history a.history) bits)
        (nextPrior w.catPhys.count w.model.physical.wires.length prior)
        (w.model.step (prior.map history) bits ψ) (hψ.2 (prior.map history) bits) hfb.2
      rw [hih, nextPrior_map _ _ _ _ _ _ ha_len ((fourierOutcomes_mem _ _).mp hb)]
    have hsum_eq :
        ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
          (selectedAxisCat ws (start + w.catPhys.count + w.model.physical.wires.length)
            (Single.historyAfter (start + w.catPhys.count + w.model.physical.wires.length)
              (Single.historyAfter (start + w.catPhys.count) history a.history) bits)
            (nextPrior w.catPhys.count w.model.physical.wires.length prior) physTerm).bornMass
            (compileFourierBranch y .inverse w.model.physical.wires (prior.map history) bits
              (a.kraus (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (Prep y ψ)))))).sum =
        ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
          Complex.normSq c *
            (idealAxis (ws.map CatWindow.model) (bits.reverse ++ prior.map history) idealTerm).bornMass
              (w.model.step (prior.map history) bits ψ))).sum := by
      apply congrArg List.sum
      exact List.map_congr_left hinner
    rw [hsum_eq, sum_map_mul_left_real]





/-! #### Two-axis catalyst bridge -/










/-! #### Static properties of `axisCat`, `trim 21`, `cost18`, and `tCount` -/

theorem cost18_zero_of_removed18 {n s e : Nat} (p : Straight n s e) (h : removed 21 p = 0) :
    cost18 p = 0 := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih h
  | recordGate i v g p ih =>
    simp only [removed] at h
    have hg : largePhase 21 g = false := by cases h1 : largePhase 21 g <;> simp [h1] at h ⊢
    have hp : removed 21 p = 0 := by simp [hg] at h; exact h
    simp only [cost18, charge18_false g hg, ih hp, add_zero]
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [removed] at h
      have hg : largePhase 21 g = false := by cases h1 : largePhase 21 g <;> simp [h1] at h ⊢
      have hp : removed 21 p = 0 := by simp [hg] at h; exact h
      simp only [cost18, charge18_false g hg, ih hp, add_zero]
    | whenBit r v g =>
      simp only [removed] at h
      have hg : largePhase 21 g = false := by cases h1 : largePhase 21 g <;> simp [h1] at h ⊢
      have hp : removed 21 p = 0 := by simp [hg] at h; exact h
      simp only [cost18, charge18_false g hg, ih hp, add_zero]

theorem cost18_literals {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, largePhase 21 g = false) :
    cost18 (AndGadget.literals gs p) = cost18 p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change charge18 g + cost18 (AndGadget.literals gs p) = cost18 p
    rw [charge18_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem cost18_whenLiterals {n s e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 21 g = false) :
    cost18 (ConditionalCatalyst.whenLiterals r v gs p) = cost18 p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change charge18 g + cost18 (ConditionalCatalyst.whenLiterals r v gs p) = cost18 p
    rw [charge18_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem cost18_recordLiterals {n s e : Nat} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 21 g = false) :
    cost18 (ConditionalCatalyst.recordLiterals i v gs p) = cost18 p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change charge18 g + cost18 (ConditionalCatalyst.recordLiterals i v gs p) = cost18 p
    rw [charge18_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

private theorem replacement_largePhase18_false (y : Wire) (g : Gate) (hg : largePhase 21 g = false) :
    ∀ x ∈ ConditionalCatalyst.replacement y g, largePhase 21 x = false := by
  intro x hx
  unfold ConditionalCatalyst.replacement at hx
  split at hx
  · simp [Catalyst.kick, controlledZ, largePhase] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · simp [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint, Gate.adjoint, largePhase] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hx; subst hx; exact hg

private theorem replacement_of_largePhase18_true (y : Wire) (g : Gate) (hg : largePhase 21 g = true) :
    ConditionalCatalyst.replacement y g = [g] := by
  cases g with
  | P d k t =>
    simp only [largePhase, decide_eq_true_eq] at hg
    have hk : k ≠ 2 := by omega
    unfold ConditionalCatalyst.replacement
    split <;> simp_all
  | _ => simp [largePhase] at hg

theorem cost18_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    cost18 (ConditionalCatalyst.compile y p) = cost18 p := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih
  | recordGate i v g p ih =>
    by_cases hg : largePhase 21 g = true
    · simp only [ConditionalCatalyst.compile, replacement_of_largePhase18_true y g hg,
        ConditionalCatalyst.recordLiterals, cost18, ih]
    · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, cost18, charge18_false g hgf, zero_add]
      rw [cost18_recordLiterals i v _ _ (replacement_largePhase18_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 21 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase18_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, cost18, ih]
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, cost18, charge18_false g hgf, zero_add]
        rw [cost18_literals _ _ (replacement_largePhase18_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : largePhase 21 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase18_true y g hg,
          ConditionalCatalyst.whenLiterals, cost18, ih]
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, cost18, charge18_false g hgf, zero_add]
        rw [cost18_whenLiterals r v _ _ (replacement_largePhase18_false y g hgf), ih]

theorem trim18_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    trim 21 (p.append q) = (trim 21 p).append (trim 21 q) := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
    | whenBit r v g => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
  | recordGate i v g p ih => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
  | measure w p ih => simp only [Straight.append, trim, ih]

theorem trim18_castFinish {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    trim 21 (castFinish h p) = castFinish h (trim 21 p) := by
  subst f; rfl

theorem trim18_prepareOuterBank {n s e : Nat} (ws : List Wire) (p : Straight n s e) :
    trim 21 (prepareOuterBank ws p) = prepareOuterBank ws (trim 21 p) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change trim 21 (.gate (.literal (.H w)) (prepareOuterBank ws p)) =
      .gate (.literal (.H w)) (prepareOuterBank ws (trim 21 p))
    simp [trim, largePhase, ih]

theorem trim18_literals_false {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, largePhase 21 g = false) :
    trim 21 (AndGadget.literals gs p) = AndGadget.literals gs (trim 21 p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change trim 21 (.gate (.literal g) (AndGadget.literals gs p)) =
      .gate (.literal g) (AndGadget.literals gs (trim 21 p))
    simp only [trim, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trim18_whenLiterals_false {n s e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 21 g = false) :
    trim 21 (ConditionalCatalyst.whenLiterals r v gs p) =
      ConditionalCatalyst.whenLiterals r v gs (trim 21 p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, trim, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trim18_recordLiterals_false {n s e : Nat} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 21 g = false) :
    trim 21 (ConditionalCatalyst.recordLiterals i v gs p) =
      ConditionalCatalyst.recordLiterals i v gs (trim 21 p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, trim, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trim18_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    trim 21 (ConditionalCatalyst.compile y p) = ConditionalCatalyst.compile y (trim 21 p) := by
  induction p with
  | done => rfl
  | measure w p ih => simp only [ConditionalCatalyst.compile, trim, ih]
  | recordGate i v g p ih =>
    by_cases hg : largePhase 21 g = true
    · simp only [ConditionalCatalyst.compile, replacement_of_largePhase18_true y g hg,
        ConditionalCatalyst.recordLiterals, trim, hg, ↓reduceIte, ih]
    · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, trim, hgf, Bool.false_eq_true, ↓reduceIte]
      rw [trim18_recordLiterals_false i v _ _ (replacement_largePhase18_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 21 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase18_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, trim, hg, ↓reduceIte, ih]
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, trim, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [trim18_literals_false _ _ (replacement_largePhase18_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : largePhase 21 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase18_true y g hg,
          ConditionalCatalyst.whenLiterals, trim, hg, ↓reduceIte, ih]
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, trim, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [trim18_whenLiterals_false r v _ _ (replacement_largePhase18_false y g hgf), ih]

theorem weight7_trim18 {n s e : Nat} (p : Straight n s e) :
    ConditionalCatalyst.weight7 (trim 21 p) + removed 21 p = ConditionalCatalyst.weight7 p := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih
  | recordGate i v g p ih =>
    by_cases hg : largePhase 21 g = true
    · have hw := (Trim18.dropped_weight18 g hg).1
      simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight7, hw]; omega
    · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
      simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
        ConditionalCatalyst.weight7]; omega
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 21 g = true
      · have hw := (Trim18.dropped_weight18 g hg).1
        simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight7, hw]; omega
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
          ConditionalCatalyst.weight7]; omega
    | whenBit r v g =>
      by_cases hg : largePhase 21 g = true
      · have hw := (Trim18.dropped_weight18 g hg).1
        simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight7, hw]; omega
      · have hgf : largePhase 21 g = false := Bool.eq_false_iff.mpr hg
        simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
          ConditionalCatalyst.weight7]; omega

theorem weight7_feedbackProgram {n s e : Nat} (dir : PhaseDir) (w : Wire)
    (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    ConditionalCatalyst.weight7 (feedbackProgram dir w indices k next) =
      ConditionalCatalyst.weight4 (feedbackProgram dir w indices k next) +
        (ConditionalCatalyst.weight7 next - ConditionalCatalyst.weight4 next) := by
  induction indices generalizing k with
  | nil =>
    have hle : ConditionalCatalyst.weight4 next ≤ ConditionalCatalyst.weight7 next := by
      clear dir w k
      induction next with
      | done => rfl
      | measure _ _ ih => exact ih
      | recordGate _ _ _ _ ih => simp only [ConditionalCatalyst.weight4, ConditionalCatalyst.weight7]; omega
      | gate g _ ih =>
        cases g with
        | literal g => cases g <;> simp only [ConditionalCatalyst.weight4, ConditionalCatalyst.weight7,
            ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
            ConditionalCatalyst.phaseTwoGate, tCost] <;> omega
        | whenBit => simp only [ConditionalCatalyst.weight4, ConditionalCatalyst.weight7]; omega
    simp only [feedbackProgram]; omega
  | cons i is ih =>
    simp only [feedbackProgram, ConditionalCatalyst.weight7, ConditionalCatalyst.weight4, ih]; omega

theorem weight7_fourierProgram (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    ConditionalCatalyst.weight7 (fourierProgram n dir ws start prior) =
      fourierWeight ws.length prior.length := by
  have heq : ConditionalCatalyst.weight7 (fourierProgram n dir ws start prior) =
      ConditionalCatalyst.weight4 (fourierProgram n dir ws start prior) := by
    induction ws generalizing start with
    | nil => rfl
    | cons w ws ih =>
      simp only [fourierProgram]
      have hc7 : ∀ {a b} (h : a = b) (p : Straight n start a),
          ConditionalCatalyst.weight7 (castFinish h p) = ConditionalCatalyst.weight7 p := by
        intro a b h p; subst b; rfl
      rw [hc7, weight4_cast, weight7_feedbackProgram]
      simp only [ConditionalCatalyst.weight7, ConditionalCatalyst.weight4, ih, Nat.sub_self, Nat.add_zero]
  rw [heq, weight4_fourier]

theorem tCount_trim18_compile_fourier (y : Wire) (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((trim 21 (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior))).instantiate read h).tCount ≤
      fourierWeight ws.length prior.length - droppedSlots18 ws.length prior.length := by
  rw [trim18_compile]
  have ht := ConditionalCatalyst.compile_t y (trim 21 (fourierProgram n dir ws start prior)) read h
  have hw := weight7_trim18 (fourierProgram n dir ws start prior)
  rw [weight7_fourierProgram, removed_fourier18] at hw
  omega

theorem append_tCount_le {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (B : Nat)
    (hq : ∀ h' : Fin m → Bool, (q.instantiate read h').tCount ≤ B) :
    ((p.append q).instantiate read h).tCount ≤ (p.instantiate read h).tCount + B := by
  induction p with
  | done => simpa [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] using hq h
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [Straight.append, Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount]
      have := ih q h hq; omega
    | whenBit r v g =>
      simp only [Straight.append, Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount]
      split_ifs <;> (have := ih q h hq; omega)
  | recordGate i v g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    split_ifs <;> (have := ih q h hq; omega)
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    have h0 := ih q (Fin.lastCases false h) hq
    have h1 := ih q (Fin.lastCases true h) hq
    exact max_le (h0.trans (Nat.add_le_add_right (le_max_left _ _) B))
      (h1.trans (Nat.add_le_add_right (le_max_right _ _) B))

theorem prepareOuterBank_tCount {n s e : Nat} (ws : List Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((prepareOuterBank ws p).instantiate read h).tCount = (p.instantiate read h).tCount := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((Straight.gate (.literal (.H w)) (prepareOuterBank ws p)).instantiate read h).tCount = _
    simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
      ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tCost, Nat.zero_add, ih]

def metadataTrimmedWeight : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (cost, width) :: rest, prior =>
      cost + (fourierWeight width prior - droppedSlots18 width prior) +
        metadataTrimmedWeight rest (prior + width)

theorem axisCat_tCount_trim18 {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (spec : List (Nat × Nat))
    (hrel : List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1) ws spec)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((trim 21 (axisCat y ws start prior)).instantiate read h).tCount ≤
      metadataTrimmedWeight spec prior.length := by
  induction ws generalizing spec start with
  | nil =>
    cases hrel
    simp [axisCat, trim, Straight.instantiate, AdaptiveCircuit.tCount, metadataTrimmedWeight]
  | cons w ws ih =>
    cases hrel with
    | cons hhd htl =>
      rename_i k rest
      simp only [axisCat, trim18_castFinish, castFinish_instantiate, trim18_append,
        trim18_prepareOuterBank, metadataTrimmedWeight]
      have htail : ∀ h' : Fin (start + w.count + w.wires.length) → Bool,
          ((trim 21 (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior))).instantiate read h').tCount ≤
            metadataTrimmedWeight rest (prior.length + k.2) := by
        intro h'
        have := ih rest htl (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior) h'
        rw [nextPrior_length] at this
        exact this.trans (le_of_eq (congrArg (fun m => metadataTrimmedWeight rest (prior.length + m)) hhd.1))
      have hmid : ∀ h' : Fin (start + w.count) → Bool,
          (((castFinish (by simp) (trim 21 (ConditionalCatalyst.compile y
              (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))))).append
            (trim 21 (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior)))).instantiate read h').tCount ≤
            (fourierWeight k.2 prior.length - droppedSlots18 k.2 prior.length) +
              metadataTrimmedWeight rest (prior.length + k.2) := by
        intro h'
        have h1 := append_tCount_le
          (castFinish (by simp) (trim 21 (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))))
          _ read h' _ htail
        rw [castFinish_instantiate] at h1
        have hf := tCount_trim18_compile_fourier y n .inverse w.wires (start + w.count) (bankPrior w.count prior) read h'
        rw [bankPrior_length] at hf
        have hf' : ((trim 21 (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))).instantiate read h').tCount ≤
            fourierWeight k.2 prior.length - droppedSlots18 k.2 prior.length :=
          hf.trans (le_of_eq (congrArg (fun m => fourierWeight m prior.length - droppedSlots18 m prior.length) hhd.1))
        omega
      have h1 := append_tCount_le (prepareOuterBank w.wires.reverse (trim 21 (w.program start))) _ read h _ hmid
      rw [prepareOuterBank_tCount] at h1
      have hw := (trim18_t (w.program start) read h).trans (hhd.2 start read h)
      omega

private theorem fourierProgram_within (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    Within ws (fourierProgram n dir ws start prior) :=
  within_of_instantiate _ ws (fun read h =>
    fourierProgram_support n dir ws start prior read h ws (List.Subset.refl ws))

private theorem within_mono {n s e : Nat} {ws₁ ws₂ : List Wire} {p : Straight n s e}
    (hsub : ws₁ ⊆ ws₂) (hp : Within ws₁ p) : Within ws₂ p :=
  within_of_instantiate p ws₂ (fun read h => (hp.instantiate read h).trans hsub)

theorem axisCat_wellFormed {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hnoY : ∀ w ∈ ws, y ∉ w.wires)
    (hwf : ∀ w ∈ ws, ∀ start, (w.program start).WellFormed)
    (start : Nat) (prior : List (Fin start)) :
    (axisCat y ws start prior).WellFormed := by
  induction ws generalizing start with
  | nil => trivial
  | cons w ws ih =>
    simp only [axisCat, castFinish_wellFormed]
    apply straight_append_wellFormed
    · exact prepareOuterBank_wellFormed _ _ (hwf w List.mem_cons_self start)
    · apply straight_append_wellFormed
      · rw [castFinish_wellFormed]
        apply ConditionalCatalyst.compile_wellFormed y _ _ (fourierProgram_wellFormed n .inverse w.wires _ _)
        apply LocalFour.fresh_of_not_mem_straightWires
        intro hm
        have hsub : ChallengeMigration.straightWires
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)) ⊆ w.wires :=
          LocalFour.straightWires_of_within _ _ (fourierProgram_within n .inverse w.wires _ _)
        exact hnoY w List.mem_cons_self (hsub hm)
      · exact ih (fun v hv => hnoY v (List.mem_cons_of_mem _ hv))
          (fun v hv => hwf v (List.mem_cons_of_mem _ hv)) _ _

theorem axisCat_support {n : Nat} (y : Wire) (ws : List (Single.Window n)) (sup : List Wire)
    (hy : y ∈ sup)
    (hbank : ∀ w ∈ ws, w.wires ⊆ sup)
    (hprog : ∀ w ∈ ws, ∀ start read h, ((w.program start).instantiate read h).wires ⊆ sup)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((axisCat y ws start prior).instantiate read h).wires ⊆ sup := by
  induction ws generalizing start with
  | nil => intro u hu; simp [axisCat, Straight.instantiate, AdaptiveCircuit.wires] at hu
  | cons w ws ih =>
    simp only [axisCat, castFinish_instantiate]
    apply outer_append_support _ _ read h sup
    · apply prepareOuterBank_support
      · exact fun u hu => hbank w List.mem_cons_self (List.mem_reverse.mp hu)
      · exact hprog w List.mem_cons_self start read h
    · intro h₁
      apply outer_append_support _ _ read h₁ sup
      · rw [castFinish_instantiate]
        have hw : Within sup (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)) :=
          within_mono (hbank w List.mem_cons_self) (fourierProgram_within n .inverse w.wires _ _)
        have hc := ConditionalCatalyst.compile_within y _ sup hw
        have hsup := hc.instantiate read h₁
        intro u hu
        have hm := hsup hu
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hy
        · exact hm
      · intro h₂
        exact ih (fun v hv => hbank v (List.mem_cons_of_mem _ hv))
          (fun v hv => hprog v (List.mem_cons_of_mem _ hv)) _ _ h₂

theorem axisCat_slots {n : Nat} (y : Wire) (ws : List (Single.Window n)) (B : Nat)
    (hb : ∀ w ∈ ws, ∀ start, (w.program start).gateSlots ≤ B)
    (start : Nat) (prior : List (Fin start)) :
    (axisCat y ws start prior).gateSlots ≤
      4 * metadataSlots B (ws.map (fun w => (w.count, w.wires.length))) prior.length := by
  induction ws generalizing start with
  | nil => simp [axisCat, Straight.gateSlots, metadataSlots]
  | cons w ws ih =>
    simp only [axisCat, castFinish_gateSlots, Straight.gateSlots_append, prepareOuterBank_slots,
      List.length_reverse, List.map_cons, metadataSlots]
    have hprog := hb w List.mem_cons_self start
    have hf1 := ConditionalCatalyst.compile_slots y
      (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))
    have hf2 := ConditionalCatalyst.phaseTwos_le_slots
      (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))
    have hf3 := fourierProgram_slots n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    rw [bankPrior_length] at hf3
    have htail := ih (fun v hv => hb v (List.mem_cons_of_mem _ hv))
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    rw [nextPrior_length] at htail
    omega

theorem axisCat_cost18_exact {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hz : ∀ w ∈ ws, ∀ start, cost18 (w.program start) = 0)
    (start : Nat) (prior : List (Fin start)) :
    cost18 (axisCat y ws start prior) =
      account18 ((ws.map (fun w => w.wires.length)).sum) prior.length := by
  induction ws generalizing start with
  | nil => simp [axisCat, cost18, account18]
  | cons w ws ih =>
    simp only [axisCat, cost18_cast, cost18_append, cost18_prepare, cost18_compile]
    rw [hz w List.mem_cons_self start, zero_add]
    have hf := cost18_fourier_exact n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hi := ih (fun v hv s => hz v (List.mem_cons_of_mem w hv) s)
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    rw [hf, hi]
    simp only [bankPrior, nextPrior, List.length_append, List.length_reverse, List.length_ofFn,
      List.length_map, List.map_cons, List.sum_cons, account18_append]
    rw [Nat.add_comm w.wires.length prior.length]

end
end ShorECDLP.Entrant.CatAxis

/-! ### Part 2c: Approximate local-catalyst axis bridge (`ApproxCat`) -/

namespace ShorECDLP.Entrant.ApproxCat
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution LocalFour Trim18 CatAxis
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
attribute [local irreducible] fourierOutcomes
local instance approxCatBody : Single.WindowBody := PathShare.bodyCF
local instance approxCatResources : Single.ProducerResources approxCatBody :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; decide)
    (by change (1 : Wire) ∈ resetWires; decide)

/-! #### Pointwise state restriction and instrument perturbation bounds -/

def restrictState (P : BasisState → Prop) (χ : State) : State := by
  classical
  exact Finsupp.onFinset χ.support (fun s => if P s then χ s else 0) (fun s hs => by
    by_cases h : s ∈ χ.support
    · exact h
    · exfalso; apply hs; simp [Finsupp.notMem_support_iff.mp h])

theorem restrictState_apply (P : BasisState → Prop) [DecidablePred P] (χ : State) (s : BasisState) :
    restrictState P χ s = if P s then χ s else 0 := by
  unfold restrictState
  rw [Finsupp.onFinset_apply]
  split_ifs <;> rfl

theorem restrictState_add_compl (P : BasisState → Prop) (χ : State) :
    restrictState P χ + restrictState (fun s => ¬ P s) χ = χ := by
  classical
  ext s
  simp only [Finsupp.add_apply, restrictState_apply]
  by_cases h : P s <;> simp [h]

theorem restrictState_supportedOn (P : BasisState → Prop) (χ : State) :
    SupportedOn P (restrictState P χ) := by
  classical
  intro s hs
  rw [restrictState_apply] at hs
  by_contra hnp
  simp [hnp] at hs

theorem restrictState_preserves (P Q : BasisState → Prop) (χ : State) (hχ : SupportedOn Q χ) :
    SupportedOn Q (restrictState P χ) := by
  classical
  intro s hs
  rw [restrictState_apply] at hs
  by_cases hp : P s
  · simp [hp] at hs; exact hχ s hs
  · simp [hp] at hs


theorem restrictState_map_add (P : BasisState → Prop) (a b : State) :
    restrictState P (a + b) = restrictState P a + restrictState P b := by
  classical
  ext s
  simp only [Finsupp.add_apply, restrictState_apply]
  split_ifs <;> simp

theorem restrictState_map_smul (P : BasisState → Prop) (c : ℂ) (a : State) :
    restrictState P (c • a) = c • restrictState P a := by
  classical
  ext s
  simp only [Finsupp.smul_apply, smul_eq_mul, restrictState_apply]
  split_ifs <;> simp


theorem restrictState_ket (P : BasisState → Prop) [DecidablePred P] (s : BasisState) :
    restrictState P (ket s) = if P s then ket s else 0 := by
  ext t
  rw [restrictState_apply]
  by_cases hst : t = s
  · subst hst; split_ifs <;> simp [ket]
  · split_ifs <;> simp [ket, hst]

theorem normSq_smul (c : ℂ) (ψ : State) :
    normSq (c • ψ) = Complex.normSq c * normSq ψ := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

theorem normSq_neg (ψ : State) : normSq (-ψ) = normSq ψ := by
  have h : -ψ = (-1 : ℂ) • ψ := by simp
  rw [h, normSq_smul]
  simp

theorem instrument_mass_neg (I : Instrument) (ψ : State) :
    I.bornMass (-ψ) = I.bornMass ψ := by
  induction I with
  | nil => rfl
  | cons b bs ih =>
    change normSq (b.kraus (-ψ)) + Instrument.bornMass bs (-ψ) = normSq (b.kraus ψ) + Instrument.bornMass bs ψ
    rw [map_neg, normSq_neg, ih]

theorem instrument_mass_upper (I : Instrument) (a b : State) (eps : ℝ) (heps : 0 < eps) :
    I.bornMass (a + b) ≤ (1 + eps) * I.bornMass a + (1 + 1 / eps) * I.bornMass b := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons br bs ih =>
    change normSq (br.kraus (a + b)) + Instrument.bornMass bs (a + b) ≤
      (1 + eps) * (normSq (br.kraus a) + Instrument.bornMass bs a) +
      (1 + 1 / eps) * (normSq (br.kraus b) + Instrument.bornMass bs b)
    have h1 := ComplementLoss.mass_upper (br.kraus a) (br.kraus b) eps
    rw [← map_add] at h1
    have h2 : normSq (br.kraus (a + b)) ≤
        (1 + eps) * normSq (br.kraus a) + (1 + 1 / eps) * normSq (br.kraus b) := by
      have hdiv : (eps * normSq (br.kraus (a + b))) / eps ≤
          ((eps + eps ^ 2) * normSq (br.kraus a) + (1 + eps) * normSq (br.kraus b)) / eps :=
        div_le_div_of_nonneg_right h1 heps.le
      have he0 : eps ≠ 0 := heps.ne'
      have hl : (eps * normSq (br.kraus (a + b))) / eps = normSq (br.kraus (a + b)) := by field_simp
      have hr : ((eps + eps ^ 2) * normSq (br.kraus a) + (1 + eps) * normSq (br.kraus b)) / eps =
          (1 + eps) * normSq (br.kraus a) + (1 + 1 / eps) * normSq (br.kraus b) := by field_simp; ring
      linarith
    linarith

theorem instrument_bornMass_nonneg (I : Instrument) (ψ : State) : 0 ≤ I.bornMass ψ := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons b bs ih =>
    change 0 ≤ normSq (b.kraus ψ) + Instrument.bornMass bs ψ
    exact add_nonneg (ApproximatePhase34.mass_nonneg _) ih

def SubUnital (I : Instrument) : Prop := ∀ φ, I.bornMass φ ≤ normSq φ

theorem subUnital_nil : SubUnital List.nil := fun φ => by
  simpa [Instrument.bornMass] using ApproximatePhase34.mass_nonneg φ

theorem subUnital_ite (c : Bool) (I : Instrument) (hI : SubUnital I) :
    SubUnital (if c then I else List.nil) := by
  cases c <;> [exact subUnital_nil; exact hI]

theorem normSq_list_sum_fourierBranch (dir : PhaseDir) (ws : List Wire) (prior : List Bool) (φ : State) :
    ((fourierOutcomes ws.length).map (fun bits => normSq (fourierBranch dir ws prior bits φ))).sum =
      normSq φ := by
  let idxs : List (Fin prior.length) := List.ofFn id
  let hist : Fin prior.length → Bool := fun i => prior[i.val]'i.isLt
  have hmap : idxs.map hist = prior := by
    apply List.ext_getElem (by simp [idxs])
    intro i hi _
    simp [idxs, hist]
  have hpres := AdaptiveCircuit.run_preservesBornMass _
    ((fourierProgram 1 dir ws prior.length idxs).instantiate_wellFormed (fun _ => false) hist
      (fourierProgram_wellFormed 1 dir ws prior.length idxs)) φ
  rw [fourierProgram_run, hmap, semiclassicalFourier_run] at hpres
  simpa only [Instrument.bornMass, List.map_map, Function.comp_def] using hpres

theorem normSq_list_sum_compileFourierBranch (y : Wire) (dir : PhaseDir) (ws : List Wire)
    (hy : y ∉ ws) (prior : List Bool) (φ : State) :
    ((fourierOutcomes ws.length).map (fun bits => normSq (compileFourierBranch y dir ws prior bits φ))).sum =
      normSq φ := by
  let idxs : List (Fin prior.length) := List.ofFn id
  let hist : Fin prior.length → Bool := fun i => prior[i.val]'i.isLt
  have hmap : idxs.map hist = prior := by
    apply List.ext_getElem (by simp [idxs])
    intro i hi _
    simp [idxs, hist]
  have hfresh : Fresh y (fourierProgram 1 dir ws prior.length idxs) := by
    apply LocalFour.fresh_of_not_mem_straightWires
    intro hm
    have hsub : ChallengeMigration.straightWires (fourierProgram 1 dir ws prior.length idxs) ⊆ ws :=
      LocalFour.straightWires_of_within _ _ (within_of_instantiate _ ws (fun r h =>
        fourierProgram_support 1 dir ws prior.length idxs r h ws (List.Subset.refl ws)))
    exact hy (hsub hm)
  have hwf := ConditionalCatalyst.compile_wellFormed y _ hfresh
    (fourierProgram_wellFormed 1 dir ws prior.length idxs)
  have hpres := AdaptiveCircuit.run_preservesBornMass _
    ((ConditionalCatalyst.compile y (fourierProgram 1 dir ws prior.length idxs)).instantiate_wellFormed (fun _ => false) hist hwf) φ
  rw [compile_fourierProgram_run, hmap] at hpres
  simpa only [Instrument.bornMass, List.map_map, Function.comp_def] using hpres


theorem normSq_add_ket (s : BasisState) (c : ℂ) (φ : State) (hφs : φ s = 0) :
    normSq (c • ket s + φ) = Complex.normSq c + normSq φ := by
  classical
  let S := (c • ket s).support ∪ φ.support
  have h1 : (c • ket s + φ).support ⊆ S := Finsupp.support_add
  have heq : ∑ u ∈ S, Complex.normSq ((c • ket s + φ) u) =
      ∑ u ∈ S, (Complex.normSq ((c • ket s) u) + Complex.normSq (φ u)) := by
    apply Finset.sum_congr rfl; intro u _
    rw [Finsupp.add_apply]
    by_cases hus : u = s
    · subst hus; simp [hφs]
    · simp [ket, hus]
  rw [ApproximatePhase34.mass_on (c • ket s + φ) S h1, heq, Finset.sum_add_distrib,
    ← ApproximatePhase34.mass_on (c • ket s) S Finset.subset_union_left,
    ← ApproximatePhase34.mass_on φ S Finset.subset_union_right, normSq_smul, normSq_ket, mul_one]

theorem lmapDomain_eval_zero_of_not_mem {f : BasisState → BasisState} (φ : State) (y : BasisState)
    (h : ∀ s ∈ φ.support, f s ≠ y) : (Finsupp.lmapDomain ℂ ℂ f φ) y = 0 := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht : t ∈ (Finsupp.single t c + g).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have hg : ∀ s ∈ g.support, f s ≠ y := fun s hs => h s (by
      have hst : s ≠ t := fun e => htg (e ▸ hs)
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hst, zero_add]
      exact Finsupp.mem_support_iff.mp hs)
    rw [map_add, Finsupp.add_apply, ih hg, add_zero]
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_eq_of_ne (Ne.symm (h t ht))]


theorem normSq_lmapDomain_injOn {f : BasisState → BasisState} (φ : State)
    (hf : Set.InjOn f (φ.support : Set BasisState)) :
    normSq (Finsupp.lmapDomain ℂ ℂ f φ) = normSq φ := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_mem : t ∈ (Finsupp.single t c + g).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have hg_sub : (g.support : Set BasisState) ⊆ ((Finsupp.single t c + g).support : Set BasisState) := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ hu)
      change u ∈ (Finsupp.single t c + g).support
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]
      exact Finsupp.mem_support_iff.mp hu
    have hket : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    have hlket : Finsupp.lmapDomain ℂ ℂ f (Finsupp.single t c) = c • ket (f t) := by
      rw [hket, map_smul, Mixed.lmap_ket']
    have hg0 : g t = 0 := Finsupp.notMem_support_iff.mp htg
    have hlg0 : (Finsupp.lmapDomain ℂ ℂ f g) (f t) = 0 :=
      lmapDomain_eval_zero_of_not_mem g (f t) (fun u hu he =>
        htg ((hf (hg_sub hu) ht_mem he) ▸ hu))
    rw [map_add, hlket, normSq_add_ket (f t) c _ hlg0, ih (hf.mono hg_sub), hket, normSq_add_ket t c g hg0]

/-! #### `ApproxCatWindow`, `taggedAxisApprox`, `selectedAxisDep`, and `axisBad` -/

structure ApproxCatWindow {n : Nat} (y : Wire) (read : ConstantBit n → Bool) where
  model : WindowModel read
  catPhys : Single.Window n
  pre : Circuit
  core : (start : Nat) → Straight n start (start + catPhys.count)
  prog_eq : ∀ start, catPhys.program start =
    (ConditionalCatalyst.compile y (literalProgram pre)).append (core start)
  pre_noY : y ∉ circuitWires pre
  pre_wf : CircuitWellFormed pre
  core_ideal : State →ₗ[ℂ] State
  ideal_eq : model.ideal = core_ideal.comp (Quantum.run pre)
  wires_eq : catPhys.wires = model.physical.wires
  noY : y ∉ model.physical.wires
  goodPred : BasisState → Prop
  catCoherent : ∀ start history,
    CatCoherent y ((core start).instantiate read history) core_ideal goodPred
  core_idealY : ∀ ψ, SupportedOn (fun s => s y = false) ψ →
    SupportedOn (fun s => s y = false) (core_ideal ψ)
  core_wf : ∀ start, (core start).WellFormed


def taggedAxisApprox {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (ApproxCatWindow y read) → (start : Nat) → (Fin start → Bool) → List (Fin start) →
      List (List Bool × InstrumentBranch)
  | [], _, history, prior => [(prior.map history, ⟨[], LinearMap.id⟩)]
  | w :: ws, start, history, prior =>
      (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
        (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (taggedAxisApprox ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)).map
            (fun b => (b.1, (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq b.2))))

def selectedAxisDep {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (physTerm : List Bool → List Bool → Instrument) : Instrument :=
  (taggedAxisApprox ws start history prior).flatMap (fun a => (physTerm a.2.history a.1).map a.2.seq)

def taggedTwoAxesApprox {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool) :
    List ((List Bool × List Bool) × InstrumentBranch) :=
  (taggedAxisApprox left start history List.nil).flatMap (fun l =>
    (taggedAxisApprox right (start + Single.axisCount (left.map ApproxCatWindow.catPhys))
      (Single.historyAfter _ history l.2.history) List.nil).map (fun r => ((l.1, r.1), l.2.seq r.2)))

def selectedTwoAxesApprox {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument) : Instrument :=
  (taggedTwoAxesApprox left right start history).flatMap (fun a => (terminal a.1.1 a.1.2).map a.2.seq)

def physicalAxesApprox {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool) : Instrument :=
  (((axisCat y (left.map ApproxCatWindow.catPhys) start List.nil).append
    (axisCat y (right.map ApproxCatWindow.catPhys) (start + Single.axisCount (left.map ApproxCatWindow.catPhys))
      List.nil)).instantiate read history).run

theorem axisCat_run_taggedApprox {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) :
    ((axisCat y (ws.map ApproxCatWindow.catPhys) start prior).instantiate read history).run =
      (taggedAxisApprox ws start history prior).map Prod.snd := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, axisCat, castFinish_instantiate]
    rw [append_run_history]
    simp only [taggedAxisApprox, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro a _
    rw [append_run_history]
    simp only [castFinish_instantiate]
    rw [compile_fourierProgram_run, bankPrior_map]
    simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro bits _
    rw [ih]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left; intro x _
    rcases a with ⟨ah, ak⟩; rcases x with ⟨xt, xh, xk⟩
    simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]

theorem taggedAxisApprox_transcript {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ taggedAxisApprox ws start history prior) :
    ∃ bits, Transcript (ws.map (fun w => (w.catPhys.count, w.catPhys.wires.length)))
        tagged.2.history bits ∧ tagged.1 = bits.reverse ++ prior.map history := by
  induction ws generalizing start tagged with
  | nil =>
    simp only [taggedAxisApprox, List.mem_singleton] at ht
    subst tagged
    exact ⟨[], Transcript.nil, rfl⟩
  | cons w ws ih =>
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨bits, hb, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hbt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨out, htrans, htag⟩ := ih _ _ _ b hbt
    have hla : a.history.length = w.catPhys.count := by
      have h := straight_history_length _ read history a ha; omega
    have hlb := (fourierOutcomes_mem _ _).mp hb
    refine ⟨bits ++ out, ?_, ?_⟩
    · simpa only [List.map_cons, InstrumentBranch.seq, List.append_assoc] using
        Transcript.cons w.catPhys.count w.catPhys.wires.length _ a.history bits b.2.history out hla hlb htrans
    · rw [htag, nextPrior_map _ _ _ _ _ _ hla hlb]
      simp only [List.reverse_append, List.append_assoc]

theorem taggedAxisApprox_readWord {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ taggedAxisApprox ws start history List.nil) (after : List Bool) :
    ShorECDLP.Challenge.readWord (List.ofFn history ++ tagged.2.history ++ after)
      (Single.axisPositions (ws.map ApproxCatWindow.catPhys) start) =
        some (fourierWordLSB tagged.1.reverse) := by
  obtain ⟨bits, htrans, htag⟩ := taggedAxisApprox_transcript ws start history List.nil tagged ht
  rw [htag]
  simpa only [List.map_nil, List.append_nil, List.reverse_reverse, List.length_ofFn,
    Single.axisPositions, List.map_map, Function.comp_def] using htrans.readWord (List.ofFn history) after

theorem taggedAxisApprox_history_length {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ taggedAxisApprox ws start history prior) :
    tagged.2.history.length = Single.axisCount (ws.map ApproxCatWindow.catPhys) := by
  have hb : tagged.2 ∈ ((axisCat y (ws.map ApproxCatWindow.catPhys) start prior).instantiate read history).run := by
    rw [axisCat_run_taggedApprox]
    exact List.mem_map.mpr ⟨tagged, ht, rfl⟩
  have h := straight_history_length _ read history tagged.2 hb
  omega

theorem twoAxesApprox_run_tagged {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool) :
    physicalAxesApprox left right start history =
      (taggedTwoAxesApprox left right start history).map Prod.snd := by
  unfold physicalAxesApprox
  rw [append_run_history, axisCat_run_taggedApprox]
  simp only [taggedTwoAxesApprox, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr; intro a _
  rw [axisCat_run_taggedApprox]
  simp only [List.map_map, Function.comp_def]

theorem selectedTwoAxesApprox_fixed_filter {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (ApproxCatWindow y read)) (J : Instrument) (accept : Nat → Nat → Bool) :
    selectedTwoAxesApprox left right 0 Fin.elim0 (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil) =
      ((physicalAxesApprox left right 0 Fin.elim0).seq J).filter (fun b =>
        pairAccept (Single.axisPositions (left.map ApproxCatWindow.catPhys) 0)
          (Single.axisPositions (right.map ApproxCatWindow.catPhys)
            (Single.axisCount (left.map ApproxCatWindow.catPhys))) accept b.history) := by
  have hconst : selectedTwoAxesApprox left right 0 Fin.elim0 (fun _ _ => J) =
      (physicalAxesApprox left right 0 Fin.elim0).seq J := by
    rw [twoAxesApprox_run_tagged]
    simp only [selectedTwoAxesApprox, Instrument.seq, List.flatMap_map]
  rw [← hconst, selectedTwoAxesApprox, selectedTwoAxesApprox, List.filter_flatMap]
  apply List.flatMap_congr; intro a ha
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  have hp (b : InstrumentBranch) :
      pairAccept (Single.axisPositions (left.map ApproxCatWindow.catPhys) 0)
        (Single.axisPositions (right.map ApproxCatWindow.catPhys)
          (Single.axisCount (left.map ApproxCatWindow.catPhys)))
        accept ((l.2.seq r.2).seq b).history =
          accept (fourierWordLSB l.1.reverse) (fourierWordLSB r.1.reverse) := by
    have hleft := taggedAxisApprox_readWord left 0 Fin.elim0 l hl (r.2.history ++ b.history)
    have hright := taggedAxisApprox_readWord right _ _ r hr b.history
    have hlen := taggedAxisApprox_history_length left 0 Fin.elim0 List.nil l hl
    rw [historyAfter_list Fin.elim0 l.2.history (by omega)] at hright
    simp only [List.ofFn_zero, List.nil_append, Nat.zero_add, InstrumentBranch.seq, List.append_assoc] at hleft hright ⊢
    simp only [pairAccept, hleft, hright, Option.bind_some, Option.map_some, Option.getD_some]
  rw [List.filter_map]
  simp only [Function.comp_def, hp]
  split <;> simp_all

theorem selectedTwoAxesApprox_expand {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument) :
    selectedTwoAxesApprox left right start history terminal =
      selectedAxisDep left start history List.nil (fun lHist lhs =>
        selectedAxisDep right (start + Single.axisCount (left.map ApproxCatWindow.catPhys))
          (Single.historyAfter _ history lHist) List.nil (fun _ rhs => terminal lhs rhs)) := by
  simp only [selectedTwoAxesApprox, taggedTwoAxesApprox, selectedAxisDep, List.flatMap_assoc,
    List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr; intro l _
  apply List.flatMap_congr; intro r _
  apply List.map_congr_left; intro b _
  rcases l with ⟨lt, lh, lk⟩; rcases r with ⟨rt, rh, rk⟩; rcases b with ⟨bh, bk⟩
  simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]

theorem selectedAxisDep_cons_mass {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (w : ApproxCatWindow y read) (ws : List (ApproxCatWindow y read)) (start : Nat)
    (history : Fin start → Bool) (prior : List (Fin start))
    (physTerm : List Bool → List Bool → Instrument) (ψ : State) :
    (selectedAxisDep (w :: ws) start history prior physTerm).bornMass ψ =
      (((w.core start).instantiate read history).run.map (fun a =>
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
            (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Quantum.run (compileCircuit y w.pre)
                (Quantum.run (w.catPhys.wires.reverse.map Gate.H) ψ)))))).sum)).sum := by
  have hcons : selectedAxisDep (w :: ws) start history prior physTerm =
      (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
        (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).map
            (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) := by
    simp only [selectedAxisDep, taggedAxisApprox, List.flatMap_assoc, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro a _
    apply List.flatMap_congr; intro bits _
    apply List.flatMap_congr; intro b _
    apply List.map_congr_left; intro c _
    rcases a with ⟨ah, ak⟩; rcases b with ⟨tag, bh, bk⟩; rcases c with ⟨ch, ck⟩
    simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]
  have hprog_run : ((w.catPhys.program start).instantiate read history).run =
      ((w.core start).instantiate read history).run.map
        (fun a => ({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a) := by
    rw [w.prog_eq start, Single.append_run_history, CatAxis.compile_literalProgram_eq]
    have hlit_eq : ∀ (gs : Circuit), AndGadget.literals gs (.done : Straight n start start) = literalProgram gs := by
      intro gs; induction gs with
      | nil => rfl
      | cons g gs ih =>
        change Straight.gate (.literal g) (AndGadget.literals gs (.done : Straight n start start)) =
          Straight.gate (.literal g) (literalProgram gs)
        rw [ih]
    have hlit : ((AndGadget.literals (compileCircuit y w.pre) (.done : Straight n start start)).instantiate read history).run =
        [{ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) }] := by
      rw [hlit_eq, ChallengeMigration.literalProgram_run]
      change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (compileCircuit y w.pre)) }] : Instrument) = _
      simp
    rw [hlit]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hhist0 : Single.historyAfter start history List.nil = history := by
      funext i; simp [Single.historyAfter, List.ofFn_getElem]
    rw [hhist0]
  rw [hcons, prepare_run, hprog_run]
  simp only [flat_mass, prefixed_mass, List.flatMap_map, List.map_map, Function.comp_def,
    InstrumentBranch.seq, LinearMap.comp_apply, List.nil_append]

theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → ℝ) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem selectedAxisDep_subUnital {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (physTerm : List Bool → List Bool → Instrument)
    (hterm : ∀ h tag, SubUnital (physTerm h tag)) :
    SubUnital (selectedAxisDep ws start history prior physTerm) := by
  induction ws generalizing start physTerm with
  | nil =>
    intro φ
    simp only [selectedAxisDep, taggedAxisApprox, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [prefixed_mass ⟨[], LinearMap.id⟩ _ φ]
    exact hterm _ _ φ
  | cons w ws ih =>
    intro φ
    rw [selectedAxisDep_cons_mass]
    have h1 : ∀ a ∈ ((w.core start).instantiate read history).run,
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
            (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Quantum.run (compileCircuit y w.pre)
                (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ)))))).sum ≤
          normSq (a.kraus (Quantum.run (compileCircuit y w.pre)
            (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ))) := by
      intro a _
      have hle : ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
            (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Quantum.run (compileCircuit y w.pre)
                (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ)))))).sum ≤
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            normSq (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Quantum.run (compileCircuit y w.pre)
                (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ)))))).sum := by
        apply list_sum_map_le; intro bits _
        exact ih _ _ _ (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)
          (fun hRest tag => hterm _ tag) _
      refine hle.trans_eq ?_
      exact normSq_list_sum_compileFourierBranch y .inverse w.catPhys.wires
        (w.wires_eq ▸ w.noY) (prior.map history) _
    have h2 : (((w.core start).instantiate read history).run.map (fun a =>
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
            let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
            (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
              (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (a.kraus (Quantum.run (compileCircuit y w.pre)
                  (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ)))))).sum)).sum ≤
        (((w.core start).instantiate read history).run.map (fun a =>
          normSq (a.kraus (Quantum.run (compileCircuit y w.pre)
            (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ))))).sum :=
      list_sum_map_le _ _ _ h1
    refine h2.trans_eq ?_
    change (((w.core start).instantiate read history).run).bornMass _ = normSq φ
    rw [AdaptiveCircuit.run_preservesBornMass _ ((w.core start).instantiate_wellFormed read history (w.core_wf start))]
    have hpre_wf : CircuitWellFormed (compileCircuit y w.pre) := by
      have hgen : ∀ (gs : Circuit), (AndGadget.literals gs (.done : Straight n start start)).WellFormed →
          CircuitWellFormed gs := by
        intro gs; induction gs with
        | nil => intro _ g hg; cases hg
        | cons g gs ihg =>
          intro hwf x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hwf.1
          · exact ihg hwf.2 x hx
      apply hgen
      rw [← CatAxis.compile_literalProgram_eq]
      apply ConditionalCatalyst.compile_wellFormed y _ _ (literalProgram_wellFormed w.pre w.pre_wf)
      apply LocalFour.fresh_of_not_mem_straightWires
      intro hm
      exact w.pre_noY (Schedule26Bridge.literalProgram_straightWires w.pre hm)
    rw [Quantum.run_preservesNormSq _ hpre_wf]
    exact Quantum.run_preservesNormSq _ (fun g hg => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg; trivial) φ

def axisBad {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (ApproxCatWindow y read) → List Bool → (List Bool → State → ℝ) → State → ℝ
  | [], prior, baseBad, ψ => baseBad prior ψ
  | w :: ws, prior, baseBad, ψ =>
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
      normSq (restrictState (fun s => ¬ w.goodPred s) χ) +
        ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
          axisBad ws (bits.reverse ++ prior) baseBad (w.model.step prior bits ψ))).sum


private theorem list_sum_map_mul_left {α : Type} (xs : List α) (r : ℝ) (f : α → ℝ) :
    (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]



private theorem bornMass_smul_real (I : Instrument) (c : ℂ) (ψ : State) :
    I.bornMass (c • ψ) = Complex.normSq c * I.bornMass ψ := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons b bs ih =>
    change normSq (b.kraus (c • ψ)) + Instrument.bornMass bs (c • ψ) =
      Complex.normSq c * (normSq (b.kraus ψ) + Instrument.bornMass bs ψ)
    rw [map_smul, normSq_smul, ih]; ring



private theorem list_sum_forall2_normSq_ge {α : Type} (xs : List α) (cs : List ℂ) (f : α → ℝ) (R : ℝ)
    {P : α → ℂ → Prop} (hal : List.Forall₂ P xs cs)
    (hf : ∀ a ∈ xs, ∀ c, P a c → f a ≤ Complex.normSq c * R)
    (hmass : (cs.map Complex.normSq).sum = 1) :
    (xs.map f).sum ≤ R := by
  have h : (xs.map f).sum ≤ (cs.map Complex.normSq).sum * R := by
    clear hmass
    induction hal with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (hf _ List.mem_cons_self _ hd)
        (ih (fun a ha c hp => hf a (List.mem_cons_of_mem _ ha) c hp))
  rwa [hmass, one_mul] at h




/-! ### Wave 11 Minkowski `ℓ^2` `ApproxCat` propagation (`axisSqrtErr`, `selectedAxisDep_sqrt_upper`) -/

theorem instrument_sqrt_add (I : Instrument) (a b : State) :
    Real.sqrt (I.bornMass (a + b)) ≤ Real.sqrt (I.bornMass a) + Real.sqrt (I.bornMass b) :=
  Trim18.sqrt_le_add_of_eps _ _ _
    (instrument_bornMass_nonneg I (a + b))
    (instrument_bornMass_nonneg I a)
    (instrument_bornMass_nonneg I b)
    (fun eps heps => by
      have h := instrument_mass_upper I a b eps heps
      have hm := mul_le_mul_of_nonneg_left h heps.le
      refine hm.trans_eq ?_
      field_simp [heps.ne']; ring)

theorem list_sqrt_sum_sq_add {α : Type} (xs : List α) (f g : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) (hg : ∀ x ∈ xs, 0 ≤ g x) :
    Real.sqrt ((xs.map (fun x => (f x + g x) ^ 2)).sum) ≤
      Real.sqrt ((xs.map (fun x => (f x) ^ 2)).sum) +
      Real.sqrt ((xs.map (fun x => (g x) ^ 2)).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hfx : 0 ≤ f x := hf x List.mem_cons_self
    have hgx : 0 ≤ g x := hg x List.mem_cons_self
    have hih := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (fun y hy => hg y (List.mem_cons_of_mem _ hy))
    have hsf : 0 ≤ (xs.map (fun y => (f y) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hsg : 0 ≤ (xs.map (fun y => (g y) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hss : 0 ≤ (xs.map (fun y => (f y + g y) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hsq_tail : (xs.map (fun y => (f y + g y) ^ 2)).sum ≤
        (Real.sqrt ((xs.map (fun y => (f y) ^ 2)).sum) + Real.sqrt ((xs.map (fun y => (g y) ^ 2)).sum)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hih 2
      rwa [Real.sq_sqrt hss] at this
    have h1 : Real.sqrt ((f x + g x) ^ 2 + (xs.map (fun y => (f y + g y) ^ 2)).sum) ≤
        Real.sqrt ((f x + g x) ^ 2 + (Real.sqrt ((xs.map (fun y => (f y) ^ 2)).sum) +
          Real.sqrt ((xs.map (fun y => (g y) ^ 2)).sum)) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add le_rfl hsq_tail)
    have h2 := Trim18.sqrt_sum_sq_add_two (f x) (Real.sqrt ((xs.map (fun y => (f y) ^ 2)).sum))
      (g x) (Real.sqrt ((xs.map (fun y => (g y) ^ 2)).sum))
      hfx (Real.sqrt_nonneg _) hgx (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hsf, Real.sq_sqrt hsg] at h2
    exact h1.trans h2

def axisSqrtErr {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (ApproxCatWindow y read) → List Bool → (List Bool → State → ℝ) → State → ℝ
  | List.nil, prior, baseErr, ψ => baseErr prior ψ
  | w :: ws, prior, baseErr, ψ =>
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
      2 * Real.sqrt (normSq (restrictState (fun s => ¬ w.goodPred s) χ)) +
      Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
        (axisSqrtErr ws (bits.reverse ++ prior) baseErr (w.model.step prior bits ψ)) ^ 2)).sum)

theorem axisSqrtErr_nonneg {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (prior : List Bool) (baseErr : List Bool → State → ℝ)
    (hbase : ∀ pr φ, 0 ≤ baseErr pr φ) (ψ : State) :
    0 ≤ axisSqrtErr ws prior baseErr ψ := by
  cases ws with
  | nil => exact hbase prior ψ
  | cons w ws =>
    dsimp only [axisSqrtErr]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem list_sqrt_axisSqrtErr_cons {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (w : ApproxCatWindow y read) (ws : List (ApproxCatWindow y read))
    (baseErr : List Bool → State → ℝ) (S : List (List Bool × State)) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (w :: ws) x.1 baseErr x.2) ^ 2)).sum) ≤
      2 * Real.sqrt ((S.map (fun x =>
        normSq (restrictState (fun s => ¬ w.goodPred s)
          (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2))))).sum) +
      Real.sqrt ((S.map (fun x =>
        ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
          (axisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum)).sum) := by
  dsimp only [axisSqrtErr]
  have h := list_sqrt_sum_sq_add S
    (fun x => 2 * Real.sqrt (normSq (restrictState (fun s => ¬ w.goodPred s)
      (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)))))
    (fun x => Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
      (axisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum))
    (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (fun _ _ => Real.sqrt_nonneg _)
  have hf_eq : (S.map (fun x => (2 * Real.sqrt (normSq (restrictState (fun s => ¬ w.goodPred s)
      (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2))))) ^ 2)).sum =
      4 * (S.map (fun x => normSq (restrictState (fun s => ¬ w.goodPred s)
      (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2))))).sum := by
    rw [← list_sum_map_mul_left]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    rw [mul_pow, Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)]; norm_num
  have hg_eq : (S.map (fun x => (Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
      (axisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum)) ^ 2)).sum =
      (S.map (fun x => ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
      (axisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    exact Real.sq_sqrt (List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _))
  rw [hf_eq, hg_eq, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  exact h

/-- Zero-overhead Minkowski `ℓ^2` upper bound on physical event mass across any `ApproxCatWindow` list. -/
theorem selectedAxisDep_sqrt_upper {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (ApproxCatWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start))
    (physTerm : List Bool → List Bool → Instrument) (idealTerm : List Bool → Instrument)
    (baseErr : List Bool → State → ℝ) (hbase_nn : ∀ pr φ, 0 ≤ baseErr pr φ)
    (Inv : State → Prop)
    (hstep_inv : ∀ w ∈ ws, ∀ pr bits φ, Inv φ → Inv (w.model.step pr bits φ))
    (hbad_iso : ∀ w ∈ ws, ∀ φ, Inv φ →
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ)
      normSq (w.core_ideal (restrictState (fun s => ¬ w.goodPred s) χ)) ≤
        normSq (restrictState (fun s => ¬ w.goodPred s) χ))
    (hphys_sub : ∀ h tag, SubUnital (physTerm h tag))
    (hterm : ∀ h tag φ, Inv φ → SupportedOn (fun s => s y = false) φ →
      Real.sqrt ((physTerm h tag).bornMass (Prep y φ)) ≤
        Real.sqrt ((idealTerm tag).bornMass φ) + baseErr tag φ)
    (ψ : State) (hψ_inv : Inv ψ) (hψY : SupportedOn (fun s => s y = false) ψ) :
    Real.sqrt ((selectedAxisDep ws start history prior physTerm).bornMass (Prep y ψ)) ≤
      Real.sqrt ((idealAxis (ws.map ApproxCatWindow.model) (prior.map history) idealTerm).bornMass ψ) +
      axisSqrtErr ws (prior.map history) baseErr ψ := by
  induction ws generalizing start physTerm ψ with
  | nil =>
    simp only [List.map_nil, idealAxis, selectedAxisDep, taggedAxisApprox,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, axisSqrtErr]
    rw [prefixed_mass ⟨[], LinearMap.id⟩ _ (Prep y ψ)]
    exact hterm List.nil (prior.map history) ψ hψ_inv hψY
  | cons w ws ih =>
    have hH_nw : y ∉ circuitWires (w.model.physical.wires.reverse.map Gate.H) := by
      intro hm
      simp only [circuitWires, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨g, ⟨v, hv, rfl⟩, hwg⟩ := hm
      simp only [gateWires, List.mem_singleton] at hwg
      exact w.noY (List.mem_reverse.mp (hwg ▸ hv))
    let χ : State := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
    let χ_good : State := restrictState w.goodPred χ
    let χ_bad : State := restrictState (fun s => ¬ w.goodPred s) χ
    have hχ_split : χ = χ_good + χ_bad := (restrictState_add_compl w.goodPred χ).symm
    have hχY : SupportedOn (fun s => s y = false) χ :=
      LocalFour.circuit_frame y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hH_nw ψ hψY)
    have hgoodY : SupportedOn (fun s => s y = false) χ_good :=
      restrictState_preserves w.goodPred _ χ hχY
    have hgood_sup : SupportedOn w.goodPred χ_good := restrictState_supportedOn w.goodPred χ
    have hpreH_prep : Quantum.run (compileCircuit y w.pre)
        (Quantum.run (w.catPhys.wires.reverse.map Gate.H) (Prep y ψ)) = Prep y χ := by
      rw [w.wires_eq, prep_circuit y _ hH_nw ψ,
        compileCircuit_prep y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hH_nw ψ hψY)]
    obtain ⟨cs, hal, hmass⟩ := w.catCoherent start history
    let tailPhys (a : InstrumentBranch) (bits : List Bool) : Instrument :=
      let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
      let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
      selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
        (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)
    let stepPhys : Instrument :=
      (((w.core start).instantiate read history).run).flatMap (fun a =>
        (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          (tailPhys a bits).map
            (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq))
    have hstepPhys_mass (φ : State) :
        stepPhys.bornMass φ =
          (((w.core start).instantiate read history).run.map (fun a =>
            ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
              (tailPhys a bits).bornMass
                (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                  (a.kraus φ)))).sum)).sum := by
      simp only [stepPhys, flat_mass, prefixed_mass, List.flatMap_map, List.map_map,
        Function.comp_def, InstrumentBranch.seq, LinearMap.comp_apply]
    have hstepPhys_eq : (selectedAxisDep (w :: ws) start history prior physTerm).bornMass (Prep y ψ) =
        stepPhys.bornMass (Prep y χ) := by
      rw [selectedAxisDep_cons_mass, hstepPhys_mass, hpreH_prep]
    have hstepPhys_sub : SubUnital stepPhys := by
      intro φ
      rw [hstepPhys_mass]
      have h1 : ∀ a ∈ ((w.core start).instantiate read history).run,
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            (tailPhys a bits).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (a.kraus φ)))).sum ≤ normSq (a.kraus φ) := by
        intro a _
        have hle : ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            (tailPhys a bits).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (a.kraus φ)))).sum ≤
            ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
              normSq (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (a.kraus φ)))).sum :=
          list_sum_map_le _ _ _ (fun bits _ =>
            selectedAxisDep_subUnital ws _ _ _ _ (fun _ tag => hphys_sub _ tag) _)
        exact hle.trans_eq (normSq_list_sum_compileFourierBranch y .inverse w.catPhys.wires
          (w.wires_eq ▸ w.noY) (prior.map history) _)
      exact (list_sum_map_le _ _ _ h1).trans_eq
        (AdaptiveCircuit.run_preservesBornMass _ ((w.core start).instantiate_wellFormed read history (w.core_wf start)) φ)
    have hfull_to_good : Real.sqrt (stepPhys.bornMass (Prep y χ)) ≤
        Real.sqrt (stepPhys.bornMass (Prep y χ_good)) + Real.sqrt (normSq χ_bad) := by
      rw [hχ_split, map_add]
      have hu := instrument_sqrt_add stepPhys (Prep y χ_good) (Prep y χ_bad)
      have hsub := Real.sqrt_le_sqrt (hstepPhys_sub (Prep y χ_bad))
      rw [LocalFour.normSq_prep] at hsub
      linarith
    let fI : List Bool → ℝ := fun bits =>
      Real.sqrt ((idealAxis (ws.map ApproxCatWindow.model) (bits.reverse ++ prior.map history) idealTerm).bornMass
        (w.model.step (prior.map history) bits ψ))
    let fE : List Bool → ℝ := fun bits =>
      axisSqrtErr ws (bits.reverse ++ prior.map history) baseErr (w.model.step (prior.map history) bits ψ)
    let fB : List Bool → ℝ := fun bits =>
      Real.sqrt (normSq (fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_bad)))
    have hgood_sq : stepPhys.bornMass (Prep y χ_good) ≤
        ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits + fE bits + fB bits) ^ 2)).sum := by
      have hper_a : ∀ a ∈ ((w.core start).instantiate read history).run, ∀ c : ℂ,
          (∀ s, w.goodPred s → a.kraus (Prep y (ket s)) = c • Prep y (w.core_ideal (ket s))) →
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            (tailPhys a bits).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (a.kraus (Prep y χ_good))))).sum ≤
          Complex.normSq c *
            ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits + fE bits + fB bits) ^ 2)).sum := by
        intro a ha_mem c ha
        have ha_len : a.history.length = w.catPhys.count := by
          have h := straight_history_length _ read history a ha_mem; omega
        have ha_good : a.kraus (Prep y χ_good) = c • Prep y (w.core_ideal χ_good) :=
          catBranch_on_supported ha χ_good hgood_sup
        have hper_bits : ∀ bits ∈ fourierOutcomes w.model.physical.wires.length,
            (tailPhys a bits).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (a.kraus (Prep y χ_good))) ≤
            Complex.normSq c * (fI bits + fE bits + fB bits) ^ 2 := by
          intro bits hb
          let φ_full := w.model.step (prior.map history) bits ψ
          let φ_good := fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_good)
          let φ_bad := fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_bad)
          have hφ_eq : φ_full = φ_good + φ_bad := by
            change fourierBranch .inverse w.model.physical.wires (prior.map history) bits
                (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)) = _
            rw [w.ideal_eq]; change fourierBranch _ _ _ _ (w.core_ideal χ) = _
            rw [hχ_split, map_add, map_add]
          have hφY : SupportedOn (fun s => s y = false) φ_full := by
            have h1 := compileFourierBranch_prep y .inverse w.model.physical.wires w.noY
              (prior.map history) bits (w.core_ideal χ) (w.core_idealY χ hχY)
            change SupportedOn _ (fourierBranch _ _ _ _ (w.model.ideal _))
            rw [w.ideal_eq]; exact h1.2
          have hih := ih (start + w.catPhys.count + w.catPhys.wires.length)
            (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
              (Single.historyAfter (start + w.catPhys.count) history a.history) bits)
            (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)
            (fun v hv => hstep_inv v (List.mem_cons_of_mem _ hv))
            (fun v hv => hbad_iso v (List.mem_cons_of_mem _ hv))
            (fun _ tag => hphys_sub _ tag)
            (fun _ tag => hterm _ tag)
            φ_full (hstep_inv w List.mem_cons_self _ bits ψ hψ_inv) hφY
          have hnp : (nextPrior w.catPhys.count w.catPhys.wires.length prior).map
              (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
                (Single.historyAfter (start + w.catPhys.count) history a.history) bits) =
              bits.reverse ++ prior.map history :=
            nextPrior_map _ _ _ _ _ _ ha_len (w.wires_eq ▸ (fourierOutcomes_mem _ _).mp hb)
          rw [hnp] at hih
          have hsplit_good : Real.sqrt ((tailPhys a bits).bornMass (Prep y φ_good)) ≤
              Real.sqrt ((tailPhys a bits).bornMass (Prep y φ_full)) + fB bits := by
            have hgs : φ_good = φ_full + (-φ_bad) := by rw [hφ_eq]; abel
            rw [hgs, map_add, map_neg]
            have hu := instrument_sqrt_add (tailPhys a bits) (Prep y φ_full) (-(Prep y φ_bad))
            rw [instrument_mass_neg] at hu
            have hsub_mass : (tailPhys a bits).bornMass (Prep y φ_bad) ≤ normSq (Prep y φ_bad) :=
              selectedAxisDep_subUnital ws _ _ _ _ (fun _ tag => hphys_sub _ tag) (Prep y φ_bad)
            have hsub := Real.sqrt_le_sqrt hsub_mass
            rw [LocalFour.normSq_prep] at hsub
            exact hu.trans (add_le_add le_rfl hsub)
          have hsqrt_le : Real.sqrt ((tailPhys a bits).bornMass (Prep y φ_good)) ≤ fI bits + fE bits + fB bits := by
            linarith
          have hmass_le : (tailPhys a bits).bornMass (Prep y φ_good) ≤ (fI bits + fE bits + fB bits) ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
            rwa [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at this
          have hcfb : compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Prep y χ_good)) = c • Prep y φ_good := by
            rw [ha_good, map_smul, w.wires_eq]
            have hfb := compileFourierBranch_prep y .inverse w.model.physical.wires w.noY
              (prior.map history) bits (w.core_ideal χ_good) (w.core_idealY χ_good hgoodY)
            rw [hfb.1]
          rw [hcfb, bornMass_smul_real]
          exact mul_le_mul_of_nonneg_left hmass_le (Complex.normSq_nonneg c)
        have hs := list_sum_map_le _ _ _ hper_bits
        rw [list_sum_map_mul_left] at hs
        rw [congrArg (fun l => fourierOutcomes l.length) w.wires_eq]
        exact hs
      rw [hstepPhys_mass]
      exact list_sum_forall2_normSq_ge _ cs _ _ hal hper_a hmass
    have hgood_sqrt : Real.sqrt (stepPhys.bornMass (Prep y χ_good)) ≤
        Real.sqrt ((idealAxis ((w :: ws).map ApproxCatWindow.model) (prior.map history) idealTerm).bornMass ψ) +
        Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fE bits) ^ 2)).sum) +
        Real.sqrt (normSq χ_bad) := by
      have hs1 := Real.sqrt_le_sqrt hgood_sq
      have hm1 := list_sqrt_sum_sq_add (fourierOutcomes w.model.physical.wires.length)
        (fun bits => fI bits + fE bits) fB
        (fun bits _ => add_nonneg (Real.sqrt_nonneg _) (axisSqrtErr_nonneg ws _ baseErr hbase_nn _))
        (fun _ _ => Real.sqrt_nonneg _)
      have hm2 := list_sqrt_sum_sq_add (fourierOutcomes w.model.physical.wires.length) fI fE
        (fun _ _ => Real.sqrt_nonneg _)
        (fun bits _ => axisSqrtErr_nonneg ws _ baseErr hbase_nn _)
      have hI_eq : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits) ^ 2)).sum =
          (idealAxis ((w :: ws).map ApproxCatWindow.model) (prior.map history) idealTerm).bornMass ψ := by
        simp only [List.map_cons, idealAxis_cons_mass]
        apply congrArg List.sum; apply List.map_congr_left; intro bits _
        exact Real.sq_sqrt (instrument_bornMass_nonneg _ _)
      have hB_le : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fB bits) ^ 2)).sum ≤ normSq χ_bad := by
        have heq : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fB bits) ^ 2)).sum =
            ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
              normSq (fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_bad)))).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro bits _
          exact Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)
        rw [heq, normSq_list_sum_fourierBranch]
        exact hbad_iso w List.mem_cons_self ψ hψ_inv
      have hB_sqrt : Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fB bits) ^ 2)).sum) ≤
          Real.sqrt (normSq χ_bad) := Real.sqrt_le_sqrt hB_le
      rw [hI_eq] at hm2
      linarith
    rw [hstepPhys_eq]
    dsimp only [axisSqrtErr]
    linarith

/-- Exact head step (`χ_bad = 0`, zero loss, Minkowski `ℓ^2`): used for `first20ApproxWin`. -/
theorem selectedAxisDep_cons_exact_sqrt {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (w : ApproxCatWindow y read) (ws : List (ApproxCatWindow y read))
    (start : Nat) (history : Fin start → Bool) (prior : List (Fin start))
    (physTerm : List Bool → List Bool → Instrument) (idealTerm : List Bool → Instrument)
    (tailErr : List Bool → ℝ) (htail_nn : ∀ bits, 0 ≤ tailErr bits)
    (ψ : State) (hψY : SupportedOn (fun s => s y = false) ψ)
    (hgood : SupportedOn w.goodPred
      (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)))
    (htail : ∀ (a : InstrumentBranch) (bits : List Bool),
      a ∈ ((w.core start).instantiate read history).run →
      bits ∈ fourierOutcomes w.model.physical.wires.length →
      let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
      let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
      Real.sqrt ((selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
        (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
          (Prep y (w.model.step (prior.map history) bits ψ))) ≤
      Real.sqrt ((idealAxis (ws.map ApproxCatWindow.model) (bits.reverse ++ prior.map history) idealTerm).bornMass
        (w.model.step (prior.map history) bits ψ)) + tailErr bits) :
    Real.sqrt ((selectedAxisDep (w :: ws) start history prior physTerm).bornMass (Prep y ψ)) ≤
      Real.sqrt ((idealAxis ((w :: ws).map ApproxCatWindow.model) (prior.map history) idealTerm).bornMass ψ) +
      Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits => (tailErr bits) ^ 2)).sum) := by
  have hH_nw : y ∉ circuitWires (w.model.physical.wires.reverse.map Gate.H) := by
    intro hm
    simp only [circuitWires, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨g, ⟨v, hv, rfl⟩, hwg⟩ := hm
    simp only [gateWires, List.mem_singleton] at hwg
    exact w.noY (List.mem_reverse.mp (hwg ▸ hv))
  let χ : State := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
  have hχY : SupportedOn (fun s => s y = false) χ :=
    LocalFour.circuit_frame y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hH_nw ψ hψY)
  have hpreH_prep : Quantum.run (compileCircuit y w.pre)
      (Quantum.run (w.catPhys.wires.reverse.map Gate.H) (Prep y ψ)) = Prep y χ := by
    rw [w.wires_eq, prep_circuit y _ hH_nw ψ,
      compileCircuit_prep y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hH_nw ψ hψY)]
  obtain ⟨cs, hal, hmass⟩ := w.catCoherent start history
  let fI : List Bool → ℝ := fun bits =>
    Real.sqrt ((idealAxis (ws.map ApproxCatWindow.model) (bits.reverse ++ prior.map history) idealTerm).bornMass
      (w.model.step (prior.map history) bits ψ))
  have hsq : (selectedAxisDep (w :: ws) start history prior physTerm).bornMass (Prep y ψ) ≤
      ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits + tailErr bits) ^ 2)).sum := by
    rw [selectedAxisDep_cons_mass, hpreH_prep]
    have hper_a : ∀ a ∈ ((w.core start).instantiate read history).run, ∀ c : ℂ,
        (∀ s, w.goodPred s → a.kraus (Prep y (ket s)) = c • Prep y (w.core_ideal (ket s))) →
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
            (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
              (a.kraus (Prep y χ))))).sum ≤
        Complex.normSq c *
          ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits + tailErr bits) ^ 2)).sum := by
      intro a ha_mem c ha
      have ha_χ : a.kraus (Prep y χ) = c • Prep y (w.core_ideal χ) := catBranch_on_supported ha χ hgood
      have hper_bits : ∀ bits ∈ fourierOutcomes w.model.physical.wires.length,
          (let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
           let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
           (selectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
             (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).bornMass
             (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
               (a.kraus (Prep y χ)))) ≤
          Complex.normSq c * (fI bits + tailErr bits) ^ 2 := by
        intro bits hb
        have hfb := compileFourierBranch_prep y .inverse w.model.physical.wires w.noY
          (prior.map history) bits (w.core_ideal χ) (w.core_idealY χ hχY)
        have hcfb : compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus (Prep y χ)) =
            c • Prep y (w.model.step (prior.map history) bits ψ) := by
          rw [ha_χ, map_smul, w.wires_eq, hfb.1]
          change c • Prep y (fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ)) =
            c • Prep y (fourierBranch .inverse w.model.physical.wires (prior.map history) bits
              (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)))
          rw [w.ideal_eq]; rfl
        rw [hcfb, bornMass_smul_real]
        have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) (htail a bits ha_mem hb) 2
        rw [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at hle
        exact mul_le_mul_of_nonneg_left hle (Complex.normSq_nonneg c)
      have hs := list_sum_map_le _ _ _ hper_bits
      rw [list_sum_map_mul_left] at hs
      rw [congrArg (fun l => fourierOutcomes l.length) w.wires_eq]
      exact hs
    exact list_sum_forall2_normSq_ge _ cs _ _ hal hper_a hmass
  have hm := list_sqrt_sum_sq_add (fourierOutcomes w.model.physical.wires.length) fI tailErr
    (fun _ _ => Real.sqrt_nonneg _) (fun bits _ => htail_nn bits)
  have hI_eq : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits) ^ 2)).sum =
      (idealAxis ((w :: ws).map ApproxCatWindow.model) (prior.map history) idealTerm).bornMass ψ := by
    simp only [List.map_cons, idealAxis_cons_mass]
    apply congrArg List.sum; apply List.map_congr_left; intro bits _
    exact Real.sq_sqrt (instrument_bornMass_nonneg _ _)
  rw [hI_eq] at hm
  exact (Real.sqrt_le_sqrt hsq).trans hm

end
end ShorECDLP.Entrant.ApproxCat

/-! ### Skywalk adaptive-envelope tail cardinality bounds (`env460`, `env465`, `env485`, `env500`, `env510`) -/

/-! ### Skywalk adaptive-envelope tail cardinality bounds (Wave 11: `env460`, `env465`, `env485`, `env500`, `env510`) -/

namespace ShorECDLP.Entrant.SkywalkTail485
open ECDSAAdd ECDSAAdd.SkywalkNat
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

attribute [local irreducible] Nat.iterate pathsOf

def BadStack (E : LocalKernel.EnvSchedule) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => ¬ LocalKernel.GoodStack E x)

def BadStackW (E : LocalKernel.EnvWidths) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => ¬ LocalKernel.GoodStackW E x)

theorem mem_BadStack {E : LocalKernel.EnvSchedule} {b : Nat} (hpos : 0 < b) (hlt : b < ECDSAAdd.p)
    (hnf : ¬ LocalKernel.GoodStack E b) : b ∈ BadStack E := by
  unfold BadStack
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, hlt⟩, hnf⟩

theorem mem_BadStackW {E : LocalKernel.EnvWidths} {b : Nat} (hpos : 0 < b) (hlt : b < ECDSAAdd.p)
    (hnf : ¬ LocalKernel.GoodStackW E b) : b ∈ BadStackW E := by
  unfold BadStackW
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hpos, hlt⟩, hnf⟩

theorem badStack_of_dyadic (E : LocalKernel.EnvSchedule) (S : Nat) (pw : Nat → Nat)
    (plan : List BadSEntry) (num den : Nat)
    (hS_eq : E.S = S) (hpw_eq : E.postW = pw)
    (hden : 0 < den)
    (hdrops_ok : ∀ i, 1 ≤ i → i < S → pw i < (if i = 0 then 258 else pw (i - 1)) → pw i < S - i + 1 →
      2 ≤ i ∧ 2 ≤ pw i ∧ pw i ≤ 257)
    (hvalid : validPlanAux S 0 plan = true)
    (hle : (evalEnvTotal S pw plan).leRat num den = true) :
    ((BadStack E).card : ℝ) ≤ (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ 256 := by
  have hS_bd : S ≤ 510 := hS_eq ▸ E.S_bounds.2.trans (by decide)
  set K := plan.length
  let Stail := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ K ∣ x)
  let SbadS := (Finset.range K).biUnion (fun k0 => BadS_k0 S k0)
  let dropIdx := (Finset.range S).filter (fun i =>
    1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)
  let Senv := dropIdx.biUnion (fun i => BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i)))
  have hcov : BadStack E ⊆ SbadS ∪ Stail ∪ Senv := by
    intro x hx
    have hxI := (Finset.mem_filter.mp hx).1
    have hng := (Finset.mem_filter.mp hx).2
    by_cases hK : 2 ^ K ∣ x
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hK⟩))
    · by_cases hterm : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0
      · apply Finset.mem_union_right
        have hne : ¬ ∀ i, 1 ≤ i → i < E.S → E.postW i < E.preW i → E.postW i < E.S - i + 1 →
            (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
            (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (E.postW i - 1) :=
          fun hall => hng ⟨hS_eq.symm ▸ hterm, hall⟩
        push_neg at hne
        have hpre_eq : ∀ j, E.preW j = if j = 0 then 258 else pw (j - 1) := fun j => by
          simp [LocalKernel.EnvSchedule.preW, LocalKernel.EnvSchedule.stageW, hpw_eq]
        let viol : Nat → Prop := fun i => 1 ≤ i ∧ i < S ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1 ∧
          2 ^ (pw i - 1) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
            (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
        have hex : ∃ i, viol i := by
          obtain ⟨i, hi1, hi2, hdrop, hramp, hge⟩ := hne
          rw [hS_eq] at hi2 hramp; rw [hpw_eq, hpre_eq] at hdrop; rw [hpw_eq] at hramp hge
          exact ⟨i, hi1, hi2, hdrop, hramp, hge⟩
        obtain ⟨hi1, hi2, hdrop, hramp, hge⟩ := Nat.find_spec hex
        have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
        set i := Nat.find hex
        have hok := hdrops_ok i hi1 hi2 hdrop hramp
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hi1, hdrop, hramp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxI, ?_⟩, ?_⟩⟩
        · rwa [show 256 - (257 - pw i) = pw i - 1 by omega]
        · rcases dropGap_spec S pw i (257 - pw i) with h0 | hspec
          · rw [h0]; rfl
          · set g := dropGap S pw i (257 - pw i)
            obtain ⟨hg1, hg2, _, _, hpwg, hchk⟩ := hspec
            have hnv := hmin (i - g) (by omega)
            have hlt : (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).u +
                (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (pw i) := by
              by_contra hcon; push_neg at hcon
              exact hnv ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2, by rw [hpwg]; simpa using hcon⟩
            rcases allE_or_halves x (i - g) g with hE | hH
            · exact hE
            · exfalso
              rw [show i - g + g = i by omega] at hH
              have h2p : 2 * 2 ^ (pw i - 1) = 2 ^ (pw i) := by
                rw [← pow_succ']; congr 1; omega
              omega
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        have hbad : x ∈ BadS S := Finset.mem_filter.mpr ⟨hxI, hterm⟩
        have hKpos : 1 ≤ K := by
          by_contra h0; have hKz : K = 0 := by omega
          rw [hKz] at hK; simp at hK
        have hex : ∃ k, ¬ 2 ^ (k + 1) ∣ x := ⟨K - 1, by rwa [Nat.sub_add_cancel hKpos]⟩
        let k0 := Nat.find hex
        have hk0_lt : k0 < K := by have := Nat.find_min' hex (show ¬ 2 ^ ((K - 1) + 1) ∣ x by rwa [Nat.sub_add_cancel hKpos]); omega
        have hdiv : 2 ^ k0 ∣ x := by
          cases hk : k0 with
          | zero => simp
          | succ j => have hnj := Nat.find_min hex (show j < k0 by omega); push_neg at hnj; exact hnj
        have hodd : (x / 2 ^ k0) % 2 = 1 := by
          have hndiv : ¬ 2 ^ (k0 + 1) ∣ x := Nat.find_spec hex
          by_contra he; apply hndiv; obtain ⟨q, hq⟩ := hdiv
          have hq_even : q % 2 = 0 := by
            have : x / 2 ^ k0 = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
            omega
          refine ⟨q / 2, ?_⟩; rw [hq, pow_succ, mul_assoc]; congr 1; omega
        exact Finset.mem_biUnion.mpr ⟨k0, Finset.mem_range.mpr hk0_lt, Finset.mem_filter.mpr ⟨hbad, hdiv, hodd⟩⟩
  have hcard_split : ((BadStack E).card : ℝ) ≤
      ((∑ k0 ∈ Finset.range K, ((BadS_k0 S k0).card : ℝ)) + (Stail.card : ℝ)) +
      (∑ i ∈ dropIdx, ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le SbadS Stail
    have h3 := Finset.card_biUnion_le (s := Finset.range K) (t := fun k0 => BadS_k0 S k0)
    have h4 := Finset.card_biUnion_le (s := dropIdx) (t := fun i => BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i)))
    have hnat : (BadStack E).card ≤ (∑ k0 ∈ Finset.range K, (BadS_k0 S k0).card) + Stail.card +
        ∑ i ∈ dropIdx, (BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card := by dsimp only [SbadS, Senv] at h1 h2; omega
    exact_mod_cast hnat
  -- Bound BadS + Stail via `evalPlanAux`
  have hplan_bound : ∀ (l : List BadSEntry) (k0 : Nat), validPlanAux S k0 l = true →
      (∑ j ∈ Finset.range l.length, ((BadS_k0 S (k0 + j)).card : ℝ)) +
        (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ (k0 + l.length) ∣ x)).card : ℝ) ≤
      (evalPlanAux S k0 l).toReal * (2 : ℝ) ^ 256 := by
    intro l; induction l with
    | nil =>
      intro k0 _
      simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero, evalPlanAux]
      have ht := tail_k0_ge k0
      have hsh : (1 / (2 : ℝ) ^ k0) ≤ (DyadicHi.one.shift (-(k0 : Int))).toReal := by
        have := DyadicHi.shift_sound DyadicHi.one (-(k0 : Int))
        simpa only [DyadicHi.toReal_one, one_mul, zpow_neg, zpow_natCast, one_div] using this
      exact ht.trans ((mul_le_mul_of_nonneg_right hsh (by positivity)).trans_eq' (by ring))
    | cons e es ih =>
      intro k0 hval
      simp only [validPlanAux, Bool.and_eq_true] at hval
      have he := evalEntry_sound S k0 e hval.1
      have hes := ih (k0 + 1) hval.2
      rw [show (k0 + 1) + es.length = k0 + (e :: es).length by simp; omega] at hes
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [List.length_cons] at hes
      have hshift_sum : ∑ j ∈ Finset.range es.length, ((BadS_k0 S (k0 + (j + 1))).card : ℝ) =
          ∑ j ∈ Finset.range es.length, ((BadS_k0 S ((k0 + 1) + j)).card : ℝ) := by
        apply Finset.sum_congr rfl; intro j _; rw [show k0 + (j + 1) = (k0 + 1) + j by omega]
      rw [hshift_sum]
      have hadd := add_le_add he hes
      rw [← add_mul] at hadd
      have hdy := mul_le_mul_of_nonneg_right (DyadicHi.add_sound (evalEntry S k0 e) (evalPlanAux S (k0 + 1) es)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
      dsimp only [evalPlanAux]; linarith
  have hbadS_le : (∑ k0 ∈ Finset.range K, ((BadS_k0 S k0).card : ℝ)) + (Stail.card : ℝ) ≤
      (evalPlanAux S 0 plan).toReal * (2 : ℝ) ^ 256 := by
    simpa only [Nat.zero_add] using hplan_bound plan 0 hvalid
  -- Bound Senv via `evalBadDropRange`
  have hdrop_bound : ∀ n ≤ S,
      (∑ i ∈ (Finset.range n).filter (fun i =>
        1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1),
        ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) ≤
      (evalBadDropRange S pw n).toReal * (2 : ℝ) ^ 256 := by
    intro n hn; induction n with
    | zero => simp [evalBadDropRange, DyadicHi.toReal_zero]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, evalBadDropRange]
      have hih := ih (by omega)
      by_cases h1 : 1 ≤ n ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1
      · have h2 : 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 := ⟨h1.1, by omega, h1.2.1, h1.2.2⟩
        rw [if_pos h1, if_pos h2, Finset.sum_insert (by simp)]
        have hok := hdrops_ok n h1.1 (by omega) h1.2.1 h1.2.2
        have hstep := evalBadDropStep_sound S pw n (257 - pw n) hok.1 (by omega) (by omega)
        have hadd := add_le_add hih hstep
        rw [← add_mul] at hadd
        have hdy := mul_le_mul_of_nonneg_right (DyadicHi.add_sound (evalBadDropRange S pw n) (evalBadDropStep S pw n (257 - pw n))) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
        linarith
      · have h2 : ¬ (1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1) := fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [if_neg h1, if_neg h2]
        exact hih
  have hSenv_le : (∑ i ∈ dropIdx, ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) ≤
      (evalBadDropRange S pw S).toReal * (2 : ℝ) ^ 256 := hdrop_bound S (le_refl S)
  have htot := hcard_split.trans (add_le_add hbadS_le hSenv_le)
  rw [← add_mul] at htot
  have hdy := mul_le_mul_of_nonneg_right (DyadicHi.add_sound (evalPlanAux S 0 plan) (evalBadDropRange S pw S)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  have hrat := mul_le_mul_of_nonneg_right (DyadicHi.leRat_sound (evalEnvTotal S pw plan) num den hden hle) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  exact htot.trans (hdy.trans hrat)

/-! ### 11. Concrete Wave 11 plans and certified `BadStack` theorems (`env460`, `env465`, `env485`, `env500`, `env510`) -/

def plan460 : List BadSEntry := [
  .k0 7 8 226 508,
  .opt1 7 8 225 508 false,
  .opt1 7 8 224 507 true,
  .opt1 7 8 222 506 true,
  .opt1 7 8 220 506 true,
  .opt2 7 7 216 450,
  .opt2 7 7 214 449,
  .opt2 7 7 212 449,
  .opt2 7 7 210 449,
  .opt2 7 7 207 450,
  .opt2 7 7 205 450,
  .opt2 7 7 203 450,
  .opt2 7 7 201 450,
  .opt2 7 7 199 449,
  .opt2 7 7 197 449,
  .opt2 7 7 194 451,
  .opt2 7 7 192 450,
  .opt2 7 7 190 450,
  .opt2 7 7 188 450,
  .opt2 7 7 186 450,
  .opt2 7 7 183 451,
  .opt2 7 7 181 451,
  .opt2 7 7 179 450,
  .opt2 7 7 177 450,
  .opt2 7 7 175 450,
  .opt2 7 7 173 450,
  .opt2 7 7 171 449,
  .opt2 7 7 168 451,
  .opt2 7 7 166 450,
  .opt2 7 7 164 450,
  .opt2 7 7 162 450,
  .opt2 7 7 160 450,
  .opt2 7 7 158 449,
  .opt2 7 7 155 451,
  .opt2 7 7 153 450
]

def plan465 : List BadSEntry := [
  .k0 7 8 225 508,
  .opt1 7 7 224 448 false,
  .opt1 7 7 223 446 true,
  .opt1 7 7 221 446 true,
  .opt1 7 7 220 444 true,
  .opt2 7 7 215 450,
  .opt2 7 7 213 450,
  .opt2 7 7 211 450,
  .opt2 7 7 209 449,
  .opt2 7 7 207 449,
  .opt2 7 7 205 449,
  .opt2 7 7 202 450,
  .opt2 7 7 200 450,
  .opt2 7 7 198 450,
  .opt2 7 7 196 450,
  .opt2 7 7 194 449,
  .opt2 7 7 192 449,
  .opt2 7 7 189 451,
  .opt2 7 7 187 450,
  .opt2 7 7 185 450,
  .opt2 7 7 183 450,
  .opt2 7 7 181 450,
  .opt2 7 7 178 451,
  .opt2 7 7 176 451,
  .opt2 7 7 174 450,
  .opt2 7 7 172 450,
  .opt2 7 7 170 450,
  .opt2 7 7 168 450,
  .opt2 7 7 166 449,
  .opt2 7 7 163 451,
  .opt2 7 7 161 450,
  .opt2 7 7 159 450,
  .opt2 7 7 157 450,
  .opt2 7 7 155 450
]

def plan485 : List BadSEntry := [
  .k0 10 10 239 634,
  .opt1 10 10 239 633 false,
  .opt1 10 10 237 633 true,
  .opt1 10 10 236 630 true,
  .opt1 10 10 235 628 true,
  .opt2 10 10 230 636,
  .opt2 10 10 228 636,
  .opt2 10 10 226 636,
  .opt2 10 10 224 636,
  .opt2 10 10 222 636,
  .opt2 10 10 220 636,
  .opt2 10 10 218 635,
  .opt2 10 10 216 635,
  .opt2 10 10 214 635,
  .opt2 10 10 212 635,
  .opt2 10 10 209 637,
  .opt2 10 10 207 637,
  .opt2 10 10 205 637,
  .opt2 10 10 203 637,
  .opt2 10 10 201 637,
  .opt2 10 10 199 637,
  .opt2 10 10 197 636,
  .opt2 10 10 195 636,
  .opt2 10 10 193 636,
  .opt2 10 10 191 636,
  .opt2 10 10 189 636,
  .opt2 10 8 187 511,
  .opt2 10 8 185 511,
  .opt2 10 8 183 510,
  .opt2 10 8 181 510,
  .opt2 10 8 179 510,
  .opt2 10 8 176 511,
  .opt2 10 8 174 511,
  .opt2 10 8 172 511,
  .opt2 10 8 170 511,
  .opt2 10 8 168 511,
  .opt2 7 8 166 510,
  .opt2 7 8 164 510,
  .opt2 7 8 161 512,
  .opt2 7 8 159 512,
  .opt2 7 8 157 511,
  .opt2 7 8 155 511,
  .opt2 7 8 153 511,
  .opt2 7 8 150 512,
  .opt2 7 8 148 512,
  .opt2 7 8 146 512,
  .opt2 7 8 144 512,
  .opt2 7 8 141 513,
  .opt2 7 8 139 513,
  .opt2 7 8 137 513,
  .opt2 7 8 135 513,
  .opt2 7 8 133 512,
  .opt2 7 8 130 514,
  .opt2 7 8 128 514,
  .opt2 7 8 126 514,
  .opt2 7 8 124 513,
  .opt2 7 8 122 513,
  .opt2 7 8 120 513,
  .opt2 7 8 117 515,
  .opt2 7 8 115 514
]

def plan500 : List BadSEntry := [
  .k0 14 14 247 886,
  .opt1 14 14 247 884 false,
  .opt1 14 14 245 884 true,
  .opt1 14 14 244 881 true,
  .opt1 14 14 243 877 true,
  .opt1 14 14 242 874 true,
  .opt2 14 14 236 889,
  .opt2 14 14 234 889,
  .opt2 14 14 232 889,
  .opt2 14 14 230 889,
  .opt2 14 14 228 889,
  .opt2 14 14 226 889,
  .opt2 14 14 224 889,
  .opt2 14 14 222 889,
  .opt2 14 14 220 889,
  .opt2 14 14 218 889,
  .opt2 14 14 216 889,
  .opt2 14 14 214 889,
  .opt2 14 14 212 889,
  .opt2 14 14 209 892,
  .opt2 14 14 207 892,
  .opt2 14 14 205 892,
  .opt2 14 14 204 888,
  .opt2 14 14 202 888,
  .opt2 14 14 199 891,
  .opt2 14 14 197 891,
  .opt2 14 14 195 891,
  .opt2 14 14 193 891,
  .opt2 14 14 191 891,
  .opt2 14 14 189 891,
  .opt2 14 14 187 891,
  .opt2 14 14 185 891,
  .opt2 14 14 183 891,
  .opt2 14 14 181 891,
  .opt2 14 14 179 891,
  .opt2 14 10 177 637,
  .opt2 14 10 175 637,
  .opt2 14 10 173 637,
  .opt2 14 10 171 637,
  .opt2 14 10 169 636,
  .opt2 14 10 167 636,
  .opt2 14 10 165 636,
  .opt2 14 10 163 636,
  .opt2 14 10 161 636,
  .opt2 10 10 159 636,
  .opt2 10 10 157 635,
  .opt2 10 10 155 635,
  .opt2 10 10 153 635,
  .opt2 10 10 150 637,
  .opt2 10 10 148 637,
  .opt2 10 10 146 637,
  .opt2 10 10 144 637,
  .opt2 10 10 142 637,
  .opt2 10 10 140 636,
  .opt2 10 10 138 636,
  .opt2 10 10 136 636,
  .opt2 10 10 134 636,
  .opt2 10 10 132 636,
  .opt2 10 10 130 636,
  .opt2 10 10 127 638,
  .opt2 10 10 126 635,
  .opt2 10 10 123 637,
  .opt2 10 10 121 637,
  .opt2 10 10 119 637,
  .opt2 10 10 117 637,
  .opt2 10 10 115 637,
  .opt2 7 10 112 639,
  .opt2 7 10 110 639,
  .opt2 7 10 108 639,
  .opt2 7 10 106 638,
  .opt2 7 10 104 638,
  .opt2 7 10 101 640,
  .opt2 7 10 99 640,
  .opt2 7 10 97 640,
  .opt2 7 10 95 640,
  .opt2 7 10 92 642,
  .opt2 7 10 90 642,
  .opt2 7 10 88 642
]

def plan510 : List BadSEntry := [
  .k0 18 14 253 887,
  .opt1 18 14 253 885 false,
  .opt1 18 14 252 882 true,
  .opt1 14 14 250 882 true,
  .opt1 14 14 249 878 true,
  .opt1 14 14 248 875 true,
  .opt2 14 14 242 890,
  .opt2 14 14 240 890,
  .opt2 14 14 238 890,
  .opt2 14 14 236 890,
  .opt2 14 14 234 890,
  .opt2 14 14 232 890,
  .opt2 14 14 230 890,
  .opt2 14 14 228 890,
  .opt2 14 14 226 890,
  .opt2 14 14 224 890,
  .opt2 14 14 222 890,
  .opt2 14 14 220 890,
  .opt2 14 14 218 890,
  .opt2 14 14 216 890,
  .opt2 14 14 214 890,
  .opt2 14 14 212 889,
  .opt2 14 14 210 889,
  .opt2 14 14 208 889,
  .opt2 14 14 206 889,
  .opt2 14 14 204 889,
  .opt2 14 14 202 889,
  .opt2 14 14 200 889,
  .opt2 14 14 198 889,
  .opt2 14 14 196 889,
  .opt2 14 14 194 889,
  .opt2 14 14 192 889,
  .opt2 14 14 189 892,
  .opt2 14 14 187 892,
  .opt2 14 14 185 892,
  .opt2 14 14 183 892,
  .opt2 14 14 181 891,
  .opt2 14 14 179 891,
  .opt2 14 14 177 891,
  .opt2 14 14 175 891,
  .opt2 14 14 173 891,
  .opt2 14 14 171 891,
  .opt2 14 14 169 891,
  .opt2 14 14 167 891,
  .opt2 14 14 165 891,
  .opt2 14 14 163 891,
  .opt2 14 14 161 890,
  .opt2 14 14 159 890,
  .opt2 14 14 157 890,
  .opt2 14 14 155 890,
  .opt2 14 14 153 890,
  .opt2 14 14 151 890,
  .opt2 14 14 149 890,
  .opt2 14 14 147 890,
  .opt2 14 14 145 890,
  .opt2 14 14 143 890,
  .opt2 14 14 141 889,
  .opt2 14 14 139 889,
  .opt2 14 14 137 889,
  .opt2 14 14 135 889,
  .opt2 14 14 133 889,
  .opt2 14 14 131 889,
  .opt2 14 14 129 889,
  .opt2 14 14 127 889,
  .opt2 14 14 125 889,
  .opt2 14 14 122 892,
  .opt2 14 14 120 892,
  .opt2 14 14 118 892,
  .opt2 14 14 116 892,
  .opt2 14 14 114 892,
  .opt2 14 14 112 891,
  .opt2 14 14 110 891,
  .opt2 14 14 108 891,
  .opt2 14 14 106 891,
  .opt2 14 14 104 891,
  .opt2 14 14 102 891,
  .opt2 14 14 100 891,
  .opt2 14 14 98 891,
  .opt2 14 14 96 891,
  .opt2 14 14 94 890,
  .opt2 14 14 92 890,
  .opt2 14 14 90 890,
  .opt2 14 14 88 890,
  .opt2 14 14 86 890,
  .opt2 14 14 84 890,
  .opt2 10 14 81 893,
  .opt2 10 14 79 893,
  .opt2 10 14 77 893,
  .opt2 10 14 75 893,
  .opt2 10 14 73 893,
  .opt2 10 14 71 893,
  .opt2 7 14 68 896
]

theorem skywalk_badStack460_card :
    ((BadStack LocalKernel.env460).card : ℝ) ≤ (351801657 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256 := by
  have h := badStack_of_dyadic LocalKernel.env460 455 LocalKernel.env460PostW plan460 351801657 (10 ^ 15)
    rfl rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 455, 1 ≤ i → LocalKernel.env460PostW i < (if i = 0 then 258 else LocalKernel.env460PostW (i - 1)) → LocalKernel.env460PostW i < 455 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env460PostW i ∧ LocalKernel.env460PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack465_card :
    ((BadStack LocalKernel.env465).card : ℝ) ≤ (533672696 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256 := by
  have h := badStack_of_dyadic LocalKernel.env465 454 LocalKernel.env465PostW plan465 533672696 (10 ^ 15)
    rfl rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 454, 1 ≤ i → LocalKernel.env465PostW i < (if i = 0 then 258 else LocalKernel.env465PostW (i - 1)) → LocalKernel.env465PostW i < 454 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env465PostW i ∧ LocalKernel.env465PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack485_card :
    ((BadStack LocalKernel.env485).card : ℝ) ≤ (333995169 : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256 := by
  have h := badStack_of_dyadic LocalKernel.env485 478 LocalKernel.env485PostW plan485 333995169 (10 ^ 21)
    rfl rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 478, 1 ≤ i → LocalKernel.env485PostW i < (if i = 0 then 258 else LocalKernel.env485PostW (i - 1)) → LocalKernel.env485PostW i < 478 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env485PostW i ∧ LocalKernel.env485PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack500_card :
    ((BadStack LocalKernel.env500).card : ℝ) ≤ (574675230 : ℝ) / 10 ^ 27 * (2 : ℝ) ^ 256 := by
  have h := badStack_of_dyadic LocalKernel.env500 493 LocalKernel.env500PostW plan500 574675230 (10 ^ 27)
    rfl rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 493, 1 ≤ i → LocalKernel.env500PostW i < (if i = 0 then 258 else LocalKernel.env500PostW (i - 1)) → LocalKernel.env500PostW i < 493 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env500PostW i ∧ LocalKernel.env500PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack510_card :
    ((BadStack LocalKernel.env510).card : ℝ) ≤ (211853932 : ℝ) / 10 ^ 32 * (2 : ℝ) ^ 256 := by
  have h := badStack_of_dyadic LocalKernel.env510 504 LocalKernel.env510PostW plan510 211853932 (10 ^ 32)
    rfl rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 504, 1 ≤ i → LocalKernel.env510PostW i < (if i = 0 then 258 else LocalKernel.env510PostW (i - 1)) → LocalKernel.env510PostW i < 504 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env510PostW i ∧ LocalKernel.env510PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

/-- Drop-only bad set for the unconditional `S = 512` envelope: every canonical `x` terminates within `512` Skywalk
steps (`exists_term_time`), so a bad `x` must violate one checked width drop; the violations are counted by
`evalBadDropRange` exactly as in `badStack_of_dyadic` (no termination plan is needed). -/
theorem badStackW512_of_dyadic (E : LocalKernel.EnvWidths) (S : Nat) (pw : Nat → Nat) (num den : Nat)
    (hS_eq : E.S = S) (hS512 : 512 ≤ S) (hpw_eq : E.postW = pw)
    (hden : 0 < den)
    (hdrops_ok : ∀ i, 1 ≤ i → i < S → pw i < (if i = 0 then 258 else pw (i - 1)) → pw i < S - i + 1 →
      2 ≤ i ∧ 2 ≤ pw i ∧ pw i ≤ 257)
    (hle : (evalBadDropRange S pw S).leRat num den = true) :
    ((BadStackW E).card : ℝ) ≤ (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ 256 := by
  have hS_bd : S ≤ 512 := hS_eq ▸ E.S_bounds.2
  let dropIdx := (Finset.range S).filter (fun i =>
    1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)
  let Senv := dropIdx.biUnion (fun i => BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i)))
  have hcov : BadStackW E ⊆ Senv := by
    intro x hx
    have hxI := (Finset.mem_filter.mp hx).1
    have hng := (Finset.mem_filter.mp hx).2
    have hx0 : 0 < x := (Finset.mem_Ioo.mp hxI).1
    have hxp : x < ECDSAAdd.p := (Finset.mem_Ioo.mp hxI).2
    have hterm : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
      by_contra hbad
      obtain ⟨L, hL1, hL2, _⟩ := exists_term_time S hS_bd hx0 hxp hbad
      omega
    have hne : ¬ ∀ i, 1 ≤ i → i < E.S → E.postW i < E.preW i → E.postW i < E.S - i + 1 →
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (E.postW i - 1) :=
      fun hall => hng ⟨hS_eq.symm ▸ hterm, hall⟩
    push_neg at hne
    have hpre_eq : ∀ j, E.preW j = if j = 0 then 258 else pw (j - 1) := fun j => by
      simp [LocalKernel.EnvWidths.preW, LocalKernel.EnvWidths.stageW, hpw_eq]
    let viol : Nat → Prop := fun i => 1 ≤ i ∧ i < S ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1 ∧
      2 ^ (pw i - 1) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
    have hex : ∃ i, viol i := by
      obtain ⟨i, hi1, hi2, hdrop, hramp, hge⟩ := hne
      rw [hS_eq] at hi2 hramp; rw [hpw_eq, hpre_eq] at hdrop; rw [hpw_eq] at hramp hge
      exact ⟨i, hi1, hi2, hdrop, hramp, hge⟩
    obtain ⟨hi1, hi2, hdrop, hramp, hge⟩ := Nat.find_spec hex
    have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
    set i := Nat.find hex
    have hok := hdrops_ok i hi1 hi2 hdrop hramp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hi1, hdrop, hramp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxI, ?_⟩, ?_⟩⟩
    · rwa [show 256 - (257 - pw i) = pw i - 1 by omega]
    · rcases dropGap_spec S pw i (257 - pw i) with h0 | hspec
      · rw [h0]; rfl
      · set g := dropGap S pw i (257 - pw i)
        obtain ⟨hg1, hg2, _, _, hpwg, hchk⟩ := hspec
        have hnv := hmin (i - g) (by omega)
        have hlt : (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).u +
            (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (pw i) := by
          by_contra hcon; push_neg at hcon
          exact hnv ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2, by rw [hpwg]; simpa using hcon⟩
        rcases allE_or_halves x (i - g) g with hE | hH
        · exact hE
        · exfalso
          rw [show i - g + g = i by omega] at hH
          have h2p : 2 * 2 ^ (pw i - 1) = 2 ^ (pw i) := by
            rw [← pow_succ']; congr 1; omega
          omega
  have hcard_split : ((BadStackW E).card : ℝ) ≤
      (∑ i ∈ dropIdx, ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) := by
    have h1 := Finset.card_le_card hcov
    have h4 := Finset.card_biUnion_le (s := dropIdx) (t := fun i => BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i)))
    have hnat : (BadStackW E).card ≤
        ∑ i ∈ dropIdx, (BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card := by dsimp only [Senv] at h1; omega
    exact_mod_cast hnat
  have hdrop_bound : ∀ n ≤ S,
      (∑ i ∈ (Finset.range n).filter (fun i =>
        1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1),
        ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) ≤
      (evalBadDropRange S pw n).toReal * (2 : ℝ) ^ 256 := by
    intro n hn; induction n with
    | zero => simp [evalBadDropRange, DyadicHi.toReal_zero]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, evalBadDropRange]
      have hih := ih (by omega)
      by_cases h1 : 1 ≤ n ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1
      · have h2 : 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 := ⟨h1.1, by omega, h1.2.1, h1.2.2⟩
        rw [if_pos h1, if_pos h2, Finset.sum_insert (by simp)]
        have hok := hdrops_ok n h1.1 (by omega) h1.2.1 h1.2.2
        have hstep := evalBadDropStep_sound S pw n (257 - pw n) hok.1 (by omega) (by omega)
        have hadd := add_le_add hih hstep
        rw [← add_mul] at hadd
        have hdy := mul_le_mul_of_nonneg_right (DyadicHi.add_sound (evalBadDropRange S pw n) (evalBadDropStep S pw n (257 - pw n))) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
        linarith
      · have h2 : ¬ (1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1) := fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [if_neg h1, if_neg h2]
        exact hih
  have hSenv_le : (∑ i ∈ dropIdx, ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) ≤
      (evalBadDropRange S pw S).toReal * (2 : ℝ) ^ 256 := hdrop_bound S (le_refl S)
  have hrat := mul_le_mul_of_nonneg_right (DyadicHi.leRat_sound (evalBadDropRange S pw S) num den hden hle) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  exact hcard_split.trans (hSenv_le.trans hrat)

theorem skywalk_badStack512X_card :
    ((BadStackW LocalKernel.env512X).card : ℝ) ≤ (393407909 : ℝ) / 10 ^ 39 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512X 512 LocalKernel.env512XPostW 393407909 (10 ^ 39)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512XPostW i < (if i = 0 then 258 else LocalKernel.env512XPostW (i - 1)) → LocalKernel.env512XPostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512XPostW i ∧ LocalKernel.env512XPostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack512Y_card :
    ((BadStackW LocalKernel.env512Y).card : ℝ) ≤ (155647587 : ℝ) / 10 ^ 44 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512Y 512 LocalKernel.env512YPostW 155647587 (10 ^ 44)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512YPostW i < (if i = 0 then 258 else LocalKernel.env512YPostW (i - 1)) → LocalKernel.env512YPostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512YPostW i ∧ LocalKernel.env512YPostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack512J7_card :
    ((BadStackW LocalKernel.env512J7).card : ℝ) ≤ (100492313 : ℝ) / 10 ^ 49 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512J7 512 LocalKernel.env512J7PostW 100492313 (10 ^ 49)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512J7PostW i < (if i = 0 then 258 else LocalKernel.env512J7PostW (i - 1)) → LocalKernel.env512J7PostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512J7PostW i ∧ LocalKernel.env512J7PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack512J6_card :
    ((BadStackW LocalKernel.env512J6).card : ℝ) ≤ (541327555 : ℝ) / 10 ^ 56 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512J6 512 LocalKernel.env512J6PostW 541327555 (10 ^ 56)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512J6PostW i < (if i = 0 then 258 else LocalKernel.env512J6PostW (i - 1)) → LocalKernel.env512J6PostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512J6PostW i ∧ LocalKernel.env512J6PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack512J5_card :
    ((BadStackW LocalKernel.env512J5).card : ℝ) ≤ (333232512 : ℝ) / 10 ^ 61 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512J5 512 LocalKernel.env512J5PostW 333232512 (10 ^ 61)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512J5PostW i < (if i = 0 then 258 else LocalKernel.env512J5PostW (i - 1)) → LocalKernel.env512J5PostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512J5PostW i ∧ LocalKernel.env512J5PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack512J4_card :
    ((BadStackW LocalKernel.env512J4).card : ℝ) ≤ (770320581 : ℝ) / 10 ^ 67 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512J4 512 LocalKernel.env512J4PostW 770320581 (10 ^ 67)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512J4PostW i < (if i = 0 then 258 else LocalKernel.env512J4PostW (i - 1)) → LocalKernel.env512J4PostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512J4PostW i ∧ LocalKernel.env512J4PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

theorem skywalk_badStack512J3_card :
    ((BadStackW LocalKernel.env512J3).card : ℝ) ≤ (153319444 : ℝ) / 10 ^ 72 * (2 : ℝ) ^ 256 := by
  have h := badStackW512_of_dyadic LocalKernel.env512J3 512 LocalKernel.env512J3PostW 153319444 (10 ^ 72)
    rfl (le_refl 512) rfl (by decide)
    (fun i hi1 hi2 hdrop hramp => (by decide +kernel : ∀ i < 512, 1 ≤ i → LocalKernel.env512J3PostW i < (if i = 0 then 258 else LocalKernel.env512J3PostW (i - 1)) → LocalKernel.env512J3PostW i < 512 - i + 1 → 2 ≤ i ∧ 2 ≤ LocalKernel.env512J3PostW i ∧ LocalKernel.env512J3PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    (by decide +kernel)
  push_cast at h
  exact h.trans_eq (congrArg (· * (2 : ℝ) ^ 256) (by norm_num))

end
end ShorECDLP.Entrant.SkywalkTail485


/-! ### Part 3: Schedule25 geometry, coefficients, specialization, and physical program (Wave 8B) -/

namespace ShorECDLP.Entrant.Schedule25
open Quantum Challenge Secp256k1 AndGadget WEXCredit ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution Width16Schedule.Specialization
open SineCircuit SineBounds SineBoundsTight Trim18 Schedule26Bridge ApproxCat
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
attribute [local irreducible] List.ofFn fourierOutcomes Single.fixedEntry

local instance bodyInst25 : Single.WindowBody := PathShare.bodyCF
local instance resourceInst25 : Single.ProducerResources bodyInst25 :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; decide)
    (by change (1 : Wire) ∈ resetWires; decide)

inductive Digit25 where
  | left18 (index : Fin 11)
  | left19 (index : Fin 2)
  | right17 (index : Fin 10)
  | right18 (index : Fin 2)

def Digit25.k : Digit25 → Nat
  | .left18 _ => 17
  | .left19 _ => 18
  | .right17 _ => 16
  | .right18 _ => 17

def Digit25.width (d : Digit25) : Nat := d.k + 1

def Digit25.bank (d : Digit25) : List Wire := GenericW.bankW d.k

def Digit25.tof : Digit25 → Nat
  | .left18 j =>
    if j.val = 10 then 2038879
    else if j.val = 9 then 2237089
    else if j.val = 8 then 2254113
    else if j.val = 7 then 2268425
    else if j.val = 6 then 2282953
    else if j.val = 5 then 2292785
    else if j.val = 4 then 2301137
    else if j.val = 3 then 2307145
    else 2309641
  | .left19 j => if j.val = 1 then 2284303 else 2347447
  | .right17 j => if j.val < 6 then 1845976 else 1841992
  | .right18 _ => 1924167


def Digit25.exponent : Digit25 → Nat
  | .left18 j => if j.val = 10 then 0 else 218 - 18 * j.val
  | .left19 j => if j.val = 1 then 18 else 37
  | .right17 j => 189 - 17 * j.val
  | .right18 j => 18 - 18 * j.val

def Digit25.base (Q : Point) : Digit25 → Point
  | .left18 _ => G
  | .left19 _ => G
  | .right17 _ => Q
  | .right18 _ => Q

theorem Digit25.k_hi (d : Digit25) : d.k ≤ 18 := by cases d <;> dsimp only [Digit25.k] <;> decide
theorem Digit25.width_ge1 (d : Digit25) : 1 ≤ d.width := by cases d <;> dsimp only [Digit25.width, Digit25.k] <;> decide

def leftDigits25 : List Digit25 :=
  List.ofFn (fun j : Fin 10 => .left18 ⟨j.val, by omega⟩) ++
    [.left19 ⟨0, by decide⟩, .left19 ⟨1, by decide⟩, .left18 ⟨10, by decide⟩]

def rightDigits25 : List Digit25 :=
  List.ofFn (fun j : Fin 10 => .right17 j) ++ List.ofFn (fun j : Fin 2 => .right18 j)

def rightHeadDigit : Digit25 := .right17 ⟨0, by decide⟩

def rightTailDigits25 : List Digit25 :=
  List.ofFn (fun j : Fin 9 => .right17 ⟨j.val + 1, by omega⟩) ++ List.ofFn (fun j : Fin 2 => .right18 j)

theorem rightDigits25_cons : rightDigits25 = rightHeadDigit :: rightTailDigits25 := by
  simp [rightDigits25, rightHeadDigit, rightTailDigits25, List.ofFn_succ]

def initialCoefficients25 (a : Nat) : PointCoeff :=
  coefficients (oddScalar 236 a) 0

def signedCoefficients25 (w : Digit25) (a : Nat) : PointCoeff :=
  match w with
  | .left18 _ => coefficients (oddScalar w.exponent a) 0
  | .left19 _ => coefficients (oddScalar w.exponent a) 0
  | .right17 _ => coefficients 0 (oddScalar w.exponent a)
  | .right18 _ => coefficients 0 (oddScalar w.exponent a)

/-- `3,407,872 = 524,288 + 11 * 131,072 + 2 * 262,144 + 10 * 65,536 + 2 * 131,072` raw rows.
The first `2,490,368` rows (`First20Signed` + all `13` left body windows) have `b = 0` and freeze during specialization. -/
def coefficientAt25 (i : Fin 3407872) : PointCoeff :=
  if i.val < 524288 then initialCoefficients25 i.val
  else if i.val < 1966080 then
    coefficients (oddScalar (if (i.val - 524288) / 131072 = 10 then 0 else 218 - 18 * ((i.val - 524288) / 131072)) ((i.val - 524288) % 131072)) 0
  else if i.val < 2490368 then
    coefficients (oddScalar (if (i.val - 1966080) / 262144 = 1 then 18 else 37) ((i.val - 1966080) % 262144)) 0
  else if i.val < 3145728 then
    coefficients 0 (oddScalar (189 - 17 * ((i.val - 2490368) / 65536)) ((i.val - 2490368) % 65536))
  else
    coefficients 0 (oddScalar (18 - 18 * ((i.val - 3145728) / 131072)) ((i.val - 3145728) % 131072))

def firstRow25 (a : Fin 524288) : Fin 3407872 := ⟨a.val, by omega⟩

def row25 : (d : Digit25) → Fin (2 ^ d.k) → Fin 3407872
  | .left18 j, a => ⟨524288 + j.val * 131072 + a.val, by have := a.isLt; dsimp [Digit25.k] at this; omega⟩
  | .left19 j, a => ⟨1966080 + j.val * 262144 + a.val, by have := a.isLt; dsimp [Digit25.k] at this; omega⟩
  | .right17 j, a => ⟨2490368 + j.val * 65536 + a.val, by have := a.isLt; dsimp [Digit25.k] at this; omega⟩
  | .right18 j, a => ⟨3145728 + j.val * 131072 + a.val, by have := a.isLt; dsimp [Digit25.k] at this; omega⟩

theorem coefficientAt25_first (a : Fin 524288) :
    coefficientAt25 (firstRow25 a) = initialCoefficients25 a.val := by
  simp [coefficientAt25, firstRow25, a.isLt]

theorem coefficientAt25_row (w : Digit25) (a : Fin (2 ^ w.k)) :
    coefficientAt25 (row25 w a) = signedCoefficients25 w a.val := by
  cases w with
  | left18 j =>
    have haLt : a.val < 131072 := a.isLt
    have h0 : ¬ (row25 (.left18 j) a).val < 524288 := by simp only [row25]; omega
    have h1 : (row25 (.left18 j) a).val < 1966080 := by simp only [row25]; omega
    have hj : ((row25 (.left18 j) a).val - 524288) / 131072 = j.val := by simp only [row25]; omega
    have ha : ((row25 (.left18 j) a).val - 524288) % 131072 = a.val := by simp only [row25]; omega
    simp [coefficientAt25, h0, h1, hj, ha, signedCoefficients25, Digit25.exponent]
  | left19 j =>
    have haLt : a.val < 262144 := a.isLt
    have h0 : ¬ (row25 (.left19 j) a).val < 524288 := by simp only [row25]; omega
    have h1 : ¬ (row25 (.left19 j) a).val < 1966080 := by simp only [row25]; omega
    have h2 : (row25 (.left19 j) a).val < 2490368 := by simp only [row25]; omega
    have hj : ((row25 (.left19 j) a).val - 1966080) / 262144 = j.val := by simp only [row25]; omega
    have ha : ((row25 (.left19 j) a).val - 1966080) % 262144 = a.val := by simp only [row25]; omega
    simp [coefficientAt25, h0, h1, h2, hj, ha, signedCoefficients25, Digit25.exponent]
  | right17 j =>
    have haLt : a.val < 65536 := a.isLt
    have h0 : ¬ (row25 (.right17 j) a).val < 524288 := by simp only [row25]; omega
    have h1 : ¬ (row25 (.right17 j) a).val < 1966080 := by simp only [row25]; omega
    have h2 : ¬ (row25 (.right17 j) a).val < 2490368 := by simp only [row25]; omega
    have h3 : (row25 (.right17 j) a).val < 3145728 := by simp only [row25]; omega
    have hj : ((row25 (.right17 j) a).val - 2490368) / 65536 = j.val := by simp only [row25]; omega
    have ha : ((row25 (.right17 j) a).val - 2490368) % 65536 = a.val := by simp only [row25]; omega
    simp [coefficientAt25, h0, h1, h2, h3, hj, ha, signedCoefficients25, Digit25.exponent]
  | right18 j =>
    have haLt : a.val < 131072 := a.isLt
    have h0 : ¬ (row25 (.right18 j) a).val < 524288 := by simp only [row25]; omega
    have h1 : ¬ (row25 (.right18 j) a).val < 1966080 := by simp only [row25]; omega
    have h2 : ¬ (row25 (.right18 j) a).val < 2490368 := by simp only [row25]; omega
    have h3 : ¬ (row25 (.right18 j) a).val < 3145728 := by simp only [row25]; omega
    have hj : ((row25 (.right18 j) a).val - 3145728) / 131072 = j.val := by simp only [row25]; omega
    have ha : ((row25 (.right18 j) a).val - 3145728) % 131072 = a.val := by simp only [row25]; omega
    simp [coefficientAt25, h0, h1, h2, h3, hj, ha, signedCoefficients25, Digit25.exponent]

def initialPositivePoint25 (a : Nat) : Point :=
  oddScalar 236 a • G

def initialPoint25 (_Q : Point) (v : Nat) : Point :=
  Width16Schedule.increment G 20 236 v

def positivePoint25 (Q : Point) (w : Digit25) (a : Nat) : Point :=
  oddScalar w.exponent a • w.base Q

theorem initialCoefficients25_point (Q : Point) (hQ : order • Q = 0) (a : Nat) :
    constantPoint Q (initialCoefficients25 a) = initialPositivePoint25 a := by
  unfold initialCoefficients25 initialPositivePoint25
  simpa using coefficients_point (oddScalar 236 a) 0 Q hQ

theorem initialPositivePoint25_ne_zero (a : Nat) (ha : a < 524288) :
    initialPositivePoint25 a ≠ 0 := by
  have hl : 1048575 < order := by norm_num [order]
  exact Width16Schedule.odd_scalar_ne_zero G generator_nsmul_eq_zero G_ne_zero 236 a (by omega)

theorem signedCoefficients25_point (Q : Point) (hQ : order • Q = 0) (w : Digit25) (a : Nat) :
    constantPoint Q (signedCoefficients25 w a) = positivePoint25 Q w a := by
  cases w <;> simp [signedCoefficients25, coefficients_point _ _ Q hQ, positivePoint25, Digit25.base]

theorem positivePoint25_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : Digit25) (a : Nat) (ha : a < 2 ^ w.k) : positivePoint25 Q w a ≠ 0 := by
  have hp : w.base Q ≠ 0 := by cases w <;> [exact G_ne_zero; exact G_ne_zero; exact hn; exact hn]
  have hr : order • w.base Q = 0 := by
    cases w <;> [exact generator_nsmul_eq_zero; exact generator_nsmul_eq_zero; exact hQ; exact hQ]
  have hpow : 2 ^ w.k ≤ 262144 := by cases w <;> dsimp only [Digit25.k] <;> decide
  have hl : 524287 < order := by norm_num [order]
  exact Width16Schedule.odd_scalar_ne_zero (w.base Q) hr hp w.exponent a (by omega)

/-- Specialization table retaining only the `917,504` `Q`-rows (`10*65,536 + 2*131,072`) plus one zero sentinel (`917,505 ≤ 983,040`). -/
@[irreducible] def retainedAt25 (i : Fin 917505) : PointCoeff :=
  if h : i.val < 917504 then coefficientAt25 ⟨2490368 + i.val, by omega⟩
  else coefficients 0 0

def sentinel25 : ConstantBit 917505 := ⟨⟨917504, by decide +kernel⟩, .x, 0⟩

def classify25 (r : ConstantBit 3407872) : Bool ⊕ ConstantBit 917505 :=
  if h : r.point.val < 2490368 then .inl (readConstant coefficientAt25 (0 : Point) r)
  else .inr ⟨⟨r.point.val - 2490368, by have := r.point.isLt; omega⟩, r.field, r.bit⟩

theorem fixed25_b_zero (i : Fin 3407872) (hhi : i.val < 2490368) :
    (coefficientAt25 i).b.val = 0 := by
  unfold coefficientAt25
  split_ifs <;> simp [initialCoefficients25, coefficients]

theorem sentinel25_false (Q : Point) : readConstant retainedAt25 Q sentinel25 = false := by
  simp [sentinel25, retainedAt25, readConstant, coefficients, constantPoint, fieldValue, pointCoordinates]

theorem retained25_agree (Q : Point) (r : ConstantBit 3407872) :
    readConstant coefficientAt25 Q r = (classify25 r).elim id (readConstant retainedAt25 Q) := by
  unfold classify25
  split
  next h =>
    simp only [Sum.elim_inl, id_eq]
    exact generator_only_readConstant coefficientAt25 r (fixed25_b_zero _ h) Q 0
  next h =>
    simp only [Sum.elim_inr, readConstant]
    have hh : r.point.val - 2490368 < 917504 := by have := r.point.isLt; omega
    have he : 2490368 + (r.point.val - 2490368) = r.point.val := by omega
    simp only [retainedAt25, hh, ↓reduceDIte, he]

def rawLimits25 : Limits := { officialLimits with coefficientRows := 3407872 }

def specializeProgram25 {s e : Nat} (p : Straight 3407872 s e) : Straight 917505 s e :=
  specialize classify25 sentinel25 p

def specializeEntry25 (e : StraightEntry)
    (he : e.coefficients = List.ofFn coefficientAt25) : StraightEntry :=
  Single.fixedEntry retainedAt25
    (specializeProgram25 (Width16Schedule.canonicalProgram coefficientAt25 e he))

theorem specializeEntry25_certificate (e : StraightEntry)
    (he : e.coefficients = List.ofFn coefficientAt25)
    (layout : DecodeLayout) (bounds : Bounds) (h : Certificate rawLimits25 layout e bounds) :
    Certificate officialLimits layout (specializeEntry25 e he) bounds := by
  have hc := Width16Schedule.canonical_certificate coefficientAt25 e he rawLimits25 layout bounds h
  exact Width16Schedule.fixed_specialize_certificate coefficientAt25 retainedAt25 classify25 sentinel25
    sentinel25_false retained25_agree (Width16Schedule.canonicalProgram coefficientAt25 e he)
    officialLimits layout bounds hc (by change 917505 ≤ 983040; omega)

/-! ### Physical windows (`GenericW` + `First20Signed`), models, and program (`1,605` qubits) -/

attribute [local irreducible] First20Signed.program Single.axis resetProgram
  GenericW.compiledProgramW GenericW.compiledProgramFnW
  GenericW.compiledProgram16 GenericW.compiledProgram17 GenericW.compiledProgram18
  GenericW.compiledProgramEnv460_16 GenericW.compiledProgramEnv465_16 GenericW.compiledProgramEnv465_17
  GenericW.compiledProgramEnv485_17 GenericW.compiledProgramEnv500_18 GenericW.compiledProgramEnv510_18
  GenericW.compiledProgramEnv512X_17 GenericW.compiledProgramEnv512Y_17 GenericW.compiledProgramEnv512J7_17 GenericW.compiledProgramEnv512J6_17 GenericW.compiledProgramEnv512J5_17 GenericW.compiledProgramEnv512J4_17 GenericW.compiledProgramEnv512J3_17
  GenericW.arithSpecFull GenericW.arithSpecEnv460 GenericW.arithSpecEnv465
  GenericW.arithSpecEnv485 GenericW.arithSpecEnv500 GenericW.arithSpecEnv510 GenericW.arithSpecEnv512X GenericW.arithSpecEnv512Y GenericW.arithSpecEnv512J7 GenericW.arithSpecEnv512J6 GenericW.arithSpecEnv512J5 GenericW.arithSpecEnv512J4 GenericW.arithSpecEnv512J3
  GenericW.fixupSpec16 GenericW.fixupSpec17 GenericW.fixupSpec18
  GenericW.compiledFixup16 GenericW.compiledFixup9 GenericW.rawFixup16 GenericW.rawFixup9
  GenericW.compact1608 GenericW.compact1607Low Readout5.suffix5 Readout6.suffix6
  LocalFour.compileLower CatAxis.axisCat ConditionalCatalyst.compile
  AndGadget.added AndGadget.residue

def top10Left : List Wire := First20Signed.bits.drop 10
def top10Right : List Wire := (GenericW.bankW 16).drop 7

private theorem resetWires_sub_range1604 : resetWires ⊆ List.range 1604 := by
  intro w hw
  simp only [resetWires, List.mem_append, List.mem_range, List.mem_singleton,
    List.mem_range'_1] at hw ⊢
  dsimp only [Wire] at *
  omega

theorem top10Left_length : top10Left.length = 10 := by decide
theorem top10Left_nodup : top10Left.Nodup := by decide
theorem top10Left_sub_bits : top10Left ⊆ First20Signed.bits := List.drop_subset 10 First20Signed.bits
theorem top10Left_sub_range : top10Left ⊆ List.range 1604 :=
  top10Left_sub_bits.trans First20Signed.bits_subset_range

theorem bankW_sub_range {k : Nat} (hk : k ≤ 18) : GenericW.bankW k ⊆ List.range 1604 := by
  intro v hv
  have hb := GenericW.mem_bankW.mp hv
  rw [List.mem_range]; dsimp only [Wire] at *; omega

theorem bankW_not_point {k : Nat} (hk : k ≤ 18) : ∀ v ∈ GenericW.bankW k, v ∉ pointLogicalWires := by
  intro v hv hm
  have hb := GenericW.mem_bankW.mp hv
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range'_1] at hm
  dsimp only [Wire] at *; omega

private theorem wire1_not_point : (1 : Wire) ∉ pointLogicalWires := by
  intro hm
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range'_1] at hm
  dsimp only [Wire] at *; omega

private theorem wire836_not_point : (836 : Wire) ∉ pointLogicalWires := by
  intro hm
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range'_1] at hm
  dsimp only [Wire] at *; omega

private theorem wire838_mem_point : (838 : Wire) ∈ pointLogicalWires := by
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons,
    or_true, true_or]

theorem top10Right_length : top10Right.length = 10 := by decide
theorem top10Right_nodup : top10Right.Nodup := by decide
theorem top10Right_sub_bank : top10Right ⊆ GenericW.bankW 16 := List.drop_subset 7 (GenericW.bankW 16)
theorem top10Right_sub_range : top10Right ⊆ List.range 1604 :=
  top10Right_sub_bank.trans (bankW_sub_range (by decide))

private theorem wire01_not_first20Bits :
    (0 : Wire) ∉ First20Signed.bits ∧ (1 : Wire) ∉ First20Signed.bits := by
  constructor <;> intro hm <;>
    (have := First20Signed.bits_subset_drop01 hm; simp only [List.mem_range'_1] at this; omega)

private theorem wire836_not_first20Bits : (836 : Wire) ∉ First20Signed.bits := by decide
private theorem wire1_not_bankW {k : Nat} : (1 : Wire) ∉ GenericW.bankW k := fun hm => by
  have hb := GenericW.mem_bankW.mp hm; dsimp only [Wire] at *; omega

def first20RawWin : Window 3407872 := First20Signed.windowGeneric firstRow25

def wideCoeffs25 (d : Digit25) : Fin (2 ^ d.k) → PointCoeff := fun a => signedCoefficients25 d a.val

theorem wide25_nonzero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit25)
    (a : Fin (2 ^ d.k)) : constantPoint Q (wideCoeffs25 d a) ≠ 0 := by
  rw [wideCoeffs25, signedCoefficients25_point Q hQ]
  exact positivePoint25_ne_zero Q hQ hn d a.val a.isLt

private theorem cFirst20_exists :
    ∃ n : Nat, n = AndGadget.Lowered.finish (LocalFour.compileLower 0 1 (first20RawWin.program 0) 0 Fin.elim0) :=
  ⟨_, rfl⟩
def cFirst20 : Nat := Classical.choose cFirst20_exists
theorem cFirst20_eq :
    cFirst20 = AndGadget.Lowered.finish (LocalFour.compileLower 0 1 (first20RawWin.program 0) 0 Fin.elim0) :=
  Classical.choose_spec cFirst20_exists


private theorem cBody17_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecFull GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17 : Nat := Classical.choose cBody17_exists
theorem cBody17_eq :
    cBody17 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecFull GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17_exists
theorem cBody17_le : cBody17 ≤ 4000000 := cBody17_eq ▸ GenericW.compiledRec17_bound


private theorem cBody16Env460_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv460 GenericW.fixupSpec16 0) := ⟨_, rfl⟩
def cBody16Env460 : Nat := Classical.choose cBody16Env460_exists
theorem cBody16Env460_eq :
    cBody16Env460 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv460 GenericW.fixupSpec16 0) :=
  Classical.choose_spec cBody16Env460_exists
theorem cBody16Env460_le : cBody16Env460 ≤ 3310000 := cBody16Env460_eq ▸ GenericW.compiledRecEnv460_16_bound

private theorem cBody16Env465_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv465 GenericW.fixupSpec16 0) := ⟨_, rfl⟩
def cBody16Env465 : Nat := Classical.choose cBody16Env465_exists
theorem cBody16Env465_eq :
    cBody16Env465 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv465 GenericW.fixupSpec16 0) :=
  Classical.choose_spec cBody16Env465_exists
theorem cBody16Env465_le : cBody16Env465 ≤ 3300000 := cBody16Env465_eq ▸ GenericW.compiledRecEnv465_16_bound

private theorem cBody17Env465_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv465 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env465 : Nat := Classical.choose cBody17Env465_exists
theorem cBody17Env465_eq :
    cBody17Env465 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv465 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env465_exists
theorem cBody17Env465_le : cBody17Env465 ≤ 3500000 := cBody17Env465_eq ▸ GenericW.compiledRecEnv465_17_bound

private theorem cBody17Env485_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv485 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env485 : Nat := Classical.choose cBody17Env485_exists
theorem cBody17Env485_eq :
    cBody17Env485 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv485 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env485_exists
theorem cBody17Env485_le : cBody17Env485 ≤ 3690000 := cBody17Env485_eq ▸ GenericW.compiledRecEnv485_17_bound

private theorem cBody18Env500_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv500 GenericW.fixupSpec18 0) := ⟨_, rfl⟩
def cBody18Env500 : Nat := Classical.choose cBody18Env500_exists
theorem cBody18Env500_eq :
    cBody18Env500 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv500 GenericW.fixupSpec18 0) :=
  Classical.choose_spec cBody18Env500_exists
theorem cBody18Env500_le : cBody18Env500 ≤ 4160000 := cBody18Env500_eq ▸ GenericW.compiledRecEnv500_18_bound

private theorem cBody18Env510_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv510 GenericW.fixupSpec18 0) := ⟨_, rfl⟩
def cBody18Env510 : Nat := Classical.choose cBody18Env510_exists
theorem cBody18Env510_eq :
    cBody18Env510 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv510 GenericW.fixupSpec18 0) :=
  Classical.choose_spec cBody18Env510_exists
theorem cBody18Env510_le : cBody18Env510 ≤ 4260000 := cBody18Env510_eq ▸ GenericW.compiledRecEnv510_18_bound

private theorem cBody17Env512X_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512X GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512X : Nat := Classical.choose cBody17Env512X_exists
theorem cBody17Env512X_eq :
    cBody17Env512X = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512X GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512X_exists
theorem cBody17Env512X_le : cBody17Env512X ≤ 4000000 := cBody17Env512X_eq ▸ GenericW.compiledRecEnv512X_17_bound

private theorem cBody17Env512Y_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512Y GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512Y : Nat := Classical.choose cBody17Env512Y_exists
theorem cBody17Env512Y_eq :
    cBody17Env512Y = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512Y GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512Y_exists
theorem cBody17Env512Y_le : cBody17Env512Y ≤ 4000000 := cBody17Env512Y_eq ▸ GenericW.compiledRecEnv512Y_17_bound

private theorem cBody17Env512J7_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J7 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512J7 : Nat := Classical.choose cBody17Env512J7_exists
theorem cBody17Env512J7_eq :
    cBody17Env512J7 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J7 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512J7_exists
theorem cBody17Env512J7_le : cBody17Env512J7 ≤ 4000000 := cBody17Env512J7_eq ▸ GenericW.compiledRecEnv512J7_17_bound

private theorem cBody17Env512J6_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J6 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512J6 : Nat := Classical.choose cBody17Env512J6_exists
theorem cBody17Env512J6_eq :
    cBody17Env512J6 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J6 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512J6_exists
theorem cBody17Env512J6_le : cBody17Env512J6 ≤ 4000000 := cBody17Env512J6_eq ▸ GenericW.compiledRecEnv512J6_17_bound

private theorem cBody17Env512J5_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J5 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512J5 : Nat := Classical.choose cBody17Env512J5_exists
theorem cBody17Env512J5_eq :
    cBody17Env512J5 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J5 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512J5_exists
theorem cBody17Env512J5_le : cBody17Env512J5 ≤ 4000000 := cBody17Env512J5_eq ▸ GenericW.compiledRecEnv512J5_17_bound

private theorem cBody17Env512J4_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J4 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512J4 : Nat := Classical.choose cBody17Env512J4_exists
theorem cBody17Env512J4_eq :
    cBody17Env512J4 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J4 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512J4_exists
theorem cBody17Env512J4_le : cBody17Env512J4 ≤ 4000000 := cBody17Env512J4_eq ▸ GenericW.compiledRecEnv512J4_17_bound

private theorem cBody17Env512J3_exists :
    ∃ n : Nat, n = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J3 GenericW.fixupSpec17 0) := ⟨_, rfl⟩
def cBody17Env512J3 : Nat := Classical.choose cBody17Env512J3_exists
theorem cBody17Env512J3_eq :
    cBody17Env512J3 = LocalFour.CatProg.finish (GenericW.compiledProgramFnW GenericW.arithSpecEnv512J3 GenericW.fixupSpec17 0) :=
  Classical.choose_spec cBody17Env512J3_exists
theorem cBody17Env512J3_le : cBody17Env512J3 ≤ 4000000 := cBody17Env512J3_eq ▸ GenericW.compiledRecEnv512J3_17_bound

private theorem compileLower_finish_zero {n e : Nat} (q y : Wire) (p : Straight n 0 e) (start : Nat) :
    (LocalFour.compileLower q y p start Fin.elim0).finish =
      start + (LocalFour.compileLower q y p 0 Fin.elim0).finish := by
  have h1 := LocalFour.compileLower_finish q y p start Fin.elim0
  have h0 := LocalFour.compileLower_finish q y p 0 Fin.elim0
  omega

private theorem compileLower_finish_le {n e : Nat} (q y : Wire) (p : Straight n 0 e)
    (E A B : Nat) (he : e ≤ E) (ha : AndGadget.added p ≤ A) (hB : E + A ≤ B) :
    (LocalFour.compileLower q y p 0 Fin.elim0).finish ≤ B := by
  have h0 := LocalFour.compileLower_finish q y p 0 Fin.elim0
  omega

theorem first20Cat_finish_eq (start : Nat) :
    (LocalFour.compileLower 0 1 (first20RawWin.program 0) start Fin.elim0).finish = start + cFirst20 := by
  rw [cFirst20_eq]
  exact compileLower_finish_zero 0 1 (first20RawWin.program 0) start

theorem first20Cat_count_le : cFirst20 ≤ 388796 := by
  rw [cFirst20_eq]
  exact compileLower_finish_le 0 1 (first20RawWin.program 0) 194405 194391 388796
    (by change 0 + 194405 ≤ 194405; omega)
    (by unfold first20RawWin First20Signed.windowGeneric; rw [added_reindex]; exact First20Signed.program_added 0)
    (by omega)

def first20Core (start : Nat) : Straight 3407872 start (start + cFirst20) :=
  ((literalProgram [.X 836]).append
    (castFinish (first20Cat_finish_eq start)
      (LocalFour.compileLower 0 1 (first20RawWin.program 0) start Fin.elim0).program)).append
    (literalProgram [.X 836])

def first20CatWin : Window 3407872 :=
  ⟨First20Signed.bits.reverse, cFirst20,
    fun start => (ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Left))).append
      (first20Core start)⟩

def bodyCatWin : Digit25 → Window 3407872
  | .left18 j =>
    if j.val = 10 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env485,
        fun start => castFinish (congrArg (start + ·) cBody17Env485_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv485_17 start)))⟩
    else if j.val = 9 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512X,
        fun start => castFinish (congrArg (start + ·) cBody17Env512X_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512X_17 start)))⟩
    else if j.val = 8 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512Y,
        fun start => castFinish (congrArg (start + ·) cBody17Env512Y_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512Y_17 start)))⟩
    else if j.val = 7 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512J7,
        fun start => castFinish (congrArg (start + ·) cBody17Env512J7_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512J7_17 start)))⟩
    else if j.val = 6 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512J6,
        fun start => castFinish (congrArg (start + ·) cBody17Env512J6_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512J6_17 start)))⟩
    else if j.val = 5 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512J5,
        fun start => castFinish (congrArg (start + ·) cBody17Env512J5_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512J5_17 start)))⟩
    else if j.val = 4 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512J4,
        fun start => castFinish (congrArg (start + ·) cBody17Env512J4_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512J4_17 start)))⟩
    else if j.val = 3 then
      ⟨(GenericW.bankW 17).reverse, cBody17Env512J3,
        fun start => castFinish (congrArg (start + ·) cBody17Env512J3_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv512J3_17 start)))⟩
    else
      ⟨(GenericW.bankW 17).reverse, cBody17,
        fun start => castFinish (congrArg (start + ·) cBody17_eq.symm)
          (reindexStraight (row25 (.left18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgram17 start)))⟩
  | .left19 j =>
    if j.val = 1 then
      ⟨(GenericW.bankW 18).reverse, cBody18Env500,
        fun start => castFinish (congrArg (start + ·) cBody18Env500_eq.symm)
          (reindexStraight (row25 (.left19 j))
            (relabelStraight GenericW.compact1608 (GenericW.compiledProgramEnv500_18 start)))⟩
    else
      ⟨(GenericW.bankW 18).reverse, cBody18Env510,
        fun start => castFinish (congrArg (start + ·) cBody18Env510_eq.symm)
          (reindexStraight (row25 (.left19 j))
            (relabelStraight GenericW.compact1608 (GenericW.compiledProgramEnv510_18 start)))⟩
  | .right17 j =>
    if j.val < 6 then
      ⟨(GenericW.bankW 16).reverse, cBody16Env460,
        fun start => castFinish (congrArg (start + ·) cBody16Env460_eq.symm)
          (reindexStraight (row25 (.right17 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv460_16 start)))⟩
    else
      ⟨(GenericW.bankW 16).reverse, cBody16Env465,
        fun start => castFinish (congrArg (start + ·) cBody16Env465_eq.symm)
          (reindexStraight (row25 (.right17 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv465_16 start)))⟩
  | .right18 j =>
    ⟨(GenericW.bankW 17).reverse, cBody17Env465,
      fun start => castFinish (congrArg (start + ·) cBody17Env465_eq.symm)
        (reindexStraight (row25 (.right18 j))
          (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv465_17 start)))⟩

theorem bodyCatWin_wires (d : Digit25) : (bodyCatWin d).wires = d.bank.reverse := by
  cases d <;> simp only [bodyCatWin] <;> (try split_ifs) <;> rfl

def rightHeadCatWin : Window 3407872 :=
  ⟨(GenericW.bankW 16).reverse, cBody16Env460,
    fun start => (ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Right))).append
      ((bodyCatWin rightHeadDigit).program start)⟩

def leftWins25Cat : List (Window 3407872) := first20CatWin :: leftDigits25.map bodyCatWin
def rightWins25Cat : List (Window 3407872) := rightHeadCatWin :: rightTailDigits25.map bodyCatWin

def leftMeta25Cat : List (Nat × Nat) :=
  (cFirst20, 20) :: List.replicate 3 (cBody17, 18) ++ [(cBody17Env512J3, 18), (cBody17Env512J4, 18), (cBody17Env512J5, 18), (cBody17Env512J6, 18), (cBody17Env512J7, 18), (cBody17Env512Y, 18), (cBody17Env512X, 18), (cBody18Env510, 19), (cBody18Env500, 19), (cBody17Env485, 18)]

def rightMeta25Cat : List (Nat × Nat) :=
  List.replicate 6 (cBody16Env460, 17) ++ List.replicate 4 (cBody16Env465, 17) ++ List.replicate 2 (cBody17Env465, 18)

theorem leftWins25Cat_meta : leftWins25Cat.map (fun w => (w.count, w.wires.length)) = leftMeta25Cat := by
  simp only [leftWins25Cat, leftMeta25Cat, leftDigits25, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, first20CatWin, List.length_reverse, First20Signed.bits_length]
  simp [List.ofFn_succ, List.replicate, bodyCatWin, GenericW.bankW_length]

theorem rightWins25Cat_meta : rightWins25Cat.map (fun w => (w.count, w.wires.length)) = rightMeta25Cat := by
  simp only [rightWins25Cat, rightMeta25Cat, rightTailDigits25, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, rightHeadCatWin, List.length_reverse, GenericW.bankW_length]
  simp [List.ofFn_succ, List.replicate, bodyCatWin, GenericW.bankW_length]

theorem leftWins25Cat_count_eq :
    axisCount leftWins25Cat = cFirst20 + 20 + 3 * (cBody17 + 18) + (cBody17Env512J3 + 18) + (cBody17Env512J4 + 18) + (cBody17Env512J5 + 18) + (cBody17Env512J6 + 18) + (cBody17Env512J7 + 18) + (cBody17Env512Y + 18) + (cBody17Env512X + 18) + (cBody18Env510 + 19) + (cBody18Env500 + 19) + (cBody17Env485 + 18) := by
  rw [← recordCount_eq_axisCount, leftWins25Cat_meta]
  simp only [leftMeta25Cat, List.replicate, List.cons_append, List.nil_append, recordCount]
  omega

theorem rightWins25Cat_count_eq :
    axisCount rightWins25Cat = 6 * (cBody16Env460 + 17) + 4 * (cBody16Env465 + 17) + 2 * (cBody17Env465 + 18) := by
  rw [← recordCount_eq_axisCount, rightWins25Cat_meta]
  simp only [rightMeta25Cat, List.replicate, List.cons_append, List.nil_append, recordCount]
  omega

def leftPositions25Cat : List Nat := positions leftMeta25Cat 0
def rightPositions25Cat : List Nat := positions rightMeta25Cat (axisCount leftWins25Cat)

theorem leftPositions25Cat_length : leftPositions25Cat.length = 256 := by
  simp only [leftPositions25Cat, positions_length, leftMeta25Cat, List.replicate,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rfl

theorem rightPositions25Cat_length : rightPositions25Cat.length = 206 := by
  simp only [rightPositions25Cat, positions_length, rightMeta25Cat, List.replicate,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  rfl

def trialPositions25Cat : TrialPositions params256 where
  left := ⟨leftPositions25Cat.toArray, by
    simpa only [List.size_toArray, params256] using leftPositions25Cat_length⟩
  right := ⟨rightPositions25Cat.toArray, by
    simpa only [List.size_toArray, params256] using rightPositions25Cat_length⟩

theorem leftPositions25Cat_bound (i : Nat) (hi : i ∈ trialPositions25Cat.left.toList) :
    i < axisCount leftWins25Cat := by
  have hi' : i ∈ leftPositions25Cat := by simpa [trialPositions25Cat] using hi
  have hb := positions_bounds leftMeta25Cat 0 i hi'
  have hr : recordCount leftMeta25Cat = axisCount leftWins25Cat := by
    rw [← leftWins25Cat_meta, recordCount_eq_axisCount]
  omega

theorem rightPositions25Cat_bound (i : Nat) (hi : i ∈ trialPositions25Cat.right.toList) :
    i < axisCount leftWins25Cat + axisCount rightWins25Cat := by
  have hi' : i ∈ rightPositions25Cat := by simpa [trialPositions25Cat] using hi
  have hb := positions_bounds rightMeta25Cat (axisCount leftWins25Cat) i hi'
  have hr : recordCount rightMeta25Cat = axisCount rightWins25Cat := by
    rw [← rightWins25Cat_meta, recordCount_eq_axisCount]
  omega

def cursor25Cat : Nat := axisCount leftWins25Cat + axisCount rightWins25Cat + resetWires.length
def cursor25Mid : Nat := cursor25Cat + 3586

def leftFinPositions25Cat : List (Fin cursor25Cat) :=
  trialPositions25Cat.left.toList.attach.map fun i =>
    ⟨i.val, (leftPositions25Cat_bound i.val i.property).trans_le (by unfold cursor25Cat; omega)⟩

theorem leftFinPositions25Cat_length : leftFinPositions25Cat.length = 256 := by
  simp [leftFinPositions25Cat, params256]

def leftBits25Cat : Vector (Fin cursor25Cat) 256 :=
  Vector.ofFn fun i => leftFinPositions25Cat[i.val]'(by rw [leftFinPositions25Cat_length]; exact i.isLt)

theorem leftBits25Cat_vals : leftBits25Cat.map Fin.val = trialPositions25Cat.left := by
  apply Vector.ext; intro i hi
  simp [leftBits25Cat, leftFinPositions25Cat]; rfl

def rightFinPositions25Cat : List (Fin cursor25Cat) :=
  trialPositions25Cat.right.toList.attach.map fun i =>
    ⟨i.val, (rightPositions25Cat_bound i.val i.property).trans_le (by unfold cursor25Cat; omega)⟩

theorem rightFinPositions25Cat_length : rightFinPositions25Cat.length = 206 := by
  simp [rightFinPositions25Cat, params256]

def rightBits25Cat : Vector (Fin cursor25Cat) 206 :=
  Vector.ofFn fun i => rightFinPositions25Cat[i.val]'(by rw [rightFinPositions25Cat_length]; exact i.isLt)

theorem rightBits25Cat_vals : rightBits25Cat.map Fin.val = trialPositions25Cat.right := by
  apply Vector.ext; intro i hi
  simp [rightBits25Cat, rightFinPositions25Cat]; rfl

def rightBits25Mid : Vector (Fin cursor25Mid) 206 :=
  rightBits25Cat.map fun i => ⟨i.val, i.isLt.trans_le (by unfold cursor25Mid; omega)⟩

def readoutL25 : Straight 3407872 cursor25Cat cursor25Mid :=
  castFinish (by unfold cursor25Mid; omega) (Readout5.suffix5 3407872 cursor25Cat 256 leftBits25Cat)

def readoutR25 : Straight 3407872 cursor25Mid (cursor25Mid + 3298) :=
  castFinish (by omega) (Readout6.suffix6 3407872 cursor25Mid 206 rightBits25Mid)

def readout25Cat : Straight 3407872 cursor25Cat (cursor25Cat + 6884) :=
  castFinish (by unfold cursor25Mid; omega) (readoutL25.append readoutR25)

/-- Frame-free physical program: starts directly on `ket zeroBasisState`, prepares catalyst wire `1`,
    runs left and right catalyst axes, and resets `resetWires`. -/
def program25Cat : Straight 3407872 0 cursor25Cat :=
  AndGadget.literals (Catalyst.prepare 1)
    (castFinish (show 0 + axisCount leftWins25Cat + axisCount rightWins25Cat + resetWires.length = cursor25Cat by unfold cursor25Cat; omega)
      (((CatAxis.axisCat 1 leftWins25Cat 0 List.nil).append
        (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)).append
          (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires)))

def fullProgram25Cat : Straight 3407872 0 (cursor25Cat + 6884) :=
  program25Cat.append readout25Cat

def rawEntry25Cat : StraightEntry := Single.fixedEntry coefficientAt25 fullProgram25Cat

def rawLayout25Cat : DecodeLayout :=
  ⟨.wrappedShift, params256,
    offsets14.map (fun p => ⟨Readout5.wordAt5 leftBits25Cat p.1, Readout6.wordAt6 rightBits25Mid p.2⟩), by
    simp only [List.length_map, offsets14_length]; decide⟩

/-! ### Ideal window models on `root := zeroBasisState` -/

def SignedWeights25 (Q P : Point) : List Digit25 → Prop
  | List.nil => True
  | w :: ws => w.base Q = P ∧ w.exponent = (ws.map Digit25.width).sum ∧ SignedWeights25 Q P ws

theorem left_signed_weights25 (Q : Point) : SignedWeights25 Q G leftDigits25 := by
  norm_num [leftDigits25, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    SignedWeights25, Digit25.exponent, Digit25.base, Digit25.width, Digit25.k]

theorem right_signed_weights25 (Q : Point) : SignedWeights25 Q Q rightDigits25 := by
  norm_num [rightDigits25, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    SignedWeights25, Digit25.exponent, Digit25.base, Digit25.width, Digit25.k]

theorem modelWeights25 {n : Nat} {read : ConstantBit n → Bool}
    (Q P : Point) (hr : order • P = 0) (f : Digit25 → WindowModel read)
    (hwidth : ∀ w, (f w).physical.wires.length = w.width)
    (hpoint : ∀ w v, (f w).point v = Width16Schedule.increment (w.base Q) w.width w.exponent v)
    (hbias : ∀ w, (f w).bias = offsetScalar w.width w.exponent • w.base Q)
    (ws : List Digit25) (hw : SignedWeights25 Q P ws) : ModelWeights P (ws.map f) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    constructor
    · intro v
      have hwidths : ((ws.map f).map (fun x => x.physical.wires.length)).sum =
          (ws.map Digit25.width).sum := by simp only [List.map_map, Function.comp_def, hwidth]
      rw [hwidths, ← hw.2.1, hpoint, hbias, hw.1]
      exact Width16Schedule.increment_offset_ge1 P hr w.width w.exponent v w.width_ge1
    · exact ih hw.2.2

theorem first20_signed_eq (Q : Point) (hQ : order • Q = 0) (v : Nat) (hv : v < 1048576) :
    First20Signed.signedPoint (fun a => coefficientAt25 (firstRow25 a)) Q v = initialPoint25 Q v := by
  unfold First20Signed.signedPoint First20Signed.tablePoint
  have hpos (a : Nat) :
      constantPoint Q (coefficientAt25 (firstRow25 ⟨a % 524288, Nat.mod_lt _ (by decide +kernel)⟩)) =
        (2 * (a % 524288) + 1) • ((halfOrder * 2 ^ 236) • G) := by
    rw [coefficientAt25_first, initialCoefficients25_point Q hQ]
    unfold initialPositivePoint25 Single.oddScalar
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 236) halfOrder, mul_smul]
  have hs := Width16Actual.signed_magnitude ((halfOrder * 2 ^ 236) • G) 524288 v (by decide) (by omega)
  have hinc : Width16Schedule.increment G 20 236 v =
      (2 * (v : Int) - 2 * (524288 : Nat) + 1) • ((halfOrder * 2 ^ 236) • G) := by
    unfold Width16Schedule.increment
    rw [show (2 : Int) ^ 20 = 2 * (524288 : Nat) by norm_num]
  rw [initialPoint25, hinc, ← hs]
  simp only [hpos, show 524288 - 1 = 524287 from rfl]

theorem first20Win_law : WindowLaw coefficientAt25 first20RawWin
    (First20Signed.update initialPoint25) First20Signed.Input := by
  apply First20Signed.window_law_generic
  · intro Q hQ _ a
    rw [coefficientAt25_first, initialCoefficients25_point Q hQ]
    exact initialPositivePoint25_ne_zero a.val a.isLt
  · intro Q hQ _ v hv
    exact first20_signed_eq Q hQ v hv

theorem signedDeltaW_eq (Q : Point) (hQ : order • Q = 0) (d : Digit25) (bs : BasisState) :
    GenericW.signedDeltaW d.k (wideCoeffs25 d) Q bs =
      Width16Schedule.increment (d.base Q) d.width d.exponent (GenericW.rawBankW d.k bs) := by
  have hsplit := GenericW.rawBankW_split d.k bs
  have hltK := GenericW.rawW_lt d.k bs
  have hltW : GenericW.rawBankW d.k bs < 2 * 2 ^ d.k := by
    cases hb : bs (GenericW.signBitW d.k) <;> simp [hb] at hsplit <;> omega
  have hpos (a : Nat) :
      constantPoint Q (wideCoeffs25 d (GenericW.rowsW d.k a)) =
        (2 * (a % 2 ^ d.k) + 1) • ((halfOrder * 2 ^ d.exponent) • d.base Q) := by
    rw [wideCoeffs25, GenericW.rowsW, signedCoefficients25_point Q hQ]
    unfold positivePoint25 Single.oddScalar
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d.exponent) halfOrder, mul_smul]
  have hs := Width16Actual.signed_magnitude ((halfOrder * 2 ^ d.exponent) • d.base Q) (2 ^ d.k)
    (GenericW.rawBankW d.k bs) (by positivity) hltW
  have hpowZ : (2 : Int) ^ d.width = 2 * ((2 ^ d.k : Nat) : Int) := by
    have hnat : 2 ^ d.width = 2 * 2 ^ d.k := by rw [Digit25.width, pow_succ']
    exact_mod_cast hnat
  have hinc : Width16Schedule.increment (d.base Q) d.width d.exponent (GenericW.rawBankW d.k bs) =
      (2 * ((GenericW.rawBankW d.k bs : Nat) : Int) - 2 * ((2 ^ d.k : Nat) : Int) + 1) •
        ((halfOrder * 2 ^ d.exponent) • d.base Q) := by
    unfold Width16Schedule.increment; rw [hpowZ]
  rw [hinc, ← hs, GenericW.signedDeltaW]
  cases hb : bs (GenericW.signBitW d.k) with
  | false =>
    simp only [hb, Bool.toNat_false, mul_zero, add_zero] at hsplit
    have hlt : GenericW.rawBankW d.k bs < 2 ^ d.k := by omega
    have hmod : (2 ^ d.k - 1 - GenericW.rawW d.k bs) % 2 ^ d.k = 2 ^ d.k - 1 - GenericW.rawW d.k bs :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, hlt, hltK, hpos, hsplit, hmod]
  | true =>
    simp only [hb, Bool.toNat_true, mul_one] at hsplit
    have hge : ¬ GenericW.rawBankW d.k bs < 2 ^ d.k := by omega
    have hsub : GenericW.rawBankW d.k bs - 2 ^ d.k = GenericW.rawW d.k bs := by omega
    have hmod : GenericW.rawW d.k bs % 2 ^ d.k = GenericW.rawW d.k bs := Nat.mod_eq_of_lt hltK
    simp only [↓reduceIte, hge, hpos, hsub, hmod]

theorem signedDeltaW_phaseWord (Q : Point) (hQ : order • Q = 0) (d : Digit25)
    (input : List Bool) (hlen : input.length = d.width) (s : BasisState) :
    GenericW.signedDeltaW d.k (wideCoeffs25 d) Q (phaseWordState d.bank input s) =
      Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input) := by
  rw [signedDeltaW_eq Q hQ d]
  have hr : GenericW.rawBankW d.k (phaseWordState d.bank input s) = boolWordToNat input := by
    rw [GenericW.rawBankW, WEX.tableAddress_word]
    exact congrArg boolWordToNat
      (phaseWordState_word d.bank (GenericW.bankW_nodup d.k) input (by simpa [Digit25.bank, Digit25.width, GenericW.bankW_length] using hlen) s)
  rw [hr]

def first20Model (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowModel (readConstant coefficientAt25 Q) where
  physical := ⟨First20Signed.bits.reverse, 0, fun _ => .done⟩
  point := initialPoint25 Q
  bias := offsetScalar 20 236 • G
  ideal := (Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)).comp
    (Quantum.run (sineFromPlus top10Left))
  valid := fun _ => False
  nodup := List.nodup_reverse.mpr First20Signed.bits_nodup
  coherent := fun _ _ => ⟨[1], .cons (fun _ h => False.elim h) .nil, by simp⟩

def bodyModel (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit25) :
    WindowModel (readConstant coefficientAt25 Q) where
  physical := ⟨d.bank.reverse, 0, fun _ => .done⟩
  point := Width16Schedule.increment (d.base Q) d.width d.exponent
  bias := offsetScalar d.width d.exponent • d.base Q
  ideal := Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
  valid := fun _ => False
  nodup := List.nodup_reverse.mpr (GenericW.bankW_nodup d.k)
  coherent := fun _ _ => ⟨[1], .cons (fun _ h => False.elim h) .nil, by simp⟩

def rightHeadModel (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowModel (readConstant coefficientAt25 Q) where
  physical := ⟨rightHeadDigit.bank.reverse, 0, fun _ => .done⟩
  point := (bodyModel Q hQ hn rightHeadDigit).point
  bias := (bodyModel Q hQ hn rightHeadDigit).bias
  ideal := (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW rightHeadDigit.k (wideCoeffs25 rightHeadDigit) Q)).comp
    (Quantum.run (sineFromPlus top10Right))
  valid := fun _ => False
  nodup := List.nodup_reverse.mpr (GenericW.bankW_nodup 16)
  coherent := fun _ _ => ⟨[1], .cons (fun _ h => False.elim h) .nil, by simp⟩

theorem zeroBasisState_clean20 : Clean First20Signed.bits zeroBasisState := fun _ _ => rfl

theorem pointWrite_zero_cleanW {k : Nat} (hk : k ≤ 18) (P : Point) :
    Clean (GenericW.bankW k) (pointWrite P zeroBasisState) := fun w hw => by
  rw [pointWrite_frame P zeroBasisState w (bankW_not_point hk w hw)]; rfl

theorem first20Model_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowedFirstRule zeroBasisState (ket zeroBasisState) (first20Model Q hQ hn) := by
  refine ⟨by change First20Signed.bits.reverse.length ≥ 10; simp [First20Signed.bits_length], ?_⟩
  intro prior output
  change fourierBranch .inverse First20Signed.bits.reverse prior output
      (Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)
        (Quantum.run (sineFromPlus top10Left)
          (Quantum.run (First20Signed.bits.reverse.reverse.map Gate.H) (ket zeroBasisState)))) = _
  rw [List.reverse_reverse]
  have hdrop : First20Signed.bits.drop (First20Signed.bits.length - 10) = top10Left := by
    simp [top10Left, First20Signed.bits_length]
  have hsb := sineFromPlus_bank First20Signed.bits (by simp [First20Signed.bits_length])
    First20Signed.bits_nodup zeroBasisState zeroBasisState_clean20
  rw [hdrop] at hsb
  rw [hsb, map_smul, map_smul, stateLinear_list_sum, stateLinear_list_sum, List.map_map, List.map_map]
  simp only [Function.comp_def, map_smul, List.length_reverse]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlen : input.length = First20Signed.bits.length := (fourierOutcomes_mem _ _).mp hi
  have hupd : First20Signed.update initialPoint25 Q (phaseWordState First20Signed.bits input zeroBasisState) =
      pointWrite (initialPoint25 Q (boolWordToNat input)) (phaseWordState First20Signed.bits input zeroBasisState) := by
    unfold First20Signed.update
    rw [WEX.tableAddress_word, phaseWordState_word First20Signed.bits First20Signed.bits_nodup input hlen]
  have hket : Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)
      (ket (phaseWordState First20Signed.bits input zeroBasisState)) =
      ket (pointWrite (initialPoint25 Q (boolWordToNat input))
        (phaseWordState First20Signed.bits input zeroBasisState)) := by
    simp only [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hupd]
  rw [hket, fourierBranch_ket,
    Mixed.branchCoeff_amplitude' .inverse First20Signed.bits.reverse (List.nodup_reverse.mpr First20Signed.bits_nodup)]
  have hmap : First20Signed.bits.reverse.map
      (pointWrite (initialPoint25 Q (boolWordToNat input))
        (phaseWordState First20Signed.bits input zeroBasisState)) = input.reverse := by
    rw [List.map_reverse]; congr 1
    have hf : First20Signed.bits.map
        (pointWrite (initialPoint25 Q (boolWordToNat input))
          (phaseWordState First20Signed.bits input zeroBasisState)) =
        First20Signed.bits.map (phaseWordState First20Signed.bits input zeroBasisState) := by
      apply List.map_congr_left; intro v hv
      exact pointWrite_frame _ _ _ (First20Signed.bits_not_point v hv)
    rw [hf]
    exact phaseWordState_word First20Signed.bits First20Signed.bits_nodup input hlen zeroBasisState
  have hclr : fourierClear First20Signed.bits.reverse
      (pointWrite (initialPoint25 Q (boolWordToNat input))
        (phaseWordState First20Signed.bits input zeroBasisState)) =
      pointWrite (initialPoint25 Q (boolWordToNat input)) zeroBasisState :=
    clear_assigned_point First20Signed.bits input zeroBasisState zeroBasisState_clean20
      (fun v hv hp => First20Signed.bits_not_point v hv hp) (initialPoint25 Q (boolWordToNat input))
  rw [hmap, hclr, smul_smul]; rfl

theorem bodyModel_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit25) :
    PointRule zeroBasisState (bodyModel Q hQ hn d) := by
  intro prior output P
  have hnot := bankW_not_point d.k_hi
  have hnd := GenericW.bankW_nodup d.k
  have hblen : d.bank.length = d.width := GenericW.bankW_length d.k
  change fourierBranch .inverse d.bank.reverse prior output
      (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
        (Quantum.run (d.bank.reverse.reverse.map Gate.H) (ket (pointWrite P zeroBasisState)))) = _
  rw [List.reverse_reverse, phaseHadamards_uniform d.bank hnd _ (pointWrite_zero_cleanW d.k_hi P)]
  simp only [phaseUniformSum, map_smul, stateLinear_list_sum, List.map_map, Function.comp_def, List.length_reverse]
  rw [show (bodyModel Q hQ hn d).physical.wires.length = d.bank.length by simp [bodyModel]]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlen : input.length = d.width := by simpa [hblen] using (fourierOutcomes_mem _ _).mp hi
  have hcoords : pointStateCoordinates (phaseWordState d.bank input (pointWrite P zeroBasisState)) =
      fig14PointEncoding P := by
    rw [phaseWordState_pointWrite d.bank hnot, pointWrite_coordinates]
  have hupd : GenericW.updateW d.k (wideCoeffs25 d) Q (phaseWordState d.bank input (pointWrite P zeroBasisState)) =
      pointWrite (P + (bodyModel Q hQ hn d).point (boolWordToNat input))
        (phaseWordState d.bank input (pointWrite P zeroBasisState)) := by
    rw [GenericW.updateW_eq hcoords, signedDeltaW_phaseWord Q hQ d input hlen]; rfl
  rw [Mixed.lmap_ket', hupd, fourierBranch_ket,
    Mixed.branchCoeff_amplitude' .inverse d.bank.reverse (List.nodup_reverse.mpr hnd)]
  have hmap : d.bank.reverse.map
      (pointWrite (P + (bodyModel Q hQ hn d).point (boolWordToNat input))
        (phaseWordState d.bank input (pointWrite P zeroBasisState))) = input.reverse := by
    rw [List.map_reverse]; congr 1
    have hf : d.bank.map
        (pointWrite (P + (bodyModel Q hQ hn d).point (boolWordToNat input))
          (phaseWordState d.bank input (pointWrite P zeroBasisState))) =
        d.bank.map (phaseWordState d.bank input (pointWrite P zeroBasisState)) := by
      apply List.map_congr_left; intro v hv; exact pointWrite_frame _ _ _ (hnot v hv)
    rw [hf]
    exact phaseWordState_word d.bank hnd input (by simpa [hblen] using hlen) _
  have hclr : fourierClear d.bank.reverse
      (pointWrite (P + (bodyModel Q hQ hn d).point (boolWordToNat input))
        (phaseWordState d.bank input (pointWrite P zeroBasisState))) =
      pointWrite (P + (bodyModel Q hQ hn d).point (boolWordToNat input)) zeroBasisState := by
    rw [clear_assigned_point d.bank input (pointWrite P zeroBasisState) (pointWrite_zero_cleanW d.k_hi P)
      hnot, pointWrite_overwrite]
  rw [hmap, hclr]

theorem rightHeadModel_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowedPointRule zeroBasisState (rightHeadModel Q hQ hn) := by
  have hnot := bankW_not_point (k := 16) (by decide)
  have hnd := GenericW.bankW_nodup 16
  refine ⟨by change (GenericW.bankW 16).reverse.length ≥ 10; simp [GenericW.bankW_length], ?_⟩
  intro prior output P
  change fourierBranch .inverse (GenericW.bankW 16).reverse prior output
      (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW 16 (wideCoeffs25 rightHeadDigit) Q)
        (Quantum.run (sineFromPlus top10Right)
          (Quantum.run ((GenericW.bankW 16).reverse.reverse.map Gate.H) (ket (pointWrite P zeroBasisState))))) = _
  rw [List.reverse_reverse]
  have hdrop : (GenericW.bankW 16).drop ((GenericW.bankW 16).length - 10) = top10Right := by
    simp [top10Right, GenericW.bankW_length]
  have hsb := sineFromPlus_bank (GenericW.bankW 16) (by simp [GenericW.bankW_length]) hnd
    (pointWrite P zeroBasisState) (pointWrite_zero_cleanW (by decide) P)
  rw [hdrop] at hsb
  rw [hsb, map_smul, map_smul, stateLinear_list_sum, stateLinear_list_sum, List.map_map, List.map_map]
  simp only [Function.comp_def, map_smul, List.length_reverse]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlen : input.length = 17 := by simpa [GenericW.bankW_length] using (fourierOutcomes_mem _ _).mp hi
  have hcoords : pointStateCoordinates (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState)) =
      fig14PointEncoding P := by
    rw [phaseWordState_pointWrite (GenericW.bankW 16) hnot, pointWrite_coordinates]
  have hupd : GenericW.updateW 16 (wideCoeffs25 rightHeadDigit) Q
        (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState)) =
      pointWrite (P + (rightHeadModel Q hQ hn).point (boolWordToNat input))
        (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState)) := by
    have hsd : GenericW.signedDeltaW 16 (wideCoeffs25 rightHeadDigit) Q
        (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState)) =
        (rightHeadModel Q hQ hn).point (boolWordToNat input) :=
      signedDeltaW_phaseWord Q hQ rightHeadDigit input hlen (pointWrite P zeroBasisState)
    rw [GenericW.updateW_eq hcoords, hsd]
  rw [Mixed.lmap_ket', hupd, fourierBranch_ket,
    Mixed.branchCoeff_amplitude' .inverse (GenericW.bankW 16).reverse (List.nodup_reverse.mpr hnd)]
  have hmap : (GenericW.bankW 16).reverse.map
      (pointWrite (P + (rightHeadModel Q hQ hn).point (boolWordToNat input))
        (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState))) = input.reverse := by
    rw [List.map_reverse]; congr 1
    have hf : (GenericW.bankW 16).map
        (pointWrite (P + (rightHeadModel Q hQ hn).point (boolWordToNat input))
          (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState))) =
        (GenericW.bankW 16).map (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState)) := by
      apply List.map_congr_left; intro v hv; exact pointWrite_frame _ _ _ (hnot v hv)
    rw [hf]
    exact phaseWordState_word (GenericW.bankW 16) hnd input (by simpa [GenericW.bankW_length] using hlen) _
  have hclr : fourierClear (GenericW.bankW 16).reverse
      (pointWrite (P + (rightHeadModel Q hQ hn).point (boolWordToNat input))
        (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState))) =
      pointWrite (P + (rightHeadModel Q hQ hn).point (boolWordToNat input)) zeroBasisState := by
    rw [clear_assigned_point (GenericW.bankW 16) input (pointWrite P zeroBasisState) (pointWrite_zero_cleanW (by decide) P)
      hnot, pointWrite_overwrite]
  rw [hmap, hclr, smul_smul]; rfl

def leftModels25 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (WindowModel (readConstant coefficientAt25 Q)) :=
  first20Model Q hQ hn :: leftDigits25.map (bodyModel Q hQ hn)

def rightModels25 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (WindowModel (readConstant coefficientAt25 Q)) :=
  rightHeadModel Q hQ hn :: rightTailDigits25.map (bodyModel Q hQ hn)

theorem leftModels25_weights (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ModelWeights G (leftModels25 Q hQ hn) := by
  constructor
  · intro v
    have hw : ((leftDigits25.map (bodyModel Q hQ hn)).map (fun x => x.physical.wires.length)).sum = 236 := by
      simp only [List.map_map, Function.comp_def, bodyModel, List.length_reverse, Digit25.bank, GenericW.bankW_length]
      simp [leftDigits25, List.ofFn_succ, Digit25.k]
    rw [hw]
    exact Width16Schedule.increment_offset_ge1 G generator_nsmul_eq_zero 20 236 v (by decide)
  · exact modelWeights25 Q G generator_nsmul_eq_zero (bodyModel Q hQ hn)
      (fun w => by simp [bodyModel, Digit25.bank, Digit25.width, GenericW.bankW_length])
      (fun _ _ => rfl) (fun _ => rfl) leftDigits25 (left_signed_weights25 Q)

theorem rightModels25_weights (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ModelWeights Q (rightModels25 Q hQ hn) := by
  have hall := modelWeights25 Q Q hQ (bodyModel Q hQ hn)
    (fun w => by simp [bodyModel, Digit25.bank, Digit25.width, GenericW.bankW_length])
    (fun _ _ => rfl) (fun _ => rfl) rightDigits25 (right_signed_weights25 Q)
  rw [rightDigits25_cons, List.map_cons] at hall
  exact hall

/-! ### `ApproxCatWindow` instances (`first20`, `body`, `rightHead`) -/

def First20Input0 (s : BasisState) : Prop :=
  s 836 = false ∧ First20Signed.Input (s[836 ↦ true])

private theorem first20Input0_upd (s : BasisState) (w : Wire) (b : Bool)
    (hw : w ∈ First20Signed.bits) (hs : First20Input0 s) :
    First20Input0 (s[w ↦ b]) := by
  have hne : w ≠ 836 := fun e => wire836_not_first20Bits (e ▸ hw)
  refine ⟨by simp [upd, hne.symm, hs.1], ?_⟩
  have hsw : (s[w ↦ b])[836 ↦ true] = (s[836 ↦ true])[w ↦ b] := by
    funext u; by_cases hu : u = 836
    · subst hu; simp [upd, hne.symm]
    · by_cases huw : u = w <;> simp [upd, hu, huw, hne]
  rw [hsw]
  refine ⟨by simp [upd, hne.symm, hs.2.1], fun v hv hnb => ?_⟩
  have hvw : v ≠ w := fun e => hnb (e ▸ hw)
  simp only [upd, hvw, ↓reduceIte]
  exact hs.2.2 v hv hnb

private theorem zeroBasisState_first20Input0 : First20Input0 zeroBasisState :=
  ⟨rfl, by simp [upd], fun v hv _ => by simp [upd, hv, zeroBasisState]⟩

private theorem first20_input_clean01 (s : BasisState) (hs : First20Signed.Input s) :
    s 0 = false ∧ s 1 = false :=
  ⟨hs.2 0 (by decide) wire01_not_first20Bits.1, hs.2 1 (by decide) wire01_not_first20Bits.2⟩

theorem first20Core_wellFormed (start : Nat) : (first20Core start).WellFormed := by
  have hwfX : (literalProgram (n := 3407872) (s := start) [.X 836]).WellFormed :=
    literalProgram_wellFormed [.X 836] (fun g hg => by simp at hg; subst hg; trivial)
  have hwfX2 : (literalProgram (n := 3407872) (s := start + cFirst20) [.X 836]).WellFormed :=
    literalProgram_wellFormed [.X 836] (fun g hg => by simp at hg; subst hg; trivial)
  apply straight_append_wellFormed _ _ _ hwfX2
  apply straight_append_wellFormed _ _ hwfX
  rw [castFinish_wellFormed]
  have hsub := First20Signed.window_support_drop01 firstRow25 0
  have hf0 : Fresh 0 (first20RawWin.program 0) :=
    LocalFour.fresh_of_not_mem_straightWires _ _ (fun hm => by
      have := hsub hm; simp only [List.mem_range'_1] at this; omega)
  have hf1 : Fresh 1 (first20RawWin.program 0) :=
    LocalFour.fresh_of_not_mem_straightWires _ _ (fun hm => by
      have := hsub hm; simp only [List.mem_range'_1] at this; omega)
  exact LocalFour.compileLower_wellFormed 0 1 (first20RawWin.program 0) start Fin.elim0 hf0 hf1 (by decide)
    (First20Signed.window_wellFormed firstRow25 0)

private theorem boolWordToNat_injective : ∀ {a b : List Bool},
    a.length = b.length → boolWordToNat a = boolWordToNat b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [boolWordToNat] at hv
    have hxy : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
    subst hxy
    have hxs : boolWordToNat xs = boolWordToNat ys := by cases x <;> simp at hv <;> omega
    exact congrArg (x :: ·) (boolWordToNat_injective hl hxs)

private theorem list_sum_fourierOutcomes_eq_range (k : Nat) (f : Nat → ℝ) :
    ((fourierOutcomes k).map (fun b => f (boolWordToNat b))).sum =
      ∑ u ∈ Finset.range (2 ^ k), f u := by
  induction k generalizing f with
  | zero => simp [fourierOutcomes, boolWordToNat]
  | succ k ih =>
    simp only [fourierOutcomes, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      boolWordToNat, Bool.toNat_false, Bool.toNat_true, zero_add]
    rw [ih (fun n => f (2 * n)), ih (fun n => f (1 + 2 * n))]
    have heven : ∑ u ∈ Finset.range (2 ^ k), f (2 * u) +
        ∑ u ∈ Finset.range (2 ^ k), f (1 + 2 * u) =
        ∑ u ∈ Finset.range (2 ^ (k + 1)), f u := by
      rw [pow_succ, mul_comm (2 ^ k) 2]
      clear ih
      induction (2 ^ k) with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_succ,
          Finset.sum_range_succ, Finset.sum_range_succ]
        rw [show 1 + 2 * m = 2 * m + 1 by omega]
        linarith
    exact heven

private theorem phaseWordState_agree : ∀ (ws : List Wire) (inp : List Bool) (s₁ s₂ : BasisState)
    (w : Wire), ws.length = inp.length → w ∈ ws →
    phaseWordState ws inp s₁ w = phaseWordState ws inp s₂ w
  | [], [], _, _, _, _, hw => by cases hw
  | u :: us, b :: bs, s₁, s₂, w, hl, hw => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    by_cases hwu : w ∈ us
    · exact phaseWordState_agree us bs (s₁[u ↦ b]) (s₂[u ↦ b]) w hl hwu
    · have hwe : w = u := by
        rcases List.mem_cons.mp hw with rfl | hm
        · rfl
        · exact absurd hm hwu
      subst hwe
      simp only [phaseWordState]
      rw [phaseWordState_frame us bs (s₁[w ↦ b]) w hwu,
          phaseWordState_frame us bs (s₂[w ↦ b]) w hwu]
      simp [upd]
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | [], _ :: _, _, _, _, hl, _ => by simp at hl

private theorem pointWrite_agree_on_point (P : Point) (s₁ s₂ : BasisState) (w : Wire)
    (hw : w ∈ pointLogicalWires) : pointWrite P s₁ w = pointWrite P s₂ w := by
  have h1 := pointWrite_word P s₁
  have h2 := pointWrite_word P s₂
  have hmap : pointLogicalWires.map (pointWrite P s₁) = pointLogicalWires.map (pointWrite P s₂) :=
    h1.trans h2.symm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hgi := congrArg (fun l : List Bool => l[i]?) hmap
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi] using hgi

private theorem surroundX836_catCoherent_aux {start fin : Nat}
    (read : ConstantBit 3407872 → Bool) (mid : Straight 3407872 start fin)
    (Q : Point) (history : Fin start → Bool)
    (hmid : LocalFour.CatCoherent 1 (mid.instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)) First20Signed.Input) :
    LocalFour.CatCoherent 1
      ((((literalProgram (n := 3407872) (s := start) [.X 836]).append mid).append
        (literalProgram (n := 3407872) (s := fin) [.X 836])).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)) First20Input0 := by
  obtain ⟨cs, hal, hmass⟩ := hmid
  refine ⟨cs, ?_, hmass⟩
  have hlit_run (s : Nat) (h : Fin s → Bool) :
      ((literalProgram (n := 3407872) (s := s) [.X 836]).instantiate read h).run =
        [{ history := List.nil, kraus := Quantum.run [.X 836] }] := by
    rw [ChallengeMigration.literalProgram_run]
    change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run [.X 836]) }] : Instrument) = _
    simp
  rw [Single.append_run_history, Single.append_run_history, hlit_run]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def]
  have hhist0 : Single.historyAfter start history List.nil = history := by
    funext i; simp [Single.historyAfter, List.ofFn_getElem]
  rw [hhist0]
  have hfm : ∀ (f : InstrumentBranch → InstrumentBranch) (l : List InstrumentBranch),
      l.flatMap (fun a => [f a]) = l.map f := by
    intro f l; induction l with | nil => rfl | cons x xs ih => simp [ih]
  have hrun_eq :
      ((mid.instantiate read history).run.map
        (fun b => ({ history := List.nil, kraus := Quantum.run [.X 836] } : InstrumentBranch).seq b)).flatMap
        (fun a => ((literalProgram (n := 3407872) (s := fin) [.X 836]).instantiate
          read (Single.historyAfter fin history a.history)).run.map a.seq) =
      (mid.instantiate read history).run.map
        (fun b => (({ history := List.nil, kraus := Quantum.run [.X 836] } : InstrumentBranch).seq b).seq
          { history := List.nil, kraus := Quantum.run [.X 836] }) := by
    rw [List.flatMap_map]
    simp only [hlit_run, List.map_cons, List.map_nil]
    exact hfm _ _
  rw [hrun_eq, List.forall₂_map_left_iff]
  refine hal.imp (fun b c hb s hs => ?_)
  change Quantum.run ([.X 836] : Circuit) (b.kraus (Quantum.run ([.X 836] : Circuit) (LocalFour.Prep 1 (ket s)))) = _
  rw [LocalFour.prep_circuit 1 ([.X 836] : Circuit) (by decide) (ket s)]
  have hx1 : Quantum.run ([.X 836] : Circuit) (ket s) = ket (s[836 ↦ true]) := by
    rw [Quantum.run_singleton, applyGate_X_ket, hs.1]; rfl
  rw [hx1, hb (s[836 ↦ true]) hs.2, map_smul, LocalFour.prep_circuit 1 ([.X 836] : Circuit) (by decide)]
  rw [Mixed.lmap_ket', Mixed.lmap_ket']
  have haddr : tableAddressValue First20Signed.bits (s[836 ↦ true]) = tableAddressValue First20Signed.bits s :=
    WEX.tableAddressValue_congr _ _ _ (fun w hw => by
      have hne : w ≠ 836 := fun e => wire836_not_first20Bits (e ▸ hw)
      simp [upd, hne])
  have h836_np : (836 : Wire) ∉ pointLogicalWires := wire836_not_point
  have h836_upd : First20Signed.update initialPoint25 Q (s[836 ↦ true]) 836 = true := by
    unfold First20Signed.update
    rw [pointWrite_frame _ _ 836 h836_np]
    simp [upd]
  have hx2 : Quantum.run ([.X 836] : Circuit) (ket (First20Signed.update initialPoint25 Q (s[836 ↦ true]))) =
      ket (First20Signed.update initialPoint25 Q s) := by
    rw [Quantum.run_singleton, applyGate_X_ket, h836_upd, Bool.not_true]
    apply congrArg ket; funext w
    unfold First20Signed.update; rw [haddr]
    by_cases hw : w = 836
    · subst hw; rw [upd_same, pointWrite_frame _ _ 836 h836_np, hs.1]
    · simp only [upd, hw, ↓reduceIte]
      by_cases hp : w ∈ pointLogicalWires
      · exact pointWrite_agree_on_point _ _ _ w hp
      · rw [pointWrite_frame _ _ w hp, pointWrite_frame _ _ w hp]; simp [upd, hw]
  rw [hx2]

theorem first20Core_catCoherent (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    LocalFour.CatCoherent 1 ((first20Core start).instantiate (readConstant coefficientAt25 Q) history)
      (Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)) First20Input0 := by
  have hsub := First20Signed.window_support_drop01 firstRow25 0
  have hf0 : Fresh 0 (first20RawWin.program 0) :=
    LocalFour.fresh_of_not_mem_straightWires _ _ (fun hm => by
      have := hsub hm; simp only [List.mem_range'_1] at this; omega)
  have hf1 : Fresh 1 (first20RawWin.program 0) :=
    LocalFour.fresh_of_not_mem_straightWires _ _ (fun hm => by
      have := hsub hm; simp only [List.mem_range'_1] at this; omega)
  have hlo := LocalFour.compileLower_catCoherent 0 1 (first20RawWin.program 0) start Fin.elim0
    (readConstant coefficientAt25 Q) Fin.elim0 history (fun i => Fin.elim0 i)
    (First20Signed.window_wellFormed firstRow25 0) hf0 hf1 (by decide)
    _ First20Signed.Input first20_input_clean01 (first20Win_law Q hQ hn 0 Fin.elim0)
  unfold first20Core
  exact surroundX836_catCoherent_aux (readConstant coefficientAt25 Q)
    (castFinish (first20Cat_finish_eq start) (LocalFour.compileLower 0 1 (first20RawWin.program 0) start Fin.elim0).program)
    Q history (by rw [castFinish_instantiate]; exact hlo)

theorem bodyCatWin_wellFormed (d : Digit25) (start : Nat) : ((bodyCatWin d).program start).WellFormed := by
  cases d with
  | left18 j =>
    by_cases hj10 : j.val = 10
    · dsimp only [bodyCatWin]; rw [if_pos hj10]; dsimp only
      rw [castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv485_17_wellFormed start))
    · by_cases hj9 : j.val = 9
      · dsimp only [bodyCatWin]; rw [if_neg hj10, if_pos hj9]; dsimp only
        rw [castFinish_wellFormed]
        exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512X_17_wellFormed start))
      · by_cases hj8 : j.val = 8
        · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_pos hj8]; dsimp only
          rw [castFinish_wellFormed]
          exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512Y_17_wellFormed start))
        · by_cases hj7 : j.val = 7
          · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_pos hj7]; dsimp only
            rw [castFinish_wellFormed]
            exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512J7_17_wellFormed start))
          · by_cases hj6 : j.val = 6
            · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_pos hj6]; dsimp only
              rw [castFinish_wellFormed]
              exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512J6_17_wellFormed start))
            · by_cases hj5 : j.val = 5
              · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_pos hj5]; dsimp only
                rw [castFinish_wellFormed]
                exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512J5_17_wellFormed start))
              · by_cases hj4 : j.val = 4
                · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_pos hj4]; dsimp only
                  rw [castFinish_wellFormed]
                  exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512J4_17_wellFormed start))
                · by_cases hj3 : j.val = 3
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_pos hj3]; dsimp only
                    rw [castFinish_wellFormed]
                    exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv512J3_17_wellFormed start))
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_neg hj3]; dsimp only
                    rw [castFinish_wellFormed]
                    exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiled17_wellFormed start))
  | left19 j =>
    rcases j with ⟨_ | _ | n, hj⟩
    · change (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv510_18 start)))).WellFormed
      rw [castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv510_18_wellFormed start))
    · change (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv500_18 start)))).WellFormed
      rw [castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv500_18_wellFormed start))
    · omega
  | right17 j =>
    by_cases hj : j.val < 6
    · dsimp only [bodyCatWin]; rw [if_pos hj]; dsimp only
      rw [castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv460_16_wellFormed start))
    · dsimp only [bodyCatWin]; rw [if_neg hj]; dsimp only
      rw [castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv465_16_wellFormed start))
  | right18 j =>
    change (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv465_17 start)))).WellFormed
    rw [castFinish_wellFormed]
    exact (reindexStraight_wellFormed _ _).mpr ((relabelStraight_wellFormed _ _).mpr (GenericW.compiledEnv465_17_wellFormed start))

def Digit25.goodPred (Q : Point) : Digit25 → BasisState → Prop
  | .left18 j =>
    if j.val = 10 then GenericW.GoodWEnv485 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 9 then GenericW.GoodWEnv512X 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 8 then GenericW.GoodWEnv512Y 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 7 then GenericW.GoodWEnv512J7 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 6 then GenericW.GoodWEnv512J6 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 5 then GenericW.GoodWEnv512J5 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 4 then GenericW.GoodWEnv512J4 17 (wideCoeffs25 (.left18 j)) Q
    else if j.val = 3 then GenericW.GoodWEnv512J3 17 (wideCoeffs25 (.left18 j)) Q
    else GenericW.GoodW 17 (wideCoeffs25 (.left18 j)) Q
  | .left19 j =>
    if j.val = 1 then GenericW.GoodWEnv500 18 (wideCoeffs25 (.left19 j)) Q
    else GenericW.GoodWEnv510 18 (wideCoeffs25 (.left19 j)) Q
  | .right17 j =>
    if j.val < 6 then GenericW.GoodWEnv460 16 (wideCoeffs25 (.right17 j)) Q
    else GenericW.GoodWEnv465 16 (wideCoeffs25 (.right17 j)) Q
  | .right18 j => GenericW.GoodWEnv465 17 (wideCoeffs25 (.right18 j)) Q

def first20ApproxWin (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ApproxCatWindow 1 (readConstant coefficientAt25 Q) where
  model := first20Model Q hQ hn
  catPhys := first20CatWin
  pre := sineFromPlus top10Left
  core := first20Core
  prog_eq := fun _ => rfl
  pre_noY := fun hm => wire01_not_first20Bits.2 (top10Left_sub_bits (sineFromPlus_wires top10Left top10Left_length hm))
  pre_wf := sineFromPlus_wellFormed top10Left top10Left_length top10Left_nodup
  core_ideal := Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)
  ideal_eq := rfl
  wires_eq := rfl
  noY := fun hm => wire01_not_first20Bits.2 (List.mem_reverse.mp hm)
  goodPred := First20Input0
  catCoherent := first20Core_catCoherent Q hQ hn
  core_idealY := fun ψ hψ => by
    refine Support.linear _ _ _ (fun s hs => ?_) ψ hψ
    rw [Mixed.lmap_ket']; apply supportedOn_ket
    unfold First20Signed.update; rw [pointWrite_frame _ _ 1 wire1_not_point]; exact hs
  core_wf := first20Core_wellFormed

def bodyApproxWin (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit25) :
    ApproxCatWindow 1 (readConstant coefficientAt25 Q) where
  model := bodyModel Q hQ hn d
  catPhys := bodyCatWin d
  pre := List.nil
  core := (bodyCatWin d).program
  prog_eq := fun _ => by rw [CatAxis.compile_literalProgram_eq]; rfl
  pre_noY := by simp [circuitWires]
  pre_wf := fun g hg => by cases hg
  core_ideal := Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
  ideal_eq := by simp [bodyModel, Quantum.run]
  wires_eq := bodyCatWin_wires d
  noY := fun hm => wire1_not_bankW (List.mem_reverse.mp hm)
  goodPred := d.goodPred Q
  catCoherent := fun start history => by
    cases d with
    | left18 j =>
      by_cases hj10 : j.val = 10
      · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_pos hj10, if_pos hj10]; dsimp only
        rw [castFinish_instantiate, reindexStraight_instantiate,
          readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
            (fun a => coefficientAt25_row (.left18 j) a)]
        exact GenericW.compiledEnv485_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
          (wide25_nonzero Q hQ hn (.left18 j)) start history
      · by_cases hj9 : j.val = 9
        · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_pos hj9, if_pos hj9]; dsimp only
          rw [castFinish_instantiate, reindexStraight_instantiate,
            readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
              (fun a => coefficientAt25_row (.left18 j) a)]
          exact GenericW.compiledEnv512X_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
            (wide25_nonzero Q hQ hn (.left18 j)) start history
        · by_cases hj8 : j.val = 8
          · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_pos hj8, if_pos hj8]; dsimp only
            rw [castFinish_instantiate, reindexStraight_instantiate,
              readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                (fun a => coefficientAt25_row (.left18 j) a)]
            exact GenericW.compiledEnv512Y_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
              (wide25_nonzero Q hQ hn (.left18 j)) start history
          · by_cases hj7 : j.val = 7
            · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_pos hj7, if_pos hj7]; dsimp only
              rw [castFinish_instantiate, reindexStraight_instantiate,
                readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                  (fun a => coefficientAt25_row (.left18 j) a)]
              exact GenericW.compiledEnv512J7_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
                (wide25_nonzero Q hQ hn (.left18 j)) start history
            · by_cases hj6 : j.val = 6
              · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_pos hj6, if_pos hj6]; dsimp only
                rw [castFinish_instantiate, reindexStraight_instantiate,
                  readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                    (fun a => coefficientAt25_row (.left18 j) a)]
                exact GenericW.compiledEnv512J6_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
                  (wide25_nonzero Q hQ hn (.left18 j)) start history
              · by_cases hj5 : j.val = 5
                · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_pos hj5, if_pos hj5]; dsimp only
                  rw [castFinish_instantiate, reindexStraight_instantiate,
                    readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                      (fun a => coefficientAt25_row (.left18 j) a)]
                  exact GenericW.compiledEnv512J5_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
                    (wide25_nonzero Q hQ hn (.left18 j)) start history
                · by_cases hj4 : j.val = 4
                  · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_neg hj5, if_neg hj5, if_pos hj4, if_pos hj4]; dsimp only
                    rw [castFinish_instantiate, reindexStraight_instantiate,
                      readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                        (fun a => coefficientAt25_row (.left18 j) a)]
                    exact GenericW.compiledEnv512J4_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
                      (wide25_nonzero Q hQ hn (.left18 j)) start history
                  · by_cases hj3 : j.val = 3
                    · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_neg hj5, if_neg hj5, if_neg hj4, if_neg hj4, if_pos hj3, if_pos hj3]; dsimp only
                      rw [castFinish_instantiate, reindexStraight_instantiate,
                        readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                          (fun a => coefficientAt25_row (.left18 j) a)]
                      exact GenericW.compiledEnv512J3_17_packed_coherent (wideCoeffs25 (.left18 j)) Q
                        (wide25_nonzero Q hQ hn (.left18 j)) start history
                    · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_neg hj5, if_neg hj5, if_neg hj4, if_neg hj4, if_neg hj3, if_neg hj3]; dsimp only
                      rw [castFinish_instantiate, reindexStraight_instantiate,
                        readConstant_reindex (row25 (.left18 j)) (wideCoeffs25 (.left18 j)) coefficientAt25 Q
                          (fun a => coefficientAt25_row (.left18 j) a)]
                      exact GenericW.compiled17_packed_coherent (wideCoeffs25 (.left18 j)) Q
                        (wide25_nonzero Q hQ hn (.left18 j)) start history
    | left19 j =>
      rcases j with ⟨_ | _ | n, hj⟩
      · change LocalFour.CatCoherent 1
          ((castFinish (congrArg (start + ·) cBody18Env510_eq.symm)
            (reindexStraight (row25 (.left19 ⟨0, hj⟩))
              (relabelStraight GenericW.compact1608 (GenericW.compiledProgramEnv510_18 start)))).instantiate
                (readConstant coefficientAt25 Q) history)
          (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW 18 (wideCoeffs25 (.left19 ⟨0, hj⟩)) Q))
          (GenericW.GoodWEnv510 18 (wideCoeffs25 (.left19 ⟨0, hj⟩)) Q)
        rw [castFinish_instantiate, reindexStraight_instantiate,
          readConstant_reindex (row25 (.left19 ⟨0, hj⟩)) (wideCoeffs25 (.left19 ⟨0, hj⟩)) coefficientAt25 Q
            (fun a => coefficientAt25_row (.left19 ⟨0, hj⟩) a)]
        exact GenericW.compiledEnv510_18_packed_coherent (wideCoeffs25 (.left19 ⟨0, hj⟩)) Q
          (wide25_nonzero Q hQ hn (.left19 ⟨0, hj⟩)) start history
      · change LocalFour.CatCoherent 1
          ((castFinish (congrArg (start + ·) cBody18Env500_eq.symm)
            (reindexStraight (row25 (.left19 ⟨1, hj⟩))
              (relabelStraight GenericW.compact1608 (GenericW.compiledProgramEnv500_18 start)))).instantiate
                (readConstant coefficientAt25 Q) history)
          (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW 18 (wideCoeffs25 (.left19 ⟨1, hj⟩)) Q))
          (GenericW.GoodWEnv500 18 (wideCoeffs25 (.left19 ⟨1, hj⟩)) Q)
        rw [castFinish_instantiate, reindexStraight_instantiate,
          readConstant_reindex (row25 (.left19 ⟨1, hj⟩)) (wideCoeffs25 (.left19 ⟨1, hj⟩)) coefficientAt25 Q
            (fun a => coefficientAt25_row (.left19 ⟨1, hj⟩) a)]
        exact GenericW.compiledEnv500_18_packed_coherent (wideCoeffs25 (.left19 ⟨1, hj⟩)) Q
          (wide25_nonzero Q hQ hn (.left19 ⟨1, hj⟩)) start history
      · omega
    | right17 j =>
      by_cases hj : j.val < 6
      · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_pos hj, if_pos hj]; dsimp only
        rw [castFinish_instantiate, reindexStraight_instantiate,
          readConstant_reindex (row25 (.right17 j)) (wideCoeffs25 (.right17 j)) coefficientAt25 Q
            (fun a => coefficientAt25_row (.right17 j) a)]
        exact GenericW.compiledEnv460_16_packed_coherent (wideCoeffs25 (.right17 j)) Q
          (wide25_nonzero Q hQ hn (.right17 j)) start history
      · dsimp only [bodyCatWin, Digit25.goodPred]; rw [if_neg hj, if_neg hj]; dsimp only
        rw [castFinish_instantiate, reindexStraight_instantiate,
          readConstant_reindex (row25 (.right17 j)) (wideCoeffs25 (.right17 j)) coefficientAt25 Q
            (fun a => coefficientAt25_row (.right17 j) a)]
        exact GenericW.compiledEnv465_16_packed_coherent (wideCoeffs25 (.right17 j)) Q
          (wide25_nonzero Q hQ hn (.right17 j)) start history
    | right18 j =>
      change LocalFour.CatCoherent 1
        ((castFinish (congrArg (start + ·) cBody17Env465_eq.symm)
          (reindexStraight (row25 (.right18 j))
            (relabelStraight GenericW.compact1607Low (GenericW.compiledProgramEnv465_17 start)))).instantiate
              (readConstant coefficientAt25 Q) history)
        (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW 17 (wideCoeffs25 (.right18 j)) Q))
        (GenericW.GoodWEnv465 17 (wideCoeffs25 (.right18 j)) Q)
      rw [castFinish_instantiate, reindexStraight_instantiate,
        readConstant_reindex (row25 (.right18 j)) (wideCoeffs25 (.right18 j)) coefficientAt25 Q
          (fun a => coefficientAt25_row (.right18 j) a)]
      exact GenericW.compiledEnv465_17_packed_coherent (wideCoeffs25 (.right18 j)) Q
        (wide25_nonzero Q hQ hn (.right18 j)) start history
  core_idealY := fun ψ hψ => by
    refine Support.linear _ _ _ (fun s hs => ?_) ψ hψ
    rw [Mixed.lmap_ket']; apply supportedOn_ket
    unfold GenericW.updateW
    split_ifs
    · rw [pointWrite_frame _ _ 1 wire1_not_point]; exact hs
    · exact hs
  core_wf := bodyCatWin_wellFormed d

def rightHeadApproxWin (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ApproxCatWindow 1 (readConstant coefficientAt25 Q) where
  model := rightHeadModel Q hQ hn
  catPhys := rightHeadCatWin
  pre := sineFromPlus top10Right
  core := (bodyCatWin rightHeadDigit).program
  prog_eq := fun _ => rfl
  pre_noY := fun hm => wire1_not_bankW (top10Right_sub_bank (sineFromPlus_wires top10Right top10Right_length hm))
  pre_wf := sineFromPlus_wellFormed top10Right top10Right_length top10Right_nodup
  core_ideal := Finsupp.lmapDomain ℂ ℂ (GenericW.updateW rightHeadDigit.k (wideCoeffs25 rightHeadDigit) Q)
  ideal_eq := rfl
  wires_eq := rfl
  noY := fun hm => wire1_not_bankW (List.mem_reverse.mp hm)
  goodPred := GenericW.GoodWEnv460 rightHeadDigit.k (wideCoeffs25 rightHeadDigit) Q
  catCoherent := (bodyApproxWin Q hQ hn rightHeadDigit).catCoherent
  core_idealY := (bodyApproxWin Q hQ hn rightHeadDigit).core_idealY
  core_wf := bodyCatWin_wellFormed rightHeadDigit

def leftRestApprox25 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
  leftDigits25.map (bodyApproxWin Q hQ hn)

def leftApprox25 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
  first20ApproxWin Q hQ hn :: leftRestApprox25 Q hQ hn

def rightApprox25 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
  rightHeadApproxWin Q hQ hn :: rightTailDigits25.map (bodyApproxWin Q hQ hn)

theorem leftApprox25_model (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (leftApprox25 Q hQ hn).map ApproxCatWindow.model = leftModels25 Q hQ hn := by
  simp [leftApprox25, leftRestApprox25, leftModels25, first20ApproxWin, bodyApproxWin, List.map_map, Function.comp_def]

theorem rightApprox25_model (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (rightApprox25 Q hQ hn).map ApproxCatWindow.model = rightModels25 Q hQ hn := by
  simp [rightApprox25, rightModels25, rightHeadApproxWin, bodyApproxWin, List.map_map, Function.comp_def]

theorem leftApprox25_catPhys (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (leftApprox25 Q hQ hn).map ApproxCatWindow.catPhys = leftWins25Cat := by
  simp [leftApprox25, leftRestApprox25, leftWins25Cat, first20ApproxWin, bodyApproxWin, List.map_map, Function.comp_def]

theorem rightApprox25_catPhys (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (rightApprox25 Q hQ hn).map ApproxCatWindow.catPhys = rightWins25Cat := by
  simp [rightApprox25, rightWins25Cat, rightHeadApproxWin, bodyApproxWin, List.map_map, Function.comp_def]

/-! ### Point-distribution propagation and exception bound (`≤ 52 / 2^236`) -/

def PointSupported (φ : State) : Prop := SupportedOn (pointFamily zeroBasisState) φ

def pointMass (φ : State) (P : Point) : ℝ := Complex.normSq (φ (pointWrite P zeroBasisState))

def BankPointFamily (bank : List Wire) : BasisState → Prop :=
  fun s => ∃ P input, input.length = bank.length ∧ s = phaseWordState bank input (pointWrite P zeroBasisState)

theorem pointSupported_y1 (φ : State) (hφ : PointSupported φ) :
    SupportedOn (fun s => s 1 = false) φ := fun s hs => by
  obtain ⟨P, rfl⟩ := hφ s hs
  rw [pointWrite_frame P zeroBasisState 1 wire1_not_point]; rfl

theorem phaseWordState_bankW_inj {k : Nat} (hk : k ≤ 18) {P₁ P₂ : Point} {in₁ in₂ : List Bool}
    (h1 : in₁.length = k + 1) (h2 : in₂.length = k + 1)
    (heq : phaseWordState (GenericW.bankW k) in₁ (pointWrite P₁ zeroBasisState) =
           phaseWordState (GenericW.bankW k) in₂ (pointWrite P₂ zeroBasisState)) :
    P₁ = P₂ ∧ in₁ = in₂ := by
  have hnd := GenericW.bankW_nodup k
  have hnot := bankW_not_point hk
  have hin : in₁ = in₂ := by
    have w1 := phaseWordState_word (GenericW.bankW k) hnd in₁ (by simpa [GenericW.bankW_length] using h1) (pointWrite P₁ zeroBasisState)
    have w2 := phaseWordState_word (GenericW.bankW k) hnd in₂ (by simpa [GenericW.bankW_length] using h2) (pointWrite P₂ zeroBasisState)
    rw [← w1, heq, w2]
  have hP : P₁ = P₂ := by
    have c1 : pointStateCoordinates (phaseWordState (GenericW.bankW k) in₁ (pointWrite P₁ zeroBasisState)) = fig14PointEncoding P₁ := by
      rw [phaseWordState_pointWrite (GenericW.bankW k) hnot, pointWrite_coordinates]
    have c2 : pointStateCoordinates (phaseWordState (GenericW.bankW k) in₂ (pointWrite P₂ zeroBasisState)) = fig14PointEncoding P₂ := by
      rw [phaseWordState_pointWrite (GenericW.bankW k) hnot, pointWrite_coordinates]
    exact fig14PointEncoding_injective (c1.symm.trans (by rw [heq, c2]))
  exact ⟨hP, hin⟩

theorem phaseWordState_bankW_goodW (Q : Point) (hQ : order • Q = 0) (d : Digit25)
    (P : Point) (input : List Bool) (hlen : input.length = d.width)
    (hgood : GenericW.GoodPoint P (Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input))) :
    GenericW.GoodW d.k (wideCoeffs25 d) Q (phaseWordState d.bank input (pointWrite P zeroBasisState)) := by
  have hkhi := d.k_hi
  have hcl : GenericW.CleanOutsideXYBank (phaseWordState d.bank input (pointWrite P zeroBasisState)) := by
    intro w h1 h2 h3
    have hnb : w ∉ d.bank := fun hm => by
      have hb := GenericW.mem_bankW.mp hm
      exact h3 ⟨hb.1, by dsimp only [Wire] at *; omega⟩
    rw [phaseWordState_frame d.bank input _ w hnb]
    by_cases h8 : w = 838
    · subst h8
      cases hP : P with
      | zero => exact absurd hP hgood.1
      | some hns => exact congrArg Prod.fst (pointWrite_coordinates (.some hns) zeroBasisState)
    · rw [pointWrite_frame P zeroBasisState w (fun hm => by
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1, or_assoc] at hm
        rcases hm with hx | hy | rfl
        · exact h1 hx
        · exact h2 hy
        · exact h8 rfl)]; rfl
  have hfp : GenericW.HasFinitePoint P (phaseWordState d.bank input (pointWrite P zeroBasisState)) := by
    obtain ⟨x, y, hns, hPeq, hx, hy⟩ := GenericW.hasFinitePoint_pointWrite P hgood.1 zeroBasisState
    refine ⟨x, y, hns, hPeq, ?_, ?_⟩
    · rw [← hx]; apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
      rw [List.mem_range'_1] at hw
      exact phaseWordState_frame d.bank input _ w (fun hm => by
        have := GenericW.mem_bankW.mp hm; dsimp only [Wire] at *; omega)
    · rw [← hy]; apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
      rw [List.mem_range'_1] at hw
      exact phaseWordState_frame d.bank input _ w (fun hm => by
        have := GenericW.mem_bankW.mp hm; dsimp only [Wire] at *; omega)
  have h873 : d.k ≤ 17 → phaseWordState d.bank input (pointWrite P zeroBasisState) 873 = false := by
    intro hk17
    have hnb : (873 : Wire) ∉ d.bank := fun hm => by
      have hb := GenericW.mem_bankW.mp hm; dsimp only [Wire] at *; omega
    rw [phaseWordState_frame d.bank input _ 873 hnb,
      pointWrite_frame P zeroBasisState 873 (fun hm => by
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1, or_assoc] at hm
        rcases hm with h | h | h <;> (dsimp only [Wire] at *; omega))]
    rfl
  refine ⟨hcl, h873, P, hfp, ?_⟩
  rwa [signedDeltaW_phaseWord Q hQ d input hlen]

theorem phaseWordState_bankW_goodWA (ax : GenericW.ArithSpec) (Q : Point) (hQ : order • Q = 0) (d : Digit25)
    (P : Point) (input : List Bool) (hlen : input.length = d.width)
    (hgood : GenericW.GoodPointA ax P (Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input))) :
    GenericW.GoodWA ax d.k (wideCoeffs25 d) Q (phaseWordState d.bank input (pointWrite P zeroBasisState)) := by
  obtain ⟨hcl, h873, R, hfp, _⟩ := phaseWordState_bankW_goodW Q hQ d P input hlen hgood.1
  have hPR : R = P := by
    have hc1 := GenericW.hasFinitePoint_coords hcl hfp
    have hc2 : pointStateCoordinates (phaseWordState d.bank input (pointWrite P zeroBasisState)) =
        fig14PointEncoding P := by
      rw [phaseWordState_pointWrite d.bank (bankW_not_point d.k_hi), pointWrite_coordinates]
    exact fig14PointEncoding_injective (hc1.symm.trans hc2)
  subst hPR
  refine ⟨hcl, h873, R, hfp, ?_⟩
  rwa [signedDeltaW_phaseWord Q hQ d input hlen]

theorem updateW_injOn_bankPoint (Q : Point) (hQ : order • Q = 0) (d : Digit25) :
    Set.InjOn (GenericW.updateW d.k (wideCoeffs25 d) Q) {s | BankPointFamily d.bank s} := by
  have hnot := bankW_not_point d.k_hi
  have hblen : d.bank.length = d.width := GenericW.bankW_length d.k
  rintro s₁ ⟨P₁, in₁, h1, rfl⟩ s₂ ⟨P₂, in₂, h2, rfl⟩ heq
  have hc1 : pointStateCoordinates (phaseWordState d.bank in₁ (pointWrite P₁ zeroBasisState)) = fig14PointEncoding P₁ := by
    rw [phaseWordState_pointWrite d.bank hnot, pointWrite_coordinates]
  have hc2 : pointStateCoordinates (phaseWordState d.bank in₂ (pointWrite P₂ zeroBasisState)) = fig14PointEncoding P₂ := by
    rw [phaseWordState_pointWrite d.bank hnot, pointWrite_coordinates]
  have h1' : GenericW.updateW d.k (wideCoeffs25 d) Q (phaseWordState d.bank in₁ (pointWrite P₁ zeroBasisState)) =
      phaseWordState d.bank in₁ (pointWrite (P₁ + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat in₁)) zeroBasisState) := by
    rw [GenericW.updateW_eq hc1, signedDeltaW_phaseWord Q hQ d in₁ (by simpa [hblen] using h1)]
    funext w
    by_cases hwb : w ∈ d.bank
    · rw [pointWrite_frame _ _ w (hnot w hwb)]
      exact (phaseWordState_agree d.bank in₁ _ _ w (by simpa [hblen] using h1.symm) hwb).symm
    · rw [phaseWordState_frame d.bank in₁ _ w hwb]
      by_cases hwp : w ∈ pointLogicalWires
      · exact pointWrite_agree_on_point _ _ _ w hwp
      · rw [pointWrite_frame _ _ w hwp, phaseWordState_frame d.bank in₁ _ w hwb,
          pointWrite_frame _ _ w hwp, pointWrite_frame _ _ w hwp]
  have h2' : GenericW.updateW d.k (wideCoeffs25 d) Q (phaseWordState d.bank in₂ (pointWrite P₂ zeroBasisState)) =
      phaseWordState d.bank in₂ (pointWrite (P₂ + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat in₂)) zeroBasisState) := by
    rw [GenericW.updateW_eq hc2, signedDeltaW_phaseWord Q hQ d in₂ (by simpa [hblen] using h2)]
    funext w
    by_cases hwb : w ∈ d.bank
    · rw [pointWrite_frame _ _ w (hnot w hwb)]
      exact (phaseWordState_agree d.bank in₂ _ _ w (by simpa [hblen] using h2.symm) hwb).symm
    · rw [phaseWordState_frame d.bank in₂ _ w hwb]
      by_cases hwp : w ∈ pointLogicalWires
      · exact pointWrite_agree_on_point _ _ _ w hwp
      · rw [pointWrite_frame _ _ w hwp, phaseWordState_frame d.bank in₂ _ w hwb,
          pointWrite_frame _ _ w hwp, pointWrite_frame _ _ w hwp]
  rw [h1', h2'] at heq
  obtain ⟨hPsum, hin⟩ := phaseWordState_bankW_inj d.k_hi (by simpa [Digit25.bank, GenericW.bankW_length] using h1)
    (by simpa [Digit25.bank, GenericW.bankW_length] using h2) heq
  subst hin
  have hP : P₁ = P₂ := add_right_cancel hPsum
  subst hP; rfl

private theorem list_sum_eval_ket_not_mem {α : Type} (xs : List α) (f : α → ℂ)
    (g : α → BasisState) (s : BasisState) (hne : ∀ a ∈ xs, g a ≠ s) :
    ((xs.map (fun a => f a • ket (g a))).sum) s = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      ih (fun a ha => hne a (List.mem_cons_of_mem _ ha)), add_zero]
    rw [show ket (g x) s = 0 from Finsupp.single_eq_of_ne (Ne.symm (hne x List.mem_cons_self)), mul_zero]

private theorem list_sum_eval_ket_mem {α : Type} (xs : List α) (hnd : xs.Nodup) (f : α → ℂ)
    (g : α → BasisState) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b)
    (a₀ : α) (ha₀ : a₀ ∈ xs) :
    ((xs.map (fun a => f a • ket (g a))).sum) (g a₀) = f a₀ := by
  induction xs with
  | nil => cases ha₀
  | cons x xs ih =>
    have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hinj' : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b :=
      fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases List.mem_cons.mp ha₀ with rfl | hm
    · rw [list_sum_eval_ket_not_mem xs f g (g a₀) (fun a ha hga =>
        hxn (hinj a (List.mem_cons_of_mem _ ha) a₀ List.mem_cons_self hga ▸ ha)), add_zero]
      simp [ket]
    · have hgx : g x ≠ g a₀ := fun h => hxn (hinj x List.mem_cons_self a₀ (List.mem_cons_of_mem _ hm) h ▸ hm)
      rw [show ket (g x) (g a₀) = 0 from Finsupp.single_eq_of_ne (Ne.symm hgx), mul_zero, zero_add]
      exact ih hnd' hinj' hm

private theorem fourierOutcomes_nodup (k : Nat) : (fourierOutcomes k).Nodup := by
  induction k with
  | zero => simp [fourierOutcomes]
  | succ k ih =>
    simp only [fourierOutcomes, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2), ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    simp

private theorem bankW_prep_eval_aux (k : Nat) (hk : k ≤ 18) (xs : List (List Bool)) (hnd : xs.Nodup)
    (hmem : ∀ a, a ∈ xs ↔ a.length = k + 1)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run ((GenericW.bankW k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) •
        (xs.map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (GenericW.bankW k) input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run ((GenericW.bankW k).map Gate.H) ψ)
    SupportedOn (BankPointFamily (GenericW.bankW k)) χ ∧
    ∀ (P : Point) (input : List Bool), input.length = k + 1 →
      χ (phaseWordState (GenericW.bankW k) input (pointWrite P zeroBasisState)) =
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) * wpre (boolWordToNat input) * ψ (pointWrite P zeroBasisState) := by
  dsimp only
  induction ψ using Finsupp.induction with
  | zero =>
    refine ⟨by simp [SupportedOn], fun P input _ => by simp⟩
  | single_add s c f hsf hc ih =>
    have hs_mem : pointFamily zeroBasisState s := hψ s (by
      simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hsf, hc])
    have hf : PointSupported f := fun t ht => hψ t (by
      have hts : t ≠ s := fun h => hsf (h ▸ Finsupp.mem_support_iff.mpr ht)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hts, zero_add]; exact ht)
    obtain ⟨Q₀, rfl⟩ := hs_mem
    obtain ⟨ih_sup, ih_eval⟩ := ih hf
    have hket : Finsupp.single (pointWrite Q₀ zeroBasisState) c = c • ket (pointWrite Q₀ zeroBasisState) := by
      ext u; simp [ket]
    have hexp : Quantum.run pre (Quantum.run ((GenericW.bankW k).map Gate.H) (c • ket (pointWrite Q₀ zeroBasisState))) =
        (c * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) •
          (xs.map (fun input =>
            wpre (boolWordToNat input) • ket (phaseWordState (GenericW.bankW k) input (pointWrite Q₀ zeroBasisState)))).sum := by
      rw [map_smul, map_smul, hpre Q₀, smul_smul]
    have hsup1 : SupportedOn (BankPointFamily (GenericW.bankW k))
        (Quantum.run pre (Quantum.run ((GenericW.bankW k).map Gate.H) (Finsupp.single (pointWrite Q₀ zeroBasisState) c))) := by
      rw [hket, hexp]
      apply Support.smul; apply Support.list_sum; intro input hi
      apply Support.smul; apply supportedOn_ket
      exact ⟨Q₀, input, by simpa [GenericW.bankW_length] using (hmem input).mp hi, rfl⟩
    refine ⟨by rw [map_add, map_add]; exact Support.add hsup1 ih_sup, fun P input hlen => ?_⟩
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hket, hexp, ih_eval P input hlen]
    rw [Finsupp.smul_apply, smul_eq_mul]
    have hinj : ∀ a ∈ xs, ∀ b ∈ xs,
        phaseWordState (GenericW.bankW k) a (pointWrite Q₀ zeroBasisState) =
        phaseWordState (GenericW.bankW k) b (pointWrite Q₀ zeroBasisState) → a = b :=
      fun a ha b hb heq => (phaseWordState_bankW_inj hk ((hmem a).mp ha) ((hmem b).mp hb) heq).2
    by_cases hP : P = Q₀
    · subst hP
      rw [list_sum_eval_ket_mem xs hnd (fun inp => wpre (boolWordToNat inp))
        (fun inp => phaseWordState (GenericW.bankW k) inp (pointWrite P zeroBasisState)) hinj input
        ((hmem input).mpr hlen)]
      simp only [Finsupp.smul_apply, ket, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      ring
    · rw [list_sum_eval_ket_not_mem xs (fun inp => wpre (boolWordToNat inp))
        (fun inp => phaseWordState (GenericW.bankW k) inp (pointWrite Q₀ zeroBasisState)) _ (fun a ha hga =>
          hP (phaseWordState_bankW_inj hk ((hmem a).mp ha) hlen hga).1.symm)]
      have hne_s : pointWrite P zeroBasisState ≠ pointWrite Q₀ zeroBasisState :=
        fun e => hP (pointWrite_injective zeroBasisState e)
      simp only [Finsupp.smul_apply, ket, Finsupp.single_eq_of_ne hne_s, mul_zero, smul_zero, zero_add]

theorem bankW_prep_eval (k : Nat) (hk : k ≤ 18) (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run ((GenericW.bankW k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) •
        ((fourierOutcomes (k + 1)).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (GenericW.bankW k) input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run ((GenericW.bankW k).map Gate.H) ψ)
    SupportedOn (BankPointFamily (GenericW.bankW k)) χ ∧
    ∀ (P : Point) (input : List Bool), input.length = k + 1 →
      χ (phaseWordState (GenericW.bankW k) input (pointWrite P zeroBasisState)) =
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) * wpre (boolWordToNat input) * ψ (pointWrite P zeroBasisState) :=
  bankW_prep_eval_aux k hk (fourierOutcomes (k + 1)) (fourierOutcomes_nodup (k + 1)) (fourierOutcomes_mem (k + 1)) pre wpre hpre ψ hψ

theorem body_pre_expandW (k : Nat) (hk : k ≤ 18) (P : Point) :
    Quantum.run ([] : Circuit) (Quantum.run ((GenericW.bankW k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) •
        ((fourierOutcomes (k + 1)).map (fun input =>
          (1 : ℂ) • ket (phaseWordState (GenericW.bankW k) input (pointWrite P zeroBasisState)))).sum := by
  rw [Quantum.run_nil, phaseHadamards_uniform (GenericW.bankW k) (GenericW.bankW_nodup k) _ (pointWrite_zero_cleanW hk P)]
  simp [phaseUniformSum, GenericW.bankW_length]

theorem rightHead_pre_expand (P : Point) :
    Quantum.run (sineFromPlus top10Right) (Quantum.run ((GenericW.bankW 16).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 17) •
        ((fourierOutcomes 17).map (fun input =>
          sineWeight 10 (boolWordToNat input / 2 ^ 7) •
            ket (phaseWordState (GenericW.bankW 16) input (pointWrite P zeroBasisState)))).sum := by
  have hdrop : (GenericW.bankW 16).drop ((GenericW.bankW 16).length - 10) = top10Right := by
    simp [top10Right, GenericW.bankW_length]
  have hsb := sineFromPlus_bank (GenericW.bankW 16) (by simp [GenericW.bankW_length]) (GenericW.bankW_nodup 16)
    (pointWrite P zeroBasisState) (pointWrite_zero_cleanW (by decide) P)
  rw [hdrop, GenericW.bankW_length] at hsb
  exact hsb

private theorem sqrt2_inv_normSq_pow (k : Nat) :
    Complex.normSq (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ k) = (1 : ℝ) / (2 : ℝ) ^ k := by
  rw [map_pow, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by norm_num), inv_pow, one_div]

private theorem finset_sum_toFinset_le {α : Type} [DecidableEq α] (xs : List α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ xs.toFinset, f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hm : x ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem hm]; linarith [hf x]
    · rw [Finset.sum_insert hm]; linarith

private theorem flatMap_sum_real {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

def badBoundW (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (D : Point → ℝ) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ w) *
    ((fourierOutcomes w).map (fun input =>
      let v := boolWordToNat input
      let Δ := delta v
      Complex.normSq (wpre v) * (D 0 + D Δ + D (-Δ) + D (-(Δ + Δ))))).sum

def stepDistW (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (D : Point → ℝ) (P' : Point) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ w) *
    ((fourierOutcomes w).map (fun input =>
      let v := boolWordToNat input
      Complex.normSq (wpre v) * D (P' - delta v))).sum

theorem badStep_le_badBoundW (Q : Point) (hQ : order • Q = 0) (d : Digit25)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run (d.bank.map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState d.bank input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run (d.bank.map Gate.H) ψ)
    normSq (restrictState (fun s => ¬ GenericW.GoodW d.k (wideCoeffs25 d) Q s) χ) ≤
      badBoundW d.width wpre (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass ψ) := by
  classical
  dsimp only
  set χ := Quantum.run pre (Quantum.run (d.bank.map Gate.H) ψ)
  set χ_bad := restrictState (fun s => ¬ GenericW.GoodW d.k (wideCoeffs25 d) Q s) χ
  obtain ⟨hχ_sup, hχ_eval⟩ := bankW_prep_eval d.k d.k_hi pre wpre hpre ψ hψ
  let badList : List BasisState :=
    (fourierOutcomes d.width).flatMap (fun input =>
      let Δ := Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input);
      ([0, Δ, -Δ, -(Δ + Δ)] : List Point).map (fun P => phaseWordState d.bank input (pointWrite P zeroBasisState)))
  have hsub : χ_bad.support ⊆ badList.toFinset := by
    intro s hs
    have hne : χ_bad s ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [restrictState_apply] at hne
    have hng : ¬ GenericW.GoodW d.k (wideCoeffs25 d) Q s := by
      by_contra hg; simp [hg] at hne
    have hχne : χ s ≠ 0 := by simpa [hng] using hne
    obtain ⟨P, input, hlen, rfl⟩ := hχ_sup s hχne
    have hlenW : input.length = d.width := by simpa [Digit25.bank, Digit25.width, GenericW.bankW_length] using hlen
    have hnb : ¬ GenericW.GoodPoint P (Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input)) :=
      fun hg => hng (phaseWordState_bankW_goodW Q hQ d P input hlenW hg)
    rw [List.mem_toFinset]
    apply List.mem_flatMap.mpr
    refine ⟨input, (fourierOutcomes_mem d.width input).mpr hlenW, List.mem_map.mpr ⟨P, ?_, rfl⟩⟩
    unfold GenericW.GoodPoint at hnb
    push_neg at hnb
    by_cases h0 : P = 0; · simp [h0]
    by_cases h1 : P = Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input); · simp [h1]
    by_cases h2 : P = -Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input); · simp [h2]
    have h3 := hnb h0 h1 h2
    simp [h3]
  have hmass_eq : normSq χ_bad = ∑ s ∈ χ_bad.support, Complex.normSq (χ_bad s) := by
    unfold normSq Quantum.inner
    rw [Finsupp.sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hle1 : normSq χ_bad ≤ ∑ s ∈ badList.toFinset, Complex.normSq (χ s) := by
    rw [hmass_eq]
    calc ∑ s ∈ χ_bad.support, Complex.normSq (χ_bad s)
        ≤ ∑ s ∈ χ_bad.support, Complex.normSq (χ s) := by
          apply Finset.sum_le_sum; intro s _
          dsimp only [χ_bad]; rw [restrictState_apply]
          split_ifs
          · simp [Complex.normSq_nonneg]
          · exact le_rfl
      _ ≤ ∑ s ∈ badList.toFinset, Complex.normSq (χ s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)
  have hle2 : ∑ s ∈ badList.toFinset, Complex.normSq (χ s) ≤ (badList.map (fun s => Complex.normSq (χ s))).sum :=
    finset_sum_toFinset_le badList (fun s => Complex.normSq (χ s)) (fun _ => Complex.normSq_nonneg _)
  suffices hsum_eq : (badList.map (fun s => Complex.normSq (χ s))).sum =
      badBoundW d.width wpre (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass ψ) by
    linarith
  dsimp only [badList, badBoundW]
  rw [flatMap_sum_real]
  have hmul : ∀ (xs : List (List Bool)) (r : ℝ) (f : List Bool → ℝ),
      r * (xs.map f).sum = (xs.map (fun x => r * f x)).sum := fun xs r f => by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  rw [hmul]
  apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlenW : input.length = d.width := (fourierOutcomes_mem d.width input).mp hi
  simp only [List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  dsimp only [χ]
  simp only [Digit25.bank, Digit25.width, hχ_eval _ input hlenW, map_mul, sqrt2_inv_normSq_pow, pointMass]
  ring

section
open scoped Classical
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Nat.iterate

private theorem p_eq_ecdsa : p = ECDSAAdd.p := by unfold p ECDSAAdd.p; rfl

private theorem zmod_sub_val_eq {n m : Nat} [NeZero n] [NeZero m] (h : n = m)
    (a b : ZMod n) (a' b' : ZMod m) (ha : a.val = a'.val) (hb : b.val = b'.val) :
    (a - b).val = (a' - b').val := by
  subst h
  have := ZMod.val_injective _ ha
  have := ZMod.val_injective _ hb
  subst_vars; rfl

private theorem zmod_genericX_sub_val_eq {n m : Nat} [NeZero n] [NeZero m] (h : n = m)
    (x y cx cy : ZMod n) (x' y' cx' cy' : ZMod m)
    (hx : x.val = x'.val) (hy : y.val = y'.val)
    (hcx : cx.val = cx'.val) (hcy : cy.val = cy'.val) :
    (cx - (((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx)).val =
    (cx' - (((y' - cy') * (x' - cx')⁻¹) ^ 2 - x' - cx')).val := by
  subst h
  have : x = x' := ZMod.val_injective _ hx
  have : y = y' := ZMod.val_injective _ hy
  have : cx = cx' := ZMod.val_injective _ hcx
  have : cy = cy' := ZMod.val_injective _ hcy
  subst_vars; rfl

private def pointsListWithX (x : Fp) : List Point :=
  if h : ∃ y : Fp, curve.toAffine.Nonsingular x y then
    let hns := Classical.choose_spec h
    (WeierstrassCurve.Affine.Point.some hns : Point) :: -(WeierstrassCurve.Affine.Point.some hns : Point) :: List.nil
  else List.nil

private theorem pointsListWithX_length_le (x : Fp) : (pointsListWithX x).length ≤ 2 := by
  unfold pointsListWithX; split_ifs <;> simp

private theorem mem_pointsListWithX {x y : Fp} (hns : curve.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some hns : Point) ∈ pointsListWithX x := by
  have hex : ∃ y' : Fp, curve.toAffine.Nonsingular x y' := ⟨y, hns⟩
  unfold pointsListWithX
  rw [dif_pos hex]
  set y' := Classical.choose hex
  have hns' : curve.toAffine.Nonsingular x y' := Classical.choose_spec hex
  have heq1 : y ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y).mp hns.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  have heq2 : y' ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y').mp hns'.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  have hsq : y = y' ∨ y = -y' := sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm)
  rcases hsq with rfl | rfl
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [List.mem_singleton, WeierstrassCurve.Affine.Point.neg_some]
    congr 1; simp [WeierstrassCurve.Affine.negY, curve, y']

private def badListOf (B : List Nat) (Δ : Point) : List Point :=
  match Δ with
  | .zero => 0 :: List.nil
  | .some (x := cx) _ =>
    (0 :: Δ :: -Δ :: -(Δ + Δ) :: List.nil) ++
    B.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : Fp))) ++
    B.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : Fp))).map (fun P' => P' - Δ))

private theorem flatMap_length_le_two {α β : Type*} (xs : List α) (f : α → List β)
    (hf : ∀ a, (f a).length ≤ 2) : (xs.flatMap f).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf a; omega

private theorem badListOf_length_le (B : List Nat) (Δ : Point) : (badListOf B Δ).length ≤ 4 + 4 * B.length := by
  cases Δ with
  | zero => simp [badListOf]; omega
  | @some cx cy hnsC =>
    let Δ' : Point := .some hnsC
    change ((0 :: Δ' :: -Δ' :: -(Δ' + Δ') :: List.nil) ++
      B.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : Fp))) ++
      B.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : Fp))).map (fun P' => P' - Δ'))).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := flatMap_length_le_two B (fun (b : Nat) => pointsListWithX (cx - (b : Fp)))
      (fun b => pointsListWithX_length_le _)
    have h2 := flatMap_length_le_two B (fun (b : Nat) => (pointsListWithX (cx - (b : Fp))).map (fun P' => P' - Δ'))
      (fun b => by simp only [List.length_map]; exact pointsListWithX_length_le _)
    omega

private theorem goodPoint_x_ne {x y cx cy : Fp}
    {hnsR : curve.toAffine.Nonsingular x y} {hnsC : curve.toAffine.Nonsingular cx cy}
    (hgp : GenericW.GoodPoint (.some hnsR) (.some hnsC)) : x ≠ cx := by
  intro hxc
  have heq1 : y ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y).mp hnsR.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  have heq2 : cy ^ 2 = cx ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  rw [hxc] at heq1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with rfl | rfl
  · exact hgp.2.1 (by congr 1)
  · apply hgp.2.2.1
    change (WeierstrassCurve.Affine.Point.some hnsR : Point) = -(.some hnsC : Point)
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1; simp [WeierstrassCurve.Affine.negY, curve]

private theorem goodPoint_gx_ne {x y cx cy : Fp}
    {hnsR : curve.toAffine.Nonsingular x y} {hnsC : curve.toAffine.Nonsingular cx cy}
    (hgp : GenericW.GoodPoint (.some hnsR) (.some hnsC)) :
    ((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx ≠ cx := by
  have hx_ne := goodPoint_x_ne hgp
  set gx : Fp := ((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx
  have haddX : curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy) = gx := by
    rw [curve.toAffine.slope_of_X_ne hx_ne]
    simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero,
      zero_mul, add_zero, div_eq_mul_inv, gx]; ring
  have hnsS0 := curve.toAffine.nonsingular_add hnsR hnsC (fun hxy => hx_ne hxy.1)
  have hadd0 : (WeierstrassCurve.Affine.Point.some hnsR : Point) + .some hnsC = .some hnsS0 :=
    WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne
  intro hgx
  have hsum_ne : (WeierstrassCurve.Affine.Point.some hnsR : Point) + .some hnsC ≠ .some hnsC := by
    intro h
    have h0 : (WeierstrassCurve.Affine.Point.some hnsR : Point) + .some hnsC = 0 + .some hnsC := by
      rw [zero_add]; exact h
    exact hgp.1 (add_right_cancel h0)
  have hsum_ne_neg : (WeierstrassCurve.Affine.Point.some hnsR : Point) + .some hnsC ≠ -(.some hnsC : Point) := by
    intro h; apply hgp.2.2.2
    have h1 : (WeierstrassCurve.Affine.Point.some hnsR : Point) = -(.some hnsC : Point) - .some hnsC := eq_sub_of_add_eq h
    simpa [sub_eq_add_neg, neg_add] using h1
  set gy := curve.toAffine.addY x cx y (curve.toAffine.slope x cx y cy)
  have heq1 : gy ^ 2 = (curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy)) ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff _ _).mp hnsS0.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  have heq2 : cy ^ 2 = cx ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  rw [haddX, hgx] at heq1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
  · apply hsum_ne; rw [hadd0]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨haddX.trans hgx, hy1⟩
  · apply hsum_ne_neg; rw [hadd0]
    change (WeierstrassCurve.Affine.Point.some hnsS0 : Point) = -(.some hnsC : Point)
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve]
    exact ⟨haddX.trans hgx, by simp [hy2]⟩

private theorem goodPointEnv_not_both {ax : GenericW.ArithSpec} {goodP : Nat → Prop}
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → goodP X.val → ax.GoodX X)
    {x y cx cy : Fp}
    {hnsR : curve.toAffine.Nonsingular x y} {hnsC : curve.toAffine.Nonsingular cx cy}
    (hgp : GenericW.GoodPoint (.some hnsR) (.some hnsC))
    (hnb : ¬ GenericW.GoodPointA ax (.some hnsR) (.some hnsC)) :
    ¬ (goodP (cx - x).val ∧
      goodP (cx - (((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx)).val) := by
  have hx_ne := goodPoint_x_ne hgp
  have hgx_ne := goodPoint_gx_ne hgp
  haveI : NeZero p := ⟨p_prime.ne_zero⟩
  haveI : NeZero ECDSAAdd.p := ⟨ECDSAAdd.Secp256k1.p_prime.ne_zero⟩
  rintro ⟨hf1, hf2⟩
  apply hnb
  refine ⟨hgp, fun x' y' cx' cy' hnsR' hnsC' hR' hC' => ?_⟩
  have hx_val : x.val = x'.val ∧ y.val = y'.val := by cases hR'; exact ⟨rfl, rfl⟩
  have hcx_val : cx.val = cx'.val ∧ cy.val = cy'.val := by cases hC'; exact ⟨rfl, rfl⟩
  have hv1 : (cx - x).val = (cx' - x').val :=
    zmod_sub_val_eq p_eq_ecdsa cx x cx' x' hcx_val.1 hx_val.1
  have hv2 : (cx - (((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx)).val =
      (cx' - ECDSAAdd.Secp256k1.genericX x' y' cx' cy').val := by
    unfold ECDSAAdd.Secp256k1.genericX ECDSAAdd.Secp256k1.genericSlope
      ECDSAAdd.Secp256k1.genericNumerator ECDSAAdd.Secp256k1.genericDenominator
    dsimp only
    exact zmod_genericX_sub_val_eq p_eq_ecdsa x y cx cy x' y' cx' cy' hx_val.1 hx_val.2 hcx_val.1 hcx_val.2
  have hne1' : cx' - x' ≠ 0 := by
    intro h0
    have h1 : (cx - x).val = 0 := hv1.trans (by rw [h0]; rfl)
    exact sub_ne_zero.mpr hx_ne.symm ((ZMod.val_eq_zero _).mp h1)
  have hne2' : cx' - ECDSAAdd.Secp256k1.genericX x' y' cx' cy' ≠ 0 := by
    intro h0
    have h2 : (cx - (((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx)).val = 0 := hv2.trans (by rw [h0]; rfl)
    exact sub_ne_zero.mpr hgx_ne.symm ((ZMod.val_eq_zero _).mp h2)
  exact ⟨hGoodX _ hne1' (hv1 ▸ hf1), hGoodX _ hne2' (hv2 ▸ hf2)⟩

private theorem not_goodPointEnv_mem_badListOf {ax : GenericW.ArithSpec} {goodP : Nat → Prop}
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → goodP X.val → ax.GoodX X)
    {B : List Nat}
    (hB : ∀ b, 0 < b → b < ECDSAAdd.p → ¬ goodP b → b ∈ B)
    {R Δ : Point} (hnb : ¬ GenericW.GoodPointA ax R Δ) :
    R ∈ badListOf B Δ := by
  cases Δ with
  | zero =>
    have hR0 : R = 0 := by
      by_contra hne
      apply hnb
      refine ⟨⟨hne, hne, by simpa using hne, by simpa using hne⟩, ?_⟩
      intro _ _ _ _ _ _ _ hC; cases hC
    change R ∈ ((0 :: List.nil) : List Point)
    simp [hR0]
  | @some cx cy hnsC =>
    let Δ' : Point := .some hnsC
    change R ∈ ((0 :: Δ' :: -Δ' :: -(Δ' + Δ') :: List.nil) : List Point) ++
      B.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : Fp))) ++
      B.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : Fp))).map (fun P' => P' - Δ'))
    by_cases hgp : GenericW.GoodPoint R Δ'
    · cases hR : R with
      | zero => exact absurd hR hgp.1
      | @some x y hnsR =>
        let R' : Point := .some hnsR
        have hgp' : GenericW.GoodPoint R' Δ' := by dsimp only [R']; rwa [← hR]
        have hnb' : ¬ GenericW.GoodPointA ax R' Δ' := by dsimp only [R']; rwa [← hR]
        have hx_ne := goodPoint_x_ne hgp'
        have hgx_ne := goodPoint_gx_ne hgp'
        have hnot_both := goodPointEnv_not_both hGoodX hgp' hnb'
        set gx : Fp := ((y - cy) * (x - cx)⁻¹) ^ 2 - x - cx
        have hne1 : cx - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
        have hne2 : cx - gx ≠ 0 := sub_ne_zero.mpr hgx_ne.symm
        by_cases hf1 : goodP (cx - x).val
        · have hnf2 : ¬ goodP (cx - gx).val := fun hf2 => hnot_both ⟨hf1, hf2⟩
          set b : Nat := (cx - gx).val
          have hb_pos : 0 < b := by
            haveI : NeZero p := ⟨p_prime.ne_zero⟩
            exact Nat.pos_of_ne_zero (fun h0 => hne2 ((ZMod.val_eq_zero _).mp h0))
          have hb_lt : b < ECDSAAdd.p := by
            haveI : NeZero p := ⟨p_prime.ne_zero⟩
            exact p_eq_ecdsa ▸ ZMod.val_lt _
          have hb_mem : b ∈ B := hB b hb_pos hb_lt hnf2
          have hcx_sub : cx - (b : Fp) = gx := by dsimp only [b]; rw [ZMod.natCast_zmod_val]; ring
          have haddX : curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy) = gx := by
            rw [curve.toAffine.slope_of_X_ne hx_ne]
            simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero,
              zero_mul, add_zero, div_eq_mul_inv, gx]; ring
          have hnsS0 := curve.toAffine.nonsingular_add hnsR hnsC (fun hxy => hx_ne hxy.1)
          have hadd0 : R' + Δ' = .some hnsS0 := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne
          have hP'_mem : R' + Δ' ∈ pointsListWithX (cx - (b : Fp)) := by
            rw [hcx_sub, ← haddX, hadd0]; exact mem_pointsListWithX hnsS0
          exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb_mem,
            List.mem_map.mpr ⟨R' + Δ', hP'_mem, add_sub_cancel_right R' Δ'⟩⟩)
        · set b : Nat := (cx - x).val
          have hb_pos : 0 < b := by
            haveI : NeZero p := ⟨p_prime.ne_zero⟩
            exact Nat.pos_of_ne_zero (fun h0 => hne1 ((ZMod.val_eq_zero _).mp h0))
          have hb_lt : b < ECDSAAdd.p := by
            haveI : NeZero p := ⟨p_prime.ne_zero⟩
            exact p_eq_ecdsa ▸ ZMod.val_lt _
          have hb_mem : b ∈ B := hB b hb_pos hb_lt hf1
          have hcx_sub : cx - (b : Fp) = x := by dsimp only [b]; rw [ZMod.natCast_zmod_val]; ring
          have hR_mem : R' ∈ pointsListWithX (cx - (b : Fp)) := by
            rw [hcx_sub]; exact mem_pointsListWithX hnsR
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb_mem, hR_mem⟩))
    · apply List.mem_append_left; apply List.mem_append_left
      unfold GenericW.GoodPoint at hgp
      push_neg at hgp
      by_cases h0 : R = 0
      · subst h0; simp
      by_cases h1 : R = Δ'
      · subst h1; simp
      by_cases h2 : R = -Δ'
      · subst h2; simp
      have h3 := hgp h0 h1 h2
      subst h3; simp

private def badListSet (B : Finset Nat) (Δ : Point) : List Point :=
  badListOf B.toList Δ

private theorem badListSet_length_le (B : Finset Nat) (Δ : Point) :
    (badListSet B Δ).length ≤ 4 + 4 * B.card := by
  simpa [badListSet, Finset.length_toList] using badListOf_length_le B.toList Δ

private theorem not_goodPointEnv_mem_badListSet {ax : GenericW.ArithSpec} {goodP : Nat → Prop}
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → goodP X.val → ax.GoodX X)
    {B : Finset Nat}
    (hB : ∀ b, 0 < b → b < ECDSAAdd.p → ¬ goodP b → b ∈ B)
    {R Δ : Point} (hnb : ¬ GenericW.GoodPointA ax R Δ) :
    R ∈ badListSet B Δ :=
  not_goodPointEnv_mem_badListOf hGoodX (fun b hpos hlt hnf => Finset.mem_toList.mpr (hB b hpos hlt hnf)) hnb

private def badListEnv (E : LocalKernel.EnvSchedule) (Δ : Point) : List Point :=
  badListSet (SkywalkTail485.BadStack E) Δ

private theorem badListEnv_length_le (E : LocalKernel.EnvSchedule) (Δ : Point) :
    (badListEnv E Δ).length ≤ 4 + 4 * (SkywalkTail485.BadStack E).card :=
  badListSet_length_le (SkywalkTail485.BadStack E) Δ

private theorem not_goodPointEnv_mem_badListEnv {ax : GenericW.ArithSpec} {E : LocalKernel.EnvSchedule}
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack E X.val → ax.GoodX X)
    {R Δ : Point} (hnb : ¬ GenericW.GoodPointA ax R Δ) :
    R ∈ badListEnv E Δ :=
  not_goodPointEnv_mem_badListSet hGoodX
    (fun _ hpos hlt hnf => SkywalkTail485.mem_BadStack hpos hlt hnf) hnb

end

private def badBoundWSet (B : Finset Nat) (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (D : Point → ℝ) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ w) *
    ((fourierOutcomes w).map (fun input =>
      let v := boolWordToNat input
      Complex.normSq (wpre v) * ((badListSet B (delta v)).map D).sum)).sum

private def badBoundWEnv (E : LocalKernel.EnvSchedule) (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (D : Point → ℝ) : ℝ :=
  badBoundWSet (SkywalkTail485.BadStack E) w wpre delta D

private theorem badStepSet_le_badBoundWSet (ax : GenericW.ArithSpec) (goodP : Nat → Prop) (B : Finset Nat)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → goodP X.val → ax.GoodX X)
    (hB : ∀ b, 0 < b → b < ECDSAAdd.p → ¬ goodP b → b ∈ B)
    (Q : Point) (hQ : order • Q = 0) (d : Digit25)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run (d.bank.map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState d.bank input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run (d.bank.map Gate.H) ψ)
    normSq (restrictState (fun s => ¬ GenericW.GoodWA ax d.k (wideCoeffs25 d) Q s) χ) ≤
      badBoundWSet B d.width wpre (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass ψ) := by
  classical
  dsimp only
  set χ := Quantum.run pre (Quantum.run (d.bank.map Gate.H) ψ)
  set χ_bad := restrictState (fun s => ¬ GenericW.GoodWA ax d.k (wideCoeffs25 d) Q s) χ
  obtain ⟨hχ_sup, hχ_eval⟩ := bankW_prep_eval d.k d.k_hi pre wpre hpre ψ hψ
  let badList : List BasisState :=
    (fourierOutcomes d.width).flatMap (fun input =>
      let Δ := Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input);
      (badListSet B Δ).map (fun P => phaseWordState d.bank input (pointWrite P zeroBasisState)))
  have hsub : χ_bad.support ⊆ badList.toFinset := by
    intro s hs
    have hne : χ_bad s ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [restrictState_apply] at hne
    have hng : ¬ GenericW.GoodWA ax d.k (wideCoeffs25 d) Q s := by
      by_contra hg; simp [hg] at hne
    have hχne : χ s ≠ 0 := by simpa [hng] using hne
    obtain ⟨P, input, hlen, rfl⟩ := hχ_sup s hχne
    have hlenW : input.length = d.width := by simpa [Digit25.bank, Digit25.width, GenericW.bankW_length] using hlen
    have hnb : ¬ GenericW.GoodPointA ax P (Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input)) :=
      fun hg => hng (phaseWordState_bankW_goodWA ax Q hQ d P input hlenW hg)
    rw [List.mem_toFinset]
    apply List.mem_flatMap.mpr
    refine ⟨input, (fourierOutcomes_mem d.width input).mpr hlenW,
      List.mem_map.mpr ⟨P, not_goodPointEnv_mem_badListSet hGoodX hB hnb, rfl⟩⟩
  have hmass_eq : normSq χ_bad = ∑ s ∈ χ_bad.support, Complex.normSq (χ_bad s) := by
    unfold normSq Quantum.inner
    rw [Finsupp.sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hle1 : normSq χ_bad ≤ ∑ s ∈ badList.toFinset, Complex.normSq (χ s) := by
    rw [hmass_eq]
    calc ∑ s ∈ χ_bad.support, Complex.normSq (χ_bad s)
        ≤ ∑ s ∈ χ_bad.support, Complex.normSq (χ s) := by
          apply Finset.sum_le_sum; intro s _
          dsimp only [χ_bad]; rw [restrictState_apply]
          split_ifs
          · simp [Complex.normSq_nonneg]
          · exact le_rfl
      _ ≤ ∑ s ∈ badList.toFinset, Complex.normSq (χ s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)
  have hle2 : ∑ s ∈ badList.toFinset, Complex.normSq (χ s) ≤ (badList.map (fun s => Complex.normSq (χ s))).sum :=
    finset_sum_toFinset_le badList (fun s => Complex.normSq (χ s)) (fun _ => Complex.normSq_nonneg _)
  suffices hsum_eq : (badList.map (fun s => Complex.normSq (χ s))).sum =
      badBoundWSet B d.width wpre (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass ψ) by
    linarith
  dsimp only [badList, badBoundWSet]
  rw [flatMap_sum_real]
  have hmul : ∀ (xs : List (List Bool)) (r : ℝ) (f : List Bool → ℝ),
      r * (xs.map f).sum = (xs.map (fun x => r * f x)).sum := fun xs r f => by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  rw [hmul]
  apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlenW : input.length = d.width := (fourierOutcomes_mem d.width input).mp hi
  rw [List.map_map]
  have hmulP : ∀ (ps : List Point) (r : ℝ) (f : Point → ℝ),
      (ps.map (fun P => r * f P)).sum = r * (ps.map f).sum := fun ps r f => by
    induction ps with
    | nil => simp
    | cons _ _ ih => simp [ih, mul_add]
  have hcongr : ∀ P ∈ badListSet B (Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input)),
      Complex.normSq (χ (phaseWordState d.bank input (pointWrite P zeroBasisState))) =
        ((1 : ℝ) / (2 : ℝ) ^ d.width * Complex.normSq (wpre (boolWordToNat input))) * pointMass ψ P := by
    intro P _
    dsimp only [χ]
    simp only [Digit25.bank, Digit25.width, hχ_eval P input hlenW, map_mul, sqrt2_inv_normSq_pow, pointMass]
  change ((badListSet B _).map (fun P => Complex.normSq (χ (phaseWordState d.bank input (pointWrite P zeroBasisState))))).sum = _
  rw [List.map_congr_left hcongr, hmulP]; ring

private theorem badStepEnv_le_badBoundWEnv (ax : GenericW.ArithSpec) (E : LocalKernel.EnvSchedule)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack E X.val → ax.GoodX X)
    (Q : Point) (hQ : order • Q = 0) (d : Digit25)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run (d.bank.map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState d.bank input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run (d.bank.map Gate.H) ψ)
    normSq (restrictState (fun s => ¬ GenericW.GoodWA ax d.k (wideCoeffs25 d) Q s) χ) ≤
      badBoundWEnv E d.width wpre (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass ψ) :=
  badStepSet_le_badBoundWSet ax (LocalKernel.GoodStack E) (SkywalkTail485.BadStack E) hGoodX
    (fun _ hpos hlt hnf => SkywalkTail485.mem_BadStack hpos hlt hnf)
    Q hQ d pre wpre hpre ψ hψ

theorem projPoint_fourierBranch_comm (ws : List Wire) (hdisj : ∀ w ∈ ws, w ∉ pointLogicalWires)
    (dir : PhaseDir) (prior bits : List Bool) (P' : Point) (φ : State) :
    fourierBranch dir ws prior bits (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ) =
      restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') (fourierBranch dir ws prior bits φ) := by
  classical
  have hclr (s : BasisState) : pointStateCoordinates (fourierClear ws s) = pointStateCoordinates s := by
    have hfr : ∀ w ∈ pointLogicalWires, fourierClear ws s w = s w := by
      intro w hw
      clear prior bits dir P' φ
      induction ws generalizing s with
      | nil => rfl
      | cons u us ih =>
        have hwu : w ≠ u := fun e => hdisj u List.mem_cons_self (e ▸ hw)
        rw [fourierClear, ih (fun v hv => hdisj v (List.mem_cons_of_mem _ hv))]
        simp [upd, hwu]
    simp only [pointStateCoordinates, wireValues]
    have hx : (List.range' 263 256).map (fourierClear ws s) = (List.range' 263 256).map s :=
      List.map_congr_left (fun w hw => hfr w (by simp only [pointLogicalWires, pointCorrectionX, List.mem_append, hw, true_or]))
    have hy : (List.range' 580 256).map (fourierClear ws s) = (List.range' 580 256).map s :=
      List.map_congr_left (fun w hw => hfr w (by simp only [pointLogicalWires, pointCorrectionYInf, List.mem_append, List.mem_cons, hw, true_or, or_true]))
    have h8 : fourierClear ws s 838 = s 838 := hfr 838 wire838_mem_point
    rw [hx, hy, h8]
  induction φ using Finsupp.induction_linear with
  | zero =>
    have hz : restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') (0 : State) = 0 := by
      ext s; simp [restrictState_apply]
    simp [hz]
  | add a b ha hb => rw [restrictState_map_add, map_add, map_add, restrictState_map_add, ha, hb]
  | single s c =>
    have hk : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hk, restrictState_map_smul, map_smul, map_smul, restrictState_map_smul,
      restrictState_ket, fourierBranch_ket, restrictState_map_smul, restrictState_ket, hclr s]
    by_cases hc : pointStateCoordinates s = fig14PointEncoding P'
    · simp [hc, fourierBranch_ket]
    · simp [hc]

theorem pointMass_eq_normSq_projPoint (φ : State) (hφ : PointSupported φ) (P' : Point) :
    pointMass φ P' = normSq (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ) := by
  classical
  have heq : restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ =
      φ (pointWrite P' zeroBasisState) • ket (pointWrite P' zeroBasisState) := by
    ext s
    rw [restrictState_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hs : s = pointWrite P' zeroBasisState
    · subst hs; simp [pointWrite_coordinates, ket]
    · simp only [ket, Finsupp.single_eq_of_ne hs, mul_zero]
      split_ifs with hco
      · by_contra hne
        obtain ⟨Q₀, rfl⟩ := hφ s hne
        rw [pointWrite_coordinates] at hco
        exact hs (congrArg (fun R => pointWrite R zeroBasisState) (fig14PointEncoding_injective hco))
      · rfl
  rw [heq, normSq_smul, normSq_ket, mul_one]; rfl

theorem step_pointMass_sumW (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit25)
    (pre : Circuit) (wpre : Nat → ℂ) (m : WindowModel (readConstant coefficientAt25 Q))
    (hm_wires : m.physical.wires = d.bank.reverse)
    (hm_ideal : m.ideal = (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)).comp (Quantum.run pre))
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run (d.bank.map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState d.bank input (pointWrite P zeroBasisState)))).sum)
    (hm_pt : ∀ prior bits φ, PointSupported φ → PointSupported (m.step prior bits φ))
    (prior : List Bool) (ψ : State) (hψ : PointSupported ψ) (P' : Point) :
    ((fourierOutcomes d.width).map (fun bits => pointMass (m.step prior bits ψ) P')).sum =
      stepDistW d.width wpre (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass ψ) P' := by
  classical
  have hnot := bankW_not_point d.k_hi
  have hblen : d.bank.length = d.width := GenericW.bankW_length d.k
  let φ_after := m.ideal (Quantum.run (m.physical.wires.reverse.map Gate.H) ψ)
  have h1 : ((fourierOutcomes d.width).map (fun bits => pointMass (m.step prior bits ψ) P')).sum =
      normSq (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ_after) := by
    have hper : ∀ bits ∈ fourierOutcomes d.width,
        pointMass (m.step prior bits ψ) P' =
          normSq (fourierBranch .inverse d.bank.reverse prior bits
            (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ_after)) := by
      intro bits _
      rw [pointMass_eq_normSq_projPoint _ (hm_pt prior bits ψ hψ) P']
      change normSq (restrictState _ (fourierBranch .inverse m.physical.wires prior bits φ_after)) = _
      rw [hm_wires, projPoint_fourierBranch_comm d.bank.reverse (fun w hw => hnot w (List.mem_reverse.mp hw))]
    rw [List.map_congr_left hper]
    simpa [hblen] using
      normSq_list_sum_fourierBranch .inverse d.bank.reverse prior
        (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ_after)
  rw [h1]
  let χ := Quantum.run pre (Quantum.run (d.bank.map Gate.H) ψ)
  obtain ⟨hχ_sup, hχ_eval⟩ := bankW_prep_eval d.k d.k_hi pre wpre hpre ψ hψ
  have hφ_eq : φ_after = Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q) χ := by
    dsimp only [φ_after, χ]; rw [hm_ideal, hm_wires, List.reverse_reverse]; rfl
  have hproj_eq : restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ_after =
      Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
        (restrictState (fun s => pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P') χ) := by
    rw [hφ_eq]
    induction χ using Finsupp.induction_linear with
    | zero =>
      have hz1 : restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') (0 : State) = 0 := by
        ext s; simp [restrictState_apply]
      have hz2 : restrictState (fun s => pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P') (0 : State) = 0 := by
        ext s; simp [restrictState_apply]
      simp [hz1, hz2]
    | add a b ha hb => rw [map_add, restrictState_map_add, restrictState_map_add, map_add, ha, hb]
    | single s c =>
      have hk : Finsupp.single s c = c • ket s := by ext u; simp [ket]
      rw [hk, map_smul, restrictState_map_smul, restrictState_map_smul, map_smul,
        Mixed.lmap_ket', restrictState_ket, restrictState_ket]
      split_ifs <;> simp [ket, Finsupp.mapDomain_single]
  have hres_sup : SupportedOn (BankPointFamily d.bank)
      (restrictState (fun s => pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P') χ) :=
    restrictState_preserves _ _ _ hχ_sup
  rw [hproj_eq, normSq_lmapDomain_injOn _ ((updateW_injOn_bankPoint Q hQ d).mono (fun s hs => hres_sup s (Finsupp.mem_support_iff.mp hs)))]
  have hres_expand :
      restrictState (fun s => pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P') χ =
      ((fourierOutcomes d.width).map (fun input =>
        let P₀ := P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input);
        χ (phaseWordState d.bank input (pointWrite P₀ zeroBasisState)) •
          ket (phaseWordState d.bank input (pointWrite P₀ zeroBasisState)))).sum := by
    have hinj : ∀ a ∈ fourierOutcomes d.width, ∀ b ∈ fourierOutcomes d.width,
        phaseWordState d.bank a (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat a)) zeroBasisState) =
        phaseWordState d.bank b (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat b)) zeroBasisState) →
        a = b := fun a ha b hb heq =>
      (phaseWordState_bankW_inj d.k_hi ((fourierOutcomes_mem d.width a).mp ha) ((fourierOutcomes_mem d.width b).mp hb) heq).2
    ext s
    rw [restrictState_apply]
    by_cases hcond : pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P' ∧ χ s ≠ 0
    · obtain ⟨hco, hχne⟩ := hcond
      rw [if_pos hco]
      obtain ⟨P, input, hlen, rfl⟩ := hχ_sup s hχne
      have hlenW : input.length = d.width := by rw [← hblen]; exact hlen
      have hc0 : pointStateCoordinates (phaseWordState d.bank input (pointWrite P zeroBasisState)) = fig14PointEncoding P := by
        rw [phaseWordState_pointWrite d.bank hnot, pointWrite_coordinates]
      have hupd_co : pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q
            (phaseWordState d.bank input (pointWrite P zeroBasisState))) =
          fig14PointEncoding (P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input)) := by
        rw [GenericW.updateW_eq hc0, signedDeltaW_phaseWord Q hQ d input hlenW, pointWrite_coordinates]
      have hP_eq : P = P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input) := by
        have hsum : P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input) = P' :=
          fig14PointEncoding_injective (hupd_co.symm.trans hco)
        exact eq_sub_of_add_eq hsum
      subst hP_eq
      symm
      exact list_sum_eval_ket_mem (fourierOutcomes d.width) (fourierOutcomes_nodup d.width)
        (fun inp => χ (phaseWordState d.bank inp (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat inp)) zeroBasisState)))
        (fun inp => phaseWordState d.bank inp (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat inp)) zeroBasisState))
        hinj input ((fourierOutcomes_mem d.width input).mpr hlenW)
    · push_neg at hcond
      have hlhs0 : (if pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P' then χ s else 0) = 0 := by
        by_cases hco : pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q s) = fig14PointEncoding P'
        · rw [if_pos hco, hcond hco]
        · rw [if_neg hco]
      rw [hlhs0]
      symm
      by_cases hex : ∃ inp ∈ fourierOutcomes d.width,
          phaseWordState d.bank inp (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat inp)) zeroBasisState) = s
      · obtain ⟨inp, hi, rfl⟩ := hex
        have hlenW : inp.length = d.width := (fourierOutcomes_mem d.width inp).mp hi
        have hc0 : pointStateCoordinates (phaseWordState d.bank inp (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat inp)) zeroBasisState)) =
            fig14PointEncoding (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat inp)) := by
          rw [phaseWordState_pointWrite d.bank hnot, pointWrite_coordinates]
        have hco : pointStateCoordinates (GenericW.updateW d.k (wideCoeffs25 d) Q
            (phaseWordState d.bank inp (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat inp)) zeroBasisState))) =
            fig14PointEncoding P' := by
          rw [GenericW.updateW_eq hc0, signedDeltaW_phaseWord Q hQ d inp hlenW, pointWrite_coordinates, sub_add_cancel]
        rw [list_sum_eval_ket_mem (fourierOutcomes d.width) (fourierOutcomes_nodup d.width)
          (fun x => χ (phaseWordState d.bank x (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat x)) zeroBasisState)))
          (fun x => phaseWordState d.bank x (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat x)) zeroBasisState))
          hinj inp hi, hcond hco]
      · push_neg at hex
        exact list_sum_eval_ket_not_mem (fourierOutcomes d.width) _ _ s hex
  rw [hres_expand]
  have hnorm_sum : ∀ (xs : List (List Bool)), xs.Nodup → (∀ x ∈ xs, x.length = d.width) →
      normSq ((xs.map (fun input =>
        let P₀ := P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input);
        χ (phaseWordState d.bank input (pointWrite P₀ zeroBasisState)) •
          ket (phaseWordState d.bank input (pointWrite P₀ zeroBasisState)))).sum) =
      (xs.map (fun input =>
        let P₀ := P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input);
        Complex.normSq (χ (phaseWordState d.bank input (pointWrite P₀ zeroBasisState))))).sum := by
    intro xs hnd hxsl
    induction xs with
    | nil => simp [normSq, Quantum.inner]
    | cons x xs ih =>
      have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
      have hxl : x.length = d.width := hxsl x List.mem_cons_self
      have hxsl' : ∀ y ∈ xs, y.length = d.width := fun y hy => hxsl y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons]
      have hzero : ((xs.map (fun input =>
          let P₀ := P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input);
          χ (phaseWordState d.bank input (pointWrite P₀ zeroBasisState)) •
            ket (phaseWordState d.bank input (pointWrite P₀ zeroBasisState)))).sum)
          (phaseWordState d.bank x (pointWrite (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat x)) zeroBasisState)) = 0 :=
        list_sum_eval_ket_not_mem xs _ _ _ (fun a ha hga =>
          hxn ((phaseWordState_bankW_inj d.k_hi (hxsl' a ha) hxl hga).2 ▸ ha))
      rw [normSq_add_ket _ _ _ hzero, ih hnd' hxsl']
  rw [hnorm_sum (fourierOutcomes d.width) (fourierOutcomes_nodup d.width) (fun x hx => (fourierOutcomes_mem d.width x).mp hx)]
  dsimp only [stepDistW]
  have hmul : ∀ (xs : List (List Bool)) (r : ℝ) (f : List Bool → ℝ),
      r * (xs.map f).sum = (xs.map (fun x => r * f x)).sum := fun xs r f => by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, mul_add]
  rw [hmul]
  apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlenW : input.length = d.width := (fourierOutcomes_mem d.width input).mp hi
  simp only [χ, Digit25.bank, Digit25.width]
  rw [hχ_eval _ input hlenW, map_mul, map_mul, sqrt2_inv_normSq_pow]
  dsimp only [pointMass]; ring

theorem zsmul_halfPow_eq_zero (e : Nat) (m : ℤ) (hm : |m| < (order : ℤ))
    (hz : m • ((halfOrder * 2 ^ e) • G) = 0) : m = 0 := by
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have ho : addOrderOf G = order := addOrderOf_eq_prime generator_nsmul_eq_zero G_ne_zero
  have hz' : (m * ((halfOrder * 2 ^ e : Nat) : ℤ)) • G = 0 := by
    simpa only [mul_zsmul, natCast_zsmul] using hz
  have hdvd : (order : ℤ) ∣ m * ((halfOrder * 2 ^ e : Nat) : ℤ) := by
    have := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz'
    rwa [ho] at this
  have hprimeZ : Prime (order : ℤ) := Nat.prime_iff_prime_int.mp order_prime
  rcases hprimeZ.dvd_or_dvd hdvd with hdm | hdh
  · by_contra hm0
    have hle : (order : ℤ) ≤ |m| := by
      have h1 : (order : ℤ) ∣ |m| := by
        rcases le_or_gt 0 m with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h]; exact dvd_neg.mpr hdm
      exact Int.le_of_dvd (abs_pos.mpr hm0) h1
    omega
  · exfalso
    have hnat : order ∣ halfOrder * 2 ^ e := Int.natCast_dvd_natCast.mp hdh
    have horder : 2 < order := by norm_num [order]
    have hh : 0 < halfOrder ∧ halfOrder < order := by dsimp [Single.halfOrder]; omega
    rcases order_prime.dvd_mul.mp hnat with h1 | h2
    · exact (Nat.le_of_dvd hh.1 h1).not_gt hh.2
    · exact (Nat.le_of_dvd (by decide : 0 < 2) (order_prime.dvd_of_dvd_pow h2)).not_gt horder

def OddSupport (acc exp : Nat) (D : Point → ℝ) : Prop :=
  (∀ P, 0 ≤ D P) ∧
  (∀ P, D P ≤ (2391 / 1000 : ℝ) / (2 : ℝ) ^ acc) ∧
  (∀ P, D P ≠ 0 → ∃ m : ℤ, Odd m ∧ |m| < (2 : ℤ) ^ acc ∧
    -(2 : ℤ) ^ acc + (2 : ℤ) ^ (acc - 9) < m ∧
    P = m • ((halfOrder * 2 ^ exp) • G))

def MaxBound (M : ℝ) (D : Point → ℝ) : Prop :=
  (∀ P, 0 ≤ D P) ∧ (∀ P, D P ≤ M)

private theorem halfPow_shift (e w : Nat) :
    ((halfOrder * 2 ^ (e + w)) • G) = ((2 : ℤ) ^ w) • ((halfOrder * 2 ^ e) • G) := by
  have h : halfOrder * 2 ^ (e + w) = 2 ^ w * (halfOrder * 2 ^ e) := by rw [pow_add]; ring
  rw [h, mul_smul, show ((2 : ℤ) ^ w) = ((2 ^ w : Nat) : ℤ) by norm_cast, natCast_zsmul]

theorem oddSupport_badBound_zero (acc e w : Nat) (hw : 2 ≤ w) (hsum : acc + w ≤ 240)
    (D : Point → ℝ) (hD : OddSupport acc (e + w) D) :
    badBoundW w (fun _ => 1) (Width16Schedule.increment G w e) D = 0 := by
  unfold badBoundW
  have hzero : ∀ input ∈ fourierOutcomes w,
      let v := boolWordToNat input
      let Δ := Width16Schedule.increment G w e v
      Complex.normSq (1 : ℂ) * (D 0 + D Δ + D (-Δ) + D (-(Δ + Δ))) = 0 := by
    intro input hi
    set v := boolWordToNat input
    have hvlt : v < 2 ^ w := by
      have hlen : input.length = w := (fourierOutcomes_mem w input).mp hi
      simpa [hlen] using boolWordToNat_lt_pow_two input
    set H := (halfOrder * 2 ^ e) • G
    set r : ℤ := 2 * (v : ℤ) - (2 : ℤ) ^ w + 1
    have hpow2 : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow4 : (2 : ℤ) ^ w = 4 * (2 : ℤ) ^ (w - 2) := by
      have : w = (w - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]; ring
    have hr_odd : Odd r := ⟨(v : ℤ) - (2 : ℤ) ^ (w - 1), by dsimp [r]; rw [hpow2]; ring⟩
    have hr_abs : |r| < (2 : ℤ) ^ w := by
      have hvltZ : (v : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hvlt
      dsimp [r]; rw [abs_lt]; constructor <;> omega
    have hΔ : Width16Schedule.increment G w e v = r • H := rfl
    have hpow_lt : (2 : ℤ) ^ acc * (2 : ℤ) ^ w + 2 * (2 : ℤ) ^ w < (order : ℤ) := by
      rw [← pow_add]
      have h1 : (2 : ℤ) ^ (acc + w) ≤ (2 : ℤ) ^ 240 := pow_le_pow_right₀ (by decide) hsum
      have h2 : (2 : ℤ) ^ w ≤ (2 : ℤ) ^ 240 := pow_le_pow_right₀ (by decide) (by omega)
      have hord : (2 : ℤ) ^ 243 < (order : ℤ) := by norm_num [order]
      have h3 : (2 : ℤ) ^ 240 + 2 * (2 : ℤ) ^ 240 < (2 : ℤ) ^ 243 := by norm_num
      linarith
    have hD_eq_zero (c : ℤ) (hc_abs : |c| < 2 * (2 : ℤ) ^ w) (hbad : ∀ m : ℤ, Odd m → m * (2 : ℤ) ^ w ≠ c) :
        D (c • H) = 0 := by
      by_contra hne
      obtain ⟨m, hm_odd, hm_abs, _, hPm⟩ := hD.2.2 (c • H) hne
      rw [halfPow_shift e w, ← mul_zsmul] at hPm
      have hsub : (m * (2 : ℤ) ^ w - c) • H = 0 := by rw [sub_zsmul, ← hPm, add_neg_cancel]
      have habs : |m * (2 : ℤ) ^ w - c| < (order : ℤ) := by
        have htri := abs_sub (m * (2 : ℤ) ^ w) c
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)] at htri
        have hm1 : |m| * (2 : ℤ) ^ w ≤ (2 : ℤ) ^ acc * (2 : ℤ) ^ w :=
          mul_le_mul_of_nonneg_right hm_abs.le (by positivity)
        linarith
      have h0 := zsmul_halfPow_eq_zero e (m * (2 : ℤ) ^ w - c) habs hsub
      exact hbad m hm_odd (sub_eq_zero.mp h0)
    have h0 : D 0 = 0 := by
      have hpw_pos : (0 : ℤ) < (2 : ℤ) ^ w := by positivity
      simpa using hD_eq_zero 0 (by rw [abs_zero]; linarith) (fun m ⟨j, hj⟩ he => by
        have hm0 : m = 0 := (mul_eq_zero.mp he).resolve_right (ne_of_gt hpw_pos)
        omega)
    have h1 : D (r • H) = 0 :=
      hD_eq_zero r (by linarith) (fun m _ he => by
        obtain ⟨j, hj⟩ := hr_odd
        have h2 : 2 * (m * (2 : ℤ) ^ (w - 1)) = r := by rw [← he, hpow2]; ring
        omega)
    have h2 : D (-(r • H)) = 0 := by
      rw [← neg_zsmul]
      exact hD_eq_zero (-r) (by rw [abs_neg]; linarith) (fun m _ he => by
        obtain ⟨j, hj⟩ := hr_odd
        have h2 : 2 * (m * (2 : ℤ) ^ (w - 1)) = -r := by rw [← he, hpow2]; ring
        omega)
    have h3 : D (-(r • H + r • H)) = 0 := by
      have hrew : -(r • H + r • H) = (-2 * r) • H := by
        rw [← add_zsmul, ← neg_zsmul]; congr 1; ring
      rw [hrew]
      exact hD_eq_zero (-2 * r) (by rw [abs_mul]; norm_num; linarith)
        (fun m _ he => by
          obtain ⟨j, hj⟩ := hr_odd
          have h4 : 2 * (m * (2 : ℤ) ^ (w - 2)) = -r := by
            have : 2 * (2 * (m * (2 : ℤ) ^ (w - 2))) = -2 * r := by rw [← he, hpow4]; ring
            linarith
          omega)
    dsimp only; rw [hΔ, h0, h1, h2, h3]; ring
  rw [List.map_congr_left hzero]
  have hsum0 : ((fourierOutcomes w).map (fun _ => (0 : ℝ))).sum = 0 := by
    induction (fourierOutcomes w) with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hsum0, mul_zero]

theorem oddSupport_stepDist (acc e w : Nat) (hacc : 9 ≤ acc) (hw : 2 ≤ w) (hsum : acc + w ≤ 240)
    (D : Point → ℝ) (hD : OddSupport acc (e + w) D) :
    OddSupport (acc + w) e (stepDistW w (fun _ => 1) (Width16Schedule.increment G w e) D) := by
  set H := (halfOrder * 2 ^ e) • G
  have hpow2 : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hnn : ∀ P', 0 ≤ stepDistW w (fun _ => 1) (Width16Schedule.increment G w e) D P' := fun P' => by
    unfold stepDistW
    apply mul_nonneg (by positivity)
    apply List.sum_nonneg; intro x hx
    obtain ⟨inp, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (Complex.normSq_nonneg _) (hD.1 _)
  have huniq : ∀ (P' : Point) (in₁ in₂ : List Bool),
      in₁ ∈ fourierOutcomes w → in₂ ∈ fourierOutcomes w →
      D (P' - Width16Schedule.increment G w e (boolWordToNat in₁)) ≠ 0 →
      D (P' - Width16Schedule.increment G w e (boolWordToNat in₂)) ≠ 0 →
      in₁ = in₂ := by
    intro P' in₁ in₂ h1 h2 hne1 hne2
    have hl1 : in₁.length = w := (fourierOutcomes_mem w in₁).mp h1
    have hl2 : in₂.length = w := (fourierOutcomes_mem w in₂).mp h2
    have hv1 : boolWordToNat in₁ < 2 ^ w := by simpa [hl1] using boolWordToNat_lt_pow_two in₁
    have hv2 : boolWordToNat in₂ < 2 ^ w := by simpa [hl2] using boolWordToNat_lt_pow_two in₂
    have hv1Z : (boolWordToNat in₁ : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv1
    have hv2Z : (boolWordToNat in₂ : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv2
    obtain ⟨m₁, hm1_odd, hm1_abs, _, hP1⟩ := hD.2.2 _ hne1
    obtain ⟨m₂, hm2_odd, hm2_abs, _, hP2⟩ := hD.2.2 _ hne2
    rw [halfPow_shift e w, ← mul_zsmul] at hP1 hP2
    set r₁ : ℤ := 2 * (boolWordToNat in₁ : ℤ) - (2 : ℤ) ^ w + 1
    set r₂ : ℤ := 2 * (boolWordToNat in₂ : ℤ) - (2 : ℤ) ^ w + 1
    have hP1' : P' = (m₁ * (2 : ℤ) ^ w + r₁) • H := by
      rw [add_zsmul, ← hP1]; exact (sub_add_cancel P' (r₁ • H)).symm
    have hP2' : P' = (m₂ * (2 : ℤ) ^ w + r₂) • H := by
      rw [add_zsmul, ← hP2]; exact (sub_add_cancel P' (r₂ • H)).symm
    have hdiff : ((m₁ - m₂) * (2 : ℤ) ^ w + (r₁ - r₂)) • H = 0 := by
      have : (m₁ - m₂) * (2 : ℤ) ^ w + (r₁ - r₂) = (m₁ * (2 : ℤ) ^ w + r₁) - (m₂ * (2 : ℤ) ^ w + r₂) := by ring
      rw [this, sub_zsmul, ← hP1', ← hP2', add_neg_cancel]
    have habs : |(m₁ - m₂) * (2 : ℤ) ^ w + (r₁ - r₂)| < (order : ℤ) := by
      have hm12 : |m₁ - m₂| < 2 * (2 : ℤ) ^ acc := by
        have := abs_sub m₁ m₂; linarith
      have hr12 : |r₁ - r₂| < 2 * (2 : ℤ) ^ w := by
        dsimp [r₁, r₂]; rw [abs_lt]; constructor <;> omega
      have htri := abs_add_le ((m₁ - m₂) * (2 : ℤ) ^ w) (r₁ - r₂)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)] at htri
      have hbound : 2 * (2 : ℤ) ^ acc * (2 : ℤ) ^ w + 2 * (2 : ℤ) ^ w ≤ (order : ℤ) := by
        have hpa : (2 : ℤ) ^ acc * (2 : ℤ) ^ w = (2 : ℤ) ^ (acc + w) := (pow_add _ _ _).symm
        have hp1 : (2 : ℤ) ^ (acc + w) ≤ (2 : ℤ) ^ 240 := pow_le_pow_right₀ (by decide) hsum
        have hp2 : (2 : ℤ) ^ w ≤ (2 : ℤ) ^ 240 := pow_le_pow_right₀ (by decide) (by omega)
        have hord : (2 : ℤ) ^ 243 < (order : ℤ) := by norm_num [order]
        have h3 : 2 * (2 : ℤ) ^ 240 + 2 * (2 : ℤ) ^ 240 < (2 : ℤ) ^ 243 := by norm_num
        nlinarith
      have hmul : |m₁ - m₂| * (2 : ℤ) ^ w < 2 * (2 : ℤ) ^ acc * (2 : ℤ) ^ w :=
        mul_lt_mul_of_pos_right hm12 (by positivity)
      linarith
    have h0 := zsmul_halfPow_eq_zero e _ habs hdiff
    obtain ⟨j₁, hj1⟩ := hm1_odd
    obtain ⟨j₂, hj2⟩ := hm2_odd
    have hdiv_eq : (2 : ℤ) ^ w * (j₁ - j₂) + ((boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ)) = 0 := by
      have hsub : (m₁ - m₂) * (2 : ℤ) ^ w + (r₁ - r₂) =
          2 * ((2 : ℤ) ^ w * (j₁ - j₂) + ((boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ))) := by
        dsimp [r₁, r₂]; rw [hj1, hj2]; ring
      linarith
    have hj_eq : j₁ - j₂ = 0 := by
      by_contra hjne
      have h1 : (1 : ℤ) ≤ |j₁ - j₂| := by rw [le_abs]; omega
      have h2 : (2 : ℤ) ^ w ≤ |(2 : ℤ) ^ w * (j₁ - j₂)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)]
        nlinarith [pow_pos (by decide : (0 : ℤ) < 2) w]
      have h3 : (2 : ℤ) ^ w * (j₁ - j₂) = -((boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ)) := by linarith
      rw [h3, abs_neg] at h2
      have h4 : |(boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ)| < (2 : ℤ) ^ w := by
        rw [abs_lt]; constructor <;> omega
      linarith
    have hv_eq : boolWordToNat in₁ = boolWordToNat in₂ := by
      rw [hj_eq, mul_zero, zero_add] at hdiv_eq; omega
    exact boolWordToNat_injective (hl1.trans hl2.symm) hv_eq
  refine ⟨hnn, fun P' => ?_, fun P' hne => ?_⟩
  · have hsum_le (xs : List (List Bool)) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ fourierOutcomes w) :
        (xs.map (fun inp => Complex.normSq (1 : ℂ) *
          D (P' - Width16Schedule.increment G w e (boolWordToNat inp)))).sum ≤
          (2391 / 1000 : ℝ) / (2 : ℝ) ^ acc := by
      induction xs with
      | nil => simp; positivity
      | cons x xs ih =>
        have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hdx : D (P' - Width16Schedule.increment G w e (boolWordToNat x)) = 0
        · rw [hdx, mul_zero, zero_add]
          exact ih hnd' (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        · have hrest0 : ∀ y ∈ xs, Complex.normSq (1 : ℂ) *
              D (P' - Width16Schedule.increment G w e (boolWordToNat y)) = 0 := by
            intro y hy
            have hdy : D (P' - Width16Schedule.increment G w e (boolWordToNat y)) = 0 := by
              by_contra hney
              exact hxn (huniq P' y x (hsub y (List.mem_cons_of_mem _ hy)) (hsub x List.mem_cons_self) hney hdx ▸ hy)
            rw [hdy, mul_zero]
          have hsum0 : (xs.map (fun inp => Complex.normSq (1 : ℂ) *
              D (P' - Width16Schedule.increment G w e (boolWordToNat inp)))).sum = 0 := by
            rw [List.map_congr_left hrest0]
            clear hrest0 ih hnd' hsub; induction xs with
            | nil => rfl
            | cons _ _ ih' => simp [ih']
          rw [hsum0, add_zero, map_one, one_mul]
          exact hD.2.1 _
    unfold stepDistW
    have h1 := hsum_le (fourierOutcomes w) (fourierOutcomes_nodup w) (fun _ h => h)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)
    refine h2.trans_eq ?_
    rw [pow_add]; ring
  · have hex : ∃ inp ∈ fourierOutcomes w,
        D (P' - Width16Schedule.increment G w e (boolWordToNat inp)) ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne; unfold stepDistW
      have hz : ∀ inp ∈ fourierOutcomes w,
          Complex.normSq (1 : ℂ) * D (P' - Width16Schedule.increment G w e (boolWordToNat inp)) = 0 :=
        fun inp hi => by rw [hall inp hi, mul_zero]
      rw [List.map_congr_left hz]
      have hs0 : ((fourierOutcomes w).map (fun _ => (0 : ℝ))).sum = 0 := by
        induction (fourierOutcomes w) with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [hs0, mul_zero]
    obtain ⟨inp, hi, hdi⟩ := hex
    have hl : inp.length = w := (fourierOutcomes_mem w inp).mp hi
    have hv : boolWordToNat inp < 2 ^ w := by simpa [hl] using boolWordToNat_lt_pow_two inp
    have hvZ : (boolWordToNat inp : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv
    obtain ⟨m, hm_odd, hm_abs, hm_lo, hPm⟩ := hD.2.2 _ hdi
    rw [halfPow_shift e w, ← mul_zsmul] at hPm
    set r : ℤ := 2 * (boolWordToNat inp : ℤ) - (2 : ℤ) ^ w + 1
    refine ⟨m * (2 : ℤ) ^ w + r, ?_, ?_, ?_, ?_⟩
    · refine ⟨m * (2 : ℤ) ^ (w - 1) + (boolWordToNat inp : ℤ) - (2 : ℤ) ^ (w - 1), ?_⟩
      dsimp [r]; rw [hpow2]; ring
    · rw [pow_add]
      have hr_abs : |r| < (2 : ℤ) ^ w := by dsimp [r]; rw [abs_lt]; constructor <;> omega
      have htri := abs_add_le (m * (2 : ℤ) ^ w) r
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)] at htri
      have hm1 : |m| ≤ (2 : ℤ) ^ acc - 1 := by omega
      have hmul : |m| * (2 : ℤ) ^ w ≤ ((2 : ℤ) ^ acc - 1) * (2 : ℤ) ^ w :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
      linarith
    · have hm_lo' : -(2 : ℤ) ^ acc + (2 : ℤ) ^ (acc - 9) + 1 ≤ m := by omega
      have hr_lo : -(2 : ℤ) ^ w + 1 ≤ r := by dsimp [r]; omega
      have hpow_sub : (2 : ℤ) ^ (acc - 9) * (2 : ℤ) ^ w = (2 : ℤ) ^ (acc + w - 9) := by
        rw [← pow_add, show acc - 9 + w = acc + w - 9 by omega]
      have hmul_lo : (-(2 : ℤ) ^ acc + (2 : ℤ) ^ (acc - 9) + 1) * (2 : ℤ) ^ w ≤ m * (2 : ℤ) ^ w :=
        mul_le_mul_of_nonneg_right hm_lo' (by positivity)
      rw [pow_add]
      linarith
    · rw [add_zsmul, ← hPm]
      exact (sub_add_cancel P' (r • H)).symm

private theorem oddSupport_stepDist_last_aux (w : Nat) (hw : w = 18) (D : Point → ℝ) (hD : OddSupport 238 w D) :
    MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ (238 + w))
      (stepDistW w (fun _ => 1) (Width16Schedule.increment G w 0) D) := by
  set H := (halfOrder * 2 ^ 0) • G
  have h2h : (2 * halfOrder) • G = G := by
    have h : 2 * halfOrder = order + 1 := by norm_num [Single.halfOrder, order]
    rw [h, add_nsmul, one_nsmul, generator_nsmul_eq_zero, zero_add]
  have hnn : ∀ P', 0 ≤ stepDistW w (fun _ => 1) (Width16Schedule.increment G w 0) D P' := fun P' => by
    unfold stepDistW
    apply mul_nonneg (by positivity)
    apply List.sum_nonneg; intro x hx
    obtain ⟨inp, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (Complex.normSq_nonneg _) (hD.1 _)
  have huniq : ∀ (P' : Point) (in₁ in₂ : List Bool),
      in₁ ∈ fourierOutcomes w → in₂ ∈ fourierOutcomes w →
      D (P' - Width16Schedule.increment G w 0 (boolWordToNat in₁)) ≠ 0 →
      D (P' - Width16Schedule.increment G w 0 (boolWordToNat in₂)) ≠ 0 →
      in₁ = in₂ := by
    intro P' in₁ in₂ h1 h2 hne1 hne2
    have hl1 : in₁.length = w := (fourierOutcomes_mem w in₁).mp h1
    have hl2 : in₂.length = w := (fourierOutcomes_mem w in₂).mp h2
    have hv1 : boolWordToNat in₁ < 2 ^ w := by simpa [hl1] using boolWordToNat_lt_pow_two in₁
    have hv2 : boolWordToNat in₂ < 2 ^ w := by simpa [hl2] using boolWordToNat_lt_pow_two in₂
    have hv1Z : (boolWordToNat in₁ : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv1
    have hv2Z : (boolWordToNat in₂ : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hv2
    obtain ⟨m₁, ⟨j₁, hj1⟩, hm1_abs, hm1_lo, hP1⟩ := hD.2.2 _ hne1
    obtain ⟨m₂, ⟨j₂, hj2⟩, hm2_abs, hm2_lo, hP2⟩ := hD.2.2 _ hne2
    have hsh : ((halfOrder * 2 ^ w) • G) = ((2 : ℤ) ^ w) • H := by
      simpa only [Nat.zero_add] using halfPow_shift 0 w
    rw [hsh, ← mul_zsmul] at hP1 hP2
    set r₁ : ℤ := 2 * (boolWordToNat in₁ : ℤ) - (2 : ℤ) ^ w + 1
    set r₂ : ℤ := 2 * (boolWordToNat in₂ : ℤ) - (2 : ℤ) ^ w + 1
    have hP1' : P' = (m₁ * (2 : ℤ) ^ w + r₁) • H := by
      rw [add_zsmul, ← hP1]; exact (sub_add_cancel P' (r₁ • H)).symm
    have hP2' : P' = (m₂ * (2 : ℤ) ^ w + r₂) • H := by
      rw [add_zsmul, ← hP2]; exact (sub_add_cancel P' (r₂ • H)).symm
    set t : ℤ := (2 : ℤ) ^ w * (j₁ - j₂) + ((boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ))
    have h2t_eq : (m₁ - m₂) * (2 : ℤ) ^ w + (r₁ - r₂) = 2 * t := by
      dsimp [r₁, r₂, t]; rw [hj1, hj2]; ring
    have hdiff : (2 * t) • H = 0 := by
      have : 2 * t = (m₁ * (2 : ℤ) ^ w + r₁) - (m₂ * (2 : ℤ) ^ w + r₂) := by linarith
      rw [this, sub_zsmul, ← hP1', ← hP2', add_neg_cancel]
    have htG : t • G = 0 := by
      have hrew : (2 * t) • H = t • G := by
        have h1 : (2 : ℤ) • H = G := by
          dsimp only [H]
          rw [pow_zero, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul, ← mul_nsmul, Nat.mul_comm, h2h]
        rw [show (2 * t : ℤ) = t * 2 by ring, mul_zsmul, h1]
      exact hrew.symm.trans hdiff
    have hj_bound : |j₁ - j₂| ≤ (2 : ℤ) ^ 238 - (2 : ℤ) ^ 228 - 1 := by
      have hm1_hi : m₁ ≤ (2 : ℤ) ^ 238 - 1 := Int.le_sub_one_of_lt (abs_lt.mp hm1_abs).2
      have hm2_hi : m₂ ≤ (2 : ℤ) ^ 238 - 1 := Int.le_sub_one_of_lt (abs_lt.mp hm2_abs).2
      have hpow229 : (2 : ℤ) ^ 229 = 2 * (2 : ℤ) ^ 228 := by ring
      rw [show (238 : Nat) - 9 = 229 from rfl] at hm1_lo hm2_lo
      rw [abs_le]; constructor <;> linarith
    have htabs : |t| < (order : ℤ) := by
      have hv_bound : |(boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ)| ≤ (2 : ℤ) ^ w - 1 := by
        have h1lo : (0 : ℤ) ≤ (boolWordToNat in₁ : ℤ) := Int.natCast_nonneg _
        have h2lo : (0 : ℤ) ≤ (boolWordToNat in₂ : ℤ) := Int.natCast_nonneg _
        have h1hi : (boolWordToNat in₁ : ℤ) ≤ (2 : ℤ) ^ w - 1 := Int.le_sub_one_of_lt hv1Z
        have h2hi : (boolWordToNat in₂ : ℤ) ≤ (2 : ℤ) ^ w - 1 := Int.le_sub_one_of_lt hv2Z
        rw [abs_le]; constructor <;> linarith
      have htri := abs_add_le ((2 : ℤ) ^ w * (j₁ - j₂)) ((boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)] at htri
      have hmul : (2 : ℤ) ^ w * |j₁ - j₂| ≤ (2 : ℤ) ^ w * ((2 : ℤ) ^ 238 - (2 : ℤ) ^ 228 - 1) :=
        mul_le_mul_of_nonneg_left hj_bound (by positivity)
      have hord : (2 : ℤ) ^ w * ((2 : ℤ) ^ 238 - (2 : ℤ) ^ 228 - 1) + ((2 : ℤ) ^ w - 1) < (order : ℤ) := by
        rw [hw]; norm_num [order]
      linarith
    have ht0 : t = 0 := by
      letI : Fact (Nat.Prime order) := ⟨order_prime⟩
      have ho : addOrderOf G = order := addOrderOf_eq_prime generator_nsmul_eq_zero G_ne_zero
      have hdvd : (order : ℤ) ∣ t := by
        have := addOrderOf_dvd_iff_zsmul_eq_zero.mpr htG
        rwa [ho] at this
      by_contra hne
      have hle : (order : ℤ) ≤ |t| := by
        have h1 : (order : ℤ) ∣ |t| := by
          rcases le_or_gt 0 t with h | h
          · rwa [abs_of_nonneg h]
          · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
        exact Int.le_of_dvd (abs_pos.mpr hne) h1
      linarith
    have hj_eq : j₁ - j₂ = 0 := by
      by_contra hjne
      have h1 : (1 : ℤ) ≤ |j₁ - j₂| := Int.one_le_abs hjne
      have h2 : (2 : ℤ) ^ w ≤ |(2 : ℤ) ^ w * (j₁ - j₂)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ w)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ w)
      have h3 : (2 : ℤ) ^ w * (j₁ - j₂) = -((boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ)) := by
        dsimp [t] at ht0; linarith
      rw [h3, abs_neg] at h2
      have h4 : |(boolWordToNat in₁ : ℤ) - (boolWordToNat in₂ : ℤ)| < (2 : ℤ) ^ w := by
        have h1lo : (0 : ℤ) ≤ (boolWordToNat in₁ : ℤ) := Int.natCast_nonneg _
        have h2lo : (0 : ℤ) ≤ (boolWordToNat in₂ : ℤ) := Int.natCast_nonneg _
        rw [abs_lt]; constructor <;> linarith
      linarith
    have hv_eq : boolWordToNat in₁ = boolWordToNat in₂ := by
      dsimp [t] at ht0; rw [hj_eq, mul_zero, zero_add] at ht0
      exact Int.ofNat.inj (sub_eq_zero.mp ht0)
    exact boolWordToNat_injective (hl1.trans hl2.symm) hv_eq
  refine ⟨hnn, fun P' => ?_⟩
  have hsum_le (xs : List (List Bool)) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ fourierOutcomes w) :
      (xs.map (fun inp => Complex.normSq (1 : ℂ) *
        D (P' - Width16Schedule.increment G w 0 (boolWordToNat inp)))).sum ≤
        (2391 / 1000 : ℝ) / (2 : ℝ) ^ 238 := by
    induction xs with
    | nil => simp; positivity
    | cons x xs ih =>
      have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hdx : D (P' - Width16Schedule.increment G w 0 (boolWordToNat x)) = 0
      · rw [hdx, mul_zero, zero_add]
        exact ih hnd' (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      · have hrest0 : ∀ y ∈ xs, Complex.normSq (1 : ℂ) *
            D (P' - Width16Schedule.increment G w 0 (boolWordToNat y)) = 0 := by
          intro y hy
          have hdy : D (P' - Width16Schedule.increment G w 0 (boolWordToNat y)) = 0 := by
            by_contra hney
            exact hxn (huniq P' y x (hsub y (List.mem_cons_of_mem _ hy)) (hsub x List.mem_cons_self) hney hdx ▸ hy)
          rw [hdy, mul_zero]
        have hsum0 : (xs.map (fun inp => Complex.normSq (1 : ℂ) *
            D (P' - Width16Schedule.increment G w 0 (boolWordToNat inp)))).sum = 0 := by
          rw [List.map_congr_left hrest0]
          clear hrest0 ih hnd' hsub hnd hxn; induction xs with
          | nil => rfl
          | cons _ _ ih' => simp only [List.map_cons, List.sum_cons, ih', zero_add]
        rw [hsum0, add_zero, map_one, one_mul]
        exact hD.2.1 _
  unfold stepDistW
  have h1 := hsum_le (fourierOutcomes w) (fourierOutcomes_nodup w) (fun _ h => h)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)
  refine h2.trans_eq ?_
  rw [pow_add]; ring

private theorem oddSupport_stepDist_last (D : Point → ℝ) (hD : OddSupport 238 18 D) :
    MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256)
      (stepDistW 18 (fun _ => 1) (Width16Schedule.increment G 18 0) D) :=
  oddSupport_stepDist_last_aux 18 rfl D hD

private theorem fourierOutcomes_length_eq (k : Nat) : (fourierOutcomes k).length = 2 ^ k := by
  induction k with
  | zero => simp [fourierOutcomes]
  | succ k ih => simp [fourierOutcomes, ih, pow_succ]; omega

private theorem sum_fourierOutcomes_one (w : Nat) :
    ((fourierOutcomes w).map (fun _ => Complex.normSq (1 : ℂ))).sum = (2 : ℝ) ^ w := by
  have hmap : (fourierOutcomes w).map (fun _ => Complex.normSq (1 : ℂ)) =
      List.replicate (fourierOutcomes w).length (1 : ℝ) := by
    simp [List.map_const']
  rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one, fourierOutcomes_length_eq]
  norm_cast

private theorem sum_fourierOutcomes17_sine :
    ((fourierOutcomes 17).map (fun input =>
      Complex.normSq (sineWeight 10 (boolWordToNat input / 2 ^ 7)))).sum = (2 : ℝ) ^ 17 := by
  rw [show (17 : Nat) = 7 + 10 from rfl, fourierOutcomes_add 7 10, flatMap_sum_real]
  have hinner : ∀ a ∈ fourierOutcomes 7,
      ((fourierOutcomes 10).map (fun b =>
        Complex.normSq (sineWeight 10 (boolWordToNat (a ++ b) / 2 ^ 7)))).sum = 1024 := by
    intro a ha
    have hal : a.length = 7 := (fourierOutcomes_mem 7 a).mp ha
    have hcongr : ∀ b ∈ fourierOutcomes 10,
        Complex.normSq (sineWeight 10 (boolWordToNat (a ++ b) / 2 ^ 7)) =
          Complex.normSq (sineWeight 10 (boolWordToNat b)) := by
      intro b _
      rw [boolWordToNat_append, hal, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 7),
        Nat.div_eq_of_lt (by simpa [hal] using boolWordToNat_lt_pow_two a), Nat.zero_add]
    rw [List.map_congr_left hcongr]
    have hfin : ((fourierOutcomes 10).map (fun b => Complex.normSq (sineWeight 10 (boolWordToNat b)))).sum =
        ∑ u ∈ Finset.range 1024, Complex.normSq (sineWeight 10 u) :=
      list_sum_fourierOutcomes_eq_range 10 (fun u => Complex.normSq (sineWeight 10 u))
    rw [hfin, SineBounds.sineWeight_sum_normSq]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left hinner]
  have hrep : (fourierOutcomes 7).map (fun _ => (1024 : ℝ)) =
      List.replicate (fourierOutcomes 7).length (1024 : ℝ) := by simp [List.map_const']
  rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq]
  norm_num

theorem maxBound_stepDistW (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (M : ℝ) (hM : 0 ≤ M)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D : Point → ℝ) (hD : MaxBound M D) :
    MaxBound M (stepDistW w wpre delta D) := by
  refine ⟨fun P' => ?_, fun P' => ?_⟩
  · unfold stepDistW
    apply mul_nonneg (by positivity)
    apply List.sum_nonneg; intro x hx
    obtain ⟨inp, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (Complex.normSq_nonneg _) (hD.1 _)
  · unfold stepDistW
    have h1 : ((fourierOutcomes w).map (fun inp =>
        Complex.normSq (wpre (boolWordToNat inp)) * D (P' - delta (boolWordToNat inp)))).sum ≤
        ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)) * M)).sum := by
      apply list_sum_map_le; intro inp _
      exact mul_le_mul_of_nonneg_left (hD.2 _) (Complex.normSq_nonneg _)
    have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
        (xs.map (fun x => f x * r)).sum = (xs.map f).sum * r := fun xs f r => by
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, add_mul]
    rw [hmr, hw] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)
    refine h2.trans_eq ?_; field_simp


private theorem maxBound_badBoundWSet (B : Finset Nat) (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (M : ℝ) (hM : 0 ≤ M)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D : Point → ℝ) (hD : MaxBound M D) :
    badBoundWSet B w wpre delta D ≤ (4 + 4 * (B.card : ℝ)) * M := by
  unfold badBoundWSet
  have hconst : ∀ (ps : List Point) (r : ℝ), (ps.map (fun _ => r)).sum = (ps.length : ℝ) * r := fun ps r => by
    induction ps with
    | nil => simp
    | cons _ ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
  have h1 : ((fourierOutcomes w).map (fun inp =>
      let v := boolWordToNat inp
      Complex.normSq (wpre v) * ((badListSet B (delta v)).map D).sum)).sum ≤
      ((fourierOutcomes w).map (fun inp =>
        Complex.normSq (wpre (boolWordToNat inp)) * ((4 + 4 * (B.card : ℝ)) * M))).sum := by
    apply list_sum_map_le; intro inp _
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    have hsum : ((badListSet B (delta (boolWordToNat inp))).map D).sum ≤
        ((badListSet B (delta (boolWordToNat inp))).length : ℝ) * M :=
      (list_sum_map_le _ D (fun _ => M) (fun P _ => hD.2 P)).trans_eq (hconst _ M)
    have hcard : ((badListSet B (delta (boolWordToNat inp))).length : ℝ) ≤ 4 + 4 * (B.card : ℝ) := by
      exact_mod_cast badListSet_length_le B (delta (boolWordToNat inp))
    exact hsum.trans (mul_le_mul_of_nonneg_right hcard hM)
  have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
      (xs.map (fun x => f x * r)).sum = (xs.map f).sum * r := fun xs f r => by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, add_mul]
  rw [hmr, hw] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)
  refine h2.trans_eq ?_; field_simp

private theorem maxBound_badBoundWEnv (E : LocalKernel.EnvSchedule) (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (M : ℝ) (hM : 0 ≤ M)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D : Point → ℝ) (hD : MaxBound M D) :
    badBoundWEnv E w wpre delta D ≤ (4 + 4 * ((SkywalkTail485.BadStack E).card : ℝ)) * M :=
  maxBound_badBoundWSet (SkywalkTail485.BadStack E) w wpre delta M hM hw D hD

/-! ### Initial `First20` distribution (`OddSupport 20 236`) and full `52 / 2^236` exception bound -/

theorem first20Model_step_pointSupported (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (prior bits : List Bool) :
    PointSupported ((first20Model Q hQ hn).step prior bits (ket zeroBasisState)) := by
  rw [(first20Model_rule Q hQ hn).2 prior bits]
  apply Support.smul; apply Support.list_sum; intro input _
  exact Support.smul _ (supportedOn_ket _ _ ⟨_, rfl⟩)

theorem bodyModel_step_pointSupported (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit25)
    (prior bits : List Bool) (φ : State) (hφ : PointSupported φ) :
    PointSupported ((bodyModel Q hQ hn d).step prior bits φ) := by
  refine Support.linear (pointFamily zeroBasisState) (pointFamily zeroBasisState)
    ((bodyModel Q hQ hn d).step prior bits) ?_ φ hφ
  intro s hs; obtain ⟨P, rfl⟩ := hs
  rw [bodyModel_rule Q hQ hn d prior bits P]
  apply Support.smul; apply Support.list_sum; intro input _
  exact Support.smul _ (supportedOn_ket _ _ ⟨_, rfl⟩)

theorem rightHeadModel_step_pointSupported (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (prior bits : List Bool) (φ : State) (hφ : PointSupported φ) :
    PointSupported ((rightHeadModel Q hQ hn).step prior bits φ) := by
  refine Support.linear (pointFamily zeroBasisState) (pointFamily zeroBasisState)
    ((rightHeadModel Q hQ hn).step prior bits) ?_ φ hφ
  intro s hs; obtain ⟨P, rfl⟩ := hs
  rw [(rightHeadModel_rule Q hQ hn).2 prior bits P]
  apply Support.smul; apply Support.list_sum; intro input _
  exact Support.smul _ (supportedOn_ket _ _ ⟨_, rfl⟩)

theorem first20_pointMass_sum_oddSupport (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    OddSupport 20 236 (fun P' =>
      ((fourierOutcomes 20).map (fun bits =>
        pointMass ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)) P')).sum) := by
  classical
  let φ₀ := (first20Model Q hQ hn).ideal (Quantum.run (First20Signed.bits.reverse.reverse.map Gate.H) (ket zeroBasisState))
  have hdrop : First20Signed.bits.drop (First20Signed.bits.length - 10) = top10Left := by
    simp [top10Left, First20Signed.bits_length]
  have hφ₀_exp : φ₀ = (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 20) •
      ((fourierOutcomes 20).map (fun input =>
        sineWeight 10 (boolWordToNat input / 2 ^ 10) •
          ket (pointWrite (initialPoint25 Q (boolWordToNat input))
            (phaseWordState First20Signed.bits input zeroBasisState)))).sum := by
    change Finsupp.lmapDomain ℂ ℂ (First20Signed.update initialPoint25 Q)
      (Quantum.run (sineFromPlus top10Left)
        (Quantum.run (First20Signed.bits.reverse.reverse.map Gate.H) (ket zeroBasisState))) = _
    rw [List.reverse_reverse]
    have hsb := sineFromPlus_bank First20Signed.bits (by simp [First20Signed.bits_length])
      First20Signed.bits_nodup zeroBasisState zeroBasisState_clean20
    rw [hdrop, First20Signed.bits_length, show (20 : Nat) - 10 = 10 from rfl] at hsb
    rw [hsb, map_smul, stateLinear_list_sum, List.map_map]
    apply congrArg (fun x => (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 20) • x)
    apply congrArg List.sum; apply List.map_congr_left
    intro input hi
    have hlen : input.length = First20Signed.bits.length := by
      simpa [First20Signed.bits_length] using (fourierOutcomes_mem 20 input).mp hi
    simp only [Function.comp_def, map_smul, Mixed.lmap_ket']
    have hupd : First20Signed.update initialPoint25 Q (phaseWordState First20Signed.bits input zeroBasisState) =
        pointWrite (initialPoint25 Q (boolWordToNat input)) (phaseWordState First20Signed.bits input zeroBasisState) := by
      unfold First20Signed.update
      rw [WEX.tableAddress_word, phaseWordState_word First20Signed.bits First20Signed.bits_nodup input hlen]
    rw [hupd]
  have hinit_inj : ∀ (a b : List Bool), a ∈ fourierOutcomes 20 → b ∈ fourierOutcomes 20 →
      initialPoint25 Q (boolWordToNat a) = initialPoint25 Q (boolWordToNat b) → a = b := by
    intro a b ha hb heq
    have hla : a.length = 20 := (fourierOutcomes_mem 20 a).mp ha
    have hlb : b.length = 20 := (fourierOutcomes_mem 20 b).mp hb
    have hva : boolWordToNat a < 2 ^ 20 := by simpa [hla] using boolWordToNat_lt_pow_two a
    have hvb : boolWordToNat b < 2 ^ 20 := by simpa [hlb] using boolWordToNat_lt_pow_two b
    have hsub : (2 * ((boolWordToNat a : ℤ) - (boolWordToNat b : ℤ))) • ((halfOrder * 2 ^ 236) • G) = 0 := by
      have hc : (2 * (boolWordToNat a : ℤ) - (2 : ℤ) ^ 20 + 1) - (2 * (boolWordToNat b : ℤ) - (2 : ℤ) ^ 20 + 1) =
          2 * ((boolWordToNat a : ℤ) - (boolWordToNat b : ℤ)) := by ring
      rw [← hc, sub_zsmul]
      exact sub_eq_zero.mpr heq
    have habs : |2 * ((boolWordToNat a : ℤ) - (boolWordToNat b : ℤ))| < (order : ℤ) := by
      have hord : (2 : ℤ) ^ 22 < (order : ℤ) := by norm_num [order]
      rw [abs_lt]; constructor <;> omega
    have h0 := zsmul_halfPow_eq_zero 236 _ habs hsub
    exact boolWordToNat_injective (hla.trans hlb.symm) (by omega)
  have hsum_eq (P' : Point) :
      ((fourierOutcomes 20).map (fun bits =>
        pointMass ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)) P')).sum =
      normSq (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ₀) := by
    have hper : ∀ bits ∈ fourierOutcomes 20,
        pointMass ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)) P' =
          normSq (fourierBranch .inverse First20Signed.bits.reverse List.nil bits
            (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ₀)) := by
      intro bits _
      rw [pointMass_eq_normSq_projPoint _ (first20Model_step_pointSupported Q hQ hn List.nil bits) P']
      change normSq (restrictState _ (fourierBranch .inverse First20Signed.bits.reverse List.nil bits φ₀)) = _
      rw [projPoint_fourierBranch_comm First20Signed.bits.reverse
        (fun w hw => First20Signed.bits_not_point w (List.mem_reverse.mp hw))]
    rw [List.map_congr_left hper]
    simpa [First20Signed.bits_length] using
      normSq_list_sum_fourierBranch .inverse First20Signed.bits.reverse List.nil
        (restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ₀)
  have hproj (P' : Point) :
      restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P') φ₀ =
        if h : ∃ inp ∈ fourierOutcomes 20, initialPoint25 Q (boolWordToNat inp) = P' then
          (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 20 * sineWeight 10 (boolWordToNat (Classical.choose h) / 2 ^ 10)) •
            ket (pointWrite P' (phaseWordState First20Signed.bits (Classical.choose h) zeroBasisState))
        else 0 := by
    rw [hφ₀_exp, restrictState_map_smul]
    have hmap_res : ∀ xs : List (List Bool),
        restrictState (fun s => pointStateCoordinates s = fig14PointEncoding P')
          ((xs.map (fun input =>
            sineWeight 10 (boolWordToNat input / 2 ^ 10) •
              ket (pointWrite (initialPoint25 Q (boolWordToNat input))
                (phaseWordState First20Signed.bits input zeroBasisState)))).sum) =
        (xs.map (fun input =>
          if initialPoint25 Q (boolWordToNat input) = P' then
            sineWeight 10 (boolWordToNat input / 2 ^ 10) •
              ket (pointWrite P' (phaseWordState First20Signed.bits input zeroBasisState))
          else 0)).sum := by
      intro xs; induction xs with
      | nil => ext s; simp [restrictState_apply]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, restrictState_map_add, ih, restrictState_map_smul,
          restrictState_ket, pointWrite_coordinates]
        by_cases he : initialPoint25 Q (boolWordToNat x) = P'
        · simp [he]
        · have hne : fig14PointEncoding (initialPoint25 Q (boolWordToNat x)) ≠ fig14PointEncoding P' :=
            fun h => he (fig14PointEncoding_injective h)
          simp [he, hne]
    rw [hmap_res]
    by_cases hex : ∃ inp ∈ fourierOutcomes 20, initialPoint25 Q (boolWordToNat inp) = P'
    · rw [dif_pos hex]
      set inp₀ := Classical.choose hex
      have hinp₀_mem : inp₀ ∈ fourierOutcomes 20 := (Classical.choose_spec hex).1
      have hinp₀_eq : initialPoint25 Q (boolWordToNat inp₀) = P' := (Classical.choose_spec hex).2
      have hsingle : ∀ (xs : List (List Bool)), xs.Nodup → (∀ x ∈ xs, x ∈ fourierOutcomes 20) →
          inp₀ ∈ xs →
          (xs.map (fun input =>
            if initialPoint25 Q (boolWordToNat input) = P' then
              sineWeight 10 (boolWordToNat input / 2 ^ 10) •
                ket (pointWrite P' (phaseWordState First20Signed.bits input zeroBasisState))
            else 0)).sum =
          sineWeight 10 (boolWordToNat inp₀ / 2 ^ 10) •
            ket (pointWrite P' (phaseWordState First20Signed.bits inp₀ zeroBasisState)) := by
        intro xs hnd hsub hmem
        induction xs with
        | nil => cases hmem
        | cons x xs ih =>
          have ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hm
          · have hrest : ∀ y ∈ xs,
                (if initialPoint25 Q (boolWordToNat y) = P' then
                  sineWeight 10 (boolWordToNat y / 2 ^ 10) •
                    ket (pointWrite P' (phaseWordState First20Signed.bits y zeroBasisState))
                else 0) = 0 := by
              intro y hy
              rw [if_neg]
              intro he
              exact hxn (hinit_inj y inp₀ (hsub y (List.mem_cons_of_mem _ hy)) (hsub inp₀ List.mem_cons_self)
                (he.trans hinp₀_eq.symm) ▸ hy)
            rw [if_pos hinp₀_eq, List.map_congr_left hrest]
            have hz : (xs.map (fun _ => (0 : State))).sum = 0 := by
              clear hrest ih hnd' hsub; induction xs with | nil => rfl | cons _ _ ih' => simp [ih']
            rw [hz, add_zero]
          · have hne : initialPoint25 Q (boolWordToNat x) ≠ P' := by
              intro he
              exact hxn (hinit_inj x inp₀ (hsub x List.mem_cons_self) hinp₀_mem (he.trans hinp₀_eq.symm) ▸ hm)
            rw [if_neg hne, zero_add]
            exact ih hnd' (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hm
      rw [hsingle (fourierOutcomes 20) (fourierOutcomes_nodup 20) (fun _ h => h) hinp₀_mem, smul_smul]
    · rw [dif_neg hex]
      have hzero : ∀ input ∈ fourierOutcomes 20,
          (if initialPoint25 Q (boolWordToNat input) = P' then
            sineWeight 10 (boolWordToNat input / 2 ^ 10) •
              ket (pointWrite P' (phaseWordState First20Signed.bits input zeroBasisState))
          else 0) = 0 := by
        intro input hi; rw [if_neg]; intro he; exact hex ⟨input, hi, he⟩
      rw [List.map_congr_left hzero]
      have hz : ((fourierOutcomes 20).map (fun _ => (0 : State))).sum = 0 := by
        induction (fourierOutcomes 20) with | nil => rfl | cons _ _ ih' => simp [ih']
      rw [hz, smul_zero]
  refine ⟨fun P' => by dsimp only; rw [hsum_eq]; exact ApproximatePhase34.mass_nonneg _, fun P' => ?_, fun P' hne => ?_⟩
  · dsimp only; rw [hsum_eq, hproj P']
    split_ifs with hex
    · rw [normSq_smul, normSq_ket, mul_one, map_mul, sqrt2_inv_normSq_pow]
      have hsw := SineCircuit.sineWeight_normSq_le 10 (boolWordToNat (Classical.choose hex) / 2 ^ 10)
      calc (1 : ℝ) / (2 : ℝ) ^ 20 * Complex.normSq (sineWeight 10 (boolWordToNat (Classical.choose hex) / 2 ^ 10))
          ≤ (1 : ℝ) / (2 : ℝ) ^ 20 * (2391 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hsw (by positivity)
        _ = (2391 / 1000 : ℝ) / (2 : ℝ) ^ 20 := by ring
    · simp only [normSq, Quantum.inner, Finsupp.sum_zero_index, Complex.zero_re]; positivity
  · dsimp only at hne; rw [hsum_eq, hproj P'] at hne
    by_cases hex : ∃ inp ∈ fourierOutcomes 20, initialPoint25 Q (boolWordToNat inp) = P'
    · rw [dif_pos hex] at hne
      set inp₀ := Classical.choose hex
      have hi : inp₀ ∈ fourierOutcomes 20 := (Classical.choose_spec hex).1
      have hPeq : initialPoint25 Q (boolWordToNat inp₀) = P' := (Classical.choose_spec hex).2
      have hl : inp₀.length = 20 := (fourierOutcomes_mem 20 inp₀).mp hi
      have hv : boolWordToNat inp₀ < 2 ^ 20 := by simpa [hl] using boolWordToNat_lt_pow_two inp₀
      have hv_ge : 2 ^ 10 ≤ boolWordToNat inp₀ := by
        by_contra hlt
        push_neg at hlt
        have hdiv0 : boolWordToNat inp₀ / 2 ^ 10 = 0 := Nat.div_eq_of_lt hlt
        have hsw0 : sineWeight 10 (boolWordToNat inp₀ / 2 ^ 10) = 0 := by
          rw [hdiv0, SineCircuit.sineWeight_eq_sin]; simp
        rw [hsw0, mul_zero, zero_smul] at hne
        simp [normSq, Quantum.inner] at hne
      set m : ℤ := 2 * (boolWordToNat inp₀ : ℤ) - (2 : ℤ) ^ 20 + 1
      refine ⟨m, ⟨(boolWordToNat inp₀ : ℤ) - 2 ^ 19, by dsimp [m]; ring⟩, ?_, ?_, ?_⟩
      · dsimp [m]; rw [abs_lt]; constructor <;> omega
      · dsimp [m]; omega
      · exact hPeq.symm
    · rw [dif_neg hex] at hne
      simp [normSq, Quantum.inner] at hne

/-! ### List-sum propagation of `axisBad` over Phase 1 (`left18 0..10` + `left19 0`) and Phase 2 (`left19 1` + `right 0..11`) -/

private theorem list_map_map_congr {α β γ : Type} (xs : List α) (g : α → β) (f : β → γ)
    (h : α → γ) (heq : ∀ x, f (g x) = h x) :
    (xs.map g).map f = xs.map h := by
  induction xs with | nil => rfl | cons x xs ih => simp [heq, ih]

private theorem badBoundW_linear_sum (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    (S.map (fun x => badBoundW w wpre delta (pointMass x.2))).sum ≤ badBoundW w wpre delta D := by
  have hsum_comm : ∀ (xs : List (List Bool × State)) (ys : List (List Bool)) (f : (List Bool × State) → List Bool → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro xs ys f
    induction xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hmul : ∀ (xs : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := fun xs r f => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  unfold badBoundW
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply list_sum_map_le; intro inp _
  rw [hmul]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  have hadd4 : ∀ (xs : List (List Bool × State)) (a b c d : (List Bool × State) → ℝ),
      (xs.map (fun x => a x + b x + c x + d x)).sum =
      (xs.map a).sum + (xs.map b).sum + (xs.map c).sum + (xs.map d).sum := by
    intro xs a b c d; induction xs with | nil => simp | cons _ _ ih => simp [ih]; ring
  rw [hadd4]
  linarith [hD 0, hD (delta (boolWordToNat inp)), hD (-delta (boolWordToNat inp)),
    hD (-(delta (boolWordToNat inp) + delta (boolWordToNat inp)))]

private theorem badBoundWSet_linear_sum (B : Finset Nat) (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    (S.map (fun x => badBoundWSet B w wpre delta (pointMass x.2))).sum ≤ badBoundWSet B w wpre delta D := by
  have hsum_comm : ∀ {β : Type} (xs : List (List Bool × State)) (ys : List β) (f : (List Bool × State) → β → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro β xs ys f
    induction xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hmul : ∀ (xs : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := fun xs r f => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  unfold badBoundWSet
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply list_sum_map_le; intro inp _
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  exact list_sum_map_le _ _ _ (fun P _ => hD P)

private theorem badBoundWEnv_linear_sum (E : LocalKernel.EnvSchedule) (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    (S.map (fun x => badBoundWEnv E w wpre delta (pointMass x.2))).sum ≤ badBoundWEnv E w wpre delta D :=
  badBoundWSet_linear_sum (SkywalkTail485.BadStack E) w wpre delta S D hD

private theorem stepDistW_linear_sum (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) (P' : Point) :
    (S.map (fun x => stepDistW w wpre delta (pointMass x.2) P')).sum ≤ stepDistW w wpre delta D P' := by
  have hsum_comm : ∀ (xs : List (List Bool × State)) (ys : List (List Bool)) (f : (List Bool × State) → List Bool → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro xs ys f
    induction xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hmul : ∀ (xs : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := fun xs r f => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  unfold stepDistW
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply list_sum_map_le; intro inp _
  rw [hmul]
  apply mul_le_mul_of_nonneg_left (hD _) (Complex.normSq_nonneg _)

private theorem goodX_env460 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack LocalKernel.env460 X.val →
    GenericW.arithSpecEnv460.GoodX X := fun _ h1 h2 => by unfold GenericW.arithSpecEnv460; exact ⟨h1, h2⟩

private theorem goodX_env465 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack LocalKernel.env465 X.val →
    GenericW.arithSpecEnv465.GoodX X := fun _ h1 h2 => by unfold GenericW.arithSpecEnv465; exact ⟨h1, h2⟩

private theorem goodX_env485 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack LocalKernel.env485 X.val →
    GenericW.arithSpecEnv485.GoodX X := fun _ h1 h2 => by unfold GenericW.arithSpecEnv485; exact ⟨h1, h2⟩

private theorem goodX_env500 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack LocalKernel.env500 X.val →
    GenericW.arithSpecEnv500.GoodX X := fun _ h1 h2 => by unfold GenericW.arithSpecEnv500; exact ⟨h1, h2⟩

private theorem goodX_env510 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack LocalKernel.env510 X.val →
    GenericW.arithSpecEnv510.GoodX X := fun _ h1 h2 => by unfold GenericW.arithSpecEnv510; exact ⟨h1, h2⟩

private theorem goodX_env512X : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512X X.val →
    GenericW.arithSpecEnv512X.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512X GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem goodX_env512Y : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512Y X.val →
    GenericW.arithSpecEnv512Y.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512Y GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem goodX_env512J7 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512J7 X.val →
    GenericW.arithSpecEnv512J7.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512J7 GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem goodX_env512J6 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512J6 X.val →
    GenericW.arithSpecEnv512J6.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512J6 GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem goodX_env512J5 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512J5 X.val →
    GenericW.arithSpecEnv512J5.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512J5 GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem goodX_env512J4 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512J4 X.val →
    GenericW.arithSpecEnv512J4.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512J4 GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem goodX_env512J3 : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW LocalKernel.env512J3 X.val →
    GenericW.arithSpecEnv512J3.GoodX X := fun _ h1 h2 => by
  unfold GenericW.arithSpecEnv512J3 GenericW.arithSpecEnv512; exact ⟨h1, h2⟩

private theorem badMass_env460_le :
    (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env460).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) ≤
      (18343 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack460_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env460).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) ≤
      (4 + 4 * ((351801657 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((351801657 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 256 + 4 * (2391 / 1000 : ℝ) * (351801657 / 10 ^ 15) := by
    have hp : (2 : ℝ) ^ 256 ≠ 0 := by positivity
    field_simp [hp]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 256 + 4 * (2391 / 1000 : ℝ) * (351801657 / 10 ^ 15) ≤ (18343 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env465_le :
    (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env465).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) ≤
      (22593 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack465_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env465).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) ≤
      (4 + 4 * ((533672696 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((533672696 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 256 + 4 * (2391 / 1000 : ℝ) * (533672696 / 10 ^ 15) := by
    have hp : (2 : ℝ) ^ 256 ≠ 0 := by positivity
    field_simp [hp]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 256 + 4 * (2391 / 1000 : ℝ) * (533672696 / 10 ^ 15) ≤ (22593 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env485_le :
    (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env485).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 238) ≤
      (9151 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack485_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env485).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 238) ≤
      (4 + 4 * ((333995169 : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 238) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((333995169 : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 238) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 238 + 4 * (2391 / 1000 : ℝ) * (333995169 / 10 ^ 21) * (2 : ℝ) ^ 18 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 238 * (2 : ℝ) ^ 18 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 238 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 238 + 4 * (2391 / 1000 : ℝ) * (333995169 / 10 ^ 21) * (2 : ℝ) ^ 18 ≤ (9151 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env500_le :
    (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env500).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 219) ≤
      (8692 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack500_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env500).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 219) ≤
      (4 + 4 * ((574675230 : ℝ) / 10 ^ 27 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 219) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((574675230 : ℝ) / 10 ^ 27 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 219) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 219 + 4 * (2391 / 1000 : ℝ) * (574675230 / 10 ^ 27) * (2 : ℝ) ^ 37 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 219 * (2 : ℝ) ^ 37 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 219 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 219 + 4 * (2391 / 1000 : ℝ) * (574675230 / 10 ^ 27) * (2 : ℝ) ^ 37 ≤ (8692 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env510_le :
    (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env510).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 200) ≤
      (12084 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack510_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStack LocalKernel.env510).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 200) ≤
      (4 + 4 * ((211853932 : ℝ) / 10 ^ 32 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 200) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((211853932 : ℝ) / 10 ^ 32 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 200) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 200 + 4 * (2391 / 1000 : ℝ) * (211853932 / 10 ^ 32) * (2 : ℝ) ^ 56 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 200 * (2 : ℝ) ^ 56 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 200 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 200 + 4 * (2391 / 1000 : ℝ) * (211853932 / 10 ^ 32) * (2 : ℝ) ^ 56 ≤ (12084 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512X_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512X).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 182) ≤
      (2666 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512X_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512X).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 182) ≤
      (4 + 4 * ((393407909 : ℝ) / 10 ^ 39 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 182) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((393407909 : ℝ) / 10 ^ 39 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 182) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 182 + 4 * (2391 / 1000 : ℝ) * (393407909 / 10 ^ 39) * (2 : ℝ) ^ 74 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 182 * (2 : ℝ) ^ 74 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 182 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 182 + 4 * (2391 / 1000 : ℝ) * (393407909 / 10 ^ 39) * (2 : ℝ) ^ 74 ≤ (2666 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512Y_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512Y).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 164) ≤
      (2716 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512Y_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512Y).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 164) ≤
      (4 + 4 * ((155647587 : ℝ) / 10 ^ 44 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 164) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((155647587 : ℝ) / 10 ^ 44 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 164) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 164 + 4 * (2391 / 1000 : ℝ) * (155647587 / 10 ^ 44) * (2 : ℝ) ^ 92 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 164 * (2 : ℝ) ^ 92 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 164 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 164 + 4 * (2391 / 1000 : ℝ) * (155647587 / 10 ^ 44) * (2 : ℝ) ^ 92 ≤ (2716 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512J7_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J7).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 146) ≤
      (3533 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512J7_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J7).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 146) ≤
      (4 + 4 * ((100492313 : ℝ) / 10 ^ 49 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 146) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((100492313 : ℝ) / 10 ^ 49 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 146) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 146 + 4 * (2391 / 1000 : ℝ) * (100492313 / 10 ^ 49) * (2 : ℝ) ^ 110 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 146 * (2 : ℝ) ^ 110 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 146 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 146 + 4 * (2391 / 1000 : ℝ) * (100492313 / 10 ^ 49) * (2 : ℝ) ^ 110 ≤ (3533 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512J6_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J6).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 128) ≤
      (1328 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512J6_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J6).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 128) ≤
      (4 + 4 * ((541327555 : ℝ) / 10 ^ 56 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 128) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((541327555 : ℝ) / 10 ^ 56 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 128) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 128 + 4 * (2391 / 1000 : ℝ) * (541327555 / 10 ^ 56) * (2 : ℝ) ^ 128 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 128 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 128 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 128 + 4 * (2391 / 1000 : ℝ) * (541327555 / 10 ^ 56) * (2 : ℝ) ^ 128 ≤ (1328 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512J5_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J5).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 110) ≤
      (1687 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512J5_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J5).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 110) ≤
      (4 + 4 * ((333232512 : ℝ) / 10 ^ 61 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 110) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((333232512 : ℝ) / 10 ^ 61 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 110) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 110 + 4 * (2391 / 1000 : ℝ) * (333232512 / 10 ^ 61) * (2 : ℝ) ^ 146 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 110 * (2 : ℝ) ^ 146 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 110 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 110 + 4 * (2391 / 1000 : ℝ) * (333232512 / 10 ^ 61) * (2 : ℝ) ^ 146 ≤ (1687 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512J4_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J4).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 92) ≤
      (1313 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512J4_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J4).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 92) ≤
      (4 + 4 * ((770320581 : ℝ) / 10 ^ 67 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 92) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((770320581 : ℝ) / 10 ^ 67 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 92) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 92 + 4 * (2391 / 1000 : ℝ) * (770320581 / 10 ^ 67) * (2 : ℝ) ^ 164 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 92 * (2 : ℝ) ^ 164 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 92 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 92 + 4 * (2391 / 1000 : ℝ) * (770320581 / 10 ^ 67) * (2 : ℝ) ^ 164 ≤ (1313 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem badMass_env512J3_le :
    (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J3).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 74) ≤
      (949 / 10000000 : ℝ) ^ 2 := by
  have hcard := SkywalkTail485.skywalk_badStack512J3_card
  have h1 : (4 + 4 * ((SkywalkTail485.BadStackW LocalKernel.env512J3).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 74) ≤
      (4 + 4 * ((153319444 : ℝ) / 10 ^ 72 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 74) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 4 * ((153319444 : ℝ) / 10 ^ 72 * (2 : ℝ) ^ 256)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 74) =
      4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 74 + 4 * (2391 / 1000 : ℝ) * (153319444 / 10 ^ 72) * (2 : ℝ) ^ 182 := by
    have hp : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 74 * (2 : ℝ) ^ 182 := by rw [← pow_add]
    have hp0 : (2 : ℝ) ^ 74 ≠ 0 := by positivity
    rw [hp]; field_simp [hp0]
  have h3 : 4 * (2391 / 1000 : ℝ) / (2 : ℝ) ^ 74 + 4 * (2391 / 1000 : ℝ) * (153319444 / 10 ^ 72) * (2 : ℝ) ^ 182 ≤ (949 / 10000000 : ℝ) ^ 2 := by norm_num
  linarith

private theorem body_sqrt_maxBound_step (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit25) (ax : GenericW.ArithSpec) (E : LocalKernel.EnvSchedule)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack E X.val → ax.GoodX X)
    (hgp : d.goodPred Q = GenericW.GoodWA ax d.k (wideCoeffs25 d) Q)
    (rest : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)))
    (baseErr : List Bool → State → ℝ) (M err Btail : ℝ) (hM : 0 ≤ M) (herr : 0 ≤ err)
    (hcard : (4 + 4 * ((SkywalkTail485.BadStack E).card : ℝ)) * M ≤ err ^ 2)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : MaxBound M D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P)
    (hnext : ∀ (S' : List (List Bool × State)) (D' : Point → ℝ),
      (∀ x ∈ S', PointSupported x.2) → MaxBound M D' →
      (∀ P, (S'.map (fun x => pointMass x.2 P)).sum ≤ D' P) →
      Real.sqrt ((S'.map (fun x => (axisSqrtErr rest x.1 baseErr x.2) ^ 2)).sum) ≤ Btail) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (bodyApproxWin Q hQ hn d :: rest) x.1 baseErr x.2) ^ 2)).sum) ≤
      2 * err + Btail := by
  have hcons := list_sqrt_axisSqrtErr_cons (bodyApproxWin Q hQ hn d) rest baseErr S
  have hbad1 : (S.map (fun x =>
      normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
        (Quantum.run (bodyApproxWin Q hQ hn d).pre
          (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
      err ^ 2 := by
    have h1 : (S.map (fun x =>
        normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
          (Quantum.run (bodyApproxWin Q hQ hn d).pre
            (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
        (S.map (fun x => badBoundWEnv E d.width (fun _ => 1) (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass x.2))).sum := by
      apply list_sum_map_le; intro x hx
      change normSq (restrictState (fun s => ¬ d.goodPred Q s)
        (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) x.2))) ≤ _
      rw [hgp, List.reverse_reverse]
      exact badStepEnv_le_badBoundWEnv ax E hGoodX Q hQ d List.nil (fun _ => 1) (body_pre_expandW d.k d.k_hi) x.2 (hS x hx)
    exact ((h1.trans (badBoundWEnv_linear_sum E d.width _ _ S D hdom)).trans
      (maxBound_badBoundWEnv E d.width _ _ M hM (sum_fourierOutcomes_one d.width) D hD)).trans hcard
  have hbad_sqrt : Real.sqrt ((S.map (fun x =>
      normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
        (Quantum.run (bodyApproxWin Q hQ hn d).pre
          (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum) ≤ err :=
    (Real.sqrt_le_sqrt hbad1).trans_eq (Real.sqrt_sq herr)
  let S' : List (List Bool × State) := S.flatMap (fun x =>
    (fourierOutcomes d.width).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2)))
  have hS'_pt : ∀ y ∈ S', PointSupported y.2 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hy
    exact bodyModel_step_pointSupported Q hQ hn d x.1 bits x.2 (hS x hx)
  let D' := stepDistW d.width (fun _ => 1) (Width16Schedule.increment (d.base Q) d.width d.exponent) D
  have hD' : MaxBound M D' := maxBound_stepDistW d.width _ _ M hM (sum_fourierOutcomes_one d.width) D hD
  have hdom' : ∀ P', (S'.map (fun y => pointMass y.2 P')).sum ≤ D' P' := by
    intro P'
    dsimp only [S']
    rw [flatMap_sum_real]
    have hper : ∀ x ∈ S,
        (((fourierOutcomes d.width).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2))).map
          (fun y => pointMass y.2 P')).sum =
        stepDistW d.width (fun _ => 1) (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass x.2) P' := by
      intro x hx
      rw [list_map_map_congr (fourierOutcomes d.width)
        (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2))
        (fun y => pointMass y.2 P')
        (fun bits => pointMass ((bodyModel Q hQ hn d).step x.1 bits x.2) P')
        (fun _ => rfl)]
      exact step_pointMass_sumW Q hQ hn d List.nil (fun _ => 1) (bodyModel Q hQ hn d) rfl
        (by simp [bodyModel, Quantum.run]) (body_pre_expandW d.k d.k_hi)
        (bodyModel_step_pointSupported Q hQ hn d) x.1 x.2 (hS x hx) P'
    rw [List.map_congr_left hper]
    exact stepDistW_linear_sum d.width _ _ S D hdom P'
  have htail_eq : (S.map (fun x =>
      ((fourierOutcomes (bodyApproxWin Q hQ hn d).model.physical.wires.length).map (fun bits =>
        (axisSqrtErr rest (bits.reverse ++ x.1) baseErr
          ((bodyApproxWin Q hQ hn d).model.step x.1 bits x.2)) ^ 2)).sum)).sum =
      (S'.map (fun y => (axisSqrtErr rest y.1 baseErr y.2) ^ 2)).sum := by
    dsimp only [S']
    rw [flatMap_sum_real]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    have hwl : (bodyApproxWin Q hQ hn d).model.physical.wires.length = d.width := by
      simp only [bodyApproxWin, bodyModel, List.length_reverse, Digit25.bank, Digit25.width, GenericW.bankW_length]
    rw [hwl]
    apply congrArg List.sum; symm
    exact list_map_map_congr _ _ _ _ (fun _ => rfl)
  rw [htail_eq] at hcons
  have h2 := hnext S' D' hS'_pt hD' hdom'
  linarith

private theorem bodyList_sqrt_maxBound (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (ax : GenericW.ArithSpec) (E : LocalKernel.EnvSchedule)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack E X.val → ax.GoodX X)
    (ds : List Digit25)
    (hgp : ∀ d ∈ ds, d.goodPred Q = GenericW.GoodWA ax d.k (wideCoeffs25 d) Q)
    (M err : ℝ) (hM : 0 ≤ M) (herr : 0 ≤ err)
    (hcard : (4 + 4 * ((SkywalkTail485.BadStack E).card : ℝ)) * M ≤ err ^ 2)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : MaxBound M D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (ds.map (bodyApproxWin Q hQ hn)) x.1 (fun _ _ => 0) x.2) ^ 2)).sum) ≤
      (ds.length : ℝ) * (2 * err) := by
  induction ds generalizing S D with
  | nil =>
    simp only [List.map_nil, axisSqrtErr, List.length_nil, Nat.cast_zero, zero_mul]
    have h0 : (S.map (fun _ => ((0 : ℝ) ^ 2))).sum = 0 := by
      induction S with | nil => rfl | cons _ _ ih => simp [ih]
    rw [h0, Real.sqrt_zero]
  | cons d ds ih =>
    simp only [List.map_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep := body_sqrt_maxBound_step Q hQ hn d ax E hGoodX (hgp d List.mem_cons_self)
      (ds.map (bodyApproxWin Q hQ hn)) (fun _ _ => 0) M err ((ds.length : ℝ) * (2 * err)) hM herr hcard
      S D hS hD hdom (fun S' D' hS' hD' hdom' => ih (fun d' hd' => hgp d' (List.mem_cons_of_mem _ hd')) S' D' hS' hD' hdom')
    linarith

private theorem bodyList_sqrt_maxBound_cont (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (ax : GenericW.ArithSpec) (E : LocalKernel.EnvSchedule)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack E X.val → ax.GoodX X)
    (ds : List Digit25)
    (hgp : ∀ d ∈ ds, d.goodPred Q = GenericW.GoodWA ax d.k (wideCoeffs25 d) Q)
    (rest : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)))
    (baseErr : List Bool → State → ℝ) (M err Btail : ℝ) (hM : 0 ≤ M) (herr : 0 ≤ err)
    (hcard : (4 + 4 * ((SkywalkTail485.BadStack E).card : ℝ)) * M ≤ err ^ 2)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : MaxBound M D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P)
    (hnext : ∀ (S' : List (List Bool × State)) (D' : Point → ℝ),
      (∀ x ∈ S', PointSupported x.2) → MaxBound M D' →
      (∀ P, (S'.map (fun x => pointMass x.2 P)).sum ≤ D' P) →
      Real.sqrt ((S'.map (fun x => (axisSqrtErr rest x.1 baseErr x.2) ^ 2)).sum) ≤ Btail) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (ds.map (bodyApproxWin Q hQ hn) ++ rest) x.1 baseErr x.2) ^ 2)).sum) ≤
      (ds.length : ℝ) * (2 * err) + Btail := by
  induction ds generalizing S D with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    exact hnext S D hS hD hdom
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep := body_sqrt_maxBound_step Q hQ hn d ax E hGoodX (hgp d List.mem_cons_self)
      (ds.map (bodyApproxWin Q hQ hn) ++ rest) baseErr M err ((ds.length : ℝ) * (2 * err) + Btail) hM herr hcard
      S D hS hD hdom (fun S' D' hS' hD' hdom' => ih (fun d' hd' => hgp d' (List.mem_cons_of_mem _ hd')) S' D' hS' hD' hdom')
    linarith

theorem rightApprox25_sqrt_maxBound (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (rightApprox25 Q hQ hn) List.nil (fun _ _ => 0) x.2) ^ 2)).sum) ≤
      6 * (2 * (18343 / 10000000 : ℝ)) + 6 * (2 * (22593 / 10000000 : ℝ)) := by
  have hcons := list_sqrt_axisSqrtErr_cons (rightHeadApproxWin Q hQ hn)
    (rightTailDigits25.map (bodyApproxWin Q hQ hn)) (fun _ _ => 0) (S.map (fun x => (List.nil, x.2)))
  have hmap_lhs : ((S.map (fun x => ((List.nil : List Bool), x.2))).map (fun x =>
      (axisSqrtErr (rightHeadApproxWin Q hQ hn :: rightTailDigits25.map (bodyApproxWin Q hQ hn)) x.1 (fun _ _ => 0) x.2) ^ 2)).sum =
      (S.map (fun x => (axisSqrtErr (rightApprox25 Q hQ hn) List.nil (fun _ _ => 0) x.2) ^ 2)).sum := by
    rw [list_map_map_congr _ _ _ _ (fun _ => rfl)]; rfl
  rw [hmap_lhs] at hcons
  have hbad1 : ((S.map (fun x => ((List.nil : List Bool), x.2))).map (fun x =>
      normSq (restrictState (fun s => ¬ (rightHeadApproxWin Q hQ hn).goodPred s)
        (Quantum.run (rightHeadApproxWin Q hQ hn).pre
          (Quantum.run ((rightHeadApproxWin Q hQ hn).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
      (18343 / 10000000 : ℝ) ^ 2 := by
    rw [list_map_map_congr _ _ _ _ (fun _ => rfl)]
    have h1 : (S.map (fun x =>
        normSq (restrictState (fun s => ¬ (rightHeadApproxWin Q hQ hn).goodPred s)
          (Quantum.run (rightHeadApproxWin Q hQ hn).pre
            (Quantum.run ((rightHeadApproxWin Q hQ hn).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
        (S.map (fun x => badBoundWEnv LocalKernel.env460 17 (fun v => sineWeight 10 (v / 2 ^ 7))
          (Width16Schedule.increment (rightHeadDigit.base Q) 17 rightHeadDigit.exponent) (pointMass x.2))).sum := by
      apply list_sum_map_le; intro x hx
      change normSq (restrictState (fun s => ¬ GenericW.GoodWA GenericW.arithSpecEnv460 16 (wideCoeffs25 rightHeadDigit) Q s)
        (Quantum.run (sineFromPlus top10Right) (Quantum.run ((GenericW.bankW 16).reverse.reverse.map Gate.H) x.2))) ≤ _
      rw [List.reverse_reverse]
      exact badStepEnv_le_badBoundWEnv GenericW.arithSpecEnv460 LocalKernel.env460 goodX_env460
        Q hQ rightHeadDigit (sineFromPlus top10Right)
        (fun v => sineWeight 10 (v / 2 ^ 7)) rightHead_pre_expand x.2 (hS x hx)
    exact ((h1.trans (badBoundWEnv_linear_sum LocalKernel.env460 17 _ _ S D hdom)).trans
      (maxBound_badBoundWEnv LocalKernel.env460 17 _ _ ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) (by positivity) sum_fourierOutcomes17_sine D hD)).trans
      badMass_env460_le
  have hbad_sqrt : Real.sqrt (((S.map (fun x => ((List.nil : List Bool), x.2))).map (fun x =>
      normSq (restrictState (fun s => ¬ (rightHeadApproxWin Q hQ hn).goodPred s)
        (Quantum.run (rightHeadApproxWin Q hQ hn).pre
          (Quantum.run ((rightHeadApproxWin Q hQ hn).model.physical.wires.reverse.map Gate.H) x.2))))).sum) ≤
      18343 / 10000000 :=
    (Real.sqrt_le_sqrt hbad1).trans_eq (Real.sqrt_sq (by norm_num))
  let S' : List (List Bool × State) := S.flatMap (fun x =>
    (fourierOutcomes 17).map (fun bits => (bits.reverse ++ List.nil, (rightHeadModel Q hQ hn).step List.nil bits x.2)))
  have hS'_pt : ∀ y ∈ S', PointSupported y.2 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hy
    exact rightHeadModel_step_pointSupported Q hQ hn List.nil bits x.2 (hS x hx)
  let D' := stepDistW 17 (fun v => sineWeight 10 (v / 2 ^ 7))
    (Width16Schedule.increment (rightHeadDigit.base Q) 17 rightHeadDigit.exponent) D
  have hD' : MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) D' :=
    maxBound_stepDistW 17 _ _ ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) (by positivity) sum_fourierOutcomes17_sine D hD
  have hdom' : ∀ P', (S'.map (fun y => pointMass y.2 P')).sum ≤ D' P' := by
    intro P'
    dsimp only [S']
    rw [flatMap_sum_real]
    have hper : ∀ x ∈ S,
        (((fourierOutcomes 17).map (fun bits => (bits.reverse ++ List.nil, (rightHeadModel Q hQ hn).step List.nil bits x.2))).map
          (fun y => pointMass y.2 P')).sum =
        stepDistW 17 (fun v => sineWeight 10 (v / 2 ^ 7))
          (Width16Schedule.increment (rightHeadDigit.base Q) 17 rightHeadDigit.exponent) (pointMass x.2) P' := by
      intro x hx
      rw [list_map_map_congr (fourierOutcomes 17)
        (fun bits => (bits.reverse ++ List.nil, (rightHeadModel Q hQ hn).step List.nil bits x.2))
        (fun y => pointMass y.2 P')
        (fun bits => pointMass ((rightHeadModel Q hQ hn).step List.nil bits x.2) P')
        (fun _ => rfl)]
      exact step_pointMass_sumW Q hQ hn rightHeadDigit (sineFromPlus top10Right)
        (fun v => sineWeight 10 (v / 2 ^ 7)) (rightHeadModel Q hQ hn) rfl rfl
        rightHead_pre_expand (rightHeadModel_step_pointSupported Q hQ hn) List.nil x.2 (hS x hx) P'
    rw [List.map_congr_left hper]
    exact stepDistW_linear_sum 17 _ _ S D hdom P'
  have htail_eq : ((S.map (fun x => ((List.nil : List Bool), x.2))).map (fun x =>
      ((fourierOutcomes (rightHeadApproxWin Q hQ hn).model.physical.wires.length).map (fun bits =>
        (axisSqrtErr (rightTailDigits25.map (bodyApproxWin Q hQ hn)) (bits.reverse ++ x.1) (fun _ _ => 0)
          ((rightHeadApproxWin Q hQ hn).model.step x.1 bits x.2)) ^ 2)).sum)).sum =
      (S'.map (fun y => (axisSqrtErr (rightTailDigits25.map (bodyApproxWin Q hQ hn)) y.1 (fun _ _ => 0) y.2) ^ 2)).sum := by
    rw [list_map_map_congr _ _ _ _ (fun _ => rfl)]
    dsimp only [S']
    rw [flatMap_sum_real]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    have hwl : (rightHeadApproxWin Q hQ hn).model.physical.wires.length = 17 := by
      simp only [rightHeadApproxWin, rightHeadModel, rightHeadDigit, List.length_reverse, Digit25.bank, Digit25.k, GenericW.bankW_length]
    rw [hwl]
    apply congrArg List.sum; symm
    exact list_map_map_congr _ _ _ _ (fun _ => rfl)
  rw [htail_eq] at hcons
  -- Split `rightTailDigits25` into `r460` (5 × env460) ++ `r465` (6 × env465)
  let r460 : List Digit25 := List.ofFn (fun j : Fin 5 => Digit25.right17 ⟨j.val + 1, by omega⟩)
  let r465 : List Digit25 :=
    List.ofFn (fun j : Fin 4 => Digit25.right17 ⟨j.val + 6, by omega⟩) ++
    List.ofFn (fun j : Fin 2 => Digit25.right18 j)
  have hrt_eq : rightTailDigits25 = r460 ++ r465 := by
    simp [rightTailDigits25, r460, r465, List.ofFn_succ]
  have hr460_len : r460.length = 5 := by simp [r460]
  have hr465_len : r465.length = 6 := by simp [r465]
  have hr460_gp : ∀ d ∈ r460, d.goodPred Q = GenericW.GoodWA GenericW.arithSpecEnv460 d.k (wideCoeffs25 d) Q := by
    intro d hd; simp only [r460, List.mem_ofFn] at hd
    rcases hd with ⟨j, rfl⟩; dsimp only [Digit25.goodPred, Digit25.k]; rw [if_pos (by omega)]; rfl
  have hr465_gp : ∀ d ∈ r465, d.goodPred Q = GenericW.GoodWA GenericW.arithSpecEnv465 d.k (wideCoeffs25 d) Q := by
    intro d hd; simp only [r465, List.mem_append, List.mem_ofFn] at hd
    rcases hd with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by omega)]; rfl
    · rfl
  have htail_le : Real.sqrt ((S'.map (fun y => (axisSqrtErr (rightTailDigits25.map (bodyApproxWin Q hQ hn)) y.1 (fun _ _ => 0) y.2) ^ 2)).sum) ≤
      5 * (2 * (18343 / 10000000 : ℝ)) + 6 * (2 * (22593 / 10000000 : ℝ)) := by
    rw [hrt_eq, List.map_append]
    have h5 := bodyList_sqrt_maxBound_cont Q hQ hn GenericW.arithSpecEnv460 LocalKernel.env460
      goodX_env460 r460 hr460_gp (r465.map (bodyApproxWin Q hQ hn)) (fun _ _ => 0)
      ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) (18343 / 10000000) (6 * (2 * (22593 / 10000000 : ℝ)))
      (by positivity) (by norm_num) badMass_env460_le S' D' hS'_pt hD' hdom' (fun S1 D1 hS1 hD1 hdom1 => by
        have h6 := bodyList_sqrt_maxBound Q hQ hn GenericW.arithSpecEnv465 LocalKernel.env465
          goodX_env465 r465 hr465_gp ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) (22593 / 10000000) (by positivity) (by norm_num) badMass_env465_le
          S1 D1 hS1 hD1 hdom1
        rw [hr465_len] at h6; exact h6.trans_eq (by norm_num))
    rw [hr460_len] at h5; exact h5.trans_eq (by norm_num)
  linarith

theorem leftPhase1_sqrt_step (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit25) (hbaseG : d.base Q = G) (hfull : d.goodPred Q = GenericW.GoodW d.k (wideCoeffs25 d) Q)
    (acc : Nat) (hacc : 9 ≤ acc) (hsum : acc + d.width ≤ 240)
    (rest : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)))
    (baseErr : List Bool → State → ℝ) (B : ℝ)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : OddSupport acc (d.exponent + d.width) D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P)
    (hnext : ∀ (S' : List (List Bool × State)) (D' : Point → ℝ),
      (∀ x ∈ S', PointSupported x.2) → OddSupport (acc + d.width) d.exponent D' →
      (∀ P, (S'.map (fun x => pointMass x.2 P)).sum ≤ D' P) →
      Real.sqrt ((S'.map (fun x => (axisSqrtErr rest x.1 baseErr x.2) ^ 2)).sum) ≤ B) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (bodyApproxWin Q hQ hn d :: rest) x.1 baseErr x.2) ^ 2)).sum) ≤ B := by
  have hw2 : 2 ≤ d.width := by cases d <;> dsimp only [Digit25.width, Digit25.k] <;> decide
  have hcons := list_sqrt_axisSqrtErr_cons (bodyApproxWin Q hQ hn d) rest baseErr S
  have hbad0 : (S.map (fun x =>
      normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
        (Quantum.run (bodyApproxWin Q hQ hn d).pre
          (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤ 0 := by
    have h1 : (S.map (fun x =>
        normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
          (Quantum.run (bodyApproxWin Q hQ hn d).pre
            (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
        (S.map (fun x => badBoundW d.width (fun _ => 1) (Width16Schedule.increment G d.width d.exponent) (pointMass x.2))).sum := by
      apply list_sum_map_le; intro x hx
      have hgp_eq : (bodyApproxWin Q hQ hn d).goodPred = GenericW.GoodW d.k (wideCoeffs25 d) Q := hfull
      rw [hgp_eq]
      change normSq (restrictState (fun s => ¬ GenericW.GoodW d.k (wideCoeffs25 d) Q s)
        (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) x.2))) ≤ _
      rw [List.reverse_reverse, ← hbaseG]
      exact badStep_le_badBoundW Q hQ d List.nil (fun _ => 1) (body_pre_expandW d.k d.k_hi) x.2 (hS x hx)
    exact (h1.trans (badBoundW_linear_sum d.width _ _ S D hdom)).trans_eq
      (oddSupport_badBound_zero acc d.exponent d.width hw2 hsum D hD)
  have hsqrt0 : Real.sqrt ((S.map (fun x =>
      normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
        (Quantum.run (bodyApproxWin Q hQ hn d).pre
          (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum) = 0 :=
    Real.sqrt_eq_zero_of_nonpos hbad0
  let S' : List (List Bool × State) := S.flatMap (fun x =>
    (fourierOutcomes d.width).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2)))
  have hS'_pt : ∀ y ∈ S', PointSupported y.2 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hy
    exact bodyModel_step_pointSupported Q hQ hn d x.1 bits x.2 (hS x hx)
  let D' := stepDistW d.width (fun _ => 1) (Width16Schedule.increment G d.width d.exponent) D
  have hD' : OddSupport (acc + d.width) d.exponent D' :=
    oddSupport_stepDist acc d.exponent d.width hacc hw2 hsum D hD
  have hdom' : ∀ P', (S'.map (fun y => pointMass y.2 P')).sum ≤ D' P' := by
    intro P'
    dsimp only [S']
    rw [flatMap_sum_real]
    have hper : ∀ x ∈ S,
        (((fourierOutcomes d.width).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2))).map
          (fun y => pointMass y.2 P')).sum =
        stepDistW d.width (fun _ => 1) (Width16Schedule.increment G d.width d.exponent) (pointMass x.2) P' := by
      intro x hx
      rw [list_map_map_congr (fourierOutcomes d.width)
        (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2))
        (fun y => pointMass y.2 P')
        (fun bits => pointMass ((bodyModel Q hQ hn d).step x.1 bits x.2) P')
        (fun _ => rfl), ← hbaseG]
      exact step_pointMass_sumW Q hQ hn d List.nil (fun _ => 1) (bodyModel Q hQ hn d) rfl
        (by simp [bodyModel, Quantum.run]) (body_pre_expandW d.k d.k_hi)
        (bodyModel_step_pointSupported Q hQ hn d) x.1 x.2 (hS x hx) P'
    rw [List.map_congr_left hper]
    exact stepDistW_linear_sum d.width _ _ S D hdom P'
  have htail_eq : (S.map (fun x =>
      ((fourierOutcomes (bodyApproxWin Q hQ hn d).model.physical.wires.length).map (fun bits =>
        (axisSqrtErr rest (bits.reverse ++ x.1) baseErr
          ((bodyApproxWin Q hQ hn d).model.step x.1 bits x.2)) ^ 2)).sum)).sum =
      (S'.map (fun y => (axisSqrtErr rest y.1 baseErr y.2) ^ 2)).sum := by
    dsimp only [S']
    rw [flatMap_sum_real]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    have hwl : (bodyApproxWin Q hQ hn d).model.physical.wires.length = d.width := by
      simp only [bodyApproxWin, bodyModel, List.length_reverse, Digit25.bank, Digit25.width, GenericW.bankW_length]
    rw [hwl]
    apply congrArg List.sum; symm
    exact list_map_map_congr _ _ _ _ (fun _ => rfl)
  rw [hsqrt0, mul_zero, zero_add, htail_eq] at hcons
  exact hcons.trans (hnext S' D' hS'_pt hD' hdom')

private theorem leftBadSet_sqrt_step (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit25) (hbaseG : d.base Q = G)
    (ax : GenericW.ArithSpec) (goodP : Nat → Prop) (B : Finset Nat)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → goodP X.val → ax.GoodX X)
    (hB : ∀ b, 0 < b → b < ECDSAAdd.p → ¬ goodP b → b ∈ B)
    (hgp : d.goodPred Q = GenericW.GoodWA ax d.k (wideCoeffs25 d) Q)
    (acc : Nat) (hacc : 9 ≤ acc) (hsum : acc + d.width ≤ 240)
    (err : ℝ) (herr : 0 ≤ err)
    (hcard : (4 + 4 * (B.card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ acc) ≤ err ^ 2)
    (rest : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)))
    (baseErr : List Bool → State → ℝ) (Btail : ℝ)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : OddSupport acc (d.exponent + d.width) D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P)
    (hnext : ∀ (S' : List (List Bool × State)) (D' : Point → ℝ),
      (∀ x ∈ S', PointSupported x.2) → OddSupport (acc + d.width) d.exponent D' →
      (∀ P, (S'.map (fun x => pointMass x.2 P)).sum ≤ D' P) →
      Real.sqrt ((S'.map (fun x => (axisSqrtErr rest x.1 baseErr x.2) ^ 2)).sum) ≤ Btail) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (bodyApproxWin Q hQ hn d :: rest) x.1 baseErr x.2) ^ 2)).sum) ≤
      2 * err + Btail := by
  have hw2 : 2 ≤ d.width := by cases d <;> dsimp only [Digit25.width, Digit25.k] <;> decide
  have hcons := list_sqrt_axisSqrtErr_cons (bodyApproxWin Q hQ hn d) rest baseErr S
  have hM : MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ acc) D := ⟨hD.1, hD.2.1⟩
  have hbad1 : (S.map (fun x =>
      normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
        (Quantum.run (bodyApproxWin Q hQ hn d).pre
          (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
      err ^ 2 := by
    have h1 : (S.map (fun x =>
        normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
          (Quantum.run (bodyApproxWin Q hQ hn d).pre
            (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
        (S.map (fun x => badBoundWSet B d.width (fun _ => 1) (Width16Schedule.increment (d.base Q) d.width d.exponent) (pointMass x.2))).sum := by
      apply list_sum_map_le; intro x hx
      change normSq (restrictState (fun s => ¬ d.goodPred Q s)
        (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) x.2))) ≤ _
      rw [hgp, List.reverse_reverse]
      exact badStepSet_le_badBoundWSet ax goodP B hGoodX hB Q hQ d List.nil (fun _ => 1) (body_pre_expandW d.k d.k_hi) x.2 (hS x hx)
    exact ((h1.trans (badBoundWSet_linear_sum B d.width _ _ S D hdom)).trans
      (maxBound_badBoundWSet B d.width _ _ ((2391 / 1000 : ℝ) / (2 : ℝ) ^ acc) (by positivity) (sum_fourierOutcomes_one d.width) D hM)).trans
      hcard
  have hbad_sqrt : Real.sqrt ((S.map (fun x =>
      normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn d).goodPred s)
        (Quantum.run (bodyApproxWin Q hQ hn d).pre
          (Quantum.run ((bodyApproxWin Q hQ hn d).model.physical.wires.reverse.map Gate.H) x.2))))).sum) ≤ err :=
    (Real.sqrt_le_sqrt hbad1).trans_eq (Real.sqrt_sq herr)
  let S' : List (List Bool × State) := S.flatMap (fun x =>
    (fourierOutcomes d.width).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2)))
  have hS'_pt : ∀ y ∈ S', PointSupported y.2 := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hy
    exact bodyModel_step_pointSupported Q hQ hn d x.1 bits x.2 (hS x hx)
  let D' := stepDistW d.width (fun _ => 1) (Width16Schedule.increment G d.width d.exponent) D
  have hD' : OddSupport (acc + d.width) d.exponent D' :=
    oddSupport_stepDist acc d.exponent d.width hacc hw2 hsum D hD
  have hdom' : ∀ P', (S'.map (fun y => pointMass y.2 P')).sum ≤ D' P' := by
    intro P'
    dsimp only [S']
    rw [flatMap_sum_real]
    have hper : ∀ x ∈ S,
        (((fourierOutcomes d.width).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2))).map
          (fun y => pointMass y.2 P')).sum =
        stepDistW d.width (fun _ => 1) (Width16Schedule.increment G d.width d.exponent) (pointMass x.2) P' := by
      intro x hx
      rw [list_map_map_congr (fourierOutcomes d.width)
        (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn d).step x.1 bits x.2))
        (fun y => pointMass y.2 P')
        (fun bits => pointMass ((bodyModel Q hQ hn d).step x.1 bits x.2) P')
        (fun _ => rfl), ← hbaseG]
      exact step_pointMass_sumW Q hQ hn d List.nil (fun _ => 1) (bodyModel Q hQ hn d) rfl
        (by simp [bodyModel, Quantum.run]) (body_pre_expandW d.k d.k_hi)
        (bodyModel_step_pointSupported Q hQ hn d) x.1 x.2 (hS x hx) P'
    rw [List.map_congr_left hper]
    exact stepDistW_linear_sum d.width _ _ S D hdom P'
  have htail_eq : (S.map (fun x =>
      ((fourierOutcomes (bodyApproxWin Q hQ hn d).model.physical.wires.length).map (fun bits =>
        (axisSqrtErr rest (bits.reverse ++ x.1) baseErr
          ((bodyApproxWin Q hQ hn d).model.step x.1 bits x.2)) ^ 2)).sum)).sum =
      (S'.map (fun y => (axisSqrtErr rest y.1 baseErr y.2) ^ 2)).sum := by
    dsimp only [S']
    rw [flatMap_sum_real]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    have hwl : (bodyApproxWin Q hQ hn d).model.physical.wires.length = d.width := by
      simp only [bodyApproxWin, bodyModel, List.length_reverse, Digit25.bank, Digit25.width, GenericW.bankW_length]
    rw [hwl]
    apply congrArg List.sum; symm
    exact list_map_map_congr _ _ _ _ (fun _ => rfl)
  rw [htail_eq] at hcons
  have h2 := hnext S' D' hS'_pt hD' hdom'
  linarith

private theorem leftEnv_sqrt_step (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit25) (hbaseG : d.base Q = G)
    (ax : GenericW.ArithSpec) (E : LocalKernel.EnvSchedule)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStack E X.val → ax.GoodX X)
    (hgp : d.goodPred Q = GenericW.GoodWA ax d.k (wideCoeffs25 d) Q)
    (acc : Nat) (hacc : 9 ≤ acc) (hsum : acc + d.width ≤ 240)
    (err : ℝ) (herr : 0 ≤ err)
    (hcard : (4 + 4 * ((SkywalkTail485.BadStack E).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ acc) ≤ err ^ 2)
    (rest : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)))
    (baseErr : List Bool → State → ℝ) (B : ℝ)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : OddSupport acc (d.exponent + d.width) D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P)
    (hnext : ∀ (S' : List (List Bool × State)) (D' : Point → ℝ),
      (∀ x ∈ S', PointSupported x.2) → OddSupport (acc + d.width) d.exponent D' →
      (∀ P, (S'.map (fun x => pointMass x.2 P)).sum ≤ D' P) →
      Real.sqrt ((S'.map (fun x => (axisSqrtErr rest x.1 baseErr x.2) ^ 2)).sum) ≤ B) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (bodyApproxWin Q hQ hn d :: rest) x.1 baseErr x.2) ^ 2)).sum) ≤
      2 * err + B :=
  leftBadSet_sqrt_step Q hQ hn d hbaseG ax (LocalKernel.GoodStack E) (SkywalkTail485.BadStack E) hGoodX
    (fun _ hpos hlt hnf => SkywalkTail485.mem_BadStack hpos hlt hnf)
    hgp acc hacc hsum err herr hcard rest baseErr B S D hS hD hdom hnext

private theorem leftEnvW_sqrt_step (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit25) (hbaseG : d.base Q = G)
    (ax : GenericW.ArithSpec) (E : LocalKernel.EnvWidths)
    (hGoodX : ∀ X : ECDSAAdd.Fp, X ≠ 0 → LocalKernel.GoodStackW E X.val → ax.GoodX X)
    (hgp : d.goodPred Q = GenericW.GoodWA ax d.k (wideCoeffs25 d) Q)
    (acc : Nat) (hacc : 9 ≤ acc) (hsum : acc + d.width ≤ 240)
    (err : ℝ) (herr : 0 ≤ err)
    (hcard : (4 + 4 * ((SkywalkTail485.BadStackW E).card : ℝ)) * ((2391 / 1000 : ℝ) / (2 : ℝ) ^ acc) ≤ err ^ 2)
    (rest : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)))
    (baseErr : List Bool → State → ℝ) (B : ℝ)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hS : ∀ x ∈ S, PointSupported x.2) (hD : OddSupport acc (d.exponent + d.width) D)
    (hdom : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P)
    (hnext : ∀ (S' : List (List Bool × State)) (D' : Point → ℝ),
      (∀ x ∈ S', PointSupported x.2) → OddSupport (acc + d.width) d.exponent D' →
      (∀ P, (S'.map (fun x => pointMass x.2 P)).sum ≤ D' P) →
      Real.sqrt ((S'.map (fun x => (axisSqrtErr rest x.1 baseErr x.2) ^ 2)).sum) ≤ B) :
    Real.sqrt ((S.map (fun x => (axisSqrtErr (bodyApproxWin Q hQ hn d :: rest) x.1 baseErr x.2) ^ 2)).sum) ≤
      2 * err + B :=
  leftBadSet_sqrt_step Q hQ hn d hbaseG ax (LocalKernel.GoodStackW E) (SkywalkTail485.BadStackW E) hGoodX
    (fun _ hpos hlt hnf => SkywalkTail485.mem_BadStackW hpos hlt hnf)
    hgp acc hacc hsum err herr hcard rest baseErr B S D hS hD hdom hnext

theorem totalSqrtErr25_bound (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    let baseR : List Bool → State → ℝ :=
      fun _ φ => axisSqrtErr (rightApprox25 Q hQ hn) List.nil (fun _ _ => 0) φ
    Real.sqrt (((fourierOutcomes 20).map (fun bits =>
      (axisSqrtErr (leftRestApprox25 Q hQ hn) bits.reverse baseR
        ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState))) ^ 2)).sum) ≤
      579470 / 10000000 := by
  dsimp only
  let baseR : List Bool → State → ℝ :=
    fun _ φ => axisSqrtErr (rightApprox25 Q hQ hn) List.nil (fun _ _ => 0) φ
  let S₀ : List (List Bool × State) := (fourierOutcomes 20).map (fun bits =>
    (bits.reverse, (first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)))
  have hS₀_pt : ∀ x ∈ S₀, PointSupported x.2 := by
    intro x hx; obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hx
    exact first20Model_step_pointSupported Q hQ hn List.nil bits
  let D₀ : Point → ℝ := fun P' =>
    ((fourierOutcomes 20).map (fun bits =>
      pointMass ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)) P')).sum
  have hD₀ : OddSupport 20 236 D₀ := first20_pointMass_sum_oddSupport Q hQ hn
  have hdom₀ : ∀ P, (S₀.map (fun x => pointMass x.2 P)).sum ≤ D₀ P := fun P => by
    dsimp only [S₀, D₀]
    rw [list_map_map_congr (fourierOutcomes 20)
      (fun bits => (bits.reverse, (first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)))
      (fun x => pointMass x.2 P)
      (fun bits => pointMass ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)) P)
      (fun _ => rfl)]
  rw [← list_map_map_congr (fourierOutcomes 20)
    (fun bits => (bits.reverse, (first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)))
    (fun x => (axisSqrtErr (leftRestApprox25 Q hQ hn) x.1 baseR x.2) ^ 2)
    (fun bits => (axisSqrtErr (leftRestApprox25 Q hQ hn) bits.reverse baseR ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState))) ^ 2)
    (fun _ => rfl)]
  change Real.sqrt ((S₀.map (fun x => (axisSqrtErr (leftRestApprox25 Q hQ hn) x.1 baseR x.2) ^ 2)).sum) ≤ 579470 / 10000000
  let dLast : Digit25 := .left18 ⟨10, by decide⟩
  let tailLast : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) := [bodyApproxWin Q hQ hn dLast]
  have htailLast : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 238 18 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tailLast x.1 baseR x.2) ^ 2)).sum) ≤
        2 * (9151 / 10000000 : ℝ) + (6 * (2 * (18343 / 10000000 : ℝ)) + 6 * (2 * (22593 / 10000000 : ℝ))) := by
    intro S D hS hD hdom
    have hcons := list_sqrt_axisSqrtErr_cons (bodyApproxWin Q hQ hn dLast) List.nil baseR S
    have hM : MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 238) D := ⟨hD.1, hD.2.1⟩
    have hbad1 : (S.map (fun x =>
        normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn dLast).goodPred s)
          (Quantum.run (bodyApproxWin Q hQ hn dLast).pre
            (Quantum.run ((bodyApproxWin Q hQ hn dLast).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
        (9151 / 10000000 : ℝ) ^ 2 := by
      have h1 : (S.map (fun x =>
          normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn dLast).goodPred s)
            (Quantum.run (bodyApproxWin Q hQ hn dLast).pre
              (Quantum.run ((bodyApproxWin Q hQ hn dLast).model.physical.wires.reverse.map Gate.H) x.2))))).sum ≤
          (S.map (fun x => badBoundWEnv LocalKernel.env485 18 (fun _ => 1) (Width16Schedule.increment G 18 0) (pointMass x.2))).sum := by
        apply list_sum_map_le; intro x hx
        change normSq (restrictState (fun s => ¬ GenericW.GoodWA GenericW.arithSpecEnv485 17 (wideCoeffs25 dLast) Q s)
          (Quantum.run List.nil (Quantum.run ((GenericW.bankW 17).reverse.reverse.map Gate.H) x.2))) ≤ _
        rw [List.reverse_reverse]
        exact badStepEnv_le_badBoundWEnv GenericW.arithSpecEnv485 LocalKernel.env485 goodX_env485
          Q hQ dLast List.nil (fun _ => 1) (body_pre_expandW 17 (by decide)) x.2 (hS x hx)
      exact ((h1.trans (badBoundWEnv_linear_sum LocalKernel.env485 18 _ _ S D hdom)).trans
        (maxBound_badBoundWEnv LocalKernel.env485 18 _ _ _ (by positivity) (sum_fourierOutcomes_one 18) D hM)).trans
        badMass_env485_le
    have hbad_sqrt : Real.sqrt ((S.map (fun x =>
        normSq (restrictState (fun s => ¬ (bodyApproxWin Q hQ hn dLast).goodPred s)
          (Quantum.run (bodyApproxWin Q hQ hn dLast).pre
            (Quantum.run ((bodyApproxWin Q hQ hn dLast).model.physical.wires.reverse.map Gate.H) x.2))))).sum) ≤
        9151 / 10000000 :=
      (Real.sqrt_le_sqrt hbad1).trans_eq (Real.sqrt_sq (by norm_num))
    let S' : List (List Bool × State) := S.flatMap (fun x =>
      (fourierOutcomes 18).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn dLast).step x.1 bits x.2)))
    have hS'_pt : ∀ y ∈ S', PointSupported y.2 := by
      intro y hy
      obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hy
      exact bodyModel_step_pointSupported Q hQ hn dLast x.1 bits x.2 (hS x hx)
    let D' := stepDistW 18 (fun _ => 1) (Width16Schedule.increment G 18 0) D
    have hD' : MaxBound ((2391 / 1000 : ℝ) / (2 : ℝ) ^ 256) D' := oddSupport_stepDist_last D hD
    have hdom' : ∀ P', (S'.map (fun y => pointMass y.2 P')).sum ≤ D' P' := by
      intro P'
      dsimp only [S']
      rw [flatMap_sum_real]
      have hper : ∀ x ∈ S,
          (((fourierOutcomes 18).map (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn dLast).step x.1 bits x.2))).map
            (fun y => pointMass y.2 P')).sum =
          stepDistW 18 (fun _ => 1) (Width16Schedule.increment G 18 0) (pointMass x.2) P' := by
        intro x hx
        rw [list_map_map_congr (fourierOutcomes 18)
          (fun bits => (bits.reverse ++ x.1, (bodyModel Q hQ hn dLast).step x.1 bits x.2))
          (fun y => pointMass y.2 P')
          (fun bits => pointMass ((bodyModel Q hQ hn dLast).step x.1 bits x.2) P')
          (fun _ => rfl)]
        exact step_pointMass_sumW Q hQ hn dLast List.nil (fun _ => 1) (bodyModel Q hQ hn dLast) rfl
          (by simp [bodyModel, Quantum.run]) (body_pre_expandW 17 (by decide))
          (bodyModel_step_pointSupported Q hQ hn dLast) x.1 x.2 (hS x hx) P'
      rw [List.map_congr_left hper]
      exact stepDistW_linear_sum 18 _ _ S D hdom P'
    have htail_eq : (S.map (fun x =>
        ((fourierOutcomes (bodyApproxWin Q hQ hn dLast).model.physical.wires.length).map (fun bits =>
          (axisSqrtErr (List.nil : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q))) (bits.reverse ++ x.1) baseR
            ((bodyApproxWin Q hQ hn dLast).model.step x.1 bits x.2)) ^ 2)).sum)).sum =
        (S'.map (fun y => (axisSqrtErr (rightApprox25 Q hQ hn) List.nil (fun _ _ => 0) y.2) ^ 2)).sum := by
      dsimp only [S', axisSqrtErr, baseR]
      rw [flatMap_sum_real]
      apply congrArg List.sum; apply List.map_congr_left; intro x _
      have hwl : (bodyApproxWin Q hQ hn dLast).model.physical.wires.length = 18 := by
        simp only [bodyApproxWin, bodyModel, dLast, List.length_reverse, Digit25.bank, Digit25.k, GenericW.bankW_length]
      rw [hwl]
      apply congrArg List.sum; symm
      exact list_map_map_congr _ _ _ _ (fun _ => rfl)
    rw [htail_eq] at hcons
    have hR := rightApprox25_sqrt_maxBound Q hQ hn S' D' hS'_pt hD' hdom'
    dsimp only [tailLast]
    linarith
  -- `left19 1` (`env500`): `OddSupport 219 37 -> OddSupport 238 18`
  let tail2 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left19 ⟨1, by decide⟩) :: tailLast
  have htail2 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 219 37 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail2 x.1 baseR x.2) ^ 2)).sum) ≤
        2 * (8692 / 10000000 : ℝ) + (2 * (9151 / 10000000 : ℝ) + (6 * (2 * (18343 / 10000000 : ℝ)) + 6 * (2 * (22593 / 10000000 : ℝ)))) := by
    intro S D hS hD hdom
    exact leftEnv_sqrt_step Q hQ hn (.left19 ⟨1, by decide⟩) rfl GenericW.arithSpecEnv500 LocalKernel.env500
      goodX_env500 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_pos (by decide)]; rfl) 219 (by decide) (by decide)
      (8692 / 10000000) (by norm_num) badMass_env500_le tailLast baseR _ S D hS hD hdom htailLast
  -- `left19 0` (`env510`): `OddSupport 200 56 -> OddSupport 219 37`
  let tail3 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left19 ⟨0, by decide⟩) :: tail2
  have htail3 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 200 56 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail3 x.1 baseR x.2) ^ 2)).sum) ≤
        2 * (12084 / 10000000 : ℝ) + (2 * (8692 / 10000000 : ℝ) + (2 * (9151 / 10000000 : ℝ) + (6 * (2 * (18343 / 10000000 : ℝ)) + 6 * (2 * (22593 / 10000000 : ℝ))))) := by
    intro S D hS hD hdom
    exact leftEnv_sqrt_step Q hQ hn (.left19 ⟨0, by decide⟩) rfl GenericW.arithSpecEnv510 LocalKernel.env510
      goodX_env510 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide)]; rfl) 200 (by decide) (by decide)
      (12084 / 10000000) (by norm_num) badMass_env510_le tail2 baseR _ S D hS hD hdom htail2
  -- `left18 9` (`env512X`): `OddSupport 182 74 -> OddSupport 200 56`
  let tail4 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨9, by decide⟩) :: tail3
  have htail4 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 182 74 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail4 x.1 baseR x.2) ^ 2)).sum) ≤ 556418 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨9, by decide⟩) rfl GenericW.arithSpecEnv512X LocalKernel.env512X
      goodX_env512X (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_pos (by decide)]; rfl) 182 (by decide) (by decide)
      (2666 / 10000000) (by norm_num) badMass_env512X_le tail3 baseR _ S D hS hD hdom htail3
    linarith
  -- `left18 8` (`env512Y`): `OddSupport 164 92 -> OddSupport 182 74`
  let tail5 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨8, by decide⟩) :: tail4
  have htail5 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 164 92 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail5 x.1 baseR x.2) ^ 2)).sum) ≤ 561850 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨8, by decide⟩) rfl GenericW.arithSpecEnv512Y LocalKernel.env512Y
      goodX_env512Y (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl) 164 (by decide) (by decide)
      (2716 / 10000000) (by norm_num) badMass_env512Y_le tail4 baseR _ S D hS hD hdom htail4
    linarith
  -- `left18 7` (`env512J7`): `OddSupport 146 110 -> OddSupport 164 92`
  let tail6 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨7, by decide⟩) :: tail5
  have htail6 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 146 110 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail6 x.1 baseR x.2) ^ 2)).sum) ≤ 568916 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨7, by decide⟩) rfl GenericW.arithSpecEnv512J7 LocalKernel.env512J7
      goodX_env512J7 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl) 146 (by decide) (by decide)
      (3533 / 10000000) (by norm_num) badMass_env512J7_le tail5 baseR _ S D hS hD hdom htail5
    linarith
  -- `left18 6` (`env512J6`): `OddSupport 128 128 -> OddSupport 146 110`
  let tail7 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨6, by decide⟩) :: tail6
  have htail7 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 128 128 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail7 x.1 baseR x.2) ^ 2)).sum) ≤ 571572 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨6, by decide⟩) rfl GenericW.arithSpecEnv512J6 LocalKernel.env512J6
      goodX_env512J6 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl) 128 (by decide) (by decide)
      (1328 / 10000000) (by norm_num) badMass_env512J6_le tail6 baseR _ S D hS hD hdom htail6
    linarith
  -- `left18 5` (`env512J5`): `OddSupport 110 146 -> OddSupport 128 128`
  let tail8 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨5, by decide⟩) :: tail7
  have htail8 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 110 146 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail8 x.1 baseR x.2) ^ 2)).sum) ≤ 574946 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨5, by decide⟩) rfl GenericW.arithSpecEnv512J5 LocalKernel.env512J5
      goodX_env512J5 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl) 110 (by decide) (by decide)
      (1687 / 10000000) (by norm_num) badMass_env512J5_le tail7 baseR _ S D hS hD hdom htail7
    linarith
  -- `left18 4` (`env512J4`): `OddSupport 92 164 -> OddSupport 110 146`
  let tail9 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨4, by decide⟩) :: tail8
  have htail9 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 92 164 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail9 x.1 baseR x.2) ^ 2)).sum) ≤ 577572 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨4, by decide⟩) rfl GenericW.arithSpecEnv512J4 LocalKernel.env512J4
      goodX_env512J4 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl) 92 (by decide) (by decide)
      (1313 / 10000000) (by norm_num) badMass_env512J4_le tail8 baseR _ S D hS hD hdom htail8
    linarith
  -- `left18 3` (`env512J3`): `OddSupport 74 182 -> OddSupport 92 164`
  let tail10 : List (ApproxCatWindow 1 (readConstant coefficientAt25 Q)) :=
    bodyApproxWin Q hQ hn (.left18 ⟨3, by decide⟩) :: tail9
  have htail10 : ∀ (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport 74 182 D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr tail10 x.1 baseR x.2) ^ 2)).sum) ≤ 579470 / 10000000 := by
    intro S D hS hD hdom
    have h := leftEnvW_sqrt_step Q hQ hn (.left18 ⟨3, by decide⟩) rfl GenericW.arithSpecEnv512J3 LocalKernel.env512J3
      goodX_env512J3 (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl) 74 (by decide) (by decide)
      (949 / 10000000) (by norm_num) badMass_env512J3_le tail9 baseR _ S D hS hD hdom htail9
    linarith
  -- Induction over the 3 full-512-step `left18 0..2` windows (`+ 0` error!)
  have hphase1a : ∀ (m : Nat) (hm : m ≤ 3) (S : List (List Bool × State)) (D : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) → OddSupport (20 + 18 * (3 - m)) (236 - 18 * (3 - m)) D →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) →
      Real.sqrt ((S.map (fun x => (axisSqrtErr
        ((List.ofFn (fun j : Fin m => Digit25.left18 ⟨(3 - m) + j.val, by omega⟩)).map (bodyApproxWin Q hQ hn) ++ tail10)
        x.1 baseR x.2) ^ 2)).sum) ≤ 579470 / 10000000 := by
    intro m
    induction m with
    | zero =>
      intro _ S D hS hD hdom
      simpa using htail10 S D hS hD hdom
    | succ m ih =>
      intro hm S D hS hD hdom
      have hlist : (List.ofFn (fun j : Fin (m + 1) => Digit25.left18 ⟨(3 - (m + 1)) + j.val, by omega⟩)).map
          (bodyApproxWin Q hQ hn) ++ tail10 =
        bodyApproxWin Q hQ hn (.left18 ⟨3 - (m + 1), by omega⟩) ::
          ((List.ofFn (fun j : Fin m => Digit25.left18 ⟨(3 - m) + j.val, by omega⟩)).map
            (bodyApproxWin Q hQ hn) ++ tail10) := by
        rw [List.ofFn_succ, List.map_cons, List.cons_append]
        apply congrArg (List.cons _)
        apply congrArg (fun l => l ++ tail10)
        apply congrArg (List.map _)
        apply congrArg List.ofFn; funext j
        apply congrArg Digit25.left18; apply Fin.ext; simp only [Fin.val_succ]; omega
      rw [hlist]
      have hne10 : ¬ (3 - (m + 1) = 10) := by omega
      have hexp_eq : 236 - 18 * (3 - (m + 1)) =
          (Digit25.left18 ⟨3 - (m + 1), by omega⟩).exponent + (Digit25.left18 ⟨3 - (m + 1), by omega⟩).width := by
        simp only [Digit25.exponent, Digit25.width, Digit25.k, if_neg hne10]; omega
      rw [hexp_eq] at hD
      have hne9 : ¬ (3 - (m + 1) = 9) := by omega
      have hne8 : ¬ (3 - (m + 1) = 8) := by omega
      have hne7 : ¬ (3 - (m + 1) = 7) := by omega
      have hne6 : ¬ (3 - (m + 1) = 6) := by omega
      have hne5 : ¬ (3 - (m + 1) = 5) := by omega
      have hne4 : ¬ (3 - (m + 1) = 4) := by omega
      have hne3 : ¬ (3 - (m + 1) = 3) := by omega
      refine leftPhase1_sqrt_step Q hQ hn (.left18 ⟨3 - (m + 1), by omega⟩) rfl
        (by dsimp only [Digit25.goodPred, Digit25.k]; rw [if_neg hne10, if_neg hne9, if_neg hne8, if_neg hne7, if_neg hne6, if_neg hne5, if_neg hne4, if_neg hne3]) (20 + 18 * (3 - (m + 1))) (by omega)
        (by simp only [Digit25.width, Digit25.k]; omega) _ baseR _ S D hS hD hdom ?_
      intro S' D' hS' hD' hdom'
      have hacc_eq : 20 + 18 * (3 - (m + 1)) + (Digit25.left18 ⟨3 - (m + 1), by omega⟩).width = 20 + 18 * (3 - m) := by
        simp only [Digit25.width, Digit25.k]; omega
      have hexp_next : (Digit25.left18 ⟨3 - (m + 1), by omega⟩).exponent = 236 - 18 * (3 - m) := by
        simp only [Digit25.exponent, if_neg hne10]; omega
      rw [hacc_eq, hexp_next] at hD'
      exact ih (by omega) S' D' hS' hD' hdom'
  have hrest_eq : leftRestApprox25 Q hQ hn =
      (List.ofFn (fun j : Fin 3 => Digit25.left18 ⟨j.val, by omega⟩)).map (bodyApproxWin Q hQ hn) ++ tail10 := by
    simp [leftRestApprox25, leftDigits25, tail10, tail9, tail8, tail7, tail6, tail5, tail4, tail3, tail2, tailLast, dLast, List.ofFn_succ]
  rw [hrest_eq]
  have h9 := hphase1a 3 (le_refl 3) S₀ D₀ hS₀_pt hD₀ hdom₀
  simpa using h9

/-! ### Physical program execution, lower bound (`≥ 99239 / 100000`), and dual `Readout5` readout -/

def resetTerminal25 : Instrument :=
  (measureResetWithCorrection resetWires (fun _ => List.nil)).run

theorem resetTerminal25_mass (ψ : State) : resetTerminal25.bornMass ψ = normSq ψ := by
  have hr := resetProgram_run 3407872 0 resetWires (fun _ => false) Fin.elim0
  rw [resetTerminal25, ← hr]
  exact AdaptiveCircuit.run_preservesBornMass _
    ((resetProgram 3407872 0 resetWires).instantiate_wellFormed _ _ (resetProgram_wellFormed _ _ _)) ψ

def fineEvent25Cat (accept : Nat → Nat → Bool) (history : List Bool) : Bool :=
  pairAccept trialPositions25Cat.left.toList trialPositions25Cat.right.toList accept history

private theorem program_prep_append_reset_run {n mid fin : Nat} (hfin : mid + resetWires.length = fin)
    (body : Straight n 0 mid) (read : ConstantBit n → Bool) :
    ((AndGadget.literals (Catalyst.prepare 1)
        (castFinish hfin (body.append (resetProgram n mid resetWires)))).instantiate read Fin.elim0).run =
      ((body.instantiate read Fin.elim0).run.seq resetTerminal25).map
        (fun b => ({ history := List.nil, kraus := Quantum.run (Catalyst.prepare 1) } : InstrumentBranch).seq b) := by
  rw [LocalFour.literals_instantiate_run, castFinish_instantiate, Single.append_run_history]
  have hres : ∀ h : Fin mid → Bool,
      ((resetProgram n mid resetWires).instantiate read h).run = resetTerminal25 := fun h =>
    resetProgram_run n mid resetWires read h
  simp only [hres, Instrument.seq]
  apply List.map_congr_left; intro b _; rfl

theorem program25Cat_run_data (read : ConstantBit 3407872 → Bool) :
    (program25Cat.instantiate read Fin.elim0).run =
      ((((CatAxis.axisCat 1 leftWins25Cat 0 List.nil).append
          (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)).instantiate read Fin.elim0).run.seq
        resetTerminal25).map
        (fun b => ({ history := List.nil, kraus := Quantum.run (Catalyst.prepare 1) } : InstrumentBranch).seq b) :=
  program_prep_append_reset_run _ _ read

private theorem approx_bad_iso (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : ApproxCatWindow 1 (readConstant coefficientAt25 Q))
    (hw : w ∈ leftRestApprox25 Q hQ hn ∨ w ∈ rightApprox25 Q hQ hn)
    (φ : State) (hφ : PointSupported φ) :
    let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ)
    normSq (w.core_ideal (restrictState (fun s => ¬ w.goodPred s) χ)) ≤
      normSq (restrictState (fun s => ¬ w.goodPred s) χ) := by
  dsimp only
  have hfor (d : Digit25) (GoodP : BasisState → Prop) (pre : Circuit) (wpre : Nat → ℂ)
      (hpre : ∀ P : Point, Quantum.run pre (Quantum.run (d.bank.map Gate.H) (ket (pointWrite P zeroBasisState))) =
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
          ((fourierOutcomes d.width).map (fun input =>
            wpre (boolWordToNat input) • ket (phaseWordState d.bank input (pointWrite P zeroBasisState)))).sum) :
      normSq (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
        (restrictState (fun s => ¬ GoodP s)
          (Quantum.run pre (Quantum.run (d.bank.map Gate.H) φ)))) ≤
      normSq (restrictState (fun s => ¬ GoodP s)
        (Quantum.run pre (Quantum.run (d.bank.map Gate.H) φ))) := by
    obtain ⟨hχ_sup, _⟩ := bankW_prep_eval d.k d.k_hi pre wpre hpre φ hφ
    have hbad_sup : SupportedOn (BankPointFamily d.bank)
        (restrictState (fun s => ¬ GoodP s)
          (Quantum.run pre (Quantum.run (d.bank.map Gate.H) φ))) :=
      restrictState_preserves _ _ _ hχ_sup
    exact le_of_eq (normSq_lmapDomain_injOn _ ((updateW_injOn_bankPoint Q hQ d).mono
      (fun s hs => hbad_sup s (Finsupp.mem_support_iff.mp hs))))
  rcases hw with hwL | hwR
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hwL
    change normSq (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
      (restrictState (fun s => ¬ d.goodPred Q s)
        (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) φ)))) ≤
      normSq (restrictState (fun s => ¬ d.goodPred Q s)
        (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) φ)))
    rw [List.reverse_reverse]
    exact hfor d (d.goodPred Q) List.nil (fun _ => 1) (body_pre_expandW d.k d.k_hi)
  · rcases List.mem_cons.mp hwR with rfl | hwR
    · change normSq (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW 16 (wideCoeffs25 rightHeadDigit) Q)
        (restrictState (fun s => ¬ GenericW.GoodWEnv460 16 (wideCoeffs25 rightHeadDigit) Q s)
          (Quantum.run (sineFromPlus top10Right) (Quantum.run ((GenericW.bankW 16).reverse.reverse.map Gate.H) φ)))) ≤
        normSq (restrictState (fun s => ¬ GenericW.GoodWEnv460 16 (wideCoeffs25 rightHeadDigit) Q s)
          (Quantum.run (sineFromPlus top10Right) (Quantum.run ((GenericW.bankW 16).reverse.reverse.map Gate.H) φ)))
      rw [List.reverse_reverse]
      exact hfor rightHeadDigit (GenericW.GoodWEnv460 16 (wideCoeffs25 rightHeadDigit) Q)
        (sineFromPlus top10Right) (fun v => sineWeight 10 (v / 2 ^ 7)) rightHead_pre_expand
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hwR
      change normSq (Finsupp.lmapDomain ℂ ℂ (GenericW.updateW d.k (wideCoeffs25 d) Q)
        (restrictState (fun s => ¬ d.goodPred Q s)
          (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) φ)))) ≤
        normSq (restrictState (fun s => ¬ d.goodPred Q s)
          (Quantum.run List.nil (Quantum.run (d.bank.reverse.reverse.map Gate.H) φ)))
      rw [List.reverse_reverse]
      exact hfor d (d.goodPred Q) List.nil (fun _ => 1) (body_pre_expandW d.k d.k_hi)

theorem program25Cat_event_sqrt_upper (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (accept : Nat → Nat → Bool) :
    Real.sqrt (Instrument.bornMass ((program25Cat.instantiate (readConstant coefficientAt25 Q) Fin.elim0).run.filter
      (fun b => fineEvent25Cat accept b.history)) (ket zeroBasisState)) ≤
      Real.sqrt (windowedEventMass Q zeroBasisState 256 206 accept) + 579470 / 10000000 := by
  have hterm_sub : ∀ (lhs rhs : List Bool), SubUnital
      (if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then resetTerminal25 else List.nil) :=
    fun _ _ => subUnital_ite _ _ (fun φ => le_of_eq (resetTerminal25_mass φ))
  have hR_step : ∀ w ∈ rightApprox25 Q hQ hn, ∀ pr bits φ, PointSupported φ → PointSupported (w.model.step pr bits φ) := by
    intro w hw pr bits φ hφ
    rcases List.mem_cons.mp hw with rfl | hw
    · exact rightHeadModel_step_pointSupported Q hQ hn pr bits φ hφ
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
      exact bodyModel_step_pointSupported Q hQ hn d pr bits φ hφ
  have hL_step : ∀ w ∈ leftRestApprox25 Q hQ hn, ∀ pr bits φ, PointSupported φ → PointSupported (w.model.step pr bits φ) := by
    intro w hw pr bits φ hφ
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
    exact bodyModel_step_pointSupported Q hQ hn d pr bits φ hφ
  let physTermL : List Bool → List Bool → Instrument := fun lHist lhs =>
    selectedAxisDep (rightApprox25 Q hQ hn)
      (0 + axisCount ((leftApprox25 Q hQ hn).map ApproxCatWindow.catPhys))
      (Single.historyAfter _ Fin.elim0 lHist) List.nil
      (fun _ rhs => if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then resetTerminal25 else List.nil)
  let idealTermL : List Bool → Instrument := fun lhs =>
    idealAxis ((rightApprox25 Q hQ hn).map ApproxCatWindow.model) List.nil
      (fun rhs => if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then resetTerminal25 else List.nil)
  let baseR : List Bool → State → ℝ :=
    fun _ φ => axisSqrtErr (rightApprox25 Q hQ hn) List.nil (fun _ _ => 0) φ
  have hbaseR_nn : ∀ pr φ, 0 ≤ baseR pr φ := fun _ φ => axisSqrtErr_nonneg _ _ _ (fun _ _ => le_rfl) φ
  have hR_bound (lHist lhs : List Bool) (φ : State) (hφ : PointSupported φ) :
      Real.sqrt ((physTermL lHist lhs).bornMass (LocalFour.Prep 1 φ)) ≤
      Real.sqrt ((idealTermL lhs).bornMass φ) + baseR lhs φ := by
    have h := selectedAxisDep_sqrt_upper (rightApprox25 Q hQ hn)
      (0 + axisCount ((leftApprox25 Q hQ hn).map ApproxCatWindow.catPhys))
      (Single.historyAfter _ Fin.elim0 lHist) List.nil
      (fun _ rhs => if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then resetTerminal25 else List.nil)
      (fun rhs => if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then resetTerminal25 else List.nil)
      (fun _ _ => 0) (fun _ _ => le_rfl) PointSupported hR_step
      (fun w hw φ' hφ' => approx_bad_iso Q hQ hn w (Or.inr hw) φ' hφ')
      (fun _ rhs => hterm_sub lhs rhs)
      (fun _ rhs φ' _ _ => by
        simp only [add_zero]
        split_ifs
        · rw [resetTerminal25_mass, resetTerminal25_mass, LocalFour.normSq_prep]
        · simp [Instrument.bornMass])
      φ hφ (pointSupported_y1 φ hφ)
    simpa [physTermL, idealTermL, baseR] using h
  have hfirst_good : SupportedOn First20Input0
      (Quantum.run (sineFromPlus top10Left)
        (Quantum.run (First20Signed.bits.reverse.reverse.map Gate.H) (ket zeroBasisState))) := by
    rw [List.reverse_reverse]
    have hH : SupportedOn First20Input0 (Quantum.run (First20Signed.bits.map Gate.H) (ket zeroBasisState)) :=
      circuit_preserves_pred (First20Signed.bits.map Gate.H) First20Input0
        (fun s w b hw hs => first20Input0_upd s w b (by
          simp only [circuitWires, List.mem_flatMap, List.mem_map] at hw
          obtain ⟨g, ⟨v, hv, rfl⟩, hwg⟩ := hw
          simp only [gateWires, List.mem_singleton] at hwg
          exact hwg ▸ hv) hs)
        zeroBasisState zeroBasisState_first20Input0
    exact Support.linear First20Input0 First20Input0 (Quantum.run (sineFromPlus top10Left))
      (fun s hs => circuit_preserves_pred (sineFromPlus top10Left) First20Input0
        (fun t w b hw ht => first20Input0_upd t w b
          (top10Left_sub_bits (sineFromPlus_wires top10Left top10Left_length hw)) ht) s hs)
      _ hH
  have hmain := selectedAxisDep_cons_exact_sqrt (first20ApproxWin Q hQ hn) (leftRestApprox25 Q hQ hn)
    0 Fin.elim0 List.nil physTermL idealTermL
    (fun bits => axisSqrtErr (leftRestApprox25 Q hQ hn) bits.reverse baseR
      ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState)))
    (fun bits => axisSqrtErr_nonneg _ _ _ hbaseR_nn _)
    (ket zeroBasisState) (supportedOn_ket _ _ rfl) hfirst_good (by
      intro a bits ha_mem hb_mem
      have ha_len : a.history.length = cFirst20 := by
        change a.history.length = (first20ApproxWin Q hQ hn).catPhys.count
        have h := straight_history_length _ (readConstant coefficientAt25 Q) Fin.elim0 a ha_mem; omega
      have hnp : (nextPrior cFirst20 20 List.nil).map
          (Single.historyAfter (0 + cFirst20 + 20)
            (Single.historyAfter (0 + cFirst20) Fin.elim0 a.history) bits) = bits.reverse := by
        simpa using nextPrior_map cFirst20 20 List.nil Fin.elim0 a.history bits ha_len
          ((fourierOutcomes_mem 20 bits).mp hb_mem)
      have hL := selectedAxisDep_sqrt_upper (leftRestApprox25 Q hQ hn)
        (0 + cFirst20 + First20Signed.bits.reverse.length)
        (Single.historyAfter (0 + cFirst20 + First20Signed.bits.reverse.length)
          (Single.historyAfter (0 + cFirst20) Fin.elim0 a.history) bits)
        (nextPrior cFirst20 First20Signed.bits.reverse.length List.nil)
        (fun hRest lhs => physTermL (a.history ++ bits ++ hRest) lhs)
        idealTermL baseR hbaseR_nn PointSupported hL_step
        (fun w hw φ' hφ' => approx_bad_iso Q hQ hn w (Or.inl hw) φ' hφ')
        (fun _ lhs => selectedAxisDep_subUnital _ _ _ _ _ (fun _ rhs => hterm_sub lhs rhs))
        (fun hRest lhs φ' hφ' _ => hR_bound (a.history ++ bits ++ hRest) lhs φ' hφ')
        ((first20Model Q hQ hn).step List.nil bits (ket zeroBasisState))
        (first20Model_step_pointSupported Q hQ hn List.nil bits)
        (pointSupported_y1 _ (first20Model_step_pointSupported Q hQ hn List.nil bits))
      have hnp' : (nextPrior cFirst20 First20Signed.bits.reverse.length List.nil).map
          (Single.historyAfter (0 + cFirst20 + First20Signed.bits.reverse.length)
            (Single.historyAfter (0 + cFirst20) Fin.elim0 a.history) bits) = bits.reverse := by
        simpa [First20Signed.bits_length] using hnp
      rw [hnp'] at hL
      simpa [List.append_nil] using hL)
  have hlhs : (idealAxis ((leftApprox25 Q hQ hn).map ApproxCatWindow.model) List.nil idealTermL).bornMass (ket zeroBasisState) =
      windowedEventMass Q zeroBasisState 256 206 accept := by
    have heq := windowed_idealTwoAxes_event_mass_anyBias Q zeroBasisState (ket zeroBasisState)
      (first20Model Q hQ hn) (leftDigits25.map (bodyModel Q hQ hn))
      (rightHeadModel Q hQ hn) (rightTailDigits25.map (bodyModel Q hQ hn))
      (first20Model_rule Q hQ hn) (rightHeadModel_rule Q hQ hn)
      (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw <;>
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact bodyModel_rule Q hQ hn d)
      (leftModels25_weights Q hQ hn) (rightModels25_weights Q hQ hn)
      resetTerminal25 resetTerminal25_mass accept
    have hpl : precision (leftModels25 Q hQ hn) = 256 := by
      simp [precision, leftModels25, leftDigits25, List.ofFn_succ, first20Model, bodyModel,
        First20Signed.bits_length, Digit25.bank, Digit25.k, GenericW.bankW_length]
    have hpr : precision (rightModels25 Q hQ hn) = 206 := by
      simp [precision, rightModels25, rightTailDigits25, List.ofFn_succ, rightHeadModel, rightHeadDigit, bodyModel,
        Digit25.bank, Digit25.k, GenericW.bankW_length]
    have hpl' : precision (first20Model Q hQ hn :: leftDigits25.map (bodyModel Q hQ hn)) = 256 := hpl
    have hpr' : precision (rightHeadModel Q hQ hn :: rightTailDigits25.map (bodyModel Q hQ hn)) = 206 := hpr
    rw [hpl', hpr'] at heq
    rw [leftApprox25_model]
    dsimp only [idealTermL]; rw [rightApprox25_model]
    simpa only [idealTwoAxes, leftModels25, rightModels25] using heq
  have hrhs : (selectedAxisDep (leftApprox25 Q hQ hn) 0 Fin.elim0 List.nil physTermL).bornMass
        (LocalFour.Prep 1 (ket zeroBasisState)) =
      Instrument.bornMass ((program25Cat.instantiate (readConstant coefficientAt25 Q) Fin.elim0).run.filter
        (fun b => fineEvent25Cat accept b.history)) (ket zeroBasisState) := by
    rw [program25Cat_run_data, prefix_filter_mass]
    rw [← selectedTwoAxesApprox_expand (leftApprox25 Q hQ hn) (rightApprox25 Q hQ hn) 0 Fin.elim0]
    rw [selectedTwoAxesApprox_fixed_filter (leftApprox25 Q hQ hn) (rightApprox25 Q hQ hn) resetTerminal25 accept]
    unfold physicalAxesApprox
    rw [leftApprox25_catPhys, rightApprox25_catPhys]
    have hposL : Single.axisPositions leftWins25Cat 0 = leftPositions25Cat := by
      rw [Single.axisPositions, leftWins25Cat_meta]; rfl
    have hposR : Single.axisPositions rightWins25Cat (axisCount leftWins25Cat) = rightPositions25Cat := by
      rw [Single.axisPositions, rightWins25Cat_meta]; rfl
    rw [hposL, hposR]
    rfl
  rw [show (first20ApproxWin Q hQ hn :: leftRestApprox25 Q hQ hn) = leftApprox25 Q hQ hn from rfl,
    List.map_nil, hlhs, hrhs] at hmain
  have hlen20 : (first20ApproxWin Q hQ hn).model.physical.wires.length = 20 := by
    simp [first20ApproxWin, first20Model, First20Signed.bits_length]
  rw [hlen20] at hmain
  have hbad := totalSqrtErr25_bound Q hQ hn
  linarith

theorem program25Cat_clean (read : ConstantBit 3407872 → Bool) (b : InstrumentBranch)
    (hb : b ∈ (program25Cat.instantiate read Fin.elim0).run) (ψ : State) :
    SupportedOn RoundedReadout.CleanReadout (b.kraus ψ) := by
  rw [program25Cat_run_data] at hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have h := resetRegister_clean resetWires resetWires_nodup c hc
    (a.kraus (Quantum.run (Catalyst.prepare 1) ψ))
  intro s hs
  exact ⟨h s hs 0 resourceInst25.reset_zero, h s hs 1 resourceInst25.reset_one⟩

theorem verified_of_reads25Cat (p : ℤ × ℤ) (hp : p ∈ offsets14)
    (Q : Point) (d : Nat) (hd : Q = d • G) (hist : List Bool) (a b : Nat)
    (hl : readWord hist (Readout5.wordAt5 leftBits25Cat p.1).toList = some a)
    (hr : readWord hist (Readout6.wordAt6 rightBits25Mid p.2).toList = some b)
    (hm : (d : ZMod order) ∈ fixedCandidates params256 a b) :
    (verifiedCandidate rawLayout25Cat Q hist).isSome := by
  classical
  apply List.find?_isSome.mpr
  refine ⟨(d : ZMod order), ?_, ?_⟩
  · unfold candidates
    apply List.mem_flatMap.mpr
    refine ⟨⟨Readout5.wordAt5 leftBits25Cat p.1, Readout6.wordAt6 rightBits25Mid p.2⟩,
      List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    simpa only [decodeTrial, trialCandidates, rawLayout25Cat, hl, hr,
      fixedCandidates_take, Finset.mem_toList] using hm
  · simp only [decide_eq_true_eq, ZMod.val_natCast]
    rw [hd]
    exact nsmul_eq_nsmul_iff_modEq.mpr (by rw [generator_order]; exact Nat.mod_mod _ _)

theorem readout25Cat_wellFormed : readout25Cat.WellFormed := by
  unfold readout25Cat readoutL25 readoutR25
  rw [castFinish_wellFormed]
  apply straight_append_wellFormed
  · rw [castFinish_wellFormed]; exact Readout5.suffix5_wellFormed _ _ _ _
  · rw [castFinish_wellFormed]; exact Readout6.suffix6_wellFormed _ _ _ _

theorem suffix25Cat_accept (Q : Point) (d : Nat) (hd : Q = d • G)
    (read : ConstantBit 3407872 → Bool) (history : Fin cursor25Cat → Bool)
    (ψ : State) (hψ : SupportedOn RoundedReadout.CleanReadout ψ)
    (hf : fineEvent25Cat (pairRecovered14 d) (List.ofFn history) = true)
    (b : InstrumentBranch) (hb : b ∈ (readout25Cat.instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) :
    (verifiedCandidate rawLayout25Cat Q (List.ofFn history ++ b.history)).isSome := by
  have hrl := NeighborReadout.input_read leftBits25Cat history
  have hrr := NeighborReadout.input_read rightBits25Cat history
  rw [leftBits25Cat_vals] at hrl
  rw [rightBits25Cat_vals] at hrr
  obtain ⟨a, ha, hrec⟩ := Rounded.pairAccept_value _ _ _ _ _ hrr hf
  have ha_eq : a = NeighborReadout.inputValue leftBits25Cat history := Option.some.inj (ha.symm.trans hrl)
  rw [ha_eq] at hrec
  unfold pairRecovered14 at hrec
  obtain ⟨p, hp, hmem⟩ := of_decide_eq_true hrec
  have hpb := offsets14_bounds p hp
  unfold readout25Cat at hb
  rw [castFinish_instantiate] at hb
  obtain ⟨h₁, bL, bR, hbL, hbR, he₁, rfl⟩ := straight_append_branch readoutL25 readoutR25 read history b hb
  have hbLn : bL.kraus ψ ≠ 0 := by
    intro h; apply hn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hreadL := Readout5.suffix5_reads 3407872 cursor25Cat 256 leftBits25Cat read history ψ hψ bL
    (by simpa only [readoutL25, castFinish_instantiate] using hbL) hbLn p.1 hpb.1
  have hbRn : bR.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hreadL.1] using hn
  have hreadR := Readout6.suffix6_reads 3407872 cursor25Mid 206 rightBits25Mid read h₁ ψ hψ bR
    (by simpa only [readoutR25, castFinish_instantiate] using hbR) hbRn p.2 hpb.2
  have hfull : List.ofFn history ++ (bL.seq bR).history = List.ofFn h₁ ++ bR.history := by
    simp only [InstrumentBranch.seq, ← List.append_assoc, ← he₁]
  have hL_final : readWord (List.ofFn history ++ (bL.seq bR).history)
      (Readout5.wordAt5 leftBits25Cat p.1).toList =
      some (neighborWord 256 (NeighborReadout.inputValue leftBits25Cat history) p.1) := by
    rw [hfull, NeighborReadout.readWord_append_left (List.ofFn h₁) bR.history _ (by
      intro x hx
      have hlt := Readout5.wordAt5_lt leftBits25Cat p.1 x hx
      simp only [List.length_ofFn, cursor25Mid]; omega), he₁]
    exact hreadL.2
  have hvalR : NeighborReadout.inputValue rightBits25Mid h₁ =
      NeighborReadout.inputValue rightBits25Cat history := by
    have hbit : ∀ i : Fin 206, h₁ (rightBits25Mid[i.val]) = history (rightBits25Cat[i.val]) := by
      intro i
      have hidx : (rightBits25Mid[i.val]).val = (rightBits25Cat[i.val]).val := by
        simp [rightBits25Mid]
      have hget := congrArg (fun l : List Bool => l[(rightBits25Cat[i.val]).val]?) he₁
      dsimp only at hget
      have hlt1 : (rightBits25Cat[i.val]).val < cursor25Mid :=
        (rightBits25Cat[i.val]).isLt.trans_le (by unfold cursor25Mid; omega)
      have hlt0 : (rightBits25Cat[i.val]).val < cursor25Cat := (rightBits25Cat[i.val]).isLt
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt1),
          List.getElem_ofFn,
          List.getElem?_append_left (by simpa only [List.length_ofFn] using hlt0),
          List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt0),
          List.getElem_ofFn] at hget
      have hfin : (⟨(rightBits25Cat[i.val]).val, hlt1⟩ : Fin cursor25Mid) = rightBits25Mid[i.val] :=
        Fin.ext hidx.symm
      rw [hfin] at hget
      exact Option.some.inj hget
    unfold NeighborReadout.inputValue
    apply congrArg boolWordToNat
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, Vector.getElem_toList]
    have hi : i < 206 := by simpa using hi1
    exact hbit ⟨i, hi⟩
  have hR_final : readWord (List.ofFn history ++ (bL.seq bR).history)
      (Readout6.wordAt6 rightBits25Mid p.2).toList =
      some (neighborWord 206 (NeighborReadout.inputValue rightBits25Cat history) p.2) := by
    rw [hfull, ← hvalR]
    exact hreadR.2
  exact verified_of_reads25Cat p hp Q d hd _ _ _ hL_final hR_final hmem

/-! ### Part 4: Static budgets (`wellFormed`, `slots`, `support`, `tCount`, `cost18`, `measurements`) -/

def IsWin25Cat (w : Window 3407872) : Prop :=
  w = first20CatWin ∨ w = rightHeadCatWin ∨ ∃ d, w = bodyCatWin d

theorem bodyCatWin_support (d : Digit25) (start : Nat) :
    straightWires ((bodyCatWin d).program start) ⊆ List.range 1604 := by
  cases d with
  | left18 j =>
    by_cases hj10 : j.val = 10
    · dsimp only [bodyCatWin]; rw [if_pos hj10]; dsimp only
      rw [straightWires_castFinish, straightWires_reindex]
      exact GenericW.compiledEnv485_17_packed_support start
    · by_cases hj9 : j.val = 9
      · dsimp only [bodyCatWin]; rw [if_neg hj10, if_pos hj9]; dsimp only
        rw [straightWires_castFinish, straightWires_reindex]
        exact GenericW.compiledEnv512X_17_packed_support start
      · by_cases hj8 : j.val = 8
        · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_pos hj8]; dsimp only
          rw [straightWires_castFinish, straightWires_reindex]
          exact GenericW.compiledEnv512Y_17_packed_support start
        · by_cases hj7 : j.val = 7
          · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_pos hj7]; dsimp only
            rw [straightWires_castFinish, straightWires_reindex]
            exact GenericW.compiledEnv512J7_17_packed_support start
          · by_cases hj6 : j.val = 6
            · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_pos hj6]; dsimp only
              rw [straightWires_castFinish, straightWires_reindex]
              exact GenericW.compiledEnv512J6_17_packed_support start
            · by_cases hj5 : j.val = 5
              · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_pos hj5]; dsimp only
                rw [straightWires_castFinish, straightWires_reindex]
                exact GenericW.compiledEnv512J5_17_packed_support start
              · by_cases hj4 : j.val = 4
                · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_pos hj4]; dsimp only
                  rw [straightWires_castFinish, straightWires_reindex]
                  exact GenericW.compiledEnv512J4_17_packed_support start
                · by_cases hj3 : j.val = 3
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_pos hj3]; dsimp only
                    rw [straightWires_castFinish, straightWires_reindex]
                    exact GenericW.compiledEnv512J3_17_packed_support start
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_neg hj3]; dsimp only
                    rw [straightWires_castFinish, straightWires_reindex]
                    exact GenericW.compiled17_packed_support start
  | left19 j =>
    rcases j with ⟨_ | _ | n, hj⟩
    · change straightWires (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv510_18 start)))) ⊆ _
      rw [straightWires_castFinish, straightWires_reindex]; exact GenericW.compiledEnv510_18_packed_support start
    · change straightWires (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv500_18 start)))) ⊆ _
      rw [straightWires_castFinish, straightWires_reindex]; exact GenericW.compiledEnv500_18_packed_support start
    · omega
  | right17 j =>
    by_cases hj : j.val < 6
    · dsimp only [bodyCatWin]; rw [if_pos hj]; dsimp only
      rw [straightWires_castFinish, straightWires_reindex]
      exact GenericW.compiledEnv460_16_packed_support start
    · dsimp only [bodyCatWin]; rw [if_neg hj]; dsimp only
      rw [straightWires_castFinish, straightWires_reindex]
      exact GenericW.compiledEnv465_16_packed_support start
  | right18 j =>
    change straightWires (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv465_17 start)))) ⊆ _
    rw [straightWires_castFinish, straightWires_reindex]; exact GenericW.compiledEnv465_17_packed_support start

theorem bodyCatWin_slots (d : Digit25) (start : Nat) : ((bodyCatWin d).program start).gateSlots ≤ 80000000000 := by
  cases d with
  | left18 j =>
    by_cases hj10 : j.val = 10
    · dsimp only [bodyCatWin]; rw [if_pos hj10]; dsimp only
      rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
      exact GenericW.compiledEnv485_17_slots start
    · by_cases hj9 : j.val = 9
      · dsimp only [bodyCatWin]; rw [if_neg hj10, if_pos hj9]; dsimp only
        rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
        exact GenericW.compiledEnv512X_17_slots start
      · by_cases hj8 : j.val = 8
        · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_pos hj8]; dsimp only
          rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
          exact GenericW.compiledEnv512Y_17_slots start
        · by_cases hj7 : j.val = 7
          · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_pos hj7]; dsimp only
            rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
            exact GenericW.compiledEnv512J7_17_slots start
          · by_cases hj6 : j.val = 6
            · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_pos hj6]; dsimp only
              rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
              exact GenericW.compiledEnv512J6_17_slots start
            · by_cases hj5 : j.val = 5
              · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_pos hj5]; dsimp only
                rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
                exact GenericW.compiledEnv512J5_17_slots start
              · by_cases hj4 : j.val = 4
                · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_pos hj4]; dsimp only
                  rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
                  exact GenericW.compiledEnv512J4_17_slots start
                · by_cases hj3 : j.val = 3
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_pos hj3]; dsimp only
                    rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
                    exact GenericW.compiledEnv512J3_17_slots start
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_neg hj3]; dsimp only
                    rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
                    exact GenericW.compiled17_slots start
  | left19 j =>
    rcases j with ⟨_ | _ | n, hj⟩
    · change (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv510_18 start)))).gateSlots ≤ _
      rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]; exact GenericW.compiledEnv510_18_slots start
    · change (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv500_18 start)))).gateSlots ≤ _
      rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]; exact GenericW.compiledEnv500_18_slots start
    · omega
  | right17 j =>
    by_cases hj : j.val < 6
    · dsimp only [bodyCatWin]; rw [if_pos hj]; dsimp only
      rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
      exact GenericW.compiledEnv460_16_slots start
    · dsimp only [bodyCatWin]; rw [if_neg hj]; dsimp only
      rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]
      exact GenericW.compiledEnv465_16_slots start
  | right18 j =>
    change (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv465_17 start)))).gateSlots ≤ _
    rw [castFinish_gateSlots, reindexStraight_gateSlots, relabelStraight_slots]; exact GenericW.compiledEnv465_17_slots start

theorem bodyCatWin_tCount (d : Digit25) (start : Nat) (read : ConstantBit 3407872 → Bool) (h : Fin start → Bool) :
    (((bodyCatWin d).program start).instantiate read h).tCount ≤ 4 * d.tof := by
  cases d with
  | left18 j =>
    by_cases hj10 : j.val = 10
    · dsimp only [bodyCatWin, Digit25.tof]; rw [if_pos hj10, if_pos hj10]; dsimp only
      rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
      exact GenericW.compiledEnv485_17_tCount start _ h
    · by_cases hj9 : j.val = 9
      · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_pos hj9, if_pos hj9]; dsimp only
        rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
        exact GenericW.compiledEnv512X_17_tCount start _ h
      · by_cases hj8 : j.val = 8
        · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_pos hj8, if_pos hj8]; dsimp only
          rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
          exact GenericW.compiledEnv512Y_17_tCount start _ h
        · by_cases hj7 : j.val = 7
          · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_pos hj7, if_pos hj7]; dsimp only
            rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
            exact GenericW.compiledEnv512J7_17_tCount start _ h
          · by_cases hj6 : j.val = 6
            · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_pos hj6, if_pos hj6]; dsimp only
              rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
              exact GenericW.compiledEnv512J6_17_tCount start _ h
            · by_cases hj5 : j.val = 5
              · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_pos hj5, if_pos hj5]; dsimp only
                rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
                exact GenericW.compiledEnv512J5_17_tCount start _ h
              · by_cases hj4 : j.val = 4
                · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_neg hj5, if_neg hj5, if_pos hj4, if_pos hj4]; dsimp only
                  rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
                  exact GenericW.compiledEnv512J4_17_tCount start _ h
                · by_cases hj3 : j.val = 3
                  · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_neg hj5, if_neg hj5, if_neg hj4, if_neg hj4, if_pos hj3, if_pos hj3]; dsimp only
                    rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
                    exact GenericW.compiledEnv512J3_17_tCount start _ h
                  · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj10, if_neg hj10, if_neg hj9, if_neg hj9, if_neg hj8, if_neg hj8, if_neg hj7, if_neg hj7, if_neg hj6, if_neg hj6, if_neg hj5, if_neg hj5, if_neg hj4, if_neg hj4, if_neg hj3, if_neg hj3]; dsimp only
                    rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
                    exact GenericW.compiled17_tCount start _ h
  | left19 j =>
    rcases j with ⟨_ | _ | n, hj⟩
    · change ((castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv510_18 start)))).instantiate read h).tCount ≤ _
      rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
      exact GenericW.compiledEnv510_18_tCount start _ h
    · change ((castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv500_18 start)))).instantiate read h).tCount ≤ _
      rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
      exact GenericW.compiledEnv500_18_tCount start _ h
    · omega
  | right17 j =>
    by_cases hj : j.val < 6
    · dsimp only [bodyCatWin, Digit25.tof]; rw [if_pos hj, if_pos hj]; dsimp only
      rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
      exact GenericW.compiledEnv460_16_tCount start _ h
    · dsimp only [bodyCatWin, Digit25.tof]; rw [if_neg hj, if_neg hj]; dsimp only
      rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
      exact GenericW.compiledEnv465_16_tCount start _ h
  | right18 j =>
    change ((castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv465_17 start)))).instantiate read h).tCount ≤ _
    rw [castFinish_instantiate, reindexStraight_instantiate, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
    exact GenericW.compiledEnv465_17_tCount start _ h

theorem bodyCatWin_cost18 (d : Digit25) (start : Nat) : cost18 ((bodyCatWin d).program start) = 0 := by
  apply CatAxis.cost18_zero_of_removed18
  have hrel : ∀ {n s e} (f : Wire ≃ Wire) (p : Straight n s e), removed 21 (relabelStraight f p) = removed 21 p := by
    intro n s e f p
    induction p with
    | done => rfl
    | measure w p ih => exact ih
    | recordGate i v g p ih => cases g <;> simp [relabelStraight, Gate.relabel, removed, largePhase, ih]
    | gate g p ih =>
      cases g with
      | literal g => cases g <;> simp [relabelStraight, relabelTemplateGate, Gate.relabel, removed, largePhase, ih]
      | whenBit r v g => cases g <;> simp [relabelStraight, relabelTemplateGate, Gate.relabel, removed, largePhase, ih]
  cases d with
  | left18 j =>
    by_cases hj10 : j.val = 10
    · dsimp only [bodyCatWin]; rw [if_pos hj10]; dsimp only
      rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
      exact GenericW.compiledEnv485_17_removed18 start
    · by_cases hj9 : j.val = 9
      · dsimp only [bodyCatWin]; rw [if_neg hj10, if_pos hj9]; dsimp only
        rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
        exact GenericW.compiledEnv512X_17_removed18 start
      · by_cases hj8 : j.val = 8
        · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_pos hj8]; dsimp only
          rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
          exact GenericW.compiledEnv512Y_17_removed18 start
        · by_cases hj7 : j.val = 7
          · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_pos hj7]; dsimp only
            rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
            exact GenericW.compiledEnv512J7_17_removed18 start
          · by_cases hj6 : j.val = 6
            · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_pos hj6]; dsimp only
              rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
              exact GenericW.compiledEnv512J6_17_removed18 start
            · by_cases hj5 : j.val = 5
              · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_pos hj5]; dsimp only
                rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
                exact GenericW.compiledEnv512J5_17_removed18 start
              · by_cases hj4 : j.val = 4
                · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_pos hj4]; dsimp only
                  rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
                  exact GenericW.compiledEnv512J4_17_removed18 start
                · by_cases hj3 : j.val = 3
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_pos hj3]; dsimp only
                    rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
                    exact GenericW.compiledEnv512J3_17_removed18 start
                  · dsimp only [bodyCatWin]; rw [if_neg hj10, if_neg hj9, if_neg hj8, if_neg hj7, if_neg hj6, if_neg hj5, if_neg hj4, if_neg hj3]; dsimp only
                    rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
                    exact GenericW.compiled17_removed18 start
  | left19 j =>
    rcases j with ⟨_ | _ | n, hj⟩
    · change removed 21 (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv510_18 start)))) = 0
      rw [LocalFour.removed_castFinish, removed18_reindex, hrel]; exact GenericW.compiledEnv510_18_removed18 start
    · change removed 21 (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv500_18 start)))) = 0
      rw [LocalFour.removed_castFinish, removed18_reindex, hrel]; exact GenericW.compiledEnv500_18_removed18 start
    · omega
  | right17 j =>
    by_cases hj : j.val < 6
    · dsimp only [bodyCatWin]; rw [if_pos hj]; dsimp only
      rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
      exact GenericW.compiledEnv460_16_removed18 start
    · dsimp only [bodyCatWin]; rw [if_neg hj]; dsimp only
      rw [LocalFour.removed_castFinish, removed18_reindex, hrel]
      exact GenericW.compiledEnv465_16_removed18 start
  | right18 j =>
    change removed 21 (castFinish _ (reindexStraight _ (relabelStraight _ (GenericW.compiledProgramEnv465_17 start)))) = 0
    rw [LocalFour.removed_castFinish, removed18_reindex, hrel]; exact GenericW.compiledEnv465_17_removed18 start

theorem first20CatWin_wellFormed (start : Nat) : (first20CatWin.program start).WellFormed := by
  apply straight_append_wellFormed
  · apply ConditionalCatalyst.compile_wellFormed 1 _ _
      (literalProgram_wellFormed _ (sineFromPlus_wellFormed top10Left top10Left_length top10Left_nodup))
    apply LocalFour.fresh_of_not_mem_straightWires
    intro hm
    exact wire01_not_first20Bits.2 (top10Left_sub_bits (sineFromPlus_wires top10Left top10Left_length
      (literalProgram_straightWires _ hm)))
  · exact first20Core_wellFormed start

theorem first20CatWin_slots (start : Nat) : (first20CatWin.program start).gateSlots ≤ 60000000000 := by
  change ((ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Left))).append (first20Core start)).gateSlots ≤ _
  rw [Straight.gateSlots_append]
  unfold first20Core
  rw [Straight.gateSlots_append, Straight.gateSlots_append, castFinish_gateSlots,
    ChallengeMigration.literalProgram_slots, ChallengeMigration.literalProgram_slots]
  have hs1 := ConditionalCatalyst.compile_slots 1 (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Left))
  have hs2 := ConditionalCatalyst.phaseTwos_le_slots (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Left))
  have hs3 : (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Left)).gateSlots = 100 := by
    rw [ChallengeMigration.literalProgram_slots, sineFromPlus_length top10Left top10Left_length]
  have hl1 := LocalFour.compileLower_slots 0 1 (first20RawWin.program 0) start Fin.elim0
  have hl2 : (first20RawWin.program 0).gateSlots ≤ 13100000000 := First20Signed.window_slots firstRow25 0
  have hl3 : AndGadget.added (first20RawWin.program 0) ≤ 194391 := by
    unfold first20RawWin First20Signed.windowGeneric; rw [added_reindex]; exact First20Signed.program_added 0
  simp only [List.length_singleton]
  omega

theorem sineFromPlus_weight7_eq_weight4 {n s : Nat} (ws : List Wire) :
    ConditionalCatalyst.weight7 (literalProgram (n := n) (s := s) (sineFromPlus ws)) =
      ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) (sineFromPlus ws)) := by
  have hno : ∀ c ts k, ∀ x ∈ SineCircuit.cPhaseLoop c ts k, ∀ a b t, x ≠ .CCX a b t := by
    intro c ts
    induction ts with
    | nil => intro _ _ hx; cases hx
    | cons u us ih =>
      intro k x hx a b t
      simp only [SineCircuit.cPhaseLoop, SineCircuit.cPhaseBlock, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | hx
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · exact ih (k - 1) x hx a b t
  have hno2 : ∀ ts k, ∀ x ∈ SineCircuit.centerLoop ts k, ∀ a b t, x ≠ .CCX a b t := by
    intro ts
    induction ts with
    | nil => intro _ _ hx; cases hx
    | cons u us ih =>
      intro k x hx a b t
      simp only [SineCircuit.centerLoop, List.mem_cons] at hx
      rcases hx with rfl | hx
      · intro h; cases h
      · exact ih (k - 1) x hx a b t
  have hnoCCX : ∀ g ∈ sineFromPlus ws, ∀ a b t, g ≠ .CCX a b t := by
    intro g hg a b t
    simp only [SineCircuit.sineFromPlus, SineCircuit.cPhaseBlock, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((((((h1 | hx) | hx) | rfl) | h2) | rfl) | hx) | hx)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h
    · exact hno _ _ 11 g hx a b t
    · exact hno _ _ 10 g hx a b t
    · intro h; cases h
    · rcases h2 with rfl | rfl | rfl | rfl <;> intro h <;> cases h
    · intro h; cases h
    · exact hno2 _ 11 g hx a b t
    · exact hno2 _ 10 g hx a b t
  have hgen : ∀ (cs : Circuit), (∀ g ∈ cs, ∀ a b t, g ≠ .CCX a b t) →
      ConditionalCatalyst.weight7 (literalProgram (n := n) (s := s) cs) =
        ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) cs) := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons g gs ih =>
      have hgw : ConditionalCatalyst.weightedGate g = ConditionalCatalyst.weightedLiteral g := by
        cases g with
        | CCX a b t => exact absurd rfl (hcs _ List.mem_cons_self a b t)
        | _ => rfl
      change ConditionalCatalyst.weightedGate g + ConditionalCatalyst.weight7 (literalProgram gs) =
        ConditionalCatalyst.weightedLiteral g + ConditionalCatalyst.weight4 (literalProgram gs)
      rw [hgw, ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))]
  exact hgen _ hnoCCX

theorem first20CatWin_tCount (start : Nat) (read : ConstantBit 3407872 → Bool) (h : Fin start → Bool) :
    ((first20CatWin.program start).instantiate read h).tCount ≤ 4 * 194391 + 56 := by
  change (((ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Left))).append
    (first20Core start)).instantiate read h).tCount ≤ _
  have hlitX_t : ∀ (s : Nat) (h' : Fin s → Bool),
      ((literalProgram (n := 3407872) (s := s) [.X 836]).instantiate read h').tCount = 0 := fun s h' => by
    simp [literalProgram, gateProgram, Straight.instantiate, TemplateGate.instantiate,
      AdaptiveCircuit.tCount, ShorECDLP.tCount, tCost]
  have hcore_t : ∀ h' : Fin start → Bool, ((first20Core start).instantiate read h').tCount ≤ 4 * 194391 := by
    intro h'
    unfold first20Core
    have h1 := CatAxis.append_tCount_le
      ((literalProgram (n := 3407872) (s := start) [.X 836]).append
        (castFinish (first20Cat_finish_eq start)
          (LocalFour.compileLower 0 1 (first20RawWin.program 0) start Fin.elim0).program))
      (literalProgram [.X 836]) read h' 0 (fun h'' => le_of_eq (hlitX_t _ h''))
    have h2 := CatAxis.append_tCount_le
      (literalProgram (n := 3407872) (s := start) [.X 836])
      (castFinish (first20Cat_finish_eq start)
        (LocalFour.compileLower 0 1 (first20RawWin.program 0) start Fin.elim0).program)
      read h' (4 * 194391) (fun h'' => by
        rw [castFinish_instantiate]
        have hlo := LocalFour.compileLower_tCount 0 1 (first20RawWin.program 0) start Fin.elim0 read h''
        have hz : residue (first20RawWin.program 0) = 0 := First20Signed.window_residue firstRow25 0
        have ha : added (first20RawWin.program 0) ≤ 194391 := by
          unfold first20RawWin First20Signed.windowGeneric; rw [added_reindex]; exact First20Signed.program_added 0
        rw [weight4_zero _ hz] at hlo
        omega)
    rw [hlitX_t] at h2
    omega
  have h1 := CatAxis.append_tCount_le
    (ConditionalCatalyst.compile 1 (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Left)))
    (first20Core start) read h (4 * 194391) hcore_t
  have hsine_t : ((ConditionalCatalyst.compile 1 (literalProgram (n := 3407872) (s := start)
      (sineFromPlus top10Left))).instantiate read h).tCount ≤ 56 := by
    have ht := ConditionalCatalyst.compile_t 1
      (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Left)) read h
    rw [sineFromPlus_weight7_eq_weight4, sineFromPlus_weight4 top10Left top10Left_length] at ht
    exact ht
  omega

theorem rightHeadCatWin_wellFormed (start : Nat) : (rightHeadCatWin.program start).WellFormed := by
  apply straight_append_wellFormed
  · apply ConditionalCatalyst.compile_wellFormed 1 _ _
      (literalProgram_wellFormed _ (sineFromPlus_wellFormed top10Right top10Right_length top10Right_nodup))
    apply LocalFour.fresh_of_not_mem_straightWires
    intro hm
    exact wire1_not_bankW (top10Right_sub_bank (sineFromPlus_wires top10Right top10Right_length
      (literalProgram_straightWires _ hm)))
  · exact bodyCatWin_wellFormed rightHeadDigit start

theorem rightHeadCatWin_slots (start : Nat) : (rightHeadCatWin.program start).gateSlots ≤ 80000000400 := by
  change ((ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Right))).append
    ((bodyCatWin rightHeadDigit).program start)).gateSlots ≤ _
  rw [Straight.gateSlots_append]
  have hs : (ConditionalCatalyst.compile 1 (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right))).gateSlots ≤ 400 := by
    have hs1 := ConditionalCatalyst.compile_slots 1 (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right))
    have hs2 := ConditionalCatalyst.phaseTwos_le_slots (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right))
    have hs3 : (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right)).gateSlots = 100 := by
      rw [ChallengeMigration.literalProgram_slots, sineFromPlus_length top10Right top10Right_length]
    omega
  exact (Nat.add_le_add hs (bodyCatWin_slots rightHeadDigit start)).trans (by decide)

theorem rightHeadCatWin_tCount (start : Nat) (read : ConstantBit 3407872 → Bool) (h : Fin start → Bool) :
    ((rightHeadCatWin.program start).instantiate read h).tCount ≤ 4 * 1845976 + 56 := by
  change (((ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Right))).append
    ((bodyCatWin rightHeadDigit).program start)).instantiate read h).tCount ≤ _
  have h1 := CatAxis.append_tCount_le
    (ConditionalCatalyst.compile 1 (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right)))
    ((bodyCatWin rightHeadDigit).program start) read h (4 * 1845976)
    (fun h' => bodyCatWin_tCount rightHeadDigit start read h')
  have hsine_t : ((ConditionalCatalyst.compile 1 (literalProgram (n := 3407872) (s := start)
      (sineFromPlus top10Right))).instantiate read h).tCount ≤ 56 := by
    have ht := ConditionalCatalyst.compile_t 1
      (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right)) read h
    rw [sineFromPlus_weight7_eq_weight4, sineFromPlus_weight4 top10Right top10Right_length] at ht
    exact ht
  exact h1.trans (Nat.add_le_add_right hsine_t _ |>.trans (by omega))

theorem win25Cat_wellFormed (w : Window 3407872) (hw : IsWin25Cat w) (start : Nat) :
    (w.program start).WellFormed := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · exact first20CatWin_wellFormed start
  · exact rightHeadCatWin_wellFormed start
  · exact bodyCatWin_wellFormed d start

theorem win25Cat_bank_support (w : Window 3407872) (hw : IsWin25Cat w) : w.wires ⊆ List.range 1604 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · intro v hv; exact First20Signed.bits_subset_range (List.mem_reverse.mp hv)
  · intro v hv; exact bankW_sub_range (by decide) (List.mem_reverse.mp hv)
  · intro v hv; rw [bodyCatWin_wires] at hv; exact bankW_sub_range d.k_hi (List.mem_reverse.mp hv)

theorem win25Cat_noY (w : Window 3407872) (hw : IsWin25Cat w) : (1 : Wire) ∉ w.wires := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · exact fun hm => wire01_not_first20Bits.2 (List.mem_reverse.mp hm)
  · exact fun hm => wire1_not_bankW (List.mem_reverse.mp hm)
  · rw [bodyCatWin_wires]; exact fun hm => wire1_not_bankW (List.mem_reverse.mp hm)

theorem win25Cat_support (w : Window 3407872) (hw : IsWin25Cat w) (start : Nat)
    (read : ConstantBit 3407872 → Bool) (history : Fin start → Bool) :
    ((w.program start).instantiate read history).wires ⊆ List.range 1604 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · apply outer_append_support _ _ read history (List.range 1604)
    · have hw1 : Within (List.range 1604)
          (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Left)) :=
        LocalFour.within_of_straightWires _ _
          ((literalProgram_straightWires _).trans
            ((sineFromPlus_wires top10Left top10Left_length).trans top10Left_sub_range))
      have hsup := (ConditionalCatalyst.compile_within 1 _ _ hw1).instantiate read history
      intro u hu
      rcases List.mem_cons.mp (hsup hu) with rfl | hm
      · exact List.mem_range.mpr (by decide)
      · exact hm
    · intro h'
      unfold first20Core
      have hx_sup : ∀ (s : Nat) (hs : Fin s → Bool),
          ((literalProgram (n := 3407872) (s := s) [.X 836]).instantiate read hs).wires ⊆ List.range 1604 := by
        intro s hs u hu
        have hm := literalProgram_straightWires [.X 836] (straight_instantiate_support _ read hs hu)
        simp only [circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_singleton] at hm
        subst hm; exact List.mem_range.mpr (by decide)
      apply outer_append_support _ _ read h' (List.range 1604) _ (fun h'' => hx_sup _ h'')
      apply outer_append_support _ _ read h' (List.range 1604) (hx_sup start h')
      intro h''
      rw [castFinish_instantiate]
      refine (straight_instantiate_support _ read h'').trans ?_
      exact LocalFour.compileLower_straightWires 0 1 (first20RawWin.program 0) (List.range 1604)
        (First20Signed.window_support firstRow25 0)
        (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) start Fin.elim0
  · apply outer_append_support _ _ read history (List.range 1604)
    · have hw1 : Within (List.range 1604)
          (literalProgram (n := 3407872) (s := start) (sineFromPlus top10Right)) :=
        LocalFour.within_of_straightWires _ _
          ((literalProgram_straightWires _).trans
            ((sineFromPlus_wires top10Right top10Right_length).trans top10Right_sub_range))
      have hsup := (ConditionalCatalyst.compile_within 1 _ _ hw1).instantiate read history
      intro u hu
      rcases List.mem_cons.mp (hsup hu) with rfl | hm
      · exact List.mem_range.mpr (by decide)
      · exact hm
    · intro h'
      exact (straight_instantiate_support _ read h').trans (bodyCatWin_support rightHeadDigit start)
  · exact (straight_instantiate_support _ read history).trans (bodyCatWin_support d start)

theorem win25Cat_cost18 (w : Window 3407872) (hw : IsWin25Cat w) (start : Nat) :
    cost18 (w.program start) = 0 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · change cost18 ((ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Left))).append
      (first20Core start)) = 0
    rw [cost18_append, CatAxis.cost18_compile,
      cost18_literal_zero _ (sineFromPlus_largePhase_false top10Left 21 (by decide)), zero_add]
    unfold first20Core
    rw [cost18_append, cost18_append,
      cost18_literal_zero [.X 836] (by decide), cost18_literal_zero [.X 836] (by decide),
      zero_add, add_zero, cost18_cast]
    apply CatAxis.cost18_zero_of_removed18
    rw [LocalFour.compileLower_removed18]
    exact LocalFour.removed18_zero_of_residue _ (First20Signed.window_residue firstRow25 0)
  · change cost18 ((ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus top10Right))).append _) = 0
    rw [cost18_append, CatAxis.cost18_compile,
      cost18_literal_zero _ (sineFromPlus_largePhase_false top10Right 21 (by decide)), zero_add]
    exact bodyCatWin_cost18 rightHeadDigit start
  · exact bodyCatWin_cost18 d start

theorem program25Cat_wellFormed : program25Cat.WellFormed := by
  unfold program25Cat
  apply Catalyst.literals_wellFormed _ _ (LocalFour.prepare_wellFormed 1)
  rw [castFinish_wellFormed]
  apply straight_append_wellFormed _ _ _ (resetProgram_wellFormed _ _ _)
  apply straight_append_wellFormed
  · exact CatAxis.axisCat_wellFormed 1 leftWins25Cat
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact win25Cat_noY _ (Or.inl rfl)
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
          exact win25Cat_noY _ (Or.inr (Or.inr ⟨d, rfl⟩)))
      (fun w hw start => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact win25Cat_wellFormed _ (Or.inl rfl) start
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
          exact win25Cat_wellFormed _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) _ _
  · exact CatAxis.axisCat_wellFormed 1 rightWins25Cat
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact win25Cat_noY _ (Or.inr (Or.inl rfl))
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
          exact win25Cat_noY _ (Or.inr (Or.inr ⟨d, rfl⟩)))
      (fun w hw start => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact win25Cat_wellFormed _ (Or.inr (Or.inl rfl)) start
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
          exact win25Cat_wellFormed _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) _ _

theorem full25Cat_wellFormed : fullProgram25Cat.WellFormed :=
  straight_append_wellFormed _ _ program25Cat_wellFormed readout25Cat_wellFormed

theorem strong_success25Cat (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    1 - (99273566 / 1000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((rawEntry25Cat.instantiate Q).run.filter (fun b => (verifiedCandidate rawLayout25Cat Q b.history).isSome))
      (ket zeroBasisState) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm order d, generator_nsmul_eq_zero, nsmul_zero]
  rw [rawEntry25Cat, Single.fixedEntry_instantiate]
  have hneighbor : 1 - (99273566 / 1000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((program25Cat.instantiate (readConstant coefficientAt25 Q) Fin.elim0).run.filter
        (fun b => fineEvent25Cat (pairRecovered14 d) b.history)) (ket zeroBasisState) := by
    have hideal_succ : (998292115 / 1000000000 : ℝ) ≤ windowedEventMass Q zeroBasisState 256 206 (pairRecovered14 d) := by
      rw [windowedEventMass_distribution Q d hd zeroBasisState 256 206]
      exact SineBoundsTight.sine_pair_success_256_206_tight14 Q d hn hd
    have hideal_compl : windowedEventMass Q zeroBasisState 256 206 (pairRecovered14 d) +
        windowedEventMass Q zeroBasisState 256 206 (fun a b => !pairRecovered14 d a b) = 1 := by
      rw [windowedEventMass_distribution Q d hd zeroBasisState 256 206,
        windowedEventMass_distribution Q d hd zeroBasisState 256 206]
      have hadd : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
            if pairRecovered14 d a.val b.val then sinePairMass order 256 206 d (a, b) else 0) +
          (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
            if !pairRecovered14 d a.val b.val then sinePairMass order 256 206 d (a, b) else 0) =
          ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), sinePairMass order 256 206 d (a, b) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro b _
        cases pairRecovered14 d a.val b.val <;> simp
      rw [hadd]
      have hswap : ∀ k : Fin order,
          ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
            Complex.normSq (sinePhaseAmplitude 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude 206 (((d * k.val % order : Nat) : ℝ) / order) b.val) = 1 := by
        intro k
        rw [← Finset.sum_mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => Complex.normSq (sinePhaseAmplitude 256 _ a)),
          Fin.sum_univ_eq_sum_range (fun b => Complex.normSq (sinePhaseAmplitude 206 _ b)),
          sinePhaseAmplitude_parseval 256 (by decide), sinePhaseAmplitude_parseval 206 (by decide), mul_one]
      simp only [sinePairMass]
      simp_rw [← Finset.mul_sum]
      have hcomm1 : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), ∑ k : Fin order,
            Complex.normSq (sinePhaseAmplitude 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude 206 (((d * k.val % order : Nat) : ℝ) / order) b.val)) =
          ∑ k : Fin order, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
            Complex.normSq (sinePhaseAmplitude 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude 206 (((d * k.val % order : Nat) : ℝ) / order) b.val) := by
        trans (∑ a : Fin (2 ^ 256), ∑ k : Fin order, ∑ b : Fin (2 ^ 206),
            Complex.normSq (sinePhaseAmplitude 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude 206 (((d * k.val % order : Nat) : ℝ) / order) b.val))
        · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [hcomm1]
      simp_rw [hswap]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr order_prime.ne_zero)
    have hideal_fail : windowedEventMass Q zeroBasisState 256 206 (fun a b => !pairRecovered14 d a b) ≤ 1707885 / 1000000000 := by
      linarith
    have hread_some : ∀ (h : List Bool) (ws : List Nat), (∀ i ∈ ws, i < h.length) → ∃ v, readWord h ws = some v := by
      intro h ws
      induction ws with
      | nil => intro _; exact ⟨0, rfl⟩
      | cons i rest ih =>
        intro hlt
        obtain ⟨v, hv⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
        have hi : i < h.length := hlt i List.mem_cons_self
        refine ⟨(if h[i] then 1 else 0) + 2 * v, ?_⟩
        simp [readWord, List.getElem?_eq_getElem hi, hv]
    set runL := (program25Cat.instantiate (readConstant coefficientAt25 Q) Fin.elim0).run
    have hfilt_compl : runL.filter (fun b => fineEvent25Cat (fun a c => !pairRecovered14 d a c) b.history) =
        runL.filter (fun b => !fineEvent25Cat (pairRecovered14 d) b.history) := by
      apply List.filter_congr
      intro b hb
      have hlen : b.history.length = cursor25Cat := by
        have h := straight_history_length program25Cat (readConstant coefficientAt25 Q) Fin.elim0 b hb
        simpa only [Nat.zero_add, Nat.sub_zero] using h
      obtain ⟨va, hva⟩ := hread_some b.history trialPositions25Cat.left.toList (fun i hi => by
        rw [hlen]; exact (leftPositions25Cat_bound i hi).trans_le (by unfold cursor25Cat; omega))
      obtain ⟨vb, hvb⟩ := hread_some b.history trialPositions25Cat.right.toList (fun i hi => by
        rw [hlen]; exact (rightPositions25Cat_bound i hi).trans_le (by unfold cursor25Cat; omega))
      simp [fineEvent25Cat, pairAccept, hva, hvb]
    have hphys_compl : Instrument.bornMass (runL.filter (fun b => fineEvent25Cat (pairRecovered14 d) b.history)) (ket zeroBasisState) +
        Instrument.bornMass (runL.filter (fun b => fineEvent25Cat (fun a c => !pairRecovered14 d a c) b.history)) (ket zeroBasisState) = 1 := by
      rw [hfilt_compl]
      have hsplit : ∀ (I : Instrument) (p : InstrumentBranch → Bool) (ψ : State),
          Instrument.bornMass (I.filter p) ψ + Instrument.bornMass (I.filter (fun b => !p b)) ψ = I.bornMass ψ := by
        intro I p ψ
        induction I with
        | nil => simp [Instrument.bornMass]
        | cons b bs ih =>
          cases hp : p b <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ite_true, ite_false, Instrument.bornMass, List.map_cons, List.sum_cons] at ih ⊢ <;> linarith
      rw [hsplit]
      have hp := AdaptiveCircuit.run_preservesBornMass _
        (program25Cat.instantiate_wellFormed (readConstant coefficientAt25 Q) Fin.elim0 program25Cat_wellFormed)
        (ket zeroBasisState)
      simpa only [runL, normSq_ket] using hp
    have hup := program25Cat_event_sqrt_upper Q hQ hn (fun a b => !pairRecovered14 d a b)
    have hideal_sqrt : Real.sqrt (windowedEventMass Q zeroBasisState 256 206 (fun a b => !pairRecovered14 d a b)) ≤ 41326566 / 1000000000 := by
      have hsq : windowedEventMass Q zeroBasisState 256 206 (fun a b => !pairRecovered14 d a b) ≤ (41326566 / 1000000000 : ℝ) ^ 2 :=
        hideal_fail.trans (by norm_num)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have hphys_sqrt : Real.sqrt (Instrument.bornMass (runL.filter (fun b => fineEvent25Cat (fun a c => !pairRecovered14 d a c) b.history)) (ket zeroBasisState)) ≤ 99273566 / 1000000000 := by
      linarith
    have hphys_fail : Instrument.bornMass (runL.filter (fun b => fineEvent25Cat (fun a c => !pairRecovered14 d a c) b.history)) (ket zeroBasisState) ≤ (99273566 / 1000000000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hphys_sqrt 2
      rwa [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at h
    linarith
  apply hneighbor.trans
  unfold fullProgram25Cat
  rw [Single.append_run_history]
  apply Rounded.appended_mass_lower
  · intro a _
    exact AdaptiveCircuit.run_preservesBornMass _
      (readout25Cat.instantiate_wellFormed _ _ readout25Cat_wellFormed) _
  · intro a ha hf b hb hne
    have hlen : a.history.length = cursor25Cat := by
      have h := straight_history_length program25Cat (readConstant coefficientAt25 Q) Fin.elim0 a ha
      simpa only [Nat.zero_add, Nat.sub_zero] using h
    have hh : List.ofFn (Single.historyAfter cursor25Cat Fin.elim0 a.history) = a.history := by
      simpa only [List.ofFn_zero, List.nil_append] using Single.historyAfter_list Fin.elim0 a.history
        (by simpa only [Nat.zero_add] using hlen)
    have h := suffix25Cat_accept Q d hd (readConstant coefficientAt25 Q)
      (Single.historyAfter cursor25Cat Fin.elim0 a.history) (a.kraus (ket zeroBasisState))
      (program25Cat_clean _ a ha _) (by simpa only [hh] using hf) b hb hne
    simpa only [hh, InstrumentBranch.seq] using h

theorem full25Cat_slots : fullProgram25Cat.gateSlots ≤ 10000000000000 := by
  have hL := CatAxis.axisCat_slots 1 leftWins25Cat 80000000400
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (first20CatWin_slots start).trans (by omega)
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact (bodyCatWin_slots d start).trans (by omega))
    0 List.nil
  have hR := CatAxis.axisCat_slots 1 rightWins25Cat 80000000400
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact rightHeadCatWin_slots start
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact (bodyCatWin_slots d start).trans (by omega))
    (0 + axisCount leftWins25Cat) List.nil
  rw [leftWins25Cat_meta, List.length_nil] at hL
  rw [rightWins25Cat_meta, List.length_nil] at hR
  have hLnum : metadataSlots 80000000400 leftMeta25Cat 0 ≤ 1300000000000 := by
    simp only [leftMeta25Cat, List.replicate, List.cons_append, List.nil_append,
      metadataSlots, fourierSlots]
    omega
  have hRnum : metadataSlots 80000000400 rightMeta25Cat 0 ≤ 1100000000000 := by
    simp only [rightMeta25Cat, List.replicate, List.cons_append, List.nil_append,
      metadataSlots, fourierSlots]
    omega
  have hro : readout25Cat.gateSlots = 24094 := by
    unfold readout25Cat readoutL25 readoutR25
    rw [castFinish_gateSlots, Straight.gateSlots_append, castFinish_gateSlots, castFinish_gateSlots,
      Readout5.suffix5_slots, Readout6.suffix6_slots]
  unfold fullProgram25Cat program25Cat
  rw [Straight.gateSlots_append, AndGadget.literals_slots, castFinish_gateSlots,
    Straight.gateSlots_append, Straight.gateSlots_append, resetProgram_gateSlots, hro]
  have hres : resetWires.length ≤ 2000 := by simp [resetWires]
  have hprep : (Catalyst.prepare 1).length = 2 := rfl
  omega

theorem full25Cat_support (read : ConstantBit 3407872 → Bool) (history : Fin 0 → Bool) :
    (fullProgram25Cat.instantiate read history).wires ⊆ List.range 1604 := by
  apply outer_append_support _ _ read history (List.range 1604)
  · unfold program25Cat
    have hlit : Within (List.range 1604)
        (AndGadget.literals (Catalyst.prepare 1)
          (castFinish (show 0 + axisCount leftWins25Cat + axisCount rightWins25Cat + resetWires.length = cursor25Cat by unfold cursor25Cat; omega)
            (((CatAxis.axisCat 1 leftWins25Cat 0 List.nil).append
              (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)).append
                (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires)))) := by
      apply Catalyst.literals_within
      · intro u hu
        simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
          List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact List.mem_range.mpr (by decide)
      · apply within_of_instantiate
        intro r h0
        rw [castFinish_instantiate]
        apply outer_append_support _ _ r h0 (List.range 1604) _
          (fun h2 => resetProgram_support _ _ _ _ r h2 resetWires_sub_range1604)
        apply outer_append_support _ _ r h0 (List.range 1604)
        · exact CatAxis.axisCat_support 1 leftWins25Cat (List.range 1604)
            (List.mem_range.mpr (by decide))
            (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact win25Cat_bank_support _ (Or.inl rfl)
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
                exact win25Cat_bank_support _ (Or.inr (Or.inr ⟨d, rfl⟩)))
            (fun w hw start r' h' => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact win25Cat_support _ (Or.inl rfl) start r' h'
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
                exact win25Cat_support _ (Or.inr (Or.inr ⟨d, rfl⟩)) start r' h')
            0 List.nil r h0
        · intro h1
          exact CatAxis.axisCat_support 1 rightWins25Cat (List.range 1604)
            (List.mem_range.mpr (by decide))
            (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact win25Cat_bank_support _ (Or.inr (Or.inl rfl))
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
                exact win25Cat_bank_support _ (Or.inr (Or.inr ⟨d, rfl⟩)))
            (fun w hw start r' h' => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact win25Cat_support _ (Or.inr (Or.inl rfl)) start r' h'
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
                exact win25Cat_support _ (Or.inr (Or.inr ⟨d, rfl⟩)) start r' h')
            (0 + axisCount leftWins25Cat) List.nil r h1
    exact hlit.instantiate read history
  · intro h
    unfold readout25Cat readoutL25 readoutR25
    rw [castFinish_instantiate]
    have h01 : ([0, 1] : List Wire) ⊆ List.range 1604 := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact List.mem_range.mpr (by decide)
    apply outer_append_support _ _ read h (List.range 1604)
    · rw [castFinish_instantiate]; exact (Readout5.suffix5_support _ _ _ _ read h).trans h01
    · intro h1; rw [castFinish_instantiate]; exact (Readout6.suffix6_support _ _ _ _ read h1).trans h01

theorem source25Cat_within : Within (List.range 1604) rawEntry25Cat.program := by
  unfold rawEntry25Cat Single.fixedEntry
  dsimp only
  exact Width16Actual.within_reindex fullProgram25Cat _ (List.range 1604)
    (within_of_instantiate fullProgram25Cat (List.range 1604) full25Cat_support)

def leftTCountMeta25Cat : List (Nat × Nat) :=
  (4 * 194391 + 56, 20) :: List.replicate 3 (4 * 2309641, 18) ++ [(4 * 2307145, 18), (4 * 2301137, 18), (4 * 2292785, 18), (4 * 2282953, 18), (4 * 2268425, 18), (4 * 2254113, 18), (4 * 2237089, 18), (4 * 2347447, 19), (4 * 2284303, 19), (4 * 2038879, 18)]

def rightTCountMeta25Cat : List (Nat × Nat) :=
  (4 * 1845976 + 56, 17) :: List.replicate 5 (4 * 1845976, 17) ++ List.replicate 4 (4 * 1841992, 17) ++ List.replicate 2 (4 * 1924167, 18)

theorem exact_trimmed_tCount25Cat :
    CatAxis.metadataTrimmedWeight leftTCountMeta25Cat 0 +
      CatAxis.metadataTrimmedWeight rightTCountMeta25Cat 0 = 208127464 := by
  decide +kernel

theorem left25Cat_tCount_relation :
    List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1)
      leftWins25Cat leftTCountMeta25Cat := by
  refine .cons ⟨by simp [first20CatWin, First20Signed.bits_length], first20CatWin_tCount⟩ ?_
  have hmap : List.replicate 3 (4 * 2309641, 18) ++ [(4 * 2307145, 18), (4 * 2301137, 18), (4 * 2292785, 18), (4 * 2282953, 18), (4 * 2268425, 18), (4 * 2254113, 18), (4 * 2237089, 18), (4 * 2347447, 19), (4 * 2284303, 19), (4 * 2038879, 18)] =
      leftDigits25.map (fun d => (4 * d.tof, d.width)) := by
    simp [leftDigits25, List.ofFn_succ, List.replicate, Digit25.tof, Digit25.width, Digit25.k]
  change List.Forall₂ _ (leftDigits25.map bodyCatWin) (List.replicate 3 (4 * 2309641, 18) ++ [(4 * 2307145, 18), (4 * 2301137, 18), (4 * 2292785, 18), (4 * 2282953, 18), (4 * 2268425, 18), (4 * 2254113, 18), (4 * 2237089, 18), (4 * 2347447, 19), (4 * 2284303, 19), (4 * 2038879, 18)])
  rw [hmap]
  induction leftDigits25 with
  | nil => exact .nil
  | cons d ds ih =>
    exact .cons ⟨by simp [bodyCatWin_wires, Digit25.bank, Digit25.width, GenericW.bankW_length], bodyCatWin_tCount d⟩ ih

theorem right25Cat_tCount_relation :
    List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1)
      rightWins25Cat rightTCountMeta25Cat := by
  refine .cons ⟨by simp [rightHeadCatWin, GenericW.bankW_length], rightHeadCatWin_tCount⟩ ?_
  have hmap : List.replicate 5 (4 * 1845976, 17) ++ List.replicate 4 (4 * 1841992, 17) ++ List.replicate 2 (4 * 1924167, 18) =
      rightTailDigits25.map (fun d => (4 * d.tof, d.width)) := by
    simp [rightTailDigits25, List.ofFn_succ, List.replicate, Digit25.tof, Digit25.width, Digit25.k]
  change List.Forall₂ _ (rightTailDigits25.map bodyCatWin) (List.replicate 5 (4 * 1845976, 17) ++ List.replicate 4 (4 * 1841992, 17) ++ List.replicate 2 (4 * 1924167, 18))
  rw [hmap]
  induction rightTailDigits25 with
  | nil => exact .nil
  | cons d ds ih =>
    exact .cons ⟨by simp [bodyCatWin_wires, Digit25.bank, Digit25.width, GenericW.bankW_length], bodyCatWin_tCount d⟩ ih

theorem full25Cat_trim18_tCount (read : ConstantBit 3407872 → Bool) (h : Fin 0 → Bool) :
    ((trim 21 fullProgram25Cat).instantiate read h).tCount ≤ 208127465 := by
  unfold fullProgram25Cat program25Cat
  have hprep_nf : ∀ g ∈ Catalyst.prepare 1, largePhase 21 g = false := by decide
  rw [CatAxis.trim18_append, CatAxis.trim18_literals_false _ _ hprep_nf]
  have hro_t : ∀ h' : Fin cursor25Cat → Bool, ((trim 21 readout25Cat).instantiate read h').tCount ≤ 0 := by
    intro h'
    have h1 := trim18_t readout25Cat read h'
    have h2 : (readout25Cat.instantiate read h').tCount = 0 := by
      unfold readout25Cat readoutL25 readoutR25
      rw [castFinish_instantiate]
      apply Readout56.append_t_zero _ _ read
      · intro h0; rw [castFinish_instantiate]; exact Readout5.suffix5_t _ _ _ _ read h0
      · intro h1; rw [castFinish_instantiate]; exact Readout6.suffix6_t _ _ _ _ read h1
    omega
  have h1 := CatAxis.append_tCount_le
    (AndGadget.literals (Catalyst.prepare 1)
      (trim 21 (castFinish (show 0 + axisCount leftWins25Cat + axisCount rightWins25Cat + resetWires.length = cursor25Cat by unfold cursor25Cat; omega)
        (((CatAxis.axisCat 1 leftWins25Cat 0 List.nil).append
          (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)).append
            (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires)))))
    (trim 21 readout25Cat) read h 0 hro_t
  rw [Catalyst.literals_t] at h1
  have hprep_t : ShorECDLP.tCount (Catalyst.prepare 1) = 1 := by decide
  rw [hprep_t] at h1
  have hbody_t : ((trim 21 (castFinish (show 0 + axisCount leftWins25Cat + axisCount rightWins25Cat + resetWires.length = cursor25Cat by unfold cursor25Cat; omega)
      (((CatAxis.axisCat 1 leftWins25Cat 0 List.nil).append
        (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)).append
          (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires)))).instantiate read h).tCount ≤ 208127464 := by
    rw [CatAxis.trim18_castFinish, castFinish_instantiate, CatAxis.trim18_append, CatAxis.trim18_append]
    have hres_t : ∀ h' : Fin (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) → Bool,
        ((trim 21 (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires)).instantiate read h').tCount ≤ 0 := by
      intro h'
      have hrt : ∀ (n start : Nat) (ws : List Wire) (r : ConstantBit n → Bool) (hist : Fin start → Bool),
          ((resetProgram n start ws).instantiate r hist).tCount = 0 := by
        intro n start ws r
        induction ws generalizing start with
        | nil => intro hist; simp [resetProgram, Straight.instantiate, AdaptiveCircuit.tCount]
        | cons w ws ih =>
          intro hist
          simp only [resetProgram, castFinish_instantiate, Straight.instantiate, AdaptiveCircuit.tCount,
            ShorECDLP.tCount, tCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.zero_add, ih, max_self]
      have hle := trim18_t (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires) read h'
      rw [hrt] at hle
      exact hle
    have hLR := CatAxis.append_tCount_le
      ((trim 21 (CatAxis.axisCat 1 leftWins25Cat 0 List.nil)).append
        (trim 21 (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)))
      (trim 21 (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires))
      read h 0 hres_t
    have hR_t : ∀ h' : Fin (0 + axisCount leftWins25Cat) → Bool,
        ((trim 21 (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil)).instantiate read h').tCount ≤
          CatAxis.metadataTrimmedWeight rightTCountMeta25Cat 0 := fun h' => by
      have hax := CatAxis.axisCat_tCount_trim18 1 rightWins25Cat rightTCountMeta25Cat
        right25Cat_tCount_relation (0 + axisCount leftWins25Cat) List.nil read h'
      rwa [List.length_nil] at hax
    have hL := CatAxis.append_tCount_le
      (trim 21 (CatAxis.axisCat 1 leftWins25Cat 0 List.nil))
      (trim 21 (CatAxis.axisCat 1 rightWins25Cat (0 + axisCount leftWins25Cat) List.nil))
      read h _ hR_t
    have hLax := CatAxis.axisCat_tCount_trim18 1 leftWins25Cat leftTCountMeta25Cat
      left25Cat_tCount_relation 0 List.nil read h
    rw [List.length_nil] at hLax
    have hex := exact_trimmed_tCount25Cat
    omega
  omega

theorem source25Cat_cost18 : cost18 rawEntry25Cat.program ≤ 626551 / 1000000000 := by
  have hL := CatAxis.axisCat_cost18_exact 1 leftWins25Cat
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact win25Cat_cost18 _ (Or.inl rfl) start
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact win25Cat_cost18 _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) 0 List.nil
  have hR := CatAxis.axisCat_cost18_exact 1 rightWins25Cat
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact win25Cat_cost18 _ (Or.inr (Or.inl rfl)) start
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact win25Cat_cost18 _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) (0 + axisCount leftWins25Cat) List.nil
  have hlw : (leftWins25Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins25Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h]; simp only [leftMeta25Cat, List.replicate, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl
  have hrw : (rightWins25Cat.map (fun w => w.wires.length)).sum = 206 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins25Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h]; simp only [rightMeta25Cat, List.replicate, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl
  rw [hlw, List.length_nil] at hL
  rw [hrw, List.length_nil] at hR
  have hreset : cost18 (resetProgram 3407872 (0 + axisCount leftWins25Cat + axisCount rightWins25Cat) resetWires) = 0 := by
    apply cost18_zero_of_residue
    have hz : ∀ (n start : Nat) (ws : List Wire), residue (resetProgram n start ws) = 0 := by
      intro n start ws; induction ws generalizing start with
      | nil => simp [resetProgram, residue]
      | cons w ws ih => simpa [resetProgram, residue_cast, residue] using ih (start + 1)
    exact hz _ _ _
  have hro : cost18 readout25Cat = 0 := by
    apply cost18_zero_of_residue
    simp only [readout25Cat, readoutL25, readoutR25, residue_cast, residue_append, Readout5.residue_suffix5, Readout6.residue_suffix6]
  unfold rawEntry25Cat Single.fixedEntry
  dsimp only
  rw [cost18_reindex]
  simp only [fullProgram25Cat, cost18_append, program25Cat]
  rw [CatAxis.cost18_literals _ _ (by decide)]
  simp only [cost18_cast, cost18_append, zero_add, add_zero, hreset, hro, hL, hR]
  exact joint_error18_256_206_tight

theorem source25Cat_cursor_le : rawEntry25Cat.finalCursor ≤ 99000000 := by
  have hfc : rawEntry25Cat.finalCursor = cursor25Cat + 6884 := by
    unfold rawEntry25Cat; rw [Single.fixedEntry_cursor]
  have h1 := first20Cat_count_le
  have h16e460 := cBody16Env460_le
  have h16e465 := cBody16Env465_le
  have h17 := cBody17_le
  have h17e465 := cBody17Env465_le
  have h17e485 := cBody17Env485_le
  have h17e512X := cBody17Env512X_le
  have h17e512Y := cBody17Env512Y_le
  have h17e512J7 := cBody17Env512J7_le
  have h17e512J6 := cBody17Env512J6_le
  have h17e512J5 := cBody17Env512J5_le
  have h17e512J4 := cBody17Env512J4_le
  have h17e512J3 := cBody17Env512J3_le
  have h18e500 := cBody18Env500_le
  have h18e510 := cBody18Env510_le
  have hL := leftWins25Cat_count_eq
  have hR := rightWins25Cat_count_eq
  have hres : resetWires.length ≤ 2000 := by simp [resetWires]
  unfold cursor25Cat at hfc
  omega

/-! ### Part 5: Raw certificate, `trim 21`, specialization, and final `1,604 × 208,145,481` certificate -/

section Cert25
attribute [local irreducible] rawEntry25Cat fullProgram25Cat program25Cat readout25Cat

def rawBounds25Cat : Bounds := ⟨1604, 70000000000000, 99000000⟩

theorem raw_certificate25Cat : Certificate rawLimits25 rawLayout25Cat rawEntry25Cat rawBounds25Cat where
  gateBudget := by
    rw [rawEntry25Cat, Single.fixedEntry_slots]
    exact full25Cat_slots.trans (by unfold rawLimits25 officialLimits; dsimp only; omega)
  recordBudget := source25Cat_cursor_le.trans (by unfold rawLimits25 officialLimits; dsimp only; omega)
  tableBudget := by rw [rawEntry25Cat, Single.fixedEntry_rows]; unfold rawLimits25; exact le_rfl
  candidateBudget := by
    change rawLayout25Cat.trials.length * (2 * (order / 2 ^ 206 + 2)) ≤ 56 * (2 ^ 49 + 2)
    have hl : rawLayout25Cat.trials.length = 14 := by
      simp only [rawLayout25Cat, List.length_map, offsets14_length]
    rw [hl]
    exact SineBoundsTight.decoder_budget14
  wellFormed := by rw [rawEntry25Cat, Single.fixedEntry_wellFormed]; exact full25Cat_wellFormed
  resources := by
    intro Q
    have hs := source25Cat_within.instantiate (readConstant rawEntry25Cat.coefficients.get Q) Fin.elim0
    have hq : (rawEntry25Cat.instantiate Q).qubitCount ≤ 1604 := by
      have ht : (rawEntry25Cat.instantiate Q).wires.dedup.toFinset ⊆ (List.range 1604).toFinset := by
        intro v hv
        exact List.mem_toFinset.mpr (hs (by simpa only [List.mem_toFinset, List.mem_dedup] using hv))
      have hc := (Finset.card_le_card ht).trans (List.toFinset_card_le _)
      rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at hc
      simpa only [AdaptiveCircuit.qubitCount, List.length_range] using hc
    refine ⟨hq, ?_, ?_⟩
    · have ht := Width16Actual.straight_t_bound rawEntry25Cat.program
        (readConstant rawEntry25Cat.coefficients.get Q) Fin.elim0
      have hb : rawEntry25Cat.program.gateSlots ≤ 10000000000000 := by
        rw [rawEntry25Cat, Single.fixedEntry_slots]; exact full25Cat_slots
      exact ht.trans (by change _ ≤ 70000000000000; omega)
    · have hm := source25Cat_cursor_le
      change (rawEntry25Cat.program.instantiate _ _).measurementCount ≤ 99000000
      rw [Straight.measurementCount]; omega
  success := by
    intro Q d hn hd
    exact (by norm_num : (99 / 100 : ℝ) ≤ 1 - (99273566 / 1000000000 : ℝ) ^ 2).trans (strong_success25Cat Q d hn hd)

def entryTrim18 (e : StraightEntry) : StraightEntry where
  coefficients := e.coefficients
  finalCursor := e.finalCursor
  program := trim 21 e.program

theorem trim18_certificate_generic (limits : Limits) (layout : DecodeLayout) (entry : StraightEntry)
    (bounds : Bounds) (ws : List Wire) (cert : Certificate limits layout entry bounds)
    (hs : Within ws entry.program) (hcost : cost18 entry.program ≤ 626551 / 1000000000)
    (hstrong : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      1 - (99273566 / 1000000000 : ℝ) ^ 2 ≤ Instrument.bornMass ((entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState)) :
    Certificate limits layout (entryTrim18 entry) ⟨ws.length, bounds.tModel, entry.finalCursor⟩ where
  gateBudget := (trim18_slots entry.program).trans cert.gateBudget
  recordBudget := cert.recordBudget
  tableBudget := cert.tableBudget
  candidateBudget := cert.candidateBudget
  wellFormed := trim18_wellFormed entry.program cert.wellFormed
  resources := by
    intro Q
    have hsup := (trim18_within entry.program ws hs).instantiate
      (readConstant entry.coefficients.get Q) Fin.elim0
    have hc : (((entryTrim18 entry).instantiate Q).wires.dedup.toFinset).card ≤ ws.length := by
      apply (Finset.card_le_card ?_).trans (List.toFinset_card_le ws)
      intro w hw
      exact List.mem_toFinset.mpr (hsup (by simpa only [List.mem_toFinset, List.mem_dedup] using hw))
    have hqc : ((entryTrim18 entry).instantiate Q).qubitCount ≤ ws.length := by
      rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at hc
      exact hc
    refine ⟨hqc, (trim18_t entry.program _ _).trans (cert.resources Q).2.1, ?_⟩
    have he := (entryTrim18 entry).program.measurementCount
      (readConstant entry.coefficients.get Q) Fin.elim0
    simpa only [Nat.add_zero] using he.le
  success := by
    intro Q d hn hd
    let acc : (Fin entry.finalCursor → Bool) → Bool :=
      fun h => (verifiedCandidate layout Q (List.ofFn h)).isSome
    have h := trim18_expectation_sqrt (readConstant entry.coefficients.get Q) entry.program
      Fin.elim0 (ket zeroBasisState) (fun h => !acc h) cert.wellFormed
    have hA := ComplementLoss.expectation_compl (readConstant entry.coefficients.get Q)
      entry.program Fin.elim0 (ket zeroBasisState) acc cert.wellFormed
    have hB := ComplementLoss.expectation_compl (readConstant entry.coefficients.get Q)
      (trim 21 entry.program) Fin.elim0 (ket zeroBasisState) acc
      (trim18_wellFormed entry.program cert.wellFormed)
    dsimp only [acc] at hA hB h
    rw [expectation_verified, normSq_ket] at hA hB
    rw [normSq_ket, Real.sqrt_one, mul_one] at h
    have hS := hstrong Q d hn hd
    change 1 - (99273566 / 1000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((entry.program.instantiate (readConstant entry.coefficients.get Q) Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) at hS
    have hf : expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome) ≤
        (99273566 / 1000000000 : ℝ) ^ 2 := by linarith
    have hf_sqrt : Real.sqrt (expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤
        99273566 / 1000000000 :=
      (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq (by norm_num))
    have ht_sqrt : Real.sqrt (expectation (readConstant entry.coefficients.get Q) (trim 21 entry.program) Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤ 1 / 10 := by
      linarith
    have ht_fail : expectation (readConstant entry.coefficients.get Q) (trim 21 entry.program) Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome) ≤ 1 / 100 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_sqrt 2
      rw [Real.sq_sqrt (ComplementLoss.expectation_nonneg _ _ _ _ _)] at hsq
      linarith [show ((1 / 10 : ℝ) ^ 2) = 1 / 100 by norm_num]
    change 99 / 100 ≤ Instrument.bornMass
      (((trim 21 entry.program).instantiate (readConstant entry.coefficients.get Q) Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState)
    linarith

theorem trimmed25Cat_coefficients :
    (entryTrim18 rawEntry25Cat).coefficients = List.ofFn coefficientAt25 := by
  unfold entryTrim18 rawEntry25Cat Single.fixedEntry; rfl

theorem trim18_reindex {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    trim 21 (reindexStraight f p) = reindexStraight f (trim 21 p) := by
  induction p with
  | done => rfl
  | measure w p ih => simp only [reindexStraight, trim, ih]
  | recordGate i v g p ih => simp only [reindexStraight, trim]; split_ifs <;> simp [reindexStraight, ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      cases h : largePhase 21 g <;> simp [reindexStraight, reindexGate, trim, h, ih]
    | whenBit r v g =>
      cases h : largePhase 21 g <;> simp [reindexStraight, reindexGate, trim, h, ih]

private theorem trim18_fixedEntry_tCount {n e : Nat} (coeffs : Fin n → PointCoeff)
    (p : Straight n 0 e) (Q : Point) (B : Nat)
    (hp : ∀ read, ((trim 21 p).instantiate read Fin.elim0).tCount ≤ B) :
    ((entryTrim18 (Single.fixedEntry coeffs p)).instantiate Q).tCount ≤ B := by
  change ((trim 21 (Single.fixedEntry coeffs p).program).instantiate _ Fin.elim0).tCount ≤ B
  unfold Single.fixedEntry
  dsimp only
  rw [trim18_reindex, reindexStraight_instantiate]
  exact hp _

theorem trimmed25Cat_tCount (Q : Point) :
    ((entryTrim18 rawEntry25Cat).instantiate Q).tCount ≤ 208127465 := by
  rw [rawEntry25Cat]
  exact trim18_fixedEntry_tCount coefficientAt25 fullProgram25Cat Q 208127465
    (fun r => full25Cat_trim18_tCount r Fin.elim0)

theorem trim18_certificate25Cat :
    Certificate rawLimits25 rawLayout25Cat (entryTrim18 rawEntry25Cat) ⟨1604, 208127465, 99000000⟩ := by
  have hbase := trim18_certificate_generic rawLimits25 rawLayout25Cat rawEntry25Cat rawBounds25Cat
    (List.range 1604) raw_certificate25Cat source25Cat_within source25Cat_cost18 strong_success25Cat
  refine ⟨hbase.gateBudget, hbase.recordBudget, hbase.tableBudget, hbase.candidateBudget,
    hbase.wellFormed, ?_, hbase.success⟩
  intro Q
  have hq : ((entryTrim18 rawEntry25Cat).instantiate Q).qubitCount ≤ 1604 := by
    simpa only [List.length_range] using (hbase.resources Q).1
  have hm : ((entryTrim18 rawEntry25Cat).instantiate Q).measurementCount ≤ 99000000 :=
    (hbase.resources Q).2.2.trans source25Cat_cursor_le
  exact ⟨hq, trimmed25Cat_tCount Q, hm⟩

end Cert25

end
end ShorECDLP.Entrant.Schedule25

namespace ShorECDLP.Entrant.Schedule25Actual
open Quantum Challenge Secp256k1 AndGadget WEXCredit ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Schedule25 Trim18
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.ofFn Single.axis Single.fixedEntry
  GenericW.compiledProgramW GenericW.compiledProgramFnW
  GenericW.compiledProgram16 GenericW.compiledProgram17 GenericW.compiledProgram18
  GenericW.compiledProgramEnv460_16 GenericW.compiledProgramEnv465_16 GenericW.compiledProgramEnv465_17
  GenericW.compiledProgramEnv485_17 GenericW.compiledProgramEnv500_18 GenericW.compiledProgramEnv510_18
  GenericW.compiledProgramEnv512X_17 GenericW.compiledProgramEnv512Y_17 GenericW.compiledProgramEnv512J7_17 GenericW.compiledProgramEnv512J6_17 GenericW.compiledProgramEnv512J5_17 GenericW.compiledProgramEnv512J4_17 GenericW.compiledProgramEnv512J3_17
  GenericW.arithSpecFull GenericW.arithSpecEnv460 GenericW.arithSpecEnv465
  GenericW.arithSpecEnv485 GenericW.arithSpecEnv500 GenericW.arithSpecEnv510 GenericW.arithSpecEnv512X GenericW.arithSpecEnv512Y GenericW.arithSpecEnv512J7 GenericW.arithSpecEnv512J6 GenericW.arithSpecEnv512J5 GenericW.arithSpecEnv512J4 GenericW.arithSpecEnv512J3
  GenericW.fixupSpec16 GenericW.fixupSpec17 GenericW.fixupSpec18
  GenericW.compiledFixup16 GenericW.compiledFixup9 GenericW.rawFixup16 GenericW.rawFixup9
  GenericW.compact1608 GenericW.compact1607Low Readout5.suffix5 Readout6.suffix6
  LocalFour.compileLower CatAxis.axisCat
  Schedule25.rawEntry25Cat Schedule25.fullProgram25Cat Schedule25.program25Cat Schedule25.readout25Cat
  Schedule25.entryTrim18 Schedule25.rawLayout25Cat Schedule25.specializeEntry25
  ConditionalCatalyst.compile

def entry : StraightEntry :=
  specializeEntry25 (entryTrim18 rawEntry25Cat) trimmed25Cat_coefficients

def layout : DecodeLayout := rawLayout25Cat

def bounds : Bounds := ⟨1604, 208127465, 99000000⟩

theorem certificate : Certificate officialLimits layout entry bounds :=
  specializeEntry25_certificate (entryTrim18 rawEntry25Cat) trimmed25Cat_coefficients
    rawLayout25Cat bounds trim18_certificate25Cat

end
end ShorECDLP.Entrant.Schedule25Actual
end

/-! ### Consolidated from `Main.lean` -/
section
-- Entrant/Main.lean
section
namespace ShorECDLP.Entrant
open Challenge
noncomputable section
def bounds : Bounds := ⟨1604, 208127465, 99000000⟩
def entry : StraightEntry := Schedule25Actual.entry
def layout : DecodeLayout := Schedule25Actual.layout
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem certificate : Certificate officialLimits layout entry bounds :=
  Schedule25Actual.certificate
end
end ShorECDLP.Entrant
end
end
