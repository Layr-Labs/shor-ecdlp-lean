import ShorECDLP.Submission.Entrant.First20Signed
import ShorECDLP.Submission.Entrant.CornerWire

set_option Elab.async false

section MainPreSection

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

/-! ### Cutoff-26 affine phase trimming (`Trim26`: `16×–32×` smaller `cost26 ≤ 19,160e-9`) -/

def charge26 : Gate → ℝ
  | .P _ k _ => if 26 < k then (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) else 0
  | _ => 0

def cost26 {n s e} : Straight n s e → ℝ
  | .done => 0
  | .gate (.literal g) p => charge26 g + cost26 p
  | .gate (.whenBit _ _ g) p => charge26 g + cost26 p
  | .recordGate _ _ g p => charge26 g + cost26 p
  | .measure _ p => cost26 p

theorem charge26_nonneg (g : Gate) : 0 ≤ charge26 g := by
  cases g <;> simp only [charge26] <;> positivity

theorem cost26_nonneg {n s e} (p : Straight n s e) : 0 ≤ cost26 p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> exact add_nonneg (charge26_nonneg _) ih
  | recordGate i v g p ih => exact add_nonneg (charge26_nonneg _) ih
  | measure w p ih => exact ih

theorem charge26_false (g : Gate) (h : largePhase 26 g = false) : charge26 g = 0 := by
  cases g <;> simp_all [largePhase, charge26]

theorem largePhase26_false_of_21 (g : Gate) (h : largePhase 21 g = false) : largePhase 26 g = false := by
  cases g <;> simp_all [largePhase] <;> omega

theorem removed26_zero_of_21 {n s e} (p : Straight n s e) (h : removed 21 p = 0) : removed 26 p = 0 := by
  induction p with
  | done => rfl
  | measure _ p ih => exact ih h
  | recordGate _ _ g p ih =>
    simp only [removed] at h ⊢
    have hg : largePhase 21 g = false := by cases h1 : largePhase 21 g <;> simp_all
    rw [largePhase26_false_of_21 g hg]; simp only [Bool.toNat_false, zero_add]; exact ih (by omega)
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [removed] at h ⊢
      have hg : largePhase 21 g = false := by cases h1 : largePhase 21 g <;> simp_all
      rw [largePhase26_false_of_21 g hg]; simp only [Bool.toNat_false, zero_add]; exact ih (by omega)
    | whenBit _ _ g =>
      simp only [removed] at h ⊢
      have hg : largePhase 21 g = false := by cases h1 : largePhase 21 g <;> simp_all
      rw [largePhase26_false_of_21 g hg]; simp only [Bool.toNat_false, zero_add]; exact ih (by omega)

theorem cost26_zero_of_removed26 {n s e} (p : Straight n s e) (h : removed 26 p = 0) : cost26 p = 0 := by
  induction p with
  | done => rfl
  | measure _ p ih => exact ih h
  | recordGate _ _ g p ih =>
    simp only [removed] at h
    have hg : largePhase 26 g = false := by cases h1 : largePhase 26 g <;> simp_all
    simp only [cost26, charge26_false g hg, zero_add]; exact ih (by omega)
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [removed] at h
      have hg : largePhase 26 g = false := by cases h1 : largePhase 26 g <;> simp_all
      simp only [cost26, charge26_false g hg, zero_add]; exact ih (by omega)
    | whenBit _ _ g =>
      simp only [removed] at h
      have hg : largePhase 26 g = false := by cases h1 : largePhase 26 g <;> simp_all
      simp only [cost26, charge26_false g hg, zero_add]; exact ih (by omega)

theorem cost26_zero_of_removed21 {n s e} (p : Straight n s e) (h : removed 21 p = 0) : cost26 p = 0 :=
  cost26_zero_of_removed26 p (removed26_zero_of_21 p h)

def potential26 (k : Nat) : ℝ := (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ (max 27 k)
def unit26 : ℝ := (6283186 / 1000000 : ℝ) / 2 ^ 27

theorem cost26_zero_of_residue {n s e} (p : Straight n s e) (h : residue p = 0) : cost26 p = 0 := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih h
  | recordGate i v g p ih =>
    have ht : residue p = 0 := by simp only [residue] at h; omega
    have hg : charge26 g = 0 := by cases g <;> simp_all [residue, tCost, charge26]
    simp [cost26, hg, ih ht]
  | gate g p ih =>
    have ht : residue p = 0 := by cases g <;> simp only [residue] at h <;> omega
    cases g with
    | literal g =>
      have hg : charge26 g = 0 := by cases g <;> simp_all [residue, primitivePhaseCost, charge26]
      simp [cost26, hg, ih ht]
    | whenBit r v g =>
      have hg : charge26 g = 0 := by cases g <;> simp_all [residue, tCost, charge26]
      simp [cost26, hg, ih ht]

theorem cost26_append {n s m e} (p : Straight n s m) (q : Straight n m e) :
    cost26 (p.append q) = cost26 p + cost26 q := by
  induction p with
  | done => simp [Straight.append, cost26]
  | gate g p ih => cases g <;> simp [Straight.append, cost26, ih, add_assoc]
  | recordGate => simp_all [Straight.append, cost26, add_assoc]
  | measure => simp_all [Straight.append, cost26]

theorem cost26_cast {n s e f} (p : Straight n s e) (h : e = f) : cost26 (castFinish h p) = cost26 p := by
  subst f; rfl

theorem cost26_prepare {n s e} (ws : List Wire) (p : Straight n s e) :
    cost26 (prepareOuterBank ws p) = cost26 p := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [prepareOuterBank, cost26, charge26] using ih

theorem cost26_reindex {n m s e} (p : Straight n s e) (f : Fin n → Fin m) :
    cost26 (reindexStraight f p) = cost26 p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp_all [reindexStraight, reindexGate, cost26]
  | recordGate => simp_all [reindexStraight, cost26]
  | measure => simp_all [reindexStraight, cost26]

theorem charge26_balance (dir : PhaseDir) (w : Wire) (k : Nat) :
    charge26 (.P dir k w) + potential26 (k + 1) = potential26 k := by
  by_cases hk : 26 < k
  · have h1 : max 27 k = k := max_eq_right (by omega)
    have h2 : max 27 (k + 1) = k + 1 := max_eq_right (by omega)
    simp only [charge26, hk, if_true, potential26, h1, h2, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  · have h1 : max 27 k = 27 := max_eq_left (by omega)
    have h2 : max 27 (k + 1) = 27 := max_eq_left (by omega)
    simp [charge26, hk, potential26, h1, h2]

theorem cost26_feedback_balance {n s e} (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (p : Straight n s e) :
    cost26 (feedbackProgram dir w indices k p) + potential26 (k + indices.length) =
      potential26 k + cost26 p := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram, add_comm]
  | cons i is ih =>
    have hi := ih (k + 1)
    have hc := charge26_balance dir w k
    have he : k + (i :: is).length = (k + 1) + is.length := by simp; omega
    simp only [feedbackProgram, cost26, he]
    linarith

def account26 : Nat → Nat → ℝ
  | 0, _ => 0
  | n + 1, p => unit26 - potential26 (p + 2) + account26 n (p + 1)

theorem account26_append (a b p : Nat) :
    account26 (a + b) p = account26 a p + account26 b (p + a) := by
  induction a generalizing p with
  | zero => simp [account26]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [account26, ih]
    have he : p + (a + 1) = (p + 1) + a := by omega
    rw [he]; ring

theorem cost26_fourier_exact (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    cost26 (fourierProgram n dir ws start prior) = account26 ws.length prior.length := by
  induction ws generalizing start with
  | nil => simp [fourierProgram, cost26, account26]
  | cons w ws ih =>
    simp only [fourierProgram, cost26_cast]
    have hi := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
    have hf := cost26_feedback_balance dir w prior 2 (.measure w
      (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))
    have he : potential26 2 = unit26 := by norm_num [potential26, unit26]
    simp only [cost26, hi, he, List.length_cons, List.length_map] at hf hi
    rw [List.length_cons, account26]
    have hn : 2 + prior.length = prior.length + 2 := by omega
    rw [hn] at hf
    linarith

theorem potential26_half (k : Nat) (hk : 27 ≤ k) :
    2 * potential26 (k + 1) = potential26 k := by
  have h1 : max 27 k = k := max_eq_right hk
  have h2 : max 27 (k + 1) = k + 1 := max_eq_right (by omega)
  simp only [potential26, h1, h2, pow_succ]; ring

theorem account26_geometric (n p : Nat) (hp : 25 ≤ p) :
    account26 n p + 2 * potential26 (p + 2) = (n : ℝ) * unit26 + 2 * potential26 (p + n + 2) := by
  induction n generalizing p with
  | zero => simp [account26]
  | succ n ih =>
    have hi := ih (p + 1) (by omega)
    have hh := potential26_half (p + 2) (by omega)
    have he : p + 2 + 1 = p + 1 + 2 := by omega
    rw [he] at hh
    have he2 : p + (n + 1) + 2 = (p + 1) + n + 2 := by omega
    simp only [account26, Nat.cast_add, Nat.cast_one, he2]
    linarith

theorem dropped_sqrt26 {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (g : Gate) (hg : largePhase 26 g = true) :
    Real.sqrt (expectation read p history psi accept) ≤
      Real.sqrt (expectation read p history (applyGate g psi) accept) +
        charge26 g * Real.sqrt (normSq psi) := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hc : charge26 (.P dir k t) = (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) := by
      simp [charge26, hg]
    have ha : (phaseAngle dir k / 2) ^ 2 ≤ (charge26 (.P dir k t)) ^ 2 := by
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
    have hdiff : normSq (psi - phi) ≤ (charge26 (.P dir k t)) ^ 2 * normSq psi := by
      have hneg : psi - phi = -(phi - psi) := by abel
      rw [hneg, normSq_neg]
      exact (phase_centered_mass dir k t psi).trans (mul_le_mul_of_nonneg_right ha (mass_nonneg psi))
    have hsplit : psi = phi + (psi - phi) := by abel
    have hadd := expectation_sqrt_add read p history phi (psi - phi) accept
    rw [← hsplit, hphi] at hadd
    have hrem : Real.sqrt (expectation read p history (psi - phi) accept) ≤
        charge26 (.P dir k t) * Real.sqrt (normSq psi) := by
      have hle := (expectation_le_mass read p history (psi - phi) accept hp).trans hdiff
      have hs := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (charge26_nonneg _)] at hs
      exact hs
    linarith

theorem trim26_expectation_sqrt {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    Real.sqrt (expectation read (trim 26 p) history psi accept) ≤
      Real.sqrt (expectation read p history psi accept) + cost26 p * Real.sqrt (normSq psi) := by
  induction p generalizing psi with
  | done => simp [trim, cost26, expectation]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    have hc := cost26_nonneg p
    set E0' := expectation read (trim 26 p) (Fin.lastCases false history) (xResetKraus w false psi) accept
    set E1' := expectation read (trim 26 p) (Fin.lastCases true history) (xResetKraus w true psi) accept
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
    have hsq0 : E0' ≤ (Real.sqrt E0 + cost26 p * Real.sqrt M0) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
      rwa [Real.sq_sqrt hE0'] at this
    have hsq1 : E1' ≤ (Real.sqrt E1 + cost26 p * Real.sqrt M1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt hE1'] at this
    simp only [trim, cost26, expectation]
    have hsum : Real.sqrt (E0' + E1') ≤
        Real.sqrt ((Real.sqrt E0 + cost26 p * Real.sqrt M0) ^ 2 + (Real.sqrt E1 + cost26 p * Real.sqrt M1) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add hsq0 hsq1)
    have hmink := sqrt_sum_sq_add_two (Real.sqrt E0) (Real.sqrt E1)
      (cost26 p * Real.sqrt M0) (cost26 p * Real.sqrt M1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) (by positivity)
    have heq1 : Real.sqrt E0 ^ 2 + Real.sqrt E1 ^ 2 = E0 + E1 := by
      rw [Real.sq_sqrt hE0, Real.sq_sqrt hE1]
    have heq2 : Real.sqrt ((cost26 p * Real.sqrt M0) ^ 2 + (cost26 p * Real.sqrt M1) ^ 2) =
        cost26 p * Real.sqrt (normSq psi) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt hM1, ← mul_add, hm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    rw [heq1, heq2] at hmink
    exact hsum.trans hmink
  | recordGate i v g p ih =>
    by_cases hg : largePhase 26 g = true
    · have hi := ih history psi accept hp.2
      have hs := dropped_sqrt26 read p history psi accept hp.2 g hg
      have hc := charge26_nonneg g
      simp only [trim, hg, if_true, cost26, expectation]
      by_cases hr : history i = v
      · simp only [hr, if_true, run_singleton]; linarith
      · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
        have : 0 ≤ charge26 g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
        linarith
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
      have hz := charge26_false g hgf
      have hi := ih history (Quantum.run (if history i = v then [g] else []) psi) accept hp.2
      have hn : normSq (Quantum.run (if history i = v then [g] else []) psi) = normSq psi := by
        apply normSq_run
        split_ifs
        · simpa [CircuitWellFormed] using hp.1
        · simp [CircuitWellFormed]
      rw [hn] at hi
      simpa only [trim, hgf, Bool.false_eq_true, if_false, cost26, hz, zero_add, expectation] using hi
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 26 g = true
      · have hi := ih history psi accept hp.2
        have hs := dropped_sqrt26 read p history psi accept hp.2 g hg
        simp only [trim, hg, if_true, cost26, expectation, TemplateGate.instantiate, run_singleton]
        linarith
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge26_false g hgf
        have hi := ih history (Quantum.run [g] psi) accept hp.2
        have hn : normSq (Quantum.run [g] psi) = normSq psi := by
          apply normSq_run; simpa [CircuitWellFormed] using hp.1
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost26, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · have hi := ih history psi accept hp.2
        have hs := dropped_sqrt26 read p history psi accept hp.2 g hg
        have hc := charge26_nonneg g
        simp only [trim, hg, if_true, cost26, expectation, TemplateGate.instantiate]
        by_cases hr : read r = v
        · simp only [hr, if_true, run_singleton]; linarith
        · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
          have : 0 ≤ charge26 g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
          linarith
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge26_false g hgf
        have hi := ih history (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) accept hp.2
        have hn : normSq (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) = normSq psi :=
          normSq_template read (.whenBit r v g) hp.1 psi
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost26, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi

def droppedSlots26 : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, prior => (prior - 25) + droppedSlots26 width (prior + 1)

theorem removed26_cast {n s e f} (p : Straight n s e) (h : e = f) :
    removed 26 (castFinish h p) = removed 26 p := by subst f; rfl

theorem removed26_feedback {n s e} (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (p : Straight n s e) :
    removed 26 (feedbackProgram dir w indices k p) =
      (indices.length - min indices.length (27 - k)) + removed 26 p := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, removed, largePhase, ih, List.length_cons]
    by_cases hk : 26 < k
    · simp only [hk, decide_true, Bool.toNat_true]; omega
    · simp only [hk, decide_false, Bool.toNat_false]; omega

theorem removed_fourier26 (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    removed 26 (fourierProgram n dir ws start prior) = droppedSlots26 ws.length prior.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp [fourierProgram, removed26_cast, removed26_feedback, removed, ih, droppedSlots26]; omega

theorem dropped_weight26 (g : Gate) (hg : largePhase 26 g = true) :
    ConditionalCatalyst.weightedGate g = 1 ∧ ConditionalCatalyst.weightedLiteral g = 1 := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hk : k ≠ 2 := by omega
    simp [ConditionalCatalyst.weightedGate, ConditionalCatalyst.weightedLiteral,
      ConditionalCatalyst.phaseTwoGate_P, hk, tCost]

theorem trim26_t {n s e} (p : Straight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((trim 26 p).instantiate read history).tCount ≤ (p.instantiate read history).tCount := by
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

theorem trim26_slots {n s e} (p : Straight n s e) : (trim 26 p).gateSlots ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
    | whenBit r v g => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | recordGate i v g p ih => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | measure w p ih => exact ih

theorem trim26_wellFormed {n s e} (p : Straight n s e) (hp : p.WellFormed) :
    (trim 26 p).WellFormed := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
    | whenBit r v g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | recordGate i v g p ih => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | measure w p ih => exact ih hp

theorem trim26_within {n s e} (p : Straight n s e) (ws : List Wire) (hp : Within ws p) :
    Within ws (trim 26 p) := by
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

end
end ShorECDLP.Entrant.SineBoundsTight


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

/-! ### Cutoff-26 `CatAxis` lemmas -/

theorem cost26_literals {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, largePhase 26 g = false) :
    cost26 (AndGadget.literals gs p) = cost26 p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change charge26 g + cost26 (AndGadget.literals gs p) = cost26 p
    rw [charge26_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem cost26_whenLiterals {n s e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 26 g = false) :
    cost26 (ConditionalCatalyst.whenLiterals r v gs p) = cost26 p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change charge26 g + cost26 (ConditionalCatalyst.whenLiterals r v gs p) = cost26 p
    rw [charge26_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem cost26_recordLiterals {n s e : Nat} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 26 g = false) :
    cost26 (ConditionalCatalyst.recordLiterals i v gs p) = cost26 p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change charge26 g + cost26 (ConditionalCatalyst.recordLiterals i v gs p) = cost26 p
    rw [charge26_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

private theorem replacement_largePhase26_false (y : Wire) (g : Gate) (hg : largePhase 26 g = false) :
    ∀ x ∈ ConditionalCatalyst.replacement y g, largePhase 26 x = false := by
  intro x hx
  unfold ConditionalCatalyst.replacement at hx
  split at hx
  · simp [Catalyst.kick, controlledZ, largePhase] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · simp [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint, Gate.adjoint, largePhase] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hx; subst hx; exact hg

private theorem replacement_of_largePhase26_true (y : Wire) (g : Gate) (hg : largePhase 26 g = true) :
    ConditionalCatalyst.replacement y g = [g] := by
  cases g with
  | P d k t =>
    simp only [largePhase, decide_eq_true_eq] at hg
    have hk : k ≠ 2 := by omega
    unfold ConditionalCatalyst.replacement
    split <;> simp_all
  | _ => simp [largePhase] at hg

theorem cost26_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    cost26 (ConditionalCatalyst.compile y p) = cost26 p := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih
  | recordGate i v g p ih =>
    by_cases hg : largePhase 26 g = true
    · simp only [ConditionalCatalyst.compile, replacement_of_largePhase26_true y g hg,
        ConditionalCatalyst.recordLiterals, cost26, ih]
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, cost26, charge26_false g hgf, zero_add]
      rw [cost26_recordLiterals i v _ _ (replacement_largePhase26_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 26 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase26_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, cost26, ih]
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, cost26, charge26_false g hgf, zero_add]
        rw [cost26_literals _ _ (replacement_largePhase26_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase26_true y g hg,
          ConditionalCatalyst.whenLiterals, cost26, ih]
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, cost26, charge26_false g hgf, zero_add]
        rw [cost26_whenLiterals r v _ _ (replacement_largePhase26_false y g hgf), ih]

theorem trim26_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    trim 26 (p.append q) = (trim 26 p).append (trim 26 q) := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
    | whenBit r v g => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
  | recordGate i v g p ih => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
  | measure w p ih => simp only [Straight.append, trim, ih]

theorem trim26_castFinish {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    trim 26 (castFinish h p) = castFinish h (trim 26 p) := by
  subst f; rfl

theorem trim26_prepareOuterBank {n s e : Nat} (ws : List Wire) (p : Straight n s e) :
    trim 26 (prepareOuterBank ws p) = prepareOuterBank ws (trim 26 p) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change trim 26 (.gate (.literal (.H w)) (prepareOuterBank ws p)) =
      .gate (.literal (.H w)) (prepareOuterBank ws (trim 26 p))
    simp [trim, largePhase, ih]

theorem trim26_literals_false {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, largePhase 26 g = false) :
    trim 26 (AndGadget.literals gs p) = AndGadget.literals gs (trim 26 p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change trim 26 (.gate (.literal g) (AndGadget.literals gs p)) =
      .gate (.literal g) (AndGadget.literals gs (trim 26 p))
    simp only [trim, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trim26_whenLiterals_false {n s e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 26 g = false) :
    trim 26 (ConditionalCatalyst.whenLiterals r v gs p) =
      ConditionalCatalyst.whenLiterals r v gs (trim 26 p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, trim, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trim26_recordLiterals_false {n s e : Nat} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, largePhase 26 g = false) :
    trim 26 (ConditionalCatalyst.recordLiterals i v gs p) =
      ConditionalCatalyst.recordLiterals i v gs (trim 26 p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, trim, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trim26_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    trim 26 (ConditionalCatalyst.compile y p) = ConditionalCatalyst.compile y (trim 26 p) := by
  induction p with
  | done => rfl
  | measure w p ih => simp only [ConditionalCatalyst.compile, trim, ih]
  | recordGate i v g p ih =>
    by_cases hg : largePhase 26 g = true
    · simp only [ConditionalCatalyst.compile, replacement_of_largePhase26_true y g hg,
        ConditionalCatalyst.recordLiterals, trim, hg, ↓reduceIte, ih]
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, trim, hgf, Bool.false_eq_true, ↓reduceIte]
      rw [trim26_recordLiterals_false i v _ _ (replacement_largePhase26_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 26 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase26_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, trim, hg, ↓reduceIte, ih]
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, trim, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [trim26_literals_false _ _ (replacement_largePhase26_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · simp only [ConditionalCatalyst.compile, replacement_of_largePhase26_true y g hg,
          ConditionalCatalyst.whenLiterals, trim, hg, ↓reduceIte, ih]
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, trim, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [trim26_whenLiterals_false r v _ _ (replacement_largePhase26_false y g hgf), ih]

theorem weight7_trim26 {n s e : Nat} (p : Straight n s e) :
    ConditionalCatalyst.weight7 (trim 26 p) + removed 26 p = ConditionalCatalyst.weight7 p := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih
  | recordGate i v g p ih =>
    by_cases hg : largePhase 26 g = true
    · have hw := (Trim18.dropped_weight26 g hg).1
      simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight7, hw]; omega
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
      simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
        ConditionalCatalyst.weight7]; omega
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 26 g = true
      · have hw := (Trim18.dropped_weight26 g hg).1
        simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight7, hw]; omega
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
          ConditionalCatalyst.weight7]; omega
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · have hw := (Trim18.dropped_weight26 g hg).1
        simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight7, hw]; omega
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
          ConditionalCatalyst.weight7]; omega

theorem tCount_trim26_compile_fourier (y : Wire) (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((trim 26 (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior))).instantiate read h).tCount ≤
      fourierWeight ws.length prior.length - droppedSlots26 ws.length prior.length := by
  rw [trim26_compile]
  have ht := ConditionalCatalyst.compile_t y (trim 26 (fourierProgram n dir ws start prior)) read h
  have hw := weight7_trim26 (fourierProgram n dir ws start prior)
  rw [weight7_fourierProgram, removed_fourier26] at hw
  omega

def metadataTrimmedWeight26 : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (cost, width) :: rest, prior =>
      cost + (fourierWeight width prior - droppedSlots26 width prior) +
        metadataTrimmedWeight26 rest (prior + width)

theorem axisCat_tCount_trim26 {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (spec : List (Nat × Nat))
    (hrel : List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1) ws spec)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((trim 26 (axisCat y ws start prior)).instantiate read h).tCount ≤
      metadataTrimmedWeight26 spec prior.length := by
  induction ws generalizing spec start with
  | nil =>
    cases hrel
    simp [axisCat, trim, Straight.instantiate, AdaptiveCircuit.tCount, metadataTrimmedWeight26]
  | cons w ws ih =>
    cases hrel with
    | cons hhd htl =>
      rename_i k rest
      simp only [axisCat, trim26_castFinish, castFinish_instantiate, trim26_append,
        trim26_prepareOuterBank, metadataTrimmedWeight26]
      have htail : ∀ h' : Fin (start + w.count + w.wires.length) → Bool,
          ((trim 26 (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior))).instantiate read h').tCount ≤
            metadataTrimmedWeight26 rest (prior.length + k.2) := by
        intro h'
        have := ih rest htl (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior) h'
        rw [nextPrior_length] at this
        exact this.trans (le_of_eq (congrArg (fun m => metadataTrimmedWeight26 rest (prior.length + m)) hhd.1))
      have hmid : ∀ h' : Fin (start + w.count) → Bool,
          (((castFinish (by simp) (trim 26 (ConditionalCatalyst.compile y
              (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))))).append
            (trim 26 (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior)))).instantiate read h').tCount ≤
            (fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length) +
              metadataTrimmedWeight26 rest (prior.length + k.2) := by
        intro h'
        have h1 := append_tCount_le
          (castFinish (by simp) (trim 26 (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))))
          _ read h' _ htail
        rw [castFinish_instantiate] at h1
        have hf := tCount_trim26_compile_fourier y n .inverse w.wires (start + w.count) (bankPrior w.count prior) read h'
        rw [bankPrior_length] at hf
        have hf' : ((trim 26 (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))).instantiate read h').tCount ≤
            fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length :=
          hf.trans (le_of_eq (congrArg (fun m => fourierWeight m prior.length - droppedSlots26 m prior.length) hhd.1))
        omega
      have h1 := append_tCount_le (prepareOuterBank w.wires.reverse (trim 26 (w.program start))) _ read h _ hmid
      rw [prepareOuterBank_tCount] at h1
      have hw := (trim26_t (w.program start) read h).trans (hhd.2 start read h)
      omega

theorem axisCat_cost26_exact {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hz : ∀ w ∈ ws, ∀ start, cost26 (w.program start) = 0)
    (start : Nat) (prior : List (Fin start)) :
    cost26 (axisCat y ws start prior) =
      account26 ((ws.map (fun w => w.wires.length)).sum) prior.length := by
  induction ws generalizing start with
  | nil => simp [axisCat, cost26, account26]
  | cons w ws ih =>
    simp only [axisCat, cost26_cast, cost26_append, cost26_prepare, cost26_compile]
    rw [hz w List.mem_cons_self start, zero_add]
    have hf := cost26_fourier_exact n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hi := ih (fun v hv s => hz v (List.mem_cons_of_mem w hv) s)
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    rw [hf, hi]
    simp only [bankPrior, nextPrior, List.length_append, List.length_reverse, List.length_ofFn,
      List.length_map, List.map_cons, List.sum_cons, account26_append]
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
end

/-! ## Section 1–5 (`Window3Pi32`) -/

section MergePart_Window3Pi32
namespace ShorECDLP.Entrant.Window3Pi32
open Classical Quantum Secp256k1 Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open Quantum.PhaseEstimation Quantum.OrderFinding Single Single.Distribution
open ShorECDLP.Entrant.SineCircuit ShorECDLP.Entrant.SineBounds ShorECDLP.Entrant.SineBoundsTight
open ShorECDLP.Entrant.WindowMassSharpProof ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open Finset
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. Angle `3π/32`, Weights, and Generalized `h`-Bit Circuit (`h ≥ 3`) -/

/-- Optimal 2-mode odd-sine mixing angle `α = 11π / 128`. -/
def alpha3 : ℝ := 11 * Real.pi / 128

/-- Constant unit global phase carried by `sineFromPlus3Pi32H`. -/
def win3GPhase : ℂ := Complex.I * Complex.exp (Complex.I * (alpha3 : ℂ))

theorem win3GPhase_normSq : Complex.normSq win3GPhase = 1 := by
  unfold win3GPhase
  rw [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_eq_norm_sq,
    show Complex.I * (alpha3 : ℂ) = (alpha3 : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem cos_sin_pi32_d9 :
    ((995184726 / 1000000000 : ℝ) ≤ Real.cos (Real.pi / 32) ∧
     Real.cos (Real.pi / 32) ≤ 995184727 / 1000000000) ∧
    ((98017138 / 1000000000 : ℝ) ≤ Real.sin (Real.pi / 32) ∧
     Real.sin (Real.pi / 32) ≤ 98017142 / 1000000000) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc4_eq : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq2_lo : (1414213562 / 1000000000 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 ≤ 1414213563 / 1000000000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc4_lo : (707106781 / 1000000000 : ℝ) ≤ Real.cos (Real.pi / 4) := by linarith
  have hc4_hi : Real.cos (Real.pi / 4) ≤ 707106782 / 1000000000 := by linarith
  have hhalf : ∀ x : ℝ, 2 * Real.cos x ^ 2 = 1 + Real.cos (2 * x) := fun x => by
    have := Real.cos_two_mul x; linarith
  have hc8_nn : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc8_sq : 2 * Real.cos (Real.pi / 8) ^ 2 = 1 + Real.cos (Real.pi / 4) := by
    simpa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using hhalf (Real.pi / 8)
  have hc8_lo : (923879532 / 1000000000 : ℝ) ≤ Real.cos (Real.pi / 8) := by nlinarith only [hc8_nn, hc8_sq, hc4_lo]
  have hc8_hi : Real.cos (Real.pi / 8) ≤ 923879533 / 1000000000 := by nlinarith only [hc8_nn, hc8_sq, hc4_hi]
  have hc16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc16_sq : 2 * Real.cos (Real.pi / 16) ^ 2 = 1 + Real.cos (Real.pi / 8) := by
    simpa [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] using hhalf (Real.pi / 16)
  have hc16_lo : (980785280 / 1000000000 : ℝ) ≤ Real.cos (Real.pi / 16) := by nlinarith only [hc16_nn, hc16_sq, hc8_lo]
  have hc16_hi : Real.cos (Real.pi / 16) ≤ 980785281 / 1000000000 := by nlinarith only [hc16_nn, hc16_sq, hc8_hi]
  have hc32_nn : 0 ≤ Real.cos (Real.pi / 32) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc32_sq : 2 * Real.cos (Real.pi / 32) ^ 2 = 1 + Real.cos (Real.pi / 16) := by
    simpa [show 2 * (Real.pi / 32) = Real.pi / 16 by ring] using hhalf (Real.pi / 32)
  have hs32_nn : 0 ≤ Real.sin (Real.pi / 32) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs32_sq : 2 * Real.sin (Real.pi / 32) ^ 2 = 1 - Real.cos (Real.pi / 16) := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 32); linarith
  exact ⟨⟨by nlinarith only [hc32_nn, hc32_sq, hc16_lo], by nlinarith only [hc32_nn, hc32_sq, hc16_hi]⟩,
    ⟨by nlinarith only [hs32_nn, hs32_sq, hc16_hi], by nlinarith only [hs32_nn, hs32_sq, hc16_lo]⟩⟩

private theorem cos_sin_pi128_d9 :
    ((999698818 / 1000000000 : ℝ) ≤ Real.cos (Real.pi / 128) ∧
     Real.cos (Real.pi / 128) ≤ 999698819 / 1000000000) ∧
    ((24541220 / 1000000000 : ℝ) ≤ Real.sin (Real.pi / 128) ∧
     Real.sin (Real.pi / 128) ≤ 24541231 / 1000000000) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc32 := cos_sin_pi32_d9.1
  have hhalf : ∀ x : ℝ, 2 * Real.cos x ^ 2 = 1 + Real.cos (2 * x) := fun x => by
    have := Real.cos_two_mul x; linarith
  have hc64_nn : 0 ≤ Real.cos (Real.pi / 64) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc64_sq : 2 * Real.cos (Real.pi / 64) ^ 2 = 1 + Real.cos (Real.pi / 32) := by
    simpa [show 2 * (Real.pi / 64) = Real.pi / 32 by ring] using hhalf (Real.pi / 64)
  have hc64_lo : (998795456 / 1000000000 : ℝ) ≤ Real.cos (Real.pi / 64) := by nlinarith only [hc64_nn, hc64_sq, hc32.1]
  have hc64_hi : Real.cos (Real.pi / 64) ≤ 998795457 / 1000000000 := by nlinarith only [hc64_nn, hc64_sq, hc32.2]
  have hc128_nn : 0 ≤ Real.cos (Real.pi / 128) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc128_sq : 2 * Real.cos (Real.pi / 128) ^ 2 = 1 + Real.cos (Real.pi / 64) := by
    simpa [show 2 * (Real.pi / 128) = Real.pi / 64 by ring] using hhalf (Real.pi / 128)
  have hs128_nn : 0 ≤ Real.sin (Real.pi / 128) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs128_sq : 2 * Real.sin (Real.pi / 128) ^ 2 = 1 - Real.cos (Real.pi / 64) := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 128); linarith
  exact ⟨⟨by nlinarith only [hc128_nn, hc128_sq, hc64_lo], by nlinarith only [hc128_nn, hc128_sq, hc64_hi]⟩,
    ⟨by nlinarith only [hs128_nn, hs128_sq, hc64_hi], by nlinarith only [hs128_nn, hs128_sq, hc64_lo]⟩⟩

private theorem cos_3pi32_bounds :
    (9569403 / 10000000 : ℝ) ≤ Real.cos (3 * Real.pi / 32) ∧ Real.cos (3 * Real.pi / 32) ≤ 9569404 / 10000000 := by
  have hc := cos_sin_pi32_d9.1
  have h3 : Real.cos (3 * Real.pi / 32) = 4 * Real.cos (Real.pi / 32) ^ 3 - 3 * Real.cos (Real.pi / 32) := by
    rw [show 3 * Real.pi / 32 = 3 * (Real.pi / 32) by ring, Real.cos_three_mul]
  rw [h3]
  have hcube_lo : (995184726 / 1000000000 : ℝ) ^ 3 ≤ Real.cos (Real.pi / 32) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hc.1 3
  have hcube_hi : Real.cos (Real.pi / 32) ^ 3 ≤ (995184727 / 1000000000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hc.2 3
  constructor <;> linarith [show (4 : ℝ) * (995184726 / 1000000000 : ℝ) ^ 3 - 3 * (995184727 / 1000000000 : ℝ) ≥ 9569403 / 10000000 by norm_num,
    show (4 : ℝ) * (995184727 / 1000000000 : ℝ) ^ 3 - 3 * (995184726 / 1000000000 : ℝ) ≤ 9569404 / 10000000 by norm_num]

private theorem sin_3pi32_bounds :
    (2902846 / 10000000 : ℝ) ≤ Real.sin (3 * Real.pi / 32) ∧ Real.sin (3 * Real.pi / 32) ≤ 2902847 / 10000000 := by
  have hs := cos_sin_pi32_d9.2
  have h3 : Real.sin (3 * Real.pi / 32) = 3 * Real.sin (Real.pi / 32) - 4 * Real.sin (Real.pi / 32) ^ 3 := by
    rw [show 3 * Real.pi / 32 = 3 * (Real.pi / 32) by ring, Real.sin_three_mul]
  rw [h3]
  have hcube_lo : (98017138 / 1000000000 : ℝ) ^ 3 ≤ Real.sin (Real.pi / 32) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hs.1 3
  have hcube_hi : Real.sin (Real.pi / 32) ^ 3 ≤ (98017142 / 1000000000 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hs.2 3
  constructor <;> linarith [show (3 : ℝ) * (98017138 / 1000000000 : ℝ) - 4 * (98017142 / 1000000000 : ℝ) ^ 3 ≥ 2902846 / 10000000 by norm_num,
    show (3 : ℝ) * (98017142 / 1000000000 : ℝ) - 4 * (98017138 / 1000000000 : ℝ) ^ 3 ≤ 2902847 / 10000000 by norm_num]

theorem cos_alpha3_bounds :
    (9637760 / 10000000 : ℝ) ≤ Real.cos alpha3 ∧ Real.cos alpha3 ≤ 9637762 / 10000000 := by
  have hc3 := cos_3pi32_bounds; have hs3 := sin_3pi32_bounds
  have hc128 := cos_sin_pi128_d9.1; have hs128 := cos_sin_pi128_d9.2
  have hsub : Real.cos alpha3 = Real.cos (3 * Real.pi / 32) * Real.cos (Real.pi / 128) +
      Real.sin (3 * Real.pi / 32) * Real.sin (Real.pi / 128) := by
    unfold alpha3; rw [show 11 * Real.pi / 128 = 3 * Real.pi / 32 - Real.pi / 128 by ring, Real.cos_sub]
  rw [hsub]
  have hp1_lo := mul_le_mul hc3.1 hc128.1 (by norm_num) (by linarith)
  have hp1_hi := mul_le_mul hc3.2 hc128.2 (by linarith) (by norm_num)
  have hp2_lo := mul_le_mul hs3.1 hs128.1 (by norm_num) (by linarith)
  have hp2_hi := mul_le_mul hs3.2 hs128.2 (by linarith) (by norm_num)
  constructor <;> linarith

theorem sin_alpha3_bounds :
    (2667126 / 10000000 : ℝ) ≤ Real.sin alpha3 ∧ Real.sin alpha3 ≤ 2667128 / 10000000 := by
  have hc3 := cos_3pi32_bounds; have hs3 := sin_3pi32_bounds
  have hc128 := cos_sin_pi128_d9.1; have hs128 := cos_sin_pi128_d9.2
  have hsub : Real.sin alpha3 = Real.sin (3 * Real.pi / 32) * Real.cos (Real.pi / 128) -
      Real.cos (3 * Real.pi / 32) * Real.sin (Real.pi / 128) := by
    unfold alpha3; rw [show 11 * Real.pi / 128 = 3 * Real.pi / 32 - Real.pi / 128 by ring, Real.sin_sub]
  rw [hsub]
  have hp1_lo := mul_le_mul hs3.1 hc128.1 (by norm_num) (by linarith)
  have hp1_hi := mul_le_mul hs3.2 hc128.2 (by linarith) (by norm_num)
  have hp2_lo := mul_le_mul hc3.1 hs128.1 (by norm_num) (by linarith)
  have hp2_hi := mul_le_mul hc3.2 hs128.2 (by linarith) (by norm_num)
  constructor <;> linarith

/-- Normalized 2-mode `α = 3π/32` odd-sine window amplitude multiplier on top-`h` index `u`. -/
def sineWeight3Pi32 (h u : Nat) : ℂ :=
  win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (((Real.cos alpha3 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)) -
         Complex.exp (-(Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)))) -
     ((Real.sin alpha3 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)) -
         Complex.exp (-(Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)))))

theorem sineWeight3Pi32_eq_sin (h u : Nat) :
    sineWeight3Pi32 h u = win3GPhase * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I *
      ((Real.cos alpha3 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
        Real.sin alpha3 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℝ) : ℂ) := by
  unfold sineWeight3Pi32
  have hexp : ∀ θ : ℝ,
      Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
        (2 : ℂ) * Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring_nf; rw [Complex.I_sq]; ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hr : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      rw [inv_mul_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt (by norm_num)]
    have hC := congrArg Complex.ofReal hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hC
  rw [hexp (Real.pi * (u : ℝ) / (2 : ℝ) ^ h), hexp (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h),
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    win3GPhase * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ((Real.cos alpha3 : ℂ) * (2 * Complex.I * (Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ)) -
         (Real.sin alpha3 : ℂ) * (2 * Complex.I * (Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ)))
      = win3GPhase * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2) * Complex.I *
          ((Real.cos alpha3 : ℂ) * (Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ) -
           (Real.sin alpha3 : ℂ) * (Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ)) := by ring
    _ = _ := by rw [hsq]

theorem sineWeight3Pi32_normSq (h u : Nat) :
    Complex.normSq (sineWeight3Pi32 h u) =
      2 * (Real.cos alpha3 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
           Real.sin alpha3 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)) ^ 2 := by
  rw [sineWeight3Pi32_eq_sin, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    win3GPhase_normSq, one_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), sq]

theorem sineWeight3Pi32_zero (h : Nat) : sineWeight3Pi32 h 0 = 0 := by
  rw [sineWeight3Pi32_eq_sin]; simp

theorem sineWeight3Pi32_pow_two (h : Nat) : sineWeight3Pi32 h (2 ^ h) = 0 := by
  rw [sineWeight3Pi32_eq_sin]
  have h2ne : (2 : ℝ) ^ h ≠ 0 := by positivity
  have h1 : Real.pi * ((2 ^ h : Nat) : ℝ) / (2 : ℝ) ^ h = Real.pi := by push_cast; field_simp [h2ne]
  have h3 : 3 * Real.pi * ((2 ^ h : Nat) : ℝ) / (2 : ℝ) ^ h = 3 * Real.pi := by push_cast; field_simp [h2ne]
  rw [h1, h3, Real.sin_pi, show 3 * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
  simp

/-- Generalized `h`-qubit (`h ≥ 3`) circuit transforming `|+⟩^{⊗h}` (LSB-first `ws`) into
    the 2-mode `α = 3π/32` odd-sine window state. Identical architecture to `sineFromPlus`
    with `P .forward 4 wB :: P .forward 5 wB` replacing `P .forward 5 wB`. -/
def sineFromPlus3Pi32H (h : Nat) (ws : List Wire) : Circuit :=
  let lo := ws.take (h - 2)
  let wA := ws.getD (h - 2) 0
  let wB := ws.getD (h - 1) 0
  ([.P .forward 1 wA, .P .forward 4 wB, .P .forward 6 wB, .P .forward 7 wB, .H wB, .X wB, .P .forward 2 wB, .CX wA wB,
    .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB] : Circuit) ++
  cPhaseLoop wB lo (h + 1) ++ cPhaseLoop wA lo h ++
  [.H wA] ++ cPhaseBlock wB wA 3 ++ [.H wB] ++
  centerLoop ws (h + 1) ++ centerLoop ws h

/-- Drop-in 10-qubit `3π/32` circuit (same 10 wires as `sineFromPlus`). -/
def sineFromPlus3Pi32 (ws : List Wire) : Circuit := sineFromPlus3Pi32H 10 ws

private theorem ws_split_h_2 (h : Nat) (hh : 3 ≤ h) (ws : List Wire) (hl : ws.length = h) :
    ws = ws.take (h - 2) ++ [ws.getD (h - 2) 0, ws.getD (h - 1) 0] := by
  have h1 : ws = ws.take (h - 2) ++ ws.drop (h - 2) := (List.take_append_drop (h - 2) ws).symm
  have hd : (ws.drop (h - 2)).length = 2 := by simp [hl]; omega
  match hdrop : ws.drop (h - 2) with
  | [a, b] =>
    have ha : ws.getD (h - 2) 0 = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      have : ws[h - 2]'(by omega) = (ws.drop (h - 2))[0]'(by rw [hd]; omega) := by simp
      rw [this]; simp [hdrop]
    have hb : ws.getD (h - 1) 0 = b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      have : ws[h - 1]'(by omega) = (ws.drop (h - 2))[1]'(by rw [hd]; omega) := by
        simp [show h - 2 + 1 = h - 1 by omega]
      rw [this]; simp [hdrop]
    rw [ha, hb, ← hdrop]; exact h1
  | [] => simp [hdrop] at hd
  | [_] => simp [hdrop] at hd
  | _ :: _ :: _ :: _ => simp [hdrop] at hd

private theorem had_pair3 (x y : ℂ) (u v : State) :
    (x • u + y • v) + (x • u + (-y) • v) = (x + x) • u := by
  rw [add_add_add_comm, ← add_smul, ← add_smul, add_neg_cancel, zero_smul, add_zero]

private theorem step_H_wA3 (wA wB : Wire) (hw : wA ≠ wB) (t : BasisState) (a00 a10 a01 a11 : ℂ) :
    let t00 := (t[wA ↦ false])[wB ↦ false]
    let t10 := (t[wA ↦ true])[wB ↦ false]
    let t01 := (t[wA ↦ false])[wB ↦ true]
    let t11 := (t[wA ↦ true])[wB ↦ true]
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    applyGate (.H wA) (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11) =
      (r * (a00 + a10)) • ket t00 + (r * (a00 - a10)) • ket t10 +
      (r * (a01 + a11)) • ket t01 + (r * (a01 - a11)) • ket t11 := by
  dsimp only
  let t00 := (t[wA ↦ false])[wB ↦ false]
  let t10 := (t[wA ↦ true])[wB ↦ false]
  let t01 := (t[wA ↦ false])[wB ↦ true]
  let t11 := (t[wA ↦ true])[wB ↦ true]
  have hst_wA : t00 wA = false ∧ t10 wA = true ∧ t01 wA = false ∧ t11 wA = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_other, upd_same, hw, hw.symm]
  have hupdA : ∀ bA bB bA', ((t[wA ↦ bA])[wB ↦ bB])[wA ↦ bA'] = (t[wA ↦ bA'])[wB ↦ bB] := by
    intro bA bB bA'; funext w
    by_cases hB : w = wB
    · subst hB; simp [upd, hw.symm]
    · by_cases hA : w = wA <;> simp [upd, hA, hB, hw]
  simp only [map_add, map_smul, applyGate_H_ket,
    hst_wA.1, hst_wA.2.1, hst_wA.2.2.1, hst_wA.2.2.2,
    Bool.false_eq_true, if_false, if_true, mul_one, mul_neg, hupdA, t00, t10, t01, t11]
  have hpair (x y : ℂ) (u v : State) :
      x • ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • v) +
      y • ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u + (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • v) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (x + y)) • u + ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (x - y)) • v := by
    simp only [smul_add, smul_smul]; rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 1 <;> congr 1 <;> ring
  rw [add_assoc (a00 • _ + a10 • _), hpair, hpair, ← add_assoc]

private theorem step_H_wB3 (wA wB : Wire) (t : BasisState) (a00 a10 a01 a11 : ℂ) :
    let t00 := (t[wA ↦ false])[wB ↦ false]
    let t10 := (t[wA ↦ true])[wB ↦ false]
    let t01 := (t[wA ↦ false])[wB ↦ true]
    let t11 := (t[wA ↦ true])[wB ↦ true]
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    applyGate (.H wB) (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11) =
      (r * (a00 + a01)) • ket t00 + (r * (a10 + a11)) • ket t10 +
      (r * (a00 - a01)) • ket t01 + (r * (a10 - a11)) • ket t11 := by
  dsimp only
  let t00 := (t[wA ↦ false])[wB ↦ false]
  let t10 := (t[wA ↦ true])[wB ↦ false]
  let t01 := (t[wA ↦ false])[wB ↦ true]
  let t11 := (t[wA ↦ true])[wB ↦ true]
  have hst_wB : t00 wB = false ∧ t10 wB = false ∧ t01 wB = true ∧ t11 wB = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_same]
  have hupdB : ∀ bA bB bB', ((t[wA ↦ bA])[wB ↦ bB])[wB ↦ bB'] = (t[wA ↦ bA])[wB ↦ bB'] := by
    intro bA bB bB'; funext w; by_cases hB : w = wB <;> simp [upd, hB]
  simp only [map_add, map_smul, applyGate_H_ket,
    hst_wB.1, hst_wB.2.1, hst_wB.2.2.1, hst_wB.2.2.2,
    Bool.false_eq_true, if_false, if_true, mul_one, mul_neg, hupdB, t00, t10, t01, t11]
  have hpair (x y : ℂ) (u v : State) :
      x • ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • v) +
      y • ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • u + (-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • v) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (x + y)) • u + ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (x - y)) • v := by
    simp only [smul_add, smul_smul]; rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 1 <;> congr 1 <;> ring
  rw [add_assoc (a00 • _ + a10 • _), add_add_add_comm, hpair, hpair, add_add_add_comm, ← add_assoc]

private theorem prep_tail_ket3 (h : Nat) (wA wB : Wire) (hw : wA ≠ wB) (t : BasisState) :
    let P : Circuit := [.X wB, .P .forward 2 wB, .CX wA wB,
      .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB]
    let t00 := (t[wA ↦ false])[wB ↦ false]
    let t10 := (t[wA ↦ true])[wB ↦ false]
    let t01 := (t[wA ↦ false])[wB ↦ true]
    let t11 := (t[wA ↦ true])[wB ↦ true]
    Quantum.run P (ket t00) = (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) • ket t01 ∧
    Quantum.run P (ket t10) = (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward h) • ket t10 ∧
    Quantum.run P (ket t01) = ket t00 ∧
    Quantum.run P (ket t11) =
      (phaseCoeff .inverse 2 * phaseCoeff .forward h * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) • ket t11 := by
  have hwA (bA bB : Bool) : ((t[wA ↦ bA])[wB ↦ bB]) wA = bA := by rw [upd_other _ wB bB hw, upd_same]
  have hwB (bA bB : Bool) : ((t[wA ↦ bA])[wB ↦ bB]) wB = bB := upd_same _ wB bB
  have hupdB (bA bB bB' : Bool) : ((t[wA ↦ bA])[wB ↦ bB])[wB ↦ bB'] = (t[wA ↦ bA])[wB ↦ bB'] := by
    funext w; by_cases hx : w = wB <;> simp [upd, hx]
  have hstep (bA bB : Bool) :
      Quantum.run [.X wB, .P .forward 2 wB, .CX wA wB,
        .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB]
        (ket ((t[wA ↦ bA])[wB ↦ bB])) =
      ((if !bB then phaseCoeff .forward 2 else 1) *
       (if bA then phaseCoeff .inverse 2 else 1) *
       (if bA then phaseCoeff .forward h else 1) *
       (if Bool.xor (!bB) bA then phaseCoeff .inverse 2 else 1) *
       (if Bool.xor (!bB) bA then phaseCoeff .forward (h + 1) else 1)) •
        ket ((t[wA ↦ bA])[wB ↦ Bool.xor (!bB) bA]) := by
    rw [Quantum.run_cons, applyGate_X_ket, hwB, hupdB,
      Quantum.run_cons, applyGate_P_ket, hwB, map_smul,
      Quantum.run_cons, applyGate_CX_ket, hwA, hwB, hupdB,
      Quantum.run_cons, applyGate_P_ket, hwA, map_smul,
      Quantum.run_cons, applyGate_P_ket, hwA, map_smul,
      Quantum.run_cons, applyGate_P_ket, hwB, map_smul,
      Quantum.run_cons, applyGate_P_ket, hwB, Quantum.run_nil]
    simp only [smul_smul, ← mul_assoc]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep false false
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep true false
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep false true
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep true true

private theorem prep_coeffs3 (h : Nat) :
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let p45 : ℂ := phaseCoeff .forward 4 * phaseCoeff .forward 6 * phaseCoeff .forward 7
    r * (r * r - r * r * p45) =
      win3GPhase * r * (-((Real.sin alpha3 : ℝ) : ℂ)) ∧
    r * (r * r * phaseCoeff .forward 1 + r * r * phaseCoeff .forward 1 * p45) *
        (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward h) =
      win3GPhase * r * (-((Real.cos alpha3 : ℝ) : ℂ)) * phaseCoeff .inverse 2 * phaseCoeff .forward h ∧
    r * (r * r + r * r * p45) *
        (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) =
      win3GPhase * r * ((Real.cos alpha3 : ℝ) : ℂ) * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) ∧
    r * (r * r * phaseCoeff .forward 1 - r * r * phaseCoeff .forward 1 * p45) *
        (phaseCoeff .inverse 2 * phaseCoeff .forward h * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) =
      win3GPhase * r * ((Real.sin alpha3 : ℝ) : ℂ) * phaseCoeff .inverse 2 * phaseCoeff .forward h *
        phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) := by
  dsimp only
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set p45 : ℂ := phaseCoeff .forward 4 * phaseCoeff .forward 6 * phaseCoeff .forward 7
  have hinv2 : r * r = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hC := congrArg Complex.ofReal hr
    simpa only [r, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hC
  have hp1 : phaseCoeff .forward 1 = -1 := by
    unfold phaseCoeff phaseAngle
    have : Complex.I * ((2 * Real.pi / (2 : ℝ) ^ 1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hp2f : phaseCoeff .forward 2 = Complex.I := by
    unfold phaseCoeff phaseAngle
    have : Complex.I * ((2 * Real.pi / (2 : ℝ) ^ 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hp45_trig : (1 + p45) / 2 =
        Complex.exp (Complex.I * (alpha3 : ℂ)) * ((Real.cos alpha3 : ℝ) : ℂ) ∧
      (1 - p45) / 2 =
        Complex.exp (Complex.I * (alpha3 : ℂ)) * (-Complex.I * ((Real.sin alpha3 : ℝ) : ℂ)) := by
    have h45 : p45 = Complex.exp (Complex.I * (alpha3 : ℂ)) * Complex.exp (Complex.I * (alpha3 : ℂ)) := by
      dsimp only [p45]; unfold phaseCoeff phaseAngle alpha3
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_inv : Complex.exp (Complex.I * (alpha3 : ℂ)) * Complex.exp (-(Complex.I * (alpha3 : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcos : ((Real.cos alpha3 : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (alpha3 : ℂ)) + Complex.exp (-(Complex.I * (alpha3 : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hsin : ((Real.sin alpha3 : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (alpha3 : ℂ)) - Complex.exp (-(Complex.I * (alpha3 : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring_nf; simp [Complex.I_sq]
    constructor
    · rw [h45, hcos]
      calc (1 + Complex.exp (Complex.I * ↑alpha3) * Complex.exp (Complex.I * ↑alpha3)) / 2
          = (Complex.exp (Complex.I * ↑alpha3) * Complex.exp (-(Complex.I * ↑alpha3)) +
              Complex.exp (Complex.I * ↑alpha3) * Complex.exp (Complex.I * ↑alpha3)) / 2 := by rw [hexp_inv]
        _ = _ := by ring
    · rw [h45, hsin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; rw [sq]
      calc 1 - Complex.exp (Complex.I * ↑alpha3) * Complex.exp (Complex.I * ↑alpha3)
          = Complex.exp (Complex.I * ↑alpha3) * Complex.exp (-(Complex.I * ↑alpha3)) -
              Complex.exp (Complex.I * ↑alpha3) * Complex.exp (Complex.I * ↑alpha3) := by rw [hexp_inv]
        _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc r * (r * r - r * r * p45) = r * ((r * r) * (1 - p45)) := by ring
      _ = r * ((1 - p45) / 2) := by rw [hinv2]; ring
      _ = _ := by rw [hp45_trig.2, win3GPhase]; ring
  · calc _ = r * ((r * r) * (1 + p45)) * phaseCoeff .forward 1 * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward h := by ring
      _ = r * ((1 + p45) / 2) * phaseCoeff .forward 1 * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward h := by rw [hinv2]; ring
      _ = _ := by rw [hp45_trig.1, hp1, hp2f, win3GPhase]; ring
  · calc _ = r * ((r * r) * (1 + p45)) * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) := by ring
      _ = r * ((1 + p45) / 2) * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) := by rw [hinv2]; ring
      _ = _ := by rw [hp45_trig.1, hp2f, win3GPhase]; ring
  · calc _ = r * ((r * r) * (1 - p45)) * phaseCoeff .forward 1 *
            phaseCoeff .inverse 2 * phaseCoeff .forward h * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) := by ring
      _ = r * ((1 - p45) / 2) * phaseCoeff .forward 1 *
            phaseCoeff .inverse 2 * phaseCoeff .forward h * phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) := by rw [hinv2]; ring
      _ = _ := by rw [hp45_trig.2, hp1, win3GPhase]; ring

private theorem sineFromPlus3Pi32H_prep (h : Nat) (wA wB : Wire) (hw : wA ≠ wB) (t : BasisState)
    (ht_wA : t wA = false) (ht_wB : t wB = false) :
    Quantum.run
      ([.P .forward 1 wA, .P .forward 4 wB, .P .forward 6 wB, .P .forward 7 wB, .H wB, .X wB, .P .forward 2 wB, .CX wA wB,
        .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB] : Circuit)
      (Quantum.run [.H wA, .H wB] (ket t)) =
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha3 : ℝ) : ℂ))) •
      ket ((t[wA ↦ false])[wB ↦ false]) +
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha3 : ℝ) : ℂ)) *
      phaseCoeff .inverse 2 * phaseCoeff .forward h) •
      ket ((t[wA ↦ true])[wB ↦ false]) +
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha3 : ℝ) : ℂ) *
      phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) •
      ket ((t[wA ↦ false])[wB ↦ true]) +
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha3 : ℝ) : ℂ) *
      phaseCoeff .inverse 2 * phaseCoeff .forward h *
      phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) •
      ket ((t[wA ↦ true])[wB ↦ true]) := by
  have hwBA : wB ≠ wA := hw.symm
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let t00 := (t[wA ↦ false])[wB ↦ false]
  let t10 := (t[wA ↦ true])[wB ↦ false]
  let t01 := (t[wA ↦ false])[wB ↦ true]
  let t11 := (t[wA ↦ true])[wB ↦ true]
  have hst_wA : t00 wA = false ∧ t10 wA = true ∧ t01 wA = false ∧ t11 wA = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_other, upd_same, hw, hwBA]
  have hst_wB : t00 wB = false ∧ t10 wB = false ∧ t01 wB = true ∧ t11 wB = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_same]
  have hH : Quantum.run [.H wA, .H wB] (ket t) =
      (r * r) • ket t00 + (r * r) • ket t10 + (r * r) • ket t01 + (r * r) • ket t11 := by
    simp only [Quantum.run_cons, Quantum.run_nil, LinearMap.id_apply]
    rw [applyGate_H_ket, ht_wA]; simp only [Bool.false_eq_true, if_false, mul_one, map_add, map_smul]
    rw [applyGate_H_ket, applyGate_H_ket, upd_other t wA false hwBA, upd_other t wA true hwBA, ht_wB]
    simp only [Bool.false_eq_true, if_false, mul_one, smul_add, smul_smul]
    change (r * r) • ket t00 + (r * r) • ket t01 + ((r * r) • ket t10 + (r * r) • ket t11) = _
    rw [add_add_add_comm, ← add_assoc]
  have hsplit : ([.P .forward 1 wA, .P .forward 4 wB, .P .forward 6 wB, .P .forward 7 wB, .H wB, .X wB, .P .forward 2 wB, .CX wA wB,
      .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB] : Circuit) =
      [.P .forward 1 wA, .P .forward 4 wB, .P .forward 6 wB, .P .forward 7 wB] ++ ([.H wB] ++ [.X wB, .P .forward 2 wB, .CX wA wB,
        .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB]) := rfl
  rw [hH, hsplit, Quantum.run_append, Quantum.run_append]
  set p45 : ℂ := phaseCoeff .forward 4 * phaseCoeff .forward 6 * phaseCoeff .forward 7
  have hp145 : Quantum.run [.P .forward 1 wA, .P .forward 4 wB, .P .forward 6 wB, .P .forward 7 wB]
      ((r * r) • ket t00 + (r * r) • ket t10 + (r * r) • ket t01 + (r * r) • ket t11) =
      (r * r) • ket t00 + (r * r * phaseCoeff .forward 1) • ket t10 +
      (r * r * p45) • ket t01 +
      (r * r * phaseCoeff .forward 1 * p45) • ket t11 := by
    have hPstep (d : PhaseDir) (k : Nat) (w : Wire) (c00 c10 c01 c11 : ℂ) :
        applyGate (.P d k w) (c00 • ket t00 + c10 • ket t10 + c01 • ket t01 + c11 • ket t11) =
          (c00 * if t00 w then phaseCoeff d k else 1) • ket t00 +
          (c10 * if t10 w then phaseCoeff d k else 1) • ket t10 +
          (c01 * if t01 w then phaseCoeff d k else 1) • ket t01 +
          (c11 * if t11 w then phaseCoeff d k else 1) • ket t11 := by
      simp only [map_add, map_smul, applyGate_P_ket, smul_smul]
    simp only [Quantum.run_cons, Quantum.run_nil, LinearMap.id_apply]
    rw [hPstep, hst_wA.1, hst_wA.2.1, hst_wA.2.2.1, hst_wA.2.2.2]
    simp only [Bool.false_eq_true, if_false, if_true, mul_one]
    rw [hPstep, hst_wB.1, hst_wB.2.1, hst_wB.2.2.1, hst_wB.2.2.2]
    simp only [Bool.false_eq_true, if_false, if_true, mul_one]
    rw [hPstep, hst_wB.1, hst_wB.2.1, hst_wB.2.2.1, hst_wB.2.2.2]
    simp only [Bool.false_eq_true, if_false, if_true, mul_one]
    rw [hPstep, hst_wB.1, hst_wB.2.1, hst_wB.2.2.1, hst_wB.2.2.2]
    simp only [Bool.false_eq_true, if_false, if_true, mul_one, p45]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hp145]
  have hHB_run : Quantum.run [.H wB]
      ((r * r) • ket t00 + (r * r * phaseCoeff .forward 1) • ket t10 +
        (r * r * p45) • ket t01 + (r * r * phaseCoeff .forward 1 * p45) • ket t11) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r + r * r * p45)) • ket t00 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r * phaseCoeff .forward 1 + r * r * phaseCoeff .forward 1 * p45)) • ket t10 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r - r * r * p45)) • ket t01 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r * phaseCoeff .forward 1 - r * r * phaseCoeff .forward 1 * p45)) • ket t11 := by
    rw [Quantum.run_cons, Quantum.run_nil]
    exact step_H_wB3 wA wB t (r * r) (r * r * phaseCoeff .forward 1)
      (r * r * p45) (r * r * phaseCoeff .forward 1 * p45)
  rw [hHB_run]
  have htail := prep_tail_ket3 h wA wB hw t
  dsimp only at htail
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  dsimp only [t00, t10, t01, t11]
  rw [htail.1, htail.2.1, htail.2.2.1, htail.2.2.2, smul_smul, smul_smul, smul_smul]
  have hreord (x0 x1 x2 x3 : State) : x2 + x1 + x0 + x3 = x0 + x1 + x2 + x3 :=
    congrArg (· + x3) (by rw [add_right_comm x2 x1 x0, add_comm x2 x0, add_right_comm x0 x2 x1])
  rw [hreord]
  have hc := prep_coeffs3 h
  dsimp only at hc
  dsimp only [r, p45]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

private theorem sineFromPlus3Pi32H_post (wA wB : Wire) (hw : wA ≠ wB) (t : BasisState)
    (a00 a10 a01 a11 : ℂ) :
    let t00 := (t[wA ↦ false])[wB ↦ false]
    let t10 := (t[wA ↦ true])[wB ↦ false]
    let t01 := (t[wA ↦ false])[wB ↦ true]
    let t11 := (t[wA ↦ true])[wB ↦ true]
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    Quantum.run [.H wB] (Quantum.run (cPhaseBlock wB wA 3) (Quantum.run [.H wA]
      (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11))) =
    (r ^ 2 * (a00 + a10 + (a01 + a11) * phaseCoeff .forward 3)) • ket t00 +
    (r ^ 2 * (a00 - a10 + (a01 - a11) * phaseCoeff .inverse 3)) • ket t10 +
    (r ^ 2 * (a00 + a10 - (a01 + a11) * phaseCoeff .forward 3)) • ket t01 +
    (r ^ 2 * (a00 - a10 - (a01 - a11) * phaseCoeff .inverse 3)) • ket t11 := by
  have hwBA : wB ≠ wA := hw.symm
  dsimp only
  let t00 := (t[wA ↦ false])[wB ↦ false]
  let t10 := (t[wA ↦ true])[wB ↦ false]
  let t01 := (t[wA ↦ false])[wB ↦ true]
  let t11 := (t[wA ↦ true])[wB ↦ true]
  have hst_wA : t00 wA = false ∧ t10 wA = true ∧ t01 wA = false ∧ t11 wA = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_other, upd_same, hw, hwBA]
  have hst_wB : t00 wB = false ∧ t10 wB = false ∧ t01 wB = true ∧ t11 wB = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_same]
  simp only [Quantum.run_cons, Quantum.run_nil, LinearMap.id_apply]
  have hA := step_H_wA3 wA wB hw t a00 a10 a01 a11
  dsimp only at hA
  rw [hA]
  have hcp : Quantum.run (cPhaseBlock wB wA 3)
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 + a10)) • ket t00 +
       ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 - a10)) • ket t10 +
       ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 + a11)) • ket t01 +
       ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 - a11)) • ket t11) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 + a10)) • ket t00 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 - a10)) • ket t10 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 + a11) * phaseCoeff .forward 3) • ket t01 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 - a11) * phaseCoeff .inverse 3) • ket t11 := by
    simp only [map_add, map_smul, cPhaseBlock_ket wB wA hwBA 3,
      hst_wA.1, hst_wA.2.1, hst_wA.2.2.1, hst_wA.2.2.2,
      hst_wB.1, hst_wB.2.1, hst_wB.2.2.1, hst_wB.2.2.2,
      Bool.false_eq_true, if_false, if_true, one_smul, smul_smul]
  change Quantum.applyGate (.H wB) (Quantum.run (cPhaseBlock wB wA 3)
      (_ • ket t00 + _ • ket t10 + _ • ket t01 + _ • ket t11)) = _
  rw [hcp]
  have hB := step_H_wB3 wA wB t
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 + a10))
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 - a10))
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 + a11) * phaseCoeff .forward 3)
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 - a11) * phaseCoeff .inverse 3)
  dsimp only at hB
  change Quantum.applyGate (.H wB) (_ • ket (t[wA ↦ false][wB ↦ false]) +
    _ • ket (t[wA ↦ true][wB ↦ false]) + _ • ket (t[wA ↦ false][wB ↦ true]) +
    _ • ket (t[wA ↦ true][wB ↦ true])) = _
  rw [hB]
  congr 1
  · congr 1
    · congr 1 <;> (congr 1; ring)
    · congr 1; ring
  · congr 1; ring

private theorem sineFromPlus3Pi32H_cphase (h : Nat) (hh : 3 ≤ h) (lo : List Wire) (wA wB : Wire)
    (hw : wA ≠ wB) (hlo_len : lo.length = h - 2) (hwA_not : wA ∉ lo) (hwB_not : wB ∉ lo)
    (t : BasisState) (v : Nat) (ht_lo : tableAddressValue lo t = v) :
    let H : ℝ := (2 : ℝ) ^ h
    let e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
    let e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
    let e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
    let qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
    Quantum.run (cPhaseLoop wA lo h) (Quantum.run (cPhaseLoop wB lo (h + 1))
      ((win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha3 : ℝ) : ℂ))) •
          ket ((t[wA ↦ false])[wB ↦ false]) +
       (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha3 : ℝ) : ℂ)) *
         phaseCoeff .inverse 2 * phaseCoeff .forward h) •
          ket ((t[wA ↦ true])[wB ↦ false]) +
       (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha3 : ℝ) : ℂ) *
         phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) •
          ket ((t[wA ↦ false])[wB ↦ true]) +
       (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha3 : ℝ) : ℂ) *
         phaseCoeff .inverse 2 * phaseCoeff .forward h *
         phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1)) •
          ket ((t[wA ↦ true])[wB ↦ true]))) =
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha3 : ℝ) : ℂ))) •
        ket ((t[wA ↦ false])[wB ↦ false]) +
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha3 : ℝ) : ℂ)) * e2) •
        ket ((t[wA ↦ true])[wB ↦ false]) +
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha3 : ℝ) : ℂ) * qm * e1) •
        ket ((t[wA ↦ false])[wB ↦ true]) +
    (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha3 : ℝ) : ℂ) * qm * e3) •
        ket ((t[wA ↦ true])[wB ↦ true]) := by
  dsimp only
  have hwBA : wB ≠ wA := hw.symm
  have hst_wA : ((t[wA ↦ false])[wB ↦ false]) wA = false ∧ ((t[wA ↦ true])[wB ↦ false]) wA = true ∧
      ((t[wA ↦ false])[wB ↦ true]) wA = false ∧ ((t[wA ↦ true])[wB ↦ true]) wA = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [upd_other, upd_same, hw, hwBA]
  have hst_wB : ((t[wA ↦ false])[wB ↦ false]) wB = false ∧ ((t[wA ↦ true])[wB ↦ false]) wB = false ∧
      ((t[wA ↦ false])[wB ↦ true]) wB = true ∧ ((t[wA ↦ true])[wB ↦ true]) wB = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [upd_same]
  have hlo_eq : ∀ bA bB, tableAddressValue lo ((t[wA ↦ bA])[wB ↦ bB]) = v := by
    intro bA bB
    refine (tableAddressValue_congr lo _ t (fun w hm => ?_)).trans ht_lo
    rw [upd_other _ wB bB (fun e => hwB_not (e ▸ hm)),
        upd_other _ wA bA (fun e => hwA_not (e ▸ hm))]
  simp only [map_add, map_smul,
    cPhaseLoop_ket wB lo (h + 1) hwB_not (by omega),
    cPhaseLoop_ket wA lo h hwA_not (by omega),
    hst_wB.1, hst_wB.2.1, hst_wB.2.2.1, hst_wB.2.2.2,
    hst_wA.1, hst_wA.2.1, hst_wA.2.2.1, hst_wA.2.2.2,
    Bool.false_eq_true, if_false, if_true, one_smul, smul_smul, hlo_len,
    hlo_eq true false, hlo_eq false true, hlo_eq true true]
  set H : ℝ := (2 : ℝ) ^ h
  have hH_ne : H ≠ 0 := by positivity
  have h2m2 : (2 : ℝ) ^ h = 4 * (2 : ℝ) ^ (h - 2) := by
    rw [show h = (h - 2) + 2 by omega, pow_add]; norm_num; ring
  have hsub1 : (1 : Nat) ≤ 2 ^ (h - 2) := Nat.one_le_pow _ _ (by decide)
  have hcast : ((2 ^ (h - 2) - 1 : Nat) : ℝ) = (2 : ℝ) ^ (h - 2) - 1 := by
    rw [Nat.cast_sub hsub1]; push_cast; rfl
  set e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
  set e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
  set e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
  set qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
  have hphA : phaseCoeff .inverse 2 * phaseCoeff .forward h *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      e2 := by
    dsimp only [e2, H]; simp only [phaseCoeff, phaseAngle, ← Complex.exp_add]
    congr 1
    have hreal : -(2 * Real.pi / (2 : ℝ) ^ 2) + 2 * Real.pi / (2 : ℝ) ^ h +
        2 * Real.pi / (2 : ℝ) ^ h * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) =
        -(4 * Real.pi * (v : ℝ) / (2 : ℝ) ^ h) := by
      rw [hcast, h2m2]; have hne : (2 : ℝ) ^ (h - 2) ≠ 0 := by positivity
      field_simp [hne]; ring
    simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
  have hphB : phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      qm * e1 := by
    dsimp only [qm, e1, H]; simp only [phaseCoeff, phaseAngle, ← Complex.exp_add]
    congr 1
    have hreal : -(2 * Real.pi / (2 : ℝ) ^ 2) + 2 * Real.pi / (2 : ℝ) ^ (h + 1) +
        2 * Real.pi / (2 : ℝ) ^ (h + 1) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) =
        -(Real.pi / 4) + -(2 * Real.pi * (v : ℝ) / (2 : ℝ) ^ h) := by
      simp only [hcast, pow_succ, h2m2]; have hne : (2 : ℝ) ^ (h - 2) ≠ 0 := by positivity
      field_simp [hne]; ring
    simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
  have he12 : e1 * e2 = e3 := by
    dsimp only [e1, e2, e3]; rw [← Complex.exp_add]; congr 1
    have hreal : -(2 * Real.pi * (v : ℝ) / H) + -(4 * Real.pi * (v : ℝ) / H) = -(6 * Real.pi * (v : ℝ) / H) := by ring
    simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
  have hc10 :
      win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha3 : ℝ) : ℂ)) *
        phaseCoeff .inverse 2 * phaseCoeff .forward h *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha3 : ℝ) : ℂ)) * e2 := by
    rw [← hphA]; ring
  have hc01 :
      win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha3 : ℝ) : ℂ) *
        phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha3 : ℝ) : ℂ) * qm * e1 := by
    rw [mul_assoc _ qm e1, ← hphB]; ring
  have hc11 :
      win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha3 : ℝ) : ℂ) *
        phaseCoeff .inverse 2 * phaseCoeff .forward h *
        phaseCoeff .inverse 2 * phaseCoeff .forward (h + 1) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (((2 ^ (h - 2) - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha3 : ℝ) : ℂ) * qm * e3 := by
    rw [← he12, ← hphA, mul_assoc _ qm (e1 * _), ← mul_assoc qm e1, ← hphB]; ring
  rw [hc10, hc01, hc11]

private theorem sineFromPlus3Pi32H_amps (h : Nat) (hh : 3 ≤ h) (v : Nat) :
    let H : ℝ := (2 : ℝ) ^ h
    let Q : Nat := 2 ^ (h - 2)
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let c : ℂ := ((Real.cos alpha3 : ℝ) : ℂ)
    let s : ℂ := ((Real.sin alpha3 : ℝ) : ℂ)
    let e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
    let e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
    let e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
    let qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
    let a00 : ℂ := win3GPhase * r * (-s)
    let a10 : ℂ := win3GPhase * r * (-c) * e2
    let a01 : ℂ := win3GPhase * r * c * qm * e1
    let a11 : ℂ := win3GPhase * r * s * qm * e3
    let ce := fun u : Nat =>
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (u : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (u : ℝ) : ℝ) : ℂ))
    ce v * (r ^ 2 * (a00 + a10 + (a01 + a11) * phaseCoeff .forward 3)) = r ^ 2 * sineWeight3Pi32 h v ∧
    ce (v + Q) * (r ^ 2 * (a00 - a10 + (a01 - a11) * phaseCoeff .inverse 3)) = r ^ 2 * sineWeight3Pi32 h (v + Q) ∧
    ce (v + 2 * Q) * (r ^ 2 * (a00 + a10 - (a01 + a11) * phaseCoeff .forward 3)) = r ^ 2 * sineWeight3Pi32 h (v + 2 * Q) ∧
    ce (v + 3 * Q) * (r ^ 2 * (a00 - a10 - (a01 - a11) * phaseCoeff .inverse 3)) = r ^ 2 * sineWeight3Pi32 h (v + 3 * Q) := by
  dsimp only
  set H : ℝ := (2 : ℝ) ^ h
  set Q : Nat := 2 ^ (h - 2)
  have hQ : (Q : ℝ) = H / 4 := by
    dsimp only [Q, H]; rw [show h = (h - 2) + 2 by omega, pow_add]; push_cast; ring
  have hHne : H ≠ 0 := by positivity
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set c : ℂ := ((Real.cos alpha3 : ℝ) : ℂ)
  set s : ℂ := ((Real.sin alpha3 : ℝ) : ℂ)
  set e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
  set e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
  set e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)))
  set qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
  have hq_fwd : qm * phaseCoeff .forward 3 = 1 := by
    dsimp only [qm]; unfold phaseCoeff phaseAngle; rw [← Complex.exp_add]
    have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) + Complex.I * ((2 * Real.pi / (2 : ℝ) ^ 3 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero]
  have hq_inv : qm * phaseCoeff .inverse 3 = -Complex.I := by
    dsimp only [qm]; unfold phaseCoeff phaseAngle; rw [← Complex.exp_add]
    have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) + Complex.I * ((-(2 * Real.pi / (2 : ℝ) ^ 3) : ℝ) : ℂ) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, neg_mul, Complex.exp_neg, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hcent (u : Nat) :
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (u : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (u : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    have hreal : 2 * Real.pi / (2 : ℝ) ^ h * (u : ℝ) + 2 * Real.pi / (2 : ℝ) ^ (h + 1) * (u : ℝ) =
        3 * Real.pi * (u : ℝ) / H := by dsimp only [H]; rw [pow_succ]; field_simp [hHne]; ring
    simpa [Complex.ofReal_add, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
  have hI_exp : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hmI_exp : -Complex.I = Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) := by
    rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hm1_exp : (-1 : ℂ) = Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) := by
    rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
  have hI_mul (z : ℂ) : Complex.I * z = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * z := congrArg (· * z) hI_exp
  have hmI_mul (z : ℂ) : (-Complex.I) * z = Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) * z := congrArg (· * z) hmI_exp
  have hm1_mul (z : ℂ) : (-1 : ℂ) * z = Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) * z := congrArg (· * z) hm1_exp
  have h2pi_exp (x : ℝ) (k : ℤ) :
      Complex.exp (Complex.I * (((x + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((x : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hmatch (u : Nat) (s0 s1 s2 s3 : ℂ)
      (hs0 : s0 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)))
      (hs1 : s1 * e1 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * (u : ℝ) / H : ℝ) : ℂ)))
      (hs2 : s2 * e2 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((Real.pi * (u : ℝ) / H : ℝ) : ℂ))))
      (hs3 : s3 * e3 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)))) :
      (Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (u : ℝ) : ℝ) : ℂ)) *
       Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (u : ℝ) : ℝ) : ℂ))) *
      (r ^ 2 * (win3GPhase * r * (c * (s1 * e1 - s2 * e2) - s * (s0 - s3 * e3)))) =
      r ^ 2 * sineWeight3Pi32 h u := by
    rw [hcent u]; unfold sineWeight3Pi32
    calc Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) *
          (r ^ 2 * (win3GPhase * r * (c * (s1 * e1 - s2 * e2) - s * (s0 - s3 * e3))))
        = r ^ 2 * (win3GPhase * r *
            (c * (s1 * e1 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) -
                  s2 * e2 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ))) -
             s * (s0 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) -
                  s3 * e3 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ))))) := by ring
      _ = _ := by rw [hs0, hs1, hs2, hs3]
  have hfactor00 : win3GPhase * r * (-s) + win3GPhase * r * (-c) * e2 +
      (win3GPhase * r * c * qm * e1 + win3GPhase * r * s * qm * e3) * phaseCoeff .forward 3 =
      win3GPhase * r * (c * (1 * e1 - 1 * e2) - s * (1 - 1 * e3)) := by
    calc _ = win3GPhase * r * (c * ((qm * phaseCoeff .forward 3) * e1 - e2) - s * (1 - (qm * phaseCoeff .forward 3) * e3)) := by ring
      _ = _ := by rw [hq_fwd]; ring
  have hfactor10 : win3GPhase * r * (-s) - win3GPhase * r * (-c) * e2 +
      (win3GPhase * r * c * qm * e1 - win3GPhase * r * s * qm * e3) * phaseCoeff .inverse 3 =
      win3GPhase * r * (c * ((-Complex.I) * e1 - (-1) * e2) - s * (1 - Complex.I * e3)) := by
    calc _ = win3GPhase * r * (c * ((qm * phaseCoeff .inverse 3) * e1 + e2) - s * (1 + (qm * phaseCoeff .inverse 3) * e3)) := by ring
      _ = _ := by rw [hq_inv]; ring
  have hfactor01 : win3GPhase * r * (-s) + win3GPhase * r * (-c) * e2 -
      (win3GPhase * r * c * qm * e1 + win3GPhase * r * s * qm * e3) * phaseCoeff .forward 3 =
      win3GPhase * r * (c * ((-1) * e1 - 1 * e2) - s * (1 - (-1) * e3)) := by
    calc _ = win3GPhase * r * (c * (-(qm * phaseCoeff .forward 3) * e1 - e2) - s * (1 + (qm * phaseCoeff .forward 3) * e3)) := by ring
      _ = _ := by rw [hq_fwd]; ring
  have hfactor11 : win3GPhase * r * (-s) - win3GPhase * r * (-c) * e2 -
      (win3GPhase * r * c * qm * e1 - win3GPhase * r * s * qm * e3) * phaseCoeff .inverse 3 =
      win3GPhase * r * (c * (Complex.I * e1 - (-1) * e2) - s * (1 - (-Complex.I) * e3)) := by
    calc _ = win3GPhase * r * (c * (-(qm * phaseCoeff .inverse 3) * e1 + e2) - s * (1 - (qm * phaseCoeff .inverse 3) * e3)) := by ring
      _ = _ := by rw [hq_inv]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfactor00]
    exact hmatch v 1 1 1 1
      (by simp only [one_mul])
      (by dsimp only [e1]; rw [one_mul, ← Complex.exp_add]; congr 1
          have : -(2 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * (v : ℝ) / H = Real.pi * (v : ℝ) / H := by ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
      (by dsimp only [e2]; rw [one_mul, ← Complex.exp_add]; congr 1
          have : -(4 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * (v : ℝ) / H = -(Real.pi * (v : ℝ) / H) := by ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
      (by dsimp only [e3]; rw [one_mul, ← Complex.exp_add]; congr 1
          have : -(6 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * (v : ℝ) / H = -(3 * Real.pi * (v : ℝ) / H) := by ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
  · rw [hfactor10]
    exact hmatch (v + Q) 1 (-Complex.I) (-1) Complex.I
      (by simp only [one_mul])
      (by dsimp only [e1]; rw [hmI_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1
          have : -(Real.pi / 2) + -(2 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + Q : Nat) : ℝ) / H =
              Real.pi * ((v + Q : Nat) : ℝ) / H := by push_cast; rw [hQ]; field_simp [hHne]; ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
      (by dsimp only [e2]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((-(Real.pi * ((v + Q : Nat) : ℝ) / H) + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(4 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + Q : Nat) : ℝ) / H =
                -(Real.pi * ((v + Q : Nat) : ℝ) / H) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
      (by dsimp only [e3]; rw [hI_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + -(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((-(3 * Real.pi * ((v + Q : Nat) : ℝ) / H) + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi / 2 + -(6 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + Q : Nat) : ℝ) / H =
                -(3 * Real.pi * ((v + Q : Nat) : ℝ) / H) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
  · rw [hfactor01]
    exact hmatch (v + 2 * Q) 1 (-1) 1 (-1)
      (by simp only [one_mul])
      (by dsimp only [e1]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((2 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((Real.pi * ((v + 2 * Q : Nat) : ℝ) / H + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(2 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H =
                Real.pi * ((v + 2 * Q : Nat) : ℝ) / H + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp])
      (by dsimp only [e2]; rw [one_mul, ← Complex.exp_add]
          have h1 : -(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((-(Real.pi * ((v + 2 * Q : Nat) : ℝ) / H) + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : -(4 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H =
                -(Real.pi * ((v + 2 * Q : Nat) : ℝ) / H) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
      (by dsimp only [e3]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((-(3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H) + ((2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(6 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H =
                -(3 * Real.pi * ((v + 2 * Q : Nat) : ℝ) / H) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
  · rw [hfactor11]
    exact hmatch (v + 3 * Q) 1 Complex.I (-1) (-Complex.I)
      (by simp only [one_mul])
      (by dsimp only [e1]; rw [hI_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + -(Complex.I * ((2 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((Real.pi * ((v + 3 * Q : Nat) : ℝ) / H + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi / 2 + -(2 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H =
                Real.pi * ((v + 3 * Q : Nat) : ℝ) / H + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp])
      (by dsimp only [e2]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((4 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((-(Real.pi * ((v + 3 * Q : Nat) : ℝ) / H) + ((2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(4 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H =
                -(Real.pi * ((v + 3 * Q : Nat) : ℝ) / H) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
      (by dsimp only [e3]; rw [hmI_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) + -(Complex.I * ((6 * Real.pi * (v : ℝ) / H : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H : ℝ) : ℂ) =
              Complex.I * (((-(3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H) + ((2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : -(Real.pi / 2) + -(6 * Real.pi * (v : ℝ) / H) + 3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H =
                -(3 * Real.pi * ((v + 3 * Q : Nat) : ℝ) / H) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; rw [hQ]; field_simp [hHne]; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])

/-- Exact action of 2-mode `α = 3π/32` `sineFromPlus3Pi32H h ws` on any clean `h`-wire bank (`h ≥ 3`). -/
theorem sineFromPlus3Pi32H_ket (h : Nat) (hh : 3 ≤ h) (ws : List Wire) (hl : ws.length = h) (hnd : ws.Nodup)
    (s : BasisState) (hclean : Clean ws s) :
    Quantum.run (sineFromPlus3Pi32H h ws) (Quantum.run (ws.map Gate.H) (ket s)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ h) •
        ((fourierOutcomes h).map (fun bs =>
          sineWeight3Pi32 h (boolWordToNat bs) • ket (phaseWordState ws bs s))).sum := by
  let lo := ws.take (h - 2)
  let wA := ws.getD (h - 2) 0
  let wB := ws.getD (h - 1) 0
  have hws : ws = lo ++ [wA, wB] := ws_split_h_2 h hh ws hl
  have hlo_len : lo.length = h - 2 := by simp [lo, hl]
  have hnd' : (lo ++ [wA, wB]).Nodup := by rwa [← hws]
  have hlo_nd : lo.Nodup := (List.nodup_append.mp hnd').1
  have hAB_nd : [wA, wB].Nodup := (List.nodup_append.mp hnd').2.1
  have hwAB : wA ≠ wB := by simp at hAB_nd; exact hAB_nd
  have hwA_not : wA ∉ lo := fun hm => (List.nodup_append.mp hnd').2.2 wA hm wA (by simp) rfl
  have hwB_not : wB ∉ lo := fun hm => (List.nodup_append.mp hnd').2.2 wB hm wB (by simp) rfl
  have hclean_lo : Clean lo s := fun w hm => hclean w (by rw [hws]; exact List.mem_append_left _ hm)
  have hclean_wA : s wA = false := hclean wA (by rw [hws]; simp)
  have hclean_wB : s wB = false := hclean wB (by rw [hws]; simp)
  have hH_split : Quantum.run (ws.map Gate.H) (ket s) =
      Quantum.run [.H wA, .H wB] (Quantum.run (lo.map Gate.H) (ket s)) := by
    rw [hws, List.map_append, Quantum.run_append]; rfl
  rw [hH_split, phaseHadamards_uniform lo hlo_nd s hclean_lo, hlo_len]
  simp only [phaseUniformSum, hlo_len, map_smul, stateLinear_list_sum, List.map_map, Function.comp_def]
  have hcenter (u : Nat) (x : ℂ) (st : BasisState) (hu : tableAddressValue ws st = u) :
      Quantum.run (centerLoop ws h) (Quantum.run (centerLoop ws (h + 1)) (x • ket st)) =
      (Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ h) * (u : ℝ) : ℝ) : ℂ)) *
       Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ (h + 1)) * (u : ℝ) : ℝ) : ℂ)) * x) • ket st := by
    simp only [map_smul, centerLoop_ket ws (h + 1) (by omega), centerLoop_ket ws h (by omega), hu, smul_smul]
    congr 1; ring
  have hswap4 (x0 x1 x2 x3 : State) : x0 + x1 + x2 + x3 = x0 + x2 + x1 + x3 :=
    congrArg (· + x3) (add_right_comm x0 x1 x2)
  have hterm (bs : List Bool) (hbs : bs ∈ fourierOutcomes (h - 2)) :
      Quantum.run (sineFromPlus3Pi32H h ws) (Quantum.run [.H wA, .H wB] (ket (phaseWordState lo bs s))) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) •
        (sineWeight3Pi32 h (boolWordToNat (bs ++ [false, false])) • ket (phaseWordState ws (bs ++ [false, false]) s) +
         sineWeight3Pi32 h (boolWordToNat (bs ++ [false, true])) • ket (phaseWordState ws (bs ++ [false, true]) s) +
         sineWeight3Pi32 h (boolWordToNat (bs ++ [true, false])) • ket (phaseWordState ws (bs ++ [true, false]) s) +
         sineWeight3Pi32 h (boolWordToNat (bs ++ [true, true])) • ket (phaseWordState ws (bs ++ [true, true]) s)) := by
    have hbl : bs.length = h - 2 := (fourierOutcomes_mem (h - 2) bs).mp hbs
    let t := phaseWordState lo bs s
    have ht_wA : t wA = false := (phaseWordState_frame lo bs s wA hwA_not).trans hclean_wA
    have ht_wB : t wB = false := (phaseWordState_frame lo bs s wB hwB_not).trans hclean_wB
    set v : Nat := boolWordToNat bs
    have ht_lo : tableAddressValue lo t = v :=
      tableAddressValue_phaseWordState lo hlo_nd bs (hbl.trans hlo_len.symm) s
    have hrun : Quantum.run (sineFromPlus3Pi32H h ws) (Quantum.run [.H wA, .H wB] (ket t)) =
        Quantum.run (centerLoop ws h) (Quantum.run (centerLoop ws (h + 1))
          (Quantum.run [.H wB] (Quantum.run (cPhaseBlock wB wA 3)
            (Quantum.run [.H wA] (Quantum.run (cPhaseLoop wA lo h)
              (Quantum.run (cPhaseLoop wB lo (h + 1))
                (Quantum.run
                  ([.P .forward 1 wA, .P .forward 4 wB, .P .forward 6 wB, .P .forward 7 wB, .H wB, .X wB, .P .forward 2 wB, .CX wA wB,
                    .P .inverse 2 wA, .P .forward h wA, .P .inverse 2 wB, .P .forward (h + 1) wB] : Circuit)
                  (Quantum.run [.H wA, .H wB] (ket t))))))))) := by
      simp only [sineFromPlus3Pi32H, lo, wA, wB, Quantum.run_append]
    rw [hrun, sineFromPlus3Pi32H_prep h wA wB hwAB t ht_wA ht_wB]
    have hcp := sineFromPlus3Pi32H_cphase h hh lo wA wB hwAB hlo_len hwA_not hwB_not t v ht_lo
    dsimp only at hcp; rw [hcp]
    have hpost := sineFromPlus3Pi32H_post wA wB hwAB t
      (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha3 : ℝ) : ℂ)))
      (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha3 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ))))
      (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha3 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ))))
      (win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha3 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ))))
    dsimp only at hpost; rw [hpost]
    have ht00' : (t[wA ↦ false])[wB ↦ false] = phaseWordState ws (bs ++ [false, false]) s := by
      rw [hws, phaseWordState_append lo ([wA, wB]) bs ([false, false]) (hbl.trans hlo_len.symm) s]; rfl
    have ht10' : (t[wA ↦ true])[wB ↦ false] = phaseWordState ws (bs ++ [true, false]) s := by
      rw [hws, phaseWordState_append lo ([wA, wB]) bs ([true, false]) (hbl.trans hlo_len.symm) s]; rfl
    have ht01' : (t[wA ↦ false])[wB ↦ true] = phaseWordState ws (bs ++ [false, true]) s := by
      rw [hws, phaseWordState_append lo ([wA, wB]) bs ([false, true]) (hbl.trans hlo_len.symm) s]; rfl
    have ht11' : (t[wA ↦ true])[wB ↦ true] = phaseWordState ws (bs ++ [true, true]) s := by
      rw [hws, phaseWordState_append lo ([wA, wB]) bs ([true, true]) (hbl.trans hlo_len.symm) s]; rfl
    set Q : Nat := 2 ^ (h - 2)
    have hv00 : boolWordToNat (bs ++ [false, false]) = v := by rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v]
    have hv10 : boolWordToNat (bs ++ [true, false]) = v + Q := by rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v, Q]
    have hv01 : boolWordToNat (bs ++ [false, true]) = v + 2 * Q := by
      rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v, Q]; ring
    have hv11 : boolWordToNat (bs ++ [true, true]) = v + 3 * Q := by
      rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v, Q]; ring
    have haddr (b2 : List Bool) (hb2 : b2.length = 2) :
        tableAddressValue ws (phaseWordState ws (bs ++ b2) s) = boolWordToNat (bs ++ b2) :=
      tableAddressValue_phaseWordState ws hnd _ (by simp [hbl, hb2, hl]; omega) s
    rw [ht00', ht10', ht01', ht11']
    simp only [map_add]
    rw [hcenter v _ _ (by rw [haddr _ rfl, hv00]),
      hcenter (v + Q) _ _ (by rw [haddr _ rfl, hv10]),
      hcenter (v + 2 * Q) _ _ (by rw [haddr _ rfl, hv01]),
      hcenter (v + 3 * Q) _ _ (by rw [haddr _ rfl, hv11]),
      hv00, hv10, hv01, hv11]
    have hamps := sineFromPlus3Pi32H_amps h hh v
    dsimp only at hamps
    rw [hamps.1, hamps.2.1, hamps.2.2.1, hamps.2.2.2]
    simp only [smul_add, smul_smul]
    exact hswap4 _ _ _ _
  have hmap : ((fourierOutcomes (h - 2)).map (fun bs =>
      Quantum.run (sineFromPlus3Pi32H h ws) (Quantum.run [.H wA, .H wB] (ket (phaseWordState lo bs s))))).sum =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) •
        ((fourierOutcomes h).map (fun bs =>
          sineWeight3Pi32 h (boolWordToNat bs) • ket (phaseWordState ws bs s))).sum := by
    rw [List.map_congr_left hterm]
    rw [show h = (h - 2) + 2 by omega, fourierOutcomes_add (h - 2) 2, fourierOutcomes_two]
    simp only [List.map_cons, List.map_nil, List.map_flatMap, List.flatMap_map]
    have hflat : ∀ (xs : List (List Bool)) (f : List Bool → State),
        (xs.flatMap (fun a =>
          [f (a ++ [false, false]), f (a ++ [false, true]), f (a ++ [true, false]), f (a ++ [true, true])])).sum =
        (xs.map (fun a =>
          f (a ++ [false, false]) + f (a ++ [false, true]) + f (a ++ [true, false]) + f (a ++ [true, true]))).sum := by
      intro xs f; induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, add_assoc]
    rw [hflat (fourierOutcomes (h - 2)) (fun bs =>
      sineWeight3Pi32 ((h - 2) + 2) (boolWordToNat bs) • ket (phaseWordState ws bs s))]
    have hsmul : ∀ (xs : List (List Bool)) (c : ℂ) (f : List Bool → State),
        (xs.map (fun a => c • f a)).sum = c • (xs.map f).sum := by
      intro xs c f; induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, smul_add]
    exact hsmul _ _ _
  rw [hmap, smul_smul, ← pow_add, show h - 2 + 2 = h by omega]

/-- Exact action of `sineFromPlus3Pi32H h` on the top `h` wires of any clean bank (`h ≥ 3, h ≤ bank.length`). -/
theorem sineFromPlus3Pi32H_bank (h : Nat) (hh : 3 ≤ h) (bank : List Wire) (hw : h ≤ bank.length)
    (hnd : bank.Nodup) (s : BasisState) (hclean : Clean bank s) :
    Quantum.run (sineFromPlus3Pi32H h (bank.drop (bank.length - h))) (Quantum.run (bank.map Gate.H) (ket s)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ bank.length) •
        ((fourierOutcomes bank.length).map (fun bs =>
          sineWeight3Pi32 h (boolWordToNat bs / 2 ^ (bank.length - h)) • ket (phaseWordState bank bs s))).sum := by
  let d := bank.length - h
  let pref := bank.take d
  let top := bank.drop d
  have hbank : bank = pref ++ top := (List.take_append_drop d bank).symm
  have hpref_len : pref.length = d := by simp [pref, d]
  have htop_len : top.length = h := by simp [top, d]; omega
  have hnd' : (pref ++ top).Nodup := by rwa [← hbank]
  obtain ⟨hpref_nd, htop_nd, hdisj⟩ := List.nodup_append.mp hnd'
  have hclean_pref : Clean pref s := fun w hm => hclean w (by rw [hbank]; exact List.mem_append_left _ hm)
  have hclean_top : Clean top s := fun w hm => hclean w (by rw [hbank]; exact List.mem_append_right _ hm)
  have hH_split : Quantum.run (bank.map Gate.H) (ket s) =
      Quantum.run (top.map Gate.H) (Quantum.run (pref.map Gate.H) (ket s)) := by
    rw [hbank, List.map_append, Quantum.run_append]
  rw [hH_split, phaseHadamards_uniform pref hpref_nd s hclean_pref, hpref_len]
  simp only [phaseUniformSum, hpref_len, map_smul, stateLinear_list_sum, List.map_map, Function.comp_def]
  have hper (a : List Bool) (ha : a ∈ fourierOutcomes d) :
      Quantum.run (sineFromPlus3Pi32H h top) (Quantum.run (top.map Gate.H) (ket (phaseWordState pref a s))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ h) •
        ((fourierOutcomes h).map (fun b =>
          sineWeight3Pi32 h (boolWordToNat (a ++ b) / 2 ^ d) • ket (phaseWordState bank (a ++ b) s))).sum := by
    have hal : a.length = d := (fourierOutcomes_mem d a).mp ha
    have hct : Clean top (phaseWordState pref a s) := fun w hm => by
      rw [phaseWordState_frame pref a s w (fun hp => hdisj w hp w hm rfl)]; exact hclean_top w hm
    rw [sineFromPlus3Pi32H_ket h hh top htop_len htop_nd (phaseWordState pref a s) hct]
    congr 1; apply congrArg List.sum; apply List.map_congr_left; intro b _
    have hdiv : boolWordToNat (a ++ b) / 2 ^ d = boolWordToNat b := by
      rw [boolWordToNat_append, hal, Nat.add_mul_div_left _ _ (pow_pos (by decide) d),
        Nat.div_eq_of_lt (by simpa [hal] using boolWordToNat_lt a), Nat.zero_add]
    have hst : phaseWordState top b (phaseWordState pref a s) = phaseWordState bank (a ++ b) s := by
      rw [hbank, phaseWordState_append pref top a b (hal.trans hpref_len.symm) s]
    rw [hdiv, hst]
  rw [List.map_congr_left hper]
  have hsmul : ∀ (xs : List (List Bool)) (c : ℂ) (f : List Bool → State),
      (xs.map (fun a => c • f a)).sum = c • (xs.map f).sum := by
    intro xs c f; induction xs with | nil => simp | cons x xs ih => simp [ih, smul_add]
  have hflat_sum : ∀ (xs : List (List Bool)) (f : List Bool → List State),
      (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
    intro xs f; induction xs with | nil => simp | cons x xs ih => simp [ih]
  rw [hsmul, smul_smul, ← pow_add]
  have hlen : d + h = bank.length := by omega
  rw [← hlen, fourierOutcomes_add d h, List.map_flatMap]
  congr 1; rw [hflat_sum]; apply congrArg List.sum; apply List.map_congr_left; intro a _
  simp [List.map_map, Function.comp_def, Nat.add_sub_cancel]

theorem sineFromPlus3Pi32_bank (bank : List Wire) (hw : 10 ≤ bank.length) (hnd : bank.Nodup)
    (s : BasisState) (hclean : Clean bank s) :
    Quantum.run (sineFromPlus3Pi32 (bank.drop (bank.length - 10))) (Quantum.run (bank.map Gate.H) (ket s)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ bank.length) •
        ((fourierOutcomes bank.length).map (fun bs =>
          sineWeight3Pi32 10 (boolWordToNat bs / 2 ^ (bank.length - 10)) • ket (phaseWordState bank bs s))).sum :=
  sineFromPlus3Pi32H_bank 10 (by decide) bank hw hnd s hclean

/-! ### Static circuit properties (`wellFormed`, `wires`, `length`, `weight4`, `largePhase_false`) -/

theorem sineFromPlus3Pi32H_wellFormed (h : Nat) (hh : 3 ≤ h) (ws : List Wire)
    (hl : ws.length = h) (hnd : ws.Nodup) :
    CircuitWellFormed (sineFromPlus3Pi32H h ws) := by
  have hws := ws_split_h_2 h hh ws hl
  have hnd' : (ws.take (h - 2) ++ [ws.getD (h - 2) 0, ws.getD (h - 1) 0]).Nodup := by rwa [← hws]
  have hAB : ws.getD (h - 2) 0 ≠ ws.getD (h - 1) 0 := by
    have := (List.nodup_append.mp hnd').2.1; simp at this; exact this
  have hAB' : ws[h - 2]?.getD 0 ≠ ws[h - 1]?.getD 0 := by simpa using hAB
  have hA_not : ws.getD (h - 2) 0 ∉ ws.take (h - 2) := fun hm =>
    (List.nodup_append.mp hnd').2.2 _ hm _ (by simp) rfl
  have hB_not : ws.getD (h - 1) 0 ∉ ws.take (h - 2) := fun hm =>
    (List.nodup_append.mp hnd').2.2 _ hm _ (by simp) rfl
  unfold sineFromPlus3Pi32H
  simp only [circuitWellFormed_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, cPhaseLoop_wf _ _ _ hB_not⟩, cPhaseLoop_wf _ _ _ hA_not⟩,
    by simp [CircuitWellFormed, Gate.WellFormed]⟩,
    by simp [cPhaseBlock, CircuitWellFormed, Gate.WellFormed, hAB', hAB'.symm]⟩,
    by simp [CircuitWellFormed, Gate.WellFormed]⟩,
    centerLoop_wf _ _⟩, centerLoop_wf _ _⟩
  simp [CircuitWellFormed, Gate.WellFormed, hAB', hAB'.symm]

theorem sineFromPlus3Pi32H_wires (h : Nat) (hh : 3 ≤ h) (ws : List Wire) (hl : ws.length = h) :
    circuitWires (sineFromPlus3Pi32H h ws) ⊆ ws := by
  have hlo_sub : ws.take (h - 2) ⊆ ws := List.take_subset (h - 2) ws
  have hwA_mem : ws.getD (h - 2) 0 ∈ ws := by
    rw [List.getD_eq_getElem _ _ (by omega : h - 2 < ws.length)]
    exact List.getElem_mem (by omega)
  have hwB_mem : ws.getD (h - 1) 0 ∈ ws := by
    rw [List.getD_eq_getElem _ _ (by omega : h - 1 < ws.length)]
    exact List.getElem_mem (by omega)
  have hcpl_sub : ∀ (c : Wire) (ts : List Wire) (k : Nat), c ∈ ws → ts ⊆ ws → circuitWires (cPhaseLoop c ts k) ⊆ ws := by
    intro c ts; induction ts with
    | nil => intro _ _ _ w hw; simp [cPhaseLoop, circuitWires] at hw
    | cons t ts ih =>
      intro k hc hts w hw
      rw [cPhaseLoop.eq_def] at hw
      simp only [MeasuredClear.circuitWires_append, List.mem_append] at hw
      rcases hw with hw | hw
      · simp [cPhaseBlock, circuitWires, gateWires] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> first | exact hts List.mem_cons_self | exact hc
      · exact ih (k - 1) hc (fun x hx => hts (List.mem_cons_of_mem _ hx)) hw
  have hcl_sub : ∀ (ts : List Wire) (k : Nat), ts ⊆ ws → circuitWires (centerLoop ts k) ⊆ ws := by
    intro ts; induction ts with
    | nil => intro _ _ w hw; simp [centerLoop, circuitWires] at hw
    | cons t ts ih =>
      intro k hts w hw
      change w ∈ circuitWires ([.P .forward k t] ++ centerLoop ts (k - 1)) at hw
      simp only [MeasuredClear.circuitWires_append, List.mem_append] at hw
      rcases hw with hw | hw
      · simp [circuitWires, gateWires] at hw; subst hw; exact hts List.mem_cons_self
      · exact ih (k - 1) (fun x hx => hts (List.mem_cons_of_mem _ hx)) hw
  unfold sineFromPlus3Pi32H
  intro w hw
  simp only [MeasuredClear.circuitWires_append, List.mem_append] at hw
  rcases hw with ((((((hpref | hw) | hw) | hw) | hcb) | hw) | hw) | hw
  · simp [circuitWires, gateWires] at hpref
    rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hwA_mem | exact hwB_mem
  · exact hcpl_sub _ _ _ hwB_mem hlo_sub hw
  · exact hcpl_sub _ _ _ hwA_mem hlo_sub hw
  · simp [circuitWires, gateWires] at hw; subst hw; exact hwA_mem
  · simp [cPhaseBlock, circuitWires, gateWires] at hcb
    rcases hcb with rfl | rfl | rfl | rfl | rfl <;> first | exact hwA_mem | exact hwB_mem
  · simp [circuitWires, gateWires] at hw; subst hw; exact hwB_mem
  · exact hcl_sub ws (h + 1) (fun _ hx => hx) hw
  · exact hcl_sub ws h (fun _ hx => hx) hw

theorem sineFromPlus3Pi32H_length (h : Nat) (hh : 3 ≤ h) (ws : List Wire) (hl : ws.length = h) :
    (sineFromPlus3Pi32H h ws).length = 10 * h + 2 := by
  have hcpl_len : ∀ (c : Wire) (ts : List Wire) (k : Nat), (cPhaseLoop c ts k).length = 4 * ts.length := by
    intro c ts; induction ts with
    | nil => intro _; rfl
    | cons _ ts ih => intro k; simp [cPhaseLoop, cPhaseBlock, ih]; omega
  have hcl_len : ∀ (ts : List Wire) (k : Nat), (centerLoop ts k).length = ts.length := by
    intro ts; induction ts with
    | nil => intro _; rfl
    | cons _ ts ih => intro k; simp [centerLoop, ih]
  unfold sineFromPlus3Pi32H
  simp only [List.length_append, List.length_cons, List.length_nil, hcpl_len, hcl_len, cPhaseBlock, List.length_take, hl]
  omega

theorem sineFromPlus3Pi32H_weight4 {n s : Nat} (h : Nat) (hh : 3 ≤ h) (ws : List Wire) (hl : ws.length = h) :
    ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) (sineFromPlus3Pi32H h ws)) = 6 * h - 2 := by
  rw [literalProgram_weight4_eq]
  unfold sineFromPlus3Pi32H
  simp only [List.map_append, List.sum_append]
  rw [cPhaseLoop_weight4 _ _ (h + 1) (by simp [hl]; omega),
    cPhaseLoop_weight4 _ _ h (by simp [hl]; omega),
    centerLoop_weight4 ws (h + 1) (by omega) (by omega),
    centerLoop_weight4_eq ws h (by omega) (by omega)]
  have hh2 : h ≠ 2 := by omega
  have hh12 : h + 1 ≠ 2 := by omega
  simp [cPhaseBlock, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
    ConditionalCatalyst.phaseTwoGate, tCost, hl, hh2, hh12]
  omega

theorem sineFromPlus3Pi32_weight4 {n s : Nat} (ws : List Wire) (hl : ws.length = 10) :
    ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) (sineFromPlus3Pi32 ws)) = 58 :=
  sineFromPlus3Pi32H_weight4 10 (by decide) ws hl

theorem sineFromPlus3Pi32H_largePhase_false (h : Nat) (hh : 3 ≤ h) (ws : List Wire)
    (cutoff : Nat) (hc : max 7 (h + 1) ≤ cutoff) :
    ∀ g ∈ sineFromPlus3Pi32H h ws, ApproximatePhase34.largePhase cutoff g = false := by
  have h1 : ∀ (c : Wire) (ts : List Wire) (k : Nat), k ≤ cutoff →
      ∀ g ∈ cPhaseLoop c ts k, ApproximatePhase34.largePhase cutoff g = false := by
    intro c ts; induction ts with
    | nil => intro _ _ _ hg; simp [cPhaseLoop] at hg
    | cons t ts ih =>
      intro k hk g hg
      rw [cPhaseLoop, List.mem_append] at hg
      rcases hg with hg | hg
      · simp only [cPhaseBlock, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;>
          simp [ApproximatePhase34.largePhase, show ¬ cutoff < k by omega]
      · exact ih (k - 1) (by omega) g hg
  have h2 : ∀ (ts : List Wire) (k : Nat), k ≤ cutoff →
      ∀ g ∈ centerLoop ts k, ApproximatePhase34.largePhase cutoff g = false := by
    intro ts; induction ts with
    | nil => intro _ _ _ hg; simp [centerLoop] at hg
    | cons t ts ih =>
      intro k hk g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [ApproximatePhase34.largePhase, show ¬ cutoff < k by omega]
      · exact ih (k - 1) (by omega) g hg
  unfold sineFromPlus3Pi32H
  intro g hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((((((hpref | hg) | hg) | rfl) | hcb) | rfl) | hg) | hg
  · rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ApproximatePhase34.largePhase, show ¬ cutoff < 1 by omega, show ¬ cutoff < 2 by omega,
        show ¬ cutoff < 4 by omega, show ¬ cutoff < 6 by omega, show ¬ cutoff < 7 by omega, show ¬ cutoff < h by omega,
        show ¬ cutoff < h + 1 by omega]
  · exact h1 _ _ (h + 1) (by omega) g hg
  · exact h1 _ _ h (by omega) g hg
  · rfl
  · simp only [cPhaseBlock, List.mem_cons, List.not_mem_nil, or_false] at hcb
    rcases hcb with rfl | rfl | rfl | rfl <;>
      simp [ApproximatePhase34.largePhase, show ¬ cutoff < 3 by omega]
  · rfl
  · exact h2 ws (h + 1) (by omega) g hg
  · exact h2 ws h (by omega) g hg

/-! ## Section 2. Amplitudes, Parseval, Exact `L²` Difference Parseval, and Far Tails -/

/-- Exact 1D phase-estimation amplitude for the `h`-bit `3π/32` odd-sine window. -/
def sinePhaseAmplitude3 (h precision : Nat) (phase : ℝ) (value : Nat) : ℂ :=
  ((2 ^ precision : Nat) : ℂ)⁻¹ *
    ∑ x ∈ Finset.range (2 ^ precision),
      sineWeight3Pi32 h (x / 2 ^ (precision - h)) *
        eigenvalue (phase - (value : ℝ) / (2 ^ precision : Nat)) ^ x

/-- Exact 2D Shor pair distribution for the `h`-bit `3π/32` window. -/
def sinePairMass3 (h r n m d : Nat) (out : Fin (2 ^ n) × Fin (2 ^ m)) : ℝ :=
  (r : ℝ)⁻¹ * ∑ k : Fin r,
    Complex.normSq (sinePhaseAmplitude3 h n ((k.val : ℝ) / r) out.1.val) *
    Complex.normSq (sinePhaseAmplitude3 h m ((((d * k.val % r : Nat) : ℝ)) / r) out.2.val)

def sineNeighborMass3 (h m r radius : ℕ) (k : Fin r) : ℝ := by
  classical
  exact ∑ x : Fin (2 ^ m), if goodNeighbor m r radius k x then
    Complex.normSq (sinePhaseAmplitude3 h m ((k.val : ℝ) / r) x.val) else 0

def sineW3 (h : Nat) (z : ℂ) : ℂ :=
  ∑ u ∈ range (2 ^ h), sineWeight3Pi32 h u * z ^ u

theorem sinePhaseAmplitude3_factor (h M : ℕ) (hM : h ≤ M) (β : ℝ) (a : ℕ) :
    let B : ℕ := 2 ^ (M - h)
    let ω := eigenvalue (β - (a : ℝ) / (2 ^ M : ℕ))
    sinePhaseAmplitude3 h M β a = ((2 ^ M : ℕ) : ℂ)⁻¹ * sineW3 h (ω ^ B) * geomB B ω := by
  dsimp only
  set B : ℕ := 2 ^ (M - h)
  set ω := eigenvalue (β - (a : ℝ) / (2 ^ M : ℕ))
  have hBpos : 0 < B := pow_pos (by decide) _
  have hN : 2 ^ M = 2 ^ h * B := by rw [← pow_add, Nat.add_sub_cancel' hM]
  unfold sinePhaseAmplitude3 sineW3 geomB
  rw [mul_assoc, Finset.sum_mul_sum]
  congr 1
  change ∑ x ∈ range (2 ^ M), sineWeight3Pi32 h (x / B) * ω ^ x = _
  rw [hN, range_mul_sum (2 ^ h) B]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro j hj
  have hdiv : (u * B + j) / B = u := by
    rw [Nat.mul_comm u B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (mem_range.mp hj), Nat.add_zero]
  rw [hdiv, pow_add, Nat.mul_comm u B, pow_mul, mul_assoc]

theorem sineWeight3Pi32_sum_normSq (h : ℕ) (hh : 3 ≤ h) :
    ∑ u ∈ range (2 ^ h), Complex.normSq (sineWeight3Pi32 h u) = (2 ^ h : ℕ) := by
  set H : ℕ := 2 ^ h
  have hHge8 : 8 ≤ H := by
    have : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    simpa [H] using this
  have hHpos : 0 < H := by omega
  have he : ∀ u ∈ range H,
      Complex.normSq (sineWeight3Pi32 h u) =
        1 - (Real.cos alpha3 ^ 2 + 2 * Real.cos alpha3 * Real.sin alpha3) *
              Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℕ)) +
            (2 * Real.cos alpha3 * Real.sin alpha3) *
              Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (H : ℕ)) -
            Real.sin alpha3 ^ 2 *
              Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) * (u : ℝ) / (H : ℕ)) := by
    intro u _
    rw [sineWeight3Pi32_normSq]
    set x : ℝ := Real.pi * (u : ℝ) / (2 : ℝ) ^ h
    have hx3 : 3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h = 3 * x := by dsimp [x]; ring
    rw [hx3]
    have hs1 : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by rw [Real.sin_sq_eq_half_sub]; ring
    have hs3 : 2 * Real.sin (3 * x) ^ 2 = 1 - Real.cos (6 * x) := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (3 * x) = 6 * x by ring]; ring
    have hprod : 2 * Real.sin x * Real.sin (3 * x) = Real.cos (2 * x) - Real.cos (4 * x) := by
      have hsub := Real.cos_sub (3 * x) x; have hadd := Real.cos_add (3 * x) x
      rw [show 3 * x - x = 2 * x by ring] at hsub; rw [show 3 * x + x = 4 * x by ring] at hadd; linarith
    have hHR : ((H : ℕ) : ℝ) = (2 : ℝ) ^ h := by dsimp [H]; push_cast; rfl
    have ha1 : 2 * x = 2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℕ) := by dsimp [x]; rw [hHR]; push_cast; ring
    have ha2 : 4 * x = 2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (H : ℕ) := by dsimp [x]; rw [hHR]; ring
    have ha3 : 6 * x = 2 * Real.pi * ((3 : ℕ) : ℝ) * (u : ℝ) / (H : ℕ) := by dsimp [x]; rw [hHR]; ring
    have hpyth := Real.sin_sq_add_cos_sq alpha3
    rw [← ha1, ← ha2, ← ha3]
    calc 2 * (Real.cos alpha3 * Real.sin x - Real.sin alpha3 * Real.sin (3 * x)) ^ 2
        = Real.cos alpha3 ^ 2 * (2 * Real.sin x ^ 2) -
            2 * Real.cos alpha3 * Real.sin alpha3 * (2 * Real.sin x * Real.sin (3 * x)) +
            Real.sin alpha3 ^ 2 * (2 * Real.sin (3 * x) ^ 2) := by ring
      _ = Real.cos alpha3 ^ 2 * (1 - Real.cos (2 * x)) -
            2 * Real.cos alpha3 * Real.sin alpha3 * (Real.cos (2 * x) - Real.cos (4 * x)) +
            Real.sin alpha3 ^ 2 * (1 - Real.cos (6 * x)) := by rw [hs1, hs3, hprod]
      _ = (Real.sin alpha3 ^ 2 + Real.cos alpha3 ^ 2) -
            (Real.cos alpha3 ^ 2 + 2 * Real.cos alpha3 * Real.sin alpha3) * Real.cos (2 * x) +
            (2 * Real.cos alpha3 * Real.sin alpha3) * Real.cos (4 * x) -
            Real.sin alpha3 ^ 2 * Real.cos (6 * x) := by ring
      _ = _ := by rw [hpyth]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnd1 : ¬ H ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnd2 : ¬ H ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnd3 : ¬ H ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  rw [sum_cos_eq_zero H 1 hHpos hnd1, sum_cos_eq_zero H 2 hHpos hnd2, sum_cos_eq_zero H 3 hHpos hnd3]
  simp

theorem sinePhaseAmplitude3_parseval (h M : ℕ) (hh : 3 ≤ h) (hM : h ≤ M) (β : ℝ) :
    ∑ a ∈ range (2 ^ M), Complex.normSq (sinePhaseAmplitude3 h M β a) = 1 := by
  set N := 2 ^ M; set H := 2 ^ h; set B := 2 ^ (M - h)
  have hNpos : 0 < N := pow_pos (by decide) M
  have hBpos : 0 < B := pow_pos (by decide) _
  have hNB : N = H * B := by rw [← pow_add, Nat.add_sub_cancel' hM]
  let f : ℕ → ℂ := fun x => sineWeight3Pi32 h (x / B) * eigenvalue (β * x)
  have hamp (a : ℕ) :
      Complex.normSq (sinePhaseAmplitude3 h M β a) =
        ((N : ℝ) ^ 2)⁻¹ * Complex.normSq (∑ x ∈ range N, f x * eigenvalue (-((a * x : ℕ) : ℝ) / N)) := by
    unfold sinePhaseAmplitude3
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast, ← sq]
    congr 2; apply Finset.sum_congr rfl; intro x _; dsimp only [f]
    rw [mul_assoc, ← eigenvalue_add, eigenvalue_pow_eq_eigenvalue_mul]
    congr 2; dsimp only [N]; push_cast; ring
  simp_rw [hamp]
  rw [← Finset.mul_sum, dft_parseval N hNpos f]
  have hf_norm (x : ℕ) : Complex.normSq (f x) = Complex.normSq (sineWeight3Pi32 h (x / B)) := by
    dsimp only [f]; rw [Complex.normSq_mul, eigenvalue_normSq, mul_one]
  simp_rw [hf_norm]
  have hsum : ∑ x ∈ range N, Complex.normSq (sineWeight3Pi32 h (x / B)) = (N : ℝ) := by
    rw [hNB, range_mul_sum H B]
    have hinner (u : ℕ) (_ : u ∈ range H) :
        ∑ j ∈ range B, Complex.normSq (sineWeight3Pi32 h ((u * B + j) / B)) =
          (B : ℝ) * Complex.normSq (sineWeight3Pi32 h u) := by
      have hcongr : ∀ j ∈ range B,
          Complex.normSq (sineWeight3Pi32 h ((u * B + j) / B)) = Complex.normSq (sineWeight3Pi32 h u) := by
        intro j hj; rw [Nat.mul_comm u B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (mem_range.mp hj), Nat.add_zero]
      rw [Finset.sum_congr rfl hcongr]; simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    dsimp only [H]; rw [sineWeight3Pi32_sum_normSq h hh]
    push_cast; ring
  rw [hsum]
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  field_simp [hNR]

theorem sineNeighborMass3_mono (h m r rad1 rad2 : ℕ) (hle : rad1 ≤ rad2) (k : Fin r) :
    sineNeighborMass3 h m r rad1 k ≤ sineNeighborMass3 h m r rad2 k := by
  classical
  unfold sineNeighborMass3; apply Finset.sum_le_sum; intro x _
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (goodNeighbor_mono hle h1)).elim
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem sineNeighborMass3_le_one (h m : ℕ) (hh : 3 ≤ h) (hm : h ≤ m) (r radius : ℕ) (k : Fin r) :
    sineNeighborMass3 h m r radius k ≤ 1 := by
  classical
  unfold sineNeighborMass3
  calc ∑ x : Fin (2 ^ m), (if goodNeighbor m r radius k x then
        Complex.normSq (sinePhaseAmplitude3 h m ((k.val : ℝ) / r) x.val) else 0)
      ≤ ∑ x : Fin (2 ^ m), Complex.normSq (sinePhaseAmplitude3 h m ((k.val : ℝ) / r) x.val) := by
        apply Finset.sum_le_sum; intro x _; split_ifs; exact le_rfl; exact Complex.normSq_nonneg _
    _ = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun a => Complex.normSq (sinePhaseAmplitude3 h m ((k.val : ℝ) / r) a))]
        exact sinePhaseAmplitude3_parseval h m hh hm _

private theorem sum_cos_shift_eq_zero (H k : ℕ) (hH : 0 < H) (hndvd : ¬ H ∣ k) (φ : ℝ) :
    ∑ u ∈ range H, Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (H : ℝ) + φ) = 0 := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  set ω : ℂ := eigenvalue ((k : ℝ) / H)
  have hω_ne : ω ≠ 1 := by
    intro h1
    have h0 := normSq_eigenvalue_sub_one ((k : ℝ) / H)
    change Complex.normSq (ω - 1) = _ at h0
    rw [h1, sub_self, Complex.normSq_zero] at h0
    have hsin0 : Real.sin (Real.pi * ((k : ℝ) / H)) = 0 := by nlinarith [sq_nonneg (Real.sin (Real.pi * ((k : ℝ) / H)))]
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    have hm_eq : (k : ℝ) = (m : ℝ) * (H : ℝ) := by
      have : Real.pi * ((k : ℝ) / H) = (m : ℝ) * Real.pi := by linarith
      have hdiv : (k : ℝ) / H = (m : ℝ) := by nlinarith [Real.pi_pos]
      field_simp [hHR.ne'] at hdiv; linarith
    have hmZ : (k : ℤ) = m * (H : ℤ) := by exact_mod_cast hm_eq
    have hmnn : 0 ≤ m := by nlinarith [show (0 : ℤ) ≤ (k : ℤ) from Int.natCast_nonneg k, show (0 : ℤ) < (H : ℤ) from by omega]
    refine hndvd ⟨m.toNat, ?_⟩
    have hmt : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmnn
    have hZ : (k : ℤ) = (H : ℤ) * (m.toNat : ℤ) := by rw [hmt]; linarith
    exact_mod_cast hZ
  have hωH : ω ^ H = 1 := by
    dsimp only [ω]; rw [eigenvalue_pow_eq_eigenvalue_mul]
    have : (H : ℝ) * ((k : ℝ) / H) = (k : ℝ) := by field_simp [hHR.ne']
    rw [this]; unfold eigenvalue
    rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul_two_pi_mul_I]
  have hsum0 : ∑ u ∈ range H, ω ^ u = 0 := by rw [geom_sum_eq hω_ne, hωH, sub_self, zero_div]
  have hterm (u : ℕ) : Real.cos (2 * Real.pi * (k : ℝ) * (u : ℝ) / (H : ℝ) + φ) =
      (Complex.exp (Complex.I * (φ : ℂ)) * ω ^ u).re := by
    dsimp only [ω]; rw [eigenvalue_pow_eq_eigenvalue_mul]; unfold eigenvalue
    rw [← Complex.exp_add]
    have harg : Complex.I * (φ : ℂ) + Complex.I * ((2 * Real.pi * ((u : ℝ) * ((k : ℝ) / H)) : ℝ) : ℂ) =
        ((2 * Real.pi * (k : ℝ) * (u : ℝ) / (H : ℝ) + φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, hsum0, mul_zero, Complex.zero_re]

theorem one_sub_mul_sineW3 (h : ℕ) (hh : 1 ≤ h) (z : ℂ) :
    (1 - z) * sineW3 h z =
      (-sineWeight3Pi32 h (2 ^ h - 1) * z ^ (2 ^ h)) +
      ∑ u ∈ range (2 ^ h - 1), (sineWeight3Pi32 h (u + 1) - sineWeight3Pi32 h u) * z ^ (u + 1) := by
  set H := 2 ^ h
  have hH1 : 1 ≤ H := Nat.one_le_pow h 2 (by decide)
  unfold sineW3
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hsplit : ∑ u ∈ range H, sineWeight3Pi32 h u * z ^ u =
      sineWeight3Pi32 h 0 * z ^ 0 + ∑ u ∈ range (H - 1), sineWeight3Pi32 h (u + 1) * z ^ (u + 1) := by
    have := Finset.sum_range_succ' (fun u => sineWeight3Pi32 h u * z ^ u) (H - 1)
    rw [Nat.sub_add_cancel hH1] at this; exact this.trans (add_comm _ _)
  have hsplit2 : ∑ u ∈ range H, z * (sineWeight3Pi32 h u * z ^ u) =
      (∑ u ∈ range (H - 1), sineWeight3Pi32 h u * z ^ (u + 1)) + sineWeight3Pi32 h (H - 1) * z ^ H := by
    have hHeq : H = H - 1 + 1 := by omega
    conv_lhs => rw [hHeq]
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro u _; rw [pow_succ]; ring
    · rw [show z ^ H = z ^ (H - 1) * z by rw [← pow_succ, Nat.sub_add_cancel hH1]]; ring
  rw [hsplit, hsplit2, sineWeight3Pi32_zero h, zero_mul, zero_add]
  have hsub : (∑ u ∈ range (H - 1), sineWeight3Pi32 h (u + 1) * z ^ (u + 1)) -
      (∑ u ∈ range (H - 1), sineWeight3Pi32 h u * z ^ (u + 1)) =
      ∑ u ∈ range (H - 1), (sineWeight3Pi32 h (u + 1) - sineWeight3Pi32 h u) * z ^ (u + 1) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
  rw [← hsub]; ring

/-- Exact `L²` difference Parseval for ANY `h ≥ 3` (`H = 2^h`, `M ≥ h`):
    `∑_{r=0}^{H-1} |(z_r - 1) sineW3 h z_r|² ≤ (1675/1000) * π²`, independent of `h`! -/
theorem sineW3_diff_parseval (h M : ℕ) (hh : 3 ≤ h) (hM : h ≤ M) (β : ℝ) :
    let H : ℕ := 2 ^ h
    let B : ℕ := 2 ^ (M - h)
    ∑ r ∈ range H, Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / H) - 1) *
      sineW3 h (eigenvalue ((B : ℝ) * β - (r : ℝ) / H))) ≤ (1675 / 1000 : ℝ) * Real.pi ^ 2 := by
  dsimp only
  set H : ℕ := 2 ^ h
  set B : ℕ := 2 ^ (M - h)
  have hHge8 : 8 ≤ H := by
    have : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    simpa [H] using this
  have hHpos : 0 < H := by omega
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  let d : ℕ → ℂ := fun u =>
    if u = 0 then -sineWeight3Pi32 h (H - 1) * eigenvalue ((H * B : ℕ) * β)
    else sineWeight3Pi32 h u - sineWeight3Pi32 h (u - 1)
  let g : ℕ → ℂ := fun u => d u * eigenvalue ((B : ℝ) * β * u)
  have hmatch (r : ℕ) :
      Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / H) - 1) *
        sineW3 h (eigenvalue ((B : ℝ) * β - (r : ℝ) / H))) =
      Complex.normSq (∑ u ∈ range H, g u * eigenvalue (-((r * u : ℕ) : ℝ) / H)) := by
    set z := eigenvalue ((B : ℝ) * β - (r : ℝ) / H)
    have hneg : (z - 1) * sineW3 h z = -((1 - z) * sineW3 h z) := by ring
    rw [hneg, Complex.normSq_neg, one_sub_mul_sineW3 h (by omega)]
    congr 1
    have hzH : z ^ H = eigenvalue ((H * B : ℕ) * β) := by
      unfold z; rw [eigenvalue_pow_eq_eigenvalue_mul]
      have harg : (H : ℝ) * ((B : ℝ) * β - (r : ℝ) / H) = ((H * B : ℕ) : ℝ) * β - (r : ℤ) := by
        push_cast; field_simp [hHR.ne']
      rw [harg, eigenvalue_sub_int]
    have hzu (u : ℕ) : g u * eigenvalue (-((r * u : ℕ) : ℝ) / H) = d u * z ^ u := by
      dsimp only [g, z]; rw [mul_assoc, ← eigenvalue_add, eigenvalue_pow_eq_eigenvalue_mul]
      congr 2; push_cast; ring
    simp_rw [hzu]
    have hHeq : H = H - 1 + 1 := by omega
    conv_rhs => rw [hHeq]
    rw [Finset.sum_range_succ' _ (H - 1)]
    simp only [d, ↓reduceIte, pow_zero, mul_one, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    have hzH' : z ^ (2 ^ h) = eigenvalue (((2 ^ h) * B : ℕ) * β) := hzH
    rw [hzH']; dsimp only [H]; ring
  simp_rw [hmatch]
  rw [dft_parseval H hHpos g]
  have hshift : ∑ u ∈ range H, Complex.normSq (g u) =
      ∑ u ∈ range H, Complex.normSq (sineWeight3Pi32 h (u + 1) - sineWeight3Pi32 h u) := by
    have hg0 : Complex.normSq (g 0) = Complex.normSq (sineWeight3Pi32 h H - sineWeight3Pi32 h (H - 1)) := by
      dsimp only [g, d]; simp only [↓reduceIte, Nat.cast_zero, mul_zero]
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg, eigenvalue_normSq, eigenvalue_normSq,
        mul_one, mul_one, sineWeight3Pi32_pow_two h, zero_sub, Complex.normSq_neg]
    have hgs (u : ℕ) : Complex.normSq (g (u + 1)) = Complex.normSq (sineWeight3Pi32 h (u + 1) - sineWeight3Pi32 h u) := by
      dsimp only [g, d]; simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Complex.normSq_mul, eigenvalue_normSq, mul_one]
    have hHeq : H = H - 1 + 1 := by omega
    conv_lhs => rw [hHeq]
    conv_rhs => rw [hHeq]
    rw [Finset.sum_range_succ' _ (H - 1), Finset.sum_range_succ _ (H - 1)]
    simp_rw [hgs]; rw [hg0, ← hHeq, add_comm]
  rw [hshift]
  set A : ℝ := 2 * Real.cos alpha3 * Real.sin (Real.pi / (2 * H))
  set B' : ℝ := 2 * Real.sin alpha3 * Real.sin (3 * Real.pi / (2 * H))
  have hHR2 : (2 : ℝ) ^ h = (H : ℝ) := by dsimp [H]; push_cast; rfl
  have hterm (u : ℕ) (_ : u ∈ range H) :
      Complex.normSq (sineWeight3Pi32 h (u + 1) - sineWeight3Pi32 h u) =
        (A ^ 2 + B' ^ 2) +
        (A ^ 2 - 2 * A * B') * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + Real.pi / H) -
        (2 * A * B') * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 2 * Real.pi / H) +
        B' ^ 2 * Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 3 * Real.pi / H) := by
    rw [sineWeight3Pi32_eq_sin, sineWeight3Pi32_eq_sin, ← mul_sub, ← Complex.ofReal_sub,
      Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, win3GPhase_normSq, one_mul,
      Complex.normSq_ofReal, Complex.normSq_I, mul_one, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num), ← sq]
    set θ : ℝ := Real.pi * ((u : ℝ) + 1 / 2) / H
    have hd1 : Real.sin (Real.pi * ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ h) - Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) =
        2 * Real.sin (Real.pi / (2 * H)) * Real.cos θ := by
      rw [Real.sin_sub_sin, hHR2]; push_cast
      have h1 : (Real.pi * ((u : ℝ) + 1) / H - Real.pi * (u : ℝ) / H) / 2 = Real.pi / (2 * H) := by field_simp [hHR.ne']; ring
      have h2 : (Real.pi * ((u : ℝ) + 1) / H + Real.pi * (u : ℝ) / H) / 2 = θ := by dsimp [θ]; field_simp [hHR.ne']; ring
      rw [h1, h2]
    have hd3 : Real.sin (3 * Real.pi * ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ h) - Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) =
        2 * Real.sin (3 * Real.pi / (2 * H)) * Real.cos (3 * θ) := by
      rw [Real.sin_sub_sin, hHR2]; push_cast
      have h1 : (3 * Real.pi * ((u : ℝ) + 1) / H - 3 * Real.pi * (u : ℝ) / H) / 2 = 3 * Real.pi / (2 * H) := by field_simp [hHR.ne']; ring
      have h2 : (3 * Real.pi * ((u : ℝ) + 1) / H + 3 * Real.pi * (u : ℝ) / H) / 2 = 3 * θ := by dsimp [θ]; field_simp [hHR.ne']; ring
      rw [h1, h2]
    have hdiff : Real.cos alpha3 * Real.sin (Real.pi * ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ h) -
        Real.sin alpha3 * Real.sin (3 * Real.pi * ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ h) -
        (Real.cos alpha3 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
         Real.sin alpha3 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)) =
        A * Real.cos θ - B' * Real.cos (3 * θ) := by
      calc _ = Real.cos alpha3 * (Real.sin (Real.pi * ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ h) -
                Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h)) -
              Real.sin alpha3 * (Real.sin (3 * Real.pi * ((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ h) -
                Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)) := by ring
        _ = _ := by rw [hd1, hd3]; dsimp [A, B']; ring
    rw [hdiff]
    have hc1 : 2 * Real.cos θ ^ 2 = 1 + Real.cos (2 * θ) := by have := Real.cos_two_mul θ; linarith
    have hc3 : 2 * Real.cos (3 * θ) ^ 2 = 1 + Real.cos (6 * θ) := by
      have := Real.cos_two_mul (3 * θ); rw [show 2 * (3 * θ) = 6 * θ by ring] at this; linarith
    have hprod : 2 * Real.cos θ * Real.cos (3 * θ) = Real.cos (2 * θ) + Real.cos (4 * θ) := by
      have h1 := Real.cos_sub (3 * θ) θ; have h2 := Real.cos_add (3 * θ) θ
      rw [show 3 * θ - θ = 2 * θ by ring] at h1; rw [show 3 * θ + θ = 4 * θ by ring] at h2; linarith
    have h2t : 2 * θ = 2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + Real.pi / H := by
      dsimp [θ]; push_cast; field_simp [hHR.ne']
    have h4t : 4 * θ = 2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 2 * Real.pi / H := by
      dsimp [θ]; field_simp [hHR.ne']; ring
    have h6t : 6 * θ = 2 * Real.pi * ((3 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 3 * Real.pi / H := by
      dsimp [θ]; field_simp [hHR.ne']; ring
    rw [← h2t, ← h4t, ← h6t]
    calc 2 * (A * Real.cos θ - B' * Real.cos (3 * θ)) ^ 2
        = A ^ 2 * (2 * Real.cos θ ^ 2) - 2 * A * B' * (2 * Real.cos θ * Real.cos (3 * θ)) +
            B' ^ 2 * (2 * Real.cos (3 * θ) ^ 2) := by ring
      _ = A ^ 2 * (1 + Real.cos (2 * θ)) - 2 * A * B' * (Real.cos (2 * θ) + Real.cos (4 * θ)) +
            B' ^ 2 * (1 + Real.cos (6 * θ)) := by rw [hc1, hc3, hprod]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnd1 : ¬ H ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnd2 : ¬ H ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hnd3 : ¬ H ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  rw [sum_cos_shift_eq_zero H 1 hHpos hnd1 _, sum_cos_shift_eq_zero H 2 hHpos hnd2 _,
    sum_cos_shift_eq_zero H 3 hHpos hnd3 _]
  simp only [mul_zero, add_zero, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs1 : Real.sin (Real.pi / (2 * H)) ^ 2 ≤ (Real.pi / (2 * H)) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi / (2 * H)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * H)]
        have : (8 : ℝ) ≤ H := by exact_mod_cast hHge8
        nlinarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 (Real.sin_le (by positivity)) 2
  have hs3 : Real.sin (3 * Real.pi / (2 * H)) ^ 2 ≤ (3 * Real.pi / (2 * H)) ^ 2 := by
    have h0 : 0 ≤ Real.sin (3 * Real.pi / (2 * H)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * H)]
        have : (8 : ℝ) ≤ H := by exact_mod_cast hHge8
        nlinarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 (Real.sin_le (by positivity)) 2
  have hA2 : A ^ 2 ≤ Real.cos alpha3 ^ 2 * Real.pi ^ 2 / (H : ℝ) ^ 2 := by
    dsimp [A]; rw [mul_pow, mul_pow]
    calc 2 ^ 2 * Real.cos alpha3 ^ 2 * Real.sin (Real.pi / (2 * H)) ^ 2
        ≤ 2 ^ 2 * Real.cos alpha3 ^ 2 * (Real.pi / (2 * H)) ^ 2 := by gcongr
      _ = Real.cos alpha3 ^ 2 * Real.pi ^ 2 / (H : ℝ) ^ 2 := by field_simp [hHR.ne']
  have hB2 : B' ^ 2 ≤ 9 * Real.sin alpha3 ^ 2 * Real.pi ^ 2 / (H : ℝ) ^ 2 := by
    dsimp [B']; rw [mul_pow, mul_pow]
    calc 2 ^ 2 * Real.sin alpha3 ^ 2 * Real.sin (3 * Real.pi / (2 * H)) ^ 2
        ≤ 2 ^ 2 * Real.sin alpha3 ^ 2 * (3 * Real.pi / (2 * H)) ^ 2 := by gcongr
      _ = 9 * Real.sin alpha3 ^ 2 * Real.pi ^ 2 / (H : ℝ) ^ 2 := by field_simp [hHR.ne']; ring
  have hsa := sin_alpha3_bounds
  have hpyth := Real.sin_sq_add_cos_sq alpha3
  have hcoef : Real.cos alpha3 ^ 2 + 9 * Real.sin alpha3 ^ 2 ≤ 1675 / 1000 := by
    have hs2 : Real.sin alpha3 ^ 2 ≤ (2667128 / 10000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hsa.1]) hsa.2 2
    nlinarith
  have hstep : (H : ℝ) * ((H : ℝ) * (A ^ 2 + B' ^ 2)) ≤ (Real.cos alpha3 ^ 2 + 9 * Real.sin alpha3 ^ 2) * Real.pi ^ 2 := by
    have hsum : A ^ 2 + B' ^ 2 ≤ (Real.cos alpha3 ^ 2 + 9 * Real.sin alpha3 ^ 2) * Real.pi ^ 2 / (H : ℝ) ^ 2 := by
      linarith [show Real.cos alpha3 ^ 2 * Real.pi ^ 2 / (H : ℝ) ^ 2 + 9 * Real.sin alpha3 ^ 2 * Real.pi ^ 2 / (H : ℝ) ^ 2 =
        (Real.cos alpha3 ^ 2 + 9 * Real.sin alpha3 ^ 2) * Real.pi ^ 2 / (H : ℝ) ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hHR.le) hHR.le
    refine hm.trans_eq ?_; field_simp [hHR.ne']
  nlinarith [sq_nonneg Real.pi]

private theorem phiR_sep_H (N H B : ℕ) (hH : 0 < H) (hN : N = H * B) (c : ℝ) (r : ℕ)
    (q1 q2 : ℕ) (hq1 : q1 < B) (hq2 : q2 < B)
    (h : |phiR N c (H * q1 + r) / H - phiR N c (H * q2 + r) / H| < 1) : q1 = q2 := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hHlt : |phiR N c (H * q1 + r) - phiR N c (H * q2 + r)| < H := by
    have := mul_lt_mul_of_pos_right h hHR
    rw [← abs_of_pos hHR, ← abs_mul] at this
    simpa [sub_mul, div_mul_cancel₀ _ hHR.ne'] using this
  unfold phiR at hHlt
  split_ifs at hHlt <;>
    (have hNR : (N : ℝ) = (H : ℝ) * (B : ℝ) := by exact_mod_cast hN
     have hZ : |(q1 : ℤ) - (q2 : ℤ)| < 1 ∨ |(q1 : ℤ) - (q2 : ℤ) + (B : ℤ)| < 1 ∨
         |(q1 : ℤ) - (q2 : ℤ) - (B : ℤ)| < 1 := by
       try rw [hNR] at hHlt
       first
       | left; have : |(q1 : ℝ) - (q2 : ℝ)| < 1 := by
           rw [abs_lt] at hHlt ⊢; constructor <;> (push_cast at hHlt; nlinarith)
         exact_mod_cast this
       | right; left; have : |(q1 : ℝ) - (q2 : ℝ) + (B : ℝ)| < 1 := by
           rw [abs_lt] at hHlt ⊢; constructor <;> (push_cast at hHlt; nlinarith)
         exact_mod_cast this
       | right; right; have : |(q1 : ℝ) - (q2 : ℝ) - (B : ℝ)| < 1 := by
           rw [abs_lt] at hHlt ⊢; constructor <;> (push_cast at hHlt; nlinarith)
         exact_mod_cast this
     rcases hZ with hZ | hZ | hZ <;> rw [abs_lt] at hZ <;> omega)

private theorem phiL_sep_H (N H B : ℕ) (hH : 0 < H) (hN : N = H * B) (c : ℝ) (r : ℕ)
    (q1 q2 : ℕ) (hq1 : q1 < B) (hq2 : q2 < B)
    (h : |phiL N c (H * q1 + r) / H - phiL N c (H * q2 + r) / H| < 1) : q1 = q2 := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hHlt : |phiL N c (H * q1 + r) - phiL N c (H * q2 + r)| < H := by
    have := mul_lt_mul_of_pos_right h hHR
    rw [← abs_of_pos hHR, ← abs_mul] at this
    simpa [sub_mul, div_mul_cancel₀ _ hHR.ne'] using this
  unfold phiL at hHlt
  split_ifs at hHlt <;>
    (have hNR : (N : ℝ) = (H : ℝ) * (B : ℝ) := by exact_mod_cast hN
     have hZ : |(q1 : ℤ) - (q2 : ℤ)| < 1 ∨ |(q1 : ℤ) - (q2 : ℤ) + (B : ℤ)| < 1 ∨
         |(q1 : ℤ) - (q2 : ℤ) - (B : ℤ)| < 1 := by
       try rw [hNR] at hHlt
       first
       | left; have : |(q1 : ℝ) - (q2 : ℝ)| < 1 := by
           rw [abs_lt] at hHlt ⊢; constructor <;> (push_cast at hHlt; nlinarith)
         exact_mod_cast this
       | right; left; have : |(q1 : ℝ) - (q2 : ℝ) + (B : ℝ)| < 1 := by
           rw [abs_lt] at hHlt ⊢; constructor <;> (push_cast at hHlt; nlinarith)
         exact_mod_cast this
       | right; right; have : |(q1 : ℝ) - (q2 : ℝ) - (B : ℝ)| < 1 := by
           rw [abs_lt] at hHlt ⊢; constructor <;> (push_cast at hHlt; nlinarith)
         exact_mod_cast this
     rcases hZ with hZ | hZ | hZ <;> rw [abs_lt] at hZ <;> omega)

/-- Unified far-tail bound for ANY `h ≥ 3`, `h ≤ M`:
    `∑_{phiR, phiL > 2^(h-1)} |A(a)|² ≤ (6 / (4 * (2^h)²) + π² / (4 * 2^h * 2^M)) * (1675/1000)`. -/
theorem sinePhaseAmplitude3_far_tail_gen (h M : ℕ) (hh : 3 ≤ h) (hM : h ≤ M) (β : ℝ) :
    let H : ℕ := 2 ^ h
    let H2 : ℝ := (H : ℝ) / 2
    (∑ a ∈ range (2 ^ M),
      if H2 < phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∧ H2 < phiL (2 ^ M) ((2 ^ M : ℕ) * β) a
      then Complex.normSq (sinePhaseAmplitude3 h M β a) else 0) ≤
      (6 / (4 * (H : ℝ) ^ 2) + Real.pi ^ 2 / (4 * (H : ℝ) * (2 ^ M : ℕ))) * (1675 / 1000 : ℝ) := by
  dsimp only
  set N := 2 ^ M; set H := 2 ^ h; set B := 2 ^ (M - h); set H2 : ℝ := (H : ℝ) / 2
  have hNpos : 0 < N := pow_pos (by decide) M
  have hHpos : 0 < H := pow_pos (by decide) h
  have hBpos : 0 < B := pow_pos (by decide) _
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hNB : N = H * B := by rw [← pow_add, Nat.add_sub_cancel' hM]
  have hNBR : (N : ℝ) = (H : ℝ) * (B : ℝ) := by exact_mod_cast hNB
  have hreidx :
      (∑ a ∈ range N,
        if H2 < phiR N ((N : ℝ) * β) a ∧ H2 < phiL N ((N : ℝ) * β) a
        then Complex.normSq (sinePhaseAmplitude3 h M β a) else 0) =
      ∑ r ∈ range H, ∑ q ∈ range B,
        if H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ H2 < phiL N ((N : ℝ) * β) (q * H + r)
        then Complex.normSq (sinePhaseAmplitude3 h M β (q * H + r)) else 0 := by
    rw [Finset.sum_comm, hNB, Nat.mul_comm H B, range_mul_sum B H]
  rw [hreidx]
  have hper_r (r : ℕ) (hr : r ∈ range H) :
      (∑ q ∈ range B,
        if H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ H2 < phiL N ((N : ℝ) * β) (q * H + r)
        then Complex.normSq (sinePhaseAmplitude3 h M β (q * H + r)) else 0) ≤
      (6 / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) *
        Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / H) - 1) *
          sineW3 h (eigenvalue ((B : ℝ) * β - (r : ℝ) / H))) := by
    set zr := eigenvalue ((B : ℝ) * β - (r : ℝ) / H)
    set num := Complex.normSq ((zr - 1) * sineW3 h zr)
    have hnum0 : 0 ≤ num := Complex.normSq_nonneg _
    let Rq := (range B).filter (fun q => H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ phiR N ((N : ℝ) * β) (q * H + r) ≤ (N : ℝ) / 2)
    let Lq := (range B).filter (fun q => H2 < phiL N ((N : ℝ) * β) (q * H + r) ∧ phiL N ((N : ℝ) * β) (q * H + r) ≤ (N : ℝ) / 2)
    have hpt (q : ℕ) (hq : q ∈ range B)
        (hfar : H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ H2 < phiL N ((N : ℝ) * β) (q * H + r)) :
        Complex.normSq (sinePhaseAmplitude3 h M β (q * H + r)) ≤
          num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) *
            ((if H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ phiR N ((N : ℝ) * β) (q * H + r) ≤ (N : ℝ) / 2
              then 1 / (phiR N ((N : ℝ) * β) (q * H + r) / H) ^ 2 else 0) +
             (if H2 < phiL N ((N : ℝ) * β) (q * H + r) ∧ phiL N ((N : ℝ) * β) (q * H + r) ≤ (N : ℝ) / 2
              then 1 / (phiL N ((N : ℝ) * β) (q * H + r) / H) ^ 2 else 0)) +
          num / (4 * (N : ℝ) ^ 2) := by
      set a := q * H + r; set ω := eigenvalue (β - (a : ℝ) / N)
      have hωB : ω ^ B = zr := by
        unfold ω zr; rw [eigenvalue_pow_eq_eigenvalue_mul]
        have harg : (B : ℝ) * (β - (a : ℝ) / N) = ((B : ℝ) * β - (r : ℝ) / H) - (q : ℤ) := by
          dsimp only [a]; rw [hNBR]; push_cast; field_simp [hBR.ne', hHR.ne']; ring
        rw [harg, eigenvalue_sub_int]
      have hne_c : (a : ℝ) ≠ (N : ℝ) * β := fun heq => by
        have h0 : phiR N ((N : ℝ) * β) a = 0 := by simp [phiR, heq]
        have : 0 < H2 := by dsimp [H2]; positivity
        linarith [hfar.1]
      have hsum_phi := phiR_add_phiL N ((N : ℝ) * β) a hne_c
      have hbd (d : ℝ) (hd : H2 < d) (hd2 : d ≤ (N : ℝ) / 2)
          (habs : |Real.sin (Real.pi * (β - (a : ℝ) / N))| = Real.sin (Real.pi * (d / N))) :
          Complex.normSq (sinePhaseAmplitude3 h M β a) ≤
            num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) * (1 / (d / H) ^ 2) + num / (4 * (N : ℝ) ^ 2) := by
        have hd0 : 0 < d := by
          have : 0 < H2 := by dsimp [H2]; positivity
          linarith
        have hsin_ge : 2 * (d / N) ≤ Real.sin (Real.pi * (d / N)) :=
          sin_jordan (d / N) (by positivity) ((div_le_iff₀ hNR).mpr (by linarith))
        have hsin_pos : 0 < |Real.sin (Real.pi * (β - (a : ℝ) / N))| := by
          rw [habs]; linarith [show (0 : ℝ) < 2 * (d / N) by positivity]
        have hω1 : ω ≠ 1 := fun h1 => by
          have h0 := normSq_eigenvalue_sub_one (β - (a : ℝ) / N)
          change Complex.normSq (ω - 1) = _ at h0; rw [h1, sub_self, Complex.normSq_zero] at h0
          have := sq_pos_of_pos hsin_pos; rw [sq_abs] at this; linarith
        have hfac := sinePhaseAmplitude3_factor h M hM β a
        change sinePhaseAmplitude3 h M β a = ((N : ℂ)⁻¹) * sineW3 h (ω ^ B) * geomB B ω at hfac
        rw [hfac, hωB, geomB, geom_sum_eq hω1, hωB]
        have heq : (N : ℂ)⁻¹ * sineW3 h zr * ((zr - 1) / (ω - 1)) = (N : ℂ)⁻¹ * ((zr - 1) * sineW3 h zr) / (ω - 1) := by ring
        rw [heq, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
          normSq_eigenvalue_sub_one, show Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 = Real.sin (Real.pi * (d / N)) ^ 2 by
            rw [← sq_abs, habs]]
        have hdN : d / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
        have hy1 : Real.pi * (d / N) ≤ 17 / 10 := by
          have := Real.pi_lt_d2
          have : 0 ≤ d / N := by positivity
          nlinarith
        have hsy := sin_sq_inv_bound (Real.pi * (d / N)) (by positivity) hy1
        have hsinpos : 0 < Real.sin (Real.pi * (d / N)) := by rw [habs] at hsin_pos; exact hsin_pos
        have key : 1 / Real.sin (Real.pi * (d / N)) ^ 2 ≤ 1 / (Real.pi * (d / N)) ^ 2 + 1 := by
          rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        calc ((N : ℝ) * N)⁻¹ * num / (4 * Real.sin (Real.pi * (d / N)) ^ 2)
            = ((N : ℝ) * N)⁻¹ * num / 4 * (1 / Real.sin (Real.pi * (d / N)) ^ 2) := by field_simp
          _ ≤ ((N : ℝ) * N)⁻¹ * num / 4 * (1 / (Real.pi * (d / N)) ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left key (by positivity)
          _ = _ := by field_simp [hNR.ne', hHR.ne', hd0.ne']
      by_cases hR : phiR N ((N : ℝ) * β) a ≤ (N : ℝ) / 2
      · have hH2pos : 0 < H2 := by dsimp [H2]; positivity
        have h1 := hbd _ hfar.1 hR (abs_sin_phiR_half N hNpos β a (by linarith [hfar.1]) hR)
        rw [if_pos ⟨hfar.1, hR⟩]
        have h2 : 0 ≤ (if H2 < phiL N ((N : ℝ) * β) a ∧ phiL N ((N : ℝ) * β) a ≤ (N : ℝ) / 2
            then 1 / (phiL N ((N : ℝ) * β) a / H) ^ 2 else 0) := by split_ifs <;> positivity
        nlinarith [mul_nonneg (show 0 ≤ num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) by positivity) h2]
      · have hL : phiL N ((N : ℝ) * β) a ≤ (N : ℝ) / 2 := by linarith
        have hH2pos : 0 < H2 := by dsimp [H2]; positivity
        have h1 := hbd _ hfar.2 hL (abs_sin_phiL_half N hNpos β a (by linarith [hfar.2]) hL)
        rw [if_neg (fun hm => hR hm.2), if_pos ⟨hfar.2, hL⟩]
        nlinarith [show 0 ≤ num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) by positivity]
    have hsum1 :
        (∑ q ∈ range B,
          if H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ H2 < phiL N ((N : ℝ) * β) (q * H + r)
          then Complex.normSq (sinePhaseAmplitude3 h M β (q * H + r)) else 0) ≤
        num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) *
          ((∑ q ∈ Rq, 1 / (phiR N ((N : ℝ) * β) (q * H + r) / H) ^ 2) +
           (∑ q ∈ Lq, 1 / (phiL N ((N : ℝ) * β) (q * H + r) / H) ^ 2)) +
        (B : ℝ) * (num / (4 * (N : ℝ) ^ 2)) := by
      have hRq : ∑ q ∈ Rq, 1 / (phiR N ((N : ℝ) * β) (q * H + r) / H) ^ 2 =
          ∑ q ∈ range B, (if H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ phiR N ((N : ℝ) * β) (q * H + r) ≤ (N : ℝ) / 2
            then 1 / (phiR N ((N : ℝ) * β) (q * H + r) / H) ^ 2 else 0) := Finset.sum_filter _ _
      have hLq : ∑ q ∈ Lq, 1 / (phiL N ((N : ℝ) * β) (q * H + r) / H) ^ 2 =
          ∑ q ∈ range B, (if H2 < phiL N ((N : ℝ) * β) (q * H + r) ∧ phiL N ((N : ℝ) * β) (q * H + r) ≤ (N : ℝ) / 2
            then 1 / (phiL N ((N : ℝ) * β) (q * H + r) / H) ^ 2 else 0) := Finset.sum_filter _ _
      have hBc : (B : ℝ) * (num / (4 * (N : ℝ) ^ 2)) = ∑ q ∈ range B, num / (4 * (N : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hRq, hLq, ← Finset.sum_add_distrib, Finset.mul_sum, hBc, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro q hq
      by_cases hfar : H2 < phiR N ((N : ℝ) * β) (q * H + r) ∧ H2 < phiL N ((N : ℝ) * β) (q * H + r)
      · rw [if_pos hfar]; exact hpt q hq hfar
      · rw [if_neg hfar]; apply add_nonneg _ (by positivity); apply mul_nonneg (by positivity)
        apply add_nonneg <;> (split_ifs <;> positivity)
    have hpair6 :
        (∑ q ∈ Rq, 1 / (phiR N ((N : ℝ) * β) (q * H + r) / H) ^ 2) +
        (∑ q ∈ Lq, 1 / (phiL N ((N : ℝ) * β) (q * H + r) / H) ^ 2) ≤ 6 := by
      apply sum_inv_sq_pair6 Rq Lq (fun q => phiR N ((N : ℝ) * β) (q * H + r) / H)
        (fun q => phiL N ((N : ℝ) * β) (q * H + r) / H)
      · intro q hq; have h1 := (Finset.mem_filter.mp hq).2.1
        rw [lt_div_iff₀ hHR]; dsimp [H2] at h1; linarith
      · intro q hq; have h1 := (Finset.mem_filter.mp hq).2.1
        rw [lt_div_iff₀ hHR]; dsimp [H2] at h1; linarith
      · intro q1 hq1 q2 hq2 hlt
        exact phiR_sep_H N H B hHpos hNB ((N : ℝ) * β) r q1 q2
          (mem_range.mp (Finset.mem_filter.mp hq1).1) (mem_range.mp (Finset.mem_filter.mp hq2).1)
          (by simpa [Nat.mul_comm] using hlt)
      · intro q1 hq1 q2 hq2 hlt
        exact phiL_sep_H N H B hHpos hNB ((N : ℝ) * β) r q1 q2
          (mem_range.mp (Finset.mem_filter.mp hq1).1) (mem_range.mp (Finset.mem_filter.mp hq2).1)
          (by simpa [Nat.mul_comm] using hlt)
      · intro q1 hq1 q2 hq2
        unfold phiR phiL
        split_ifs
        · refine ⟨(q1 : ℤ) - (q2 : ℤ), ?_⟩; push_cast; field_simp [hHR.ne']; ring
        · refine ⟨(q1 : ℤ) - (q2 : ℤ) + (B : ℤ), ?_⟩; rw [hNBR]; push_cast; field_simp [hHR.ne']; ring
        · refine ⟨(B : ℤ) + (q1 : ℤ) - (q2 : ℤ), ?_⟩; rw [hNBR]; push_cast; field_simp [hHR.ne']; ring
        · refine ⟨2 * (B : ℤ) + (q1 : ℤ) - (q2 : ℤ), ?_⟩; rw [hNBR]; push_cast; field_simp [hHR.ne']; ring
    have hmul : num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) *
        ((∑ q ∈ Rq, 1 / (phiR N ((N : ℝ) * β) (q * H + r) / H) ^ 2) +
         (∑ q ∈ Lq, 1 / (phiL N ((N : ℝ) * β) (q * H + r) / H) ^ 2)) ≤
        num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) * 6 :=
      mul_le_mul_of_nonneg_left hpair6 (by positivity)
    linarith [show (6 / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) * num =
      num / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) * 6 + (B : ℝ) * (num / (4 * (N : ℝ) ^ 2)) by ring]
  have hsum_all := Finset.sum_le_sum hper_r
  rw [← Finset.mul_sum] at hsum_all
  have hdiff := sineW3_diff_parseval h M hh hM β
  dsimp only at hdiff
  calc _ ≤ (6 / (4 * Real.pi ^ 2 * (H : ℝ) ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) * ((1675 / 1000 : ℝ) * Real.pi ^ 2) :=
        hsum_all.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    _ = (6 / (4 * (H : ℝ) ^ 2) + Real.pi ^ 2 / (4 * (H : ℝ) * (N : ℝ))) * (1675 / 1000 : ℝ) := by
        rw [hNBR]; field_simp [Real.pi_pos.ne', hHR.ne', hBR.ne']

theorem sinePhaseAmplitude3_far_tail_h10 (M : ℕ) (hM : 20 ≤ M) (β : ℝ) :
    (∑ a ∈ range (2 ^ M),
      if 512 < phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∧ 512 < phiL (2 ^ M) ((2 ^ M : ℕ) * β) a
      then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) ≤ 241 / 100000000 := by
  have h := sinePhaseAmplitude3_far_tail_gen 10 M (by decide) (by omega) β
  dsimp only at h
  have hN : (2 ^ 20 : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
    have : 2 ^ 20 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hpi : Real.pi ^ 2 ≤ 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have hsmall : Real.pi ^ 2 / (4 * ((2 ^ 10 : ℕ) : ℝ) * ((2 ^ M : ℕ) : ℝ)) ≤ 10 / (4 * 1024 * 2 ^ 20) := by
    apply div_le_div₀ (by norm_num) hpi (by positivity)
    push_cast at hN ⊢; nlinarith
  norm_num at h hsmall ⊢; linarith

/-! ## Section 3. Generalized Closed Form & Sign-Flip-Safe Envelope (`h = 10` and `h = 12`) -/

private theorem eigenvalue_sub_one_eq3 (a : ℝ) :
    eigenvalue a - 1 = eigenvalue (a / 2) * ((2 : ℂ) * Complex.I * ((Real.sin (Real.pi * a) : ℝ) : ℂ)) := by
  have hsin : ((Real.sin (Real.pi * a) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * ((Real.pi * a : ℝ) : ℂ)) -
       Complex.exp (-(Complex.I * ((Real.pi * a : ℝ) : ℂ)))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring_nf; simp [Complex.I_sq]
  rw [hsin, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  unfold eigenvalue; rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : Complex.I * ((2 * Real.pi * (a / 2) : ℝ) : ℂ) + Complex.I * ((Real.pi * a : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.I * ((2 * Real.pi * (a / 2) : ℝ) : ℂ) + -(Complex.I * ((Real.pi * a : ℝ) : ℂ)) = 0 := by
    push_cast; ring
  rw [h1, h2, Complex.exp_zero]

private theorem geom_odd_pair_H (H : ℕ) (hH : 0 < H) (z : ℂ) (θ : ℝ) (hz : z = eigenvalue θ)
    (m : ℕ) (hodd : m % 2 = 1)
    (hp : Real.sin (Real.pi * (θ + (m : ℝ) / (2 * H))) ≠ 0)
    (hm : Real.sin (Real.pi * (θ - (m : ℝ) / (2 * H))) ≠ 0) :
    (∑ u ∈ range H, (eigenvalue ((m : ℝ) / (2 * H)) * z) ^ u) -
    (∑ u ∈ range H, (eigenvalue (-((m : ℝ) / (2 * H))) * z) ^ u) =
      (z ^ H + 1) * (-Complex.I / 2) *
        ((Real.sin (Real.pi * (m : ℝ) / H) /
          (Real.sin (Real.pi * (θ + (m : ℝ) / (2 * H))) *
           Real.sin (Real.pi * (θ - (m : ℝ) / (2 * H)))) : ℝ) : ℂ) := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  set ζ : ℂ := eigenvalue ((m : ℝ) / (2 * H))
  set ζm : ℂ := eigenvalue (-((m : ℝ) / (2 * H)))
  have hζp : ζ * z = eigenvalue (θ + (m : ℝ) / (2 * H)) := by rw [hz, ← eigenvalue_add]; congr 1; ring
  have hζm : ζm * z = eigenvalue (θ - (m : ℝ) / (2 * H)) := by rw [hz, ← eigenvalue_add]; congr 1; ring
  have hp_ne : ζ * z ≠ 1 := fun h1 => by
    have h0 := normSq_eigenvalue_sub_one (θ + (m : ℝ) / (2 * H))
    rw [← hζp, h1, sub_self, Complex.normSq_zero] at h0; linarith [sq_pos_of_ne_zero hp]
  have hm_ne : ζm * z ≠ 1 := fun h1 => by
    have h0 := normSq_eigenvalue_sub_one (θ - (m : ℝ) / (2 * H))
    rw [← hζm, h1, sub_self, Complex.normSq_zero] at h0; linarith [sq_pos_of_ne_zero hm]
  obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  have hmR : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
  have hζH : ζ ^ H = -1 := by
    dsimp [ζ]; rw [eigenvalue_pow_eq_eigenvalue_mul]; unfold eigenvalue
    have harg : Complex.I * ((2 * Real.pi * ((H : ℝ) * ((m : ℝ) / (2 * H))) : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      have : 2 * Real.pi * ((H : ℝ) * ((m : ℝ) / (2 * H))) = Real.pi + (q : ℝ) * (2 * Real.pi) := by
        rw [hmR]; field_simp [hHR.ne']; ring
      rw [this]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hζmH : ζm ^ H = -1 := by
    dsimp [ζm]; rw [eigenvalue_pow_eq_eigenvalue_mul]; unfold eigenvalue
    have harg : Complex.I * ((2 * Real.pi * ((H : ℝ) * (-((m : ℝ) / (2 * H)))) : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I + (q : ℂ) * (2 * Real.pi * Complex.I)) := by
      have : 2 * Real.pi * ((H : ℝ) * (-((m : ℝ) / (2 * H)))) = -(Real.pi + (q : ℝ) * (2 * Real.pi)) := by
        rw [hmR]; field_simp [hHR.ne']; ring
      rw [this]; push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]; norm_num
  rw [geom_sum_eq hp_ne, geom_sum_eq hm_ne, mul_pow, mul_pow, hζH, hζmH]
  have hcomb : ((-1) * z ^ H - 1) / (ζ * z - 1) - ((-1) * z ^ H - 1) / (ζm * z - 1) =
      (z ^ H + 1) * (((ζ - ζm) * z) / ((ζ * z - 1) * (ζm * z - 1))) := by
    rw [div_sub_div _ _ (sub_ne_zero.mpr hp_ne) (sub_ne_zero.mpr hm_ne)]; ring
  rw [hcomb, mul_assoc]; congr 1
  have hnum : ζ - ζm = (2 : ℂ) * Complex.I * ((Real.sin (Real.pi * (m : ℝ) / H) : ℝ) : ℂ) := by
    have hsin : ((Real.sin (Real.pi * (m : ℝ) / H) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * ((Real.pi * (m : ℝ) / H : ℝ) : ℂ)) -
         Complex.exp (-(Complex.I * ((Real.pi * (m : ℝ) / H : ℝ) : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]; have hI := Complex.I_ne_zero; field_simp [hI]; ring_nf; simp [Complex.I_sq]
    rw [hsin, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    unfold ζ ζm eigenvalue
    congr 1 <;> congr 1
    · have : 2 * Real.pi * ((m : ℝ) / (2 * H)) = Real.pi * (m : ℝ) / H := by field_simp [hHR.ne']
      rw [this]
    · have : 2 * Real.pi * (-((m : ℝ) / (2 * H))) = -(Real.pi * (m : ℝ) / H) := by field_simp [hHR.ne']
      rw [this]; push_cast; ring
  have hden : (ζ * z - 1) * (ζm * z - 1) =
      (-4 : ℂ) * z * (((Real.sin (Real.pi * (θ + (m : ℝ) / (2 * H))) *
        Real.sin (Real.pi * (θ - (m : ℝ) / (2 * H))) : ℝ) : ℂ)) := by
    rw [hζp, hζm, eigenvalue_sub_one_eq3, eigenvalue_sub_one_eq3]
    have hmid : eigenvalue ((θ + (m : ℝ) / (2 * H)) / 2) * eigenvalue ((θ - (m : ℝ) / (2 * H)) / 2) = z := by
      rw [← eigenvalue_add, hz]; congr 1; ring
    rw [Complex.ofReal_mul]
    calc _ = (eigenvalue ((θ + (m : ℝ) / (2 * H)) / 2) * eigenvalue ((θ - (m : ℝ) / (2 * H)) / 2)) * (4 * Complex.I ^ 2) *
          (((Real.sin (Real.pi * (θ + (m : ℝ) / (2 * H))) : ℝ) : ℂ) * ((Real.sin (Real.pi * (θ - (m : ℝ) / (2 * H))) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hmid, Complex.I_sq]; ring
  have hz_ne : z ≠ 0 := by rw [hz]; unfold eigenvalue; exact Complex.exp_ne_zero _
  have hprod_ne : (((Real.sin (Real.pi * (θ + (m : ℝ) / (2 * H))) *
      Real.sin (Real.pi * (θ - (m : ℝ) / (2 * H))) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero hp hm
  rw [hnum, hden, Complex.ofReal_div]; field_simp [hz_ne, hprod_ne]; ring

theorem sinePhaseAmplitude3_closed_form (h M : ℕ) (hh : 3 ≤ h) (hM : max 204 h ≤ M)
    (β : ℝ) (a : ℕ) (φ : ℝ) (hlo : 3 / 2 < φ) (hhi : φ ≤ (2 ^ h : ℕ) / 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    let N := (2 ^ M : ℕ)
    let H := (2 ^ h : ℕ)
    Complex.normSq (sinePhaseAmplitude3 h M β a) =
      Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / H) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      (Real.cos alpha3 * Real.sin (Real.pi / H) /
        (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H)) -
       Real.sin alpha3 * Real.sin (3 * Real.pi / H) /
        (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H))) ^ 2 := by
  dsimp only
  set N := (2 ^ M : ℕ); set H := (2 ^ h : ℕ); set B := 2 ^ (M - h)
  have hMh : h ≤ M := le_trans (le_max_right _ _) hM
  have hNpos : 0 < N := pow_pos (by decide) M
  have hHpos : 0 < H := pow_pos (by decide) h
  have hHge8 : (8 : ℝ) ≤ (H : ℝ) := by
    have : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hNB : N = H * B := by rw [← pow_add, Nat.add_sub_cancel' hMh]
  have hNBR : (N : ℝ) = (H : ℝ) * (B : ℝ) := by exact_mod_cast hNB
  have hNbig : (H : ℝ) ≤ (N : ℝ) := by
    have : H ≤ N := by rw [hNB]; exact Nat.le_mul_of_pos_right H (pow_pos (by decide) _)
    exact_mod_cast this
  set θ := (B : ℝ) * (β - (a : ℝ) / N)
  set ω := eigenvalue (β - (a : ℝ) / N)
  have hωB : ω ^ B = eigenvalue θ := by unfold ω θ; rw [eigenvalue_pow_eq_eigenvalue_mul]
  have hrel : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ k : ℤ, (N : ℝ) * β - (a : ℝ) = sgn * φ + (k : ℝ) * (N : ℝ) := by
    rcases hφ with rfl | rfl
    · unfold phiR; split_ifs
      · exact ⟨-1, Or.inr rfl, 0, by ring⟩
      · exact ⟨-1, Or.inr rfl, 1, by ring⟩
    · unfold phiL; split_ifs
      · exact ⟨1, Or.inl rfl, 0, by ring⟩
      · exact ⟨1, Or.inl rfl, -1, by ring⟩
  obtain ⟨sgn, hsgn, k, hrel⟩ := hrel
  have hθ : θ = (sgn * φ) / H + (k * B : ℤ) := by
    unfold θ
    have h1 : (N : ℝ) * (β - (a : ℝ) / N) = (N : ℝ) * β - (a : ℝ) := by field_simp [hNR.ne']
    have h2 : (H : ℝ) * ((B : ℝ) * (β - (a : ℝ) / N)) = sgn * φ + (k : ℝ) * ((H : ℝ) * (B : ℝ)) := by
      rw [← mul_assoc, ← hNBR, h1, hrel, hNBR]
    push_cast; field_simp [hHR.ne']
    rw [show β * (N : ℝ) - (a : ℝ) = sgn * φ + (k : ℝ) * (N : ℝ) by linarith [hrel], hNBR]; ring
  have hneg1_sq : ∀ m : ℤ, ((-1 : ℝ) ^ m) ^ 2 = 1 := fun m => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hsin_sq_shift : ∀ (u : ℝ) (m : ℤ), Real.sin (u + (m : ℝ) * Real.pi) ^ 2 = Real.sin u ^ 2 := fun u m => by
    rw [Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  have hcos_sq_shift : ∀ (u : ℝ) (m : ℤ), Real.cos (u + (m : ℝ) * Real.pi) ^ 2 = Real.cos u ^ 2 := fun u m => by
    rw [Real.cos_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  have hsin_prod (r : ℝ) (hr1 : 0 < φ - r) (hr2 : φ + r < H) :
      Real.sin (Real.pi * (θ + r / H)) * Real.sin (Real.pi * (θ - r / H)) =
        Real.sin (Real.pi * (φ + r) / H) * Real.sin (Real.pi * (φ - r) / H) := by
    have hshift : ∀ u : ℝ, Real.sin (u + ((k * B : ℤ) : ℝ) * Real.pi) = (-1 : ℝ) ^ (k * B : ℤ) * Real.sin u := fun u =>
      Real.sin_add_int_mul_pi u (k * B)
    have hp : Real.pi * (θ + r / H) = Real.pi * (sgn * φ + r) / H + ((k * B : ℤ) : ℝ) * Real.pi := by rw [hθ]; ring
    have hm : Real.pi * (θ - r / H) = Real.pi * (sgn * φ - r) / H + ((k * B : ℤ) : ℝ) * Real.pi := by rw [hθ]; ring
    rw [hp, hm, hshift, hshift]
    have hmul : ((-1 : ℝ) ^ (k * B : ℤ) * Real.sin (Real.pi * (sgn * φ + r) / H)) *
        ((-1 : ℝ) ^ (k * B : ℤ) * Real.sin (Real.pi * (sgn * φ - r) / H)) =
        ((-1 : ℝ) ^ (k * B : ℤ)) ^ 2 * (Real.sin (Real.pi * (sgn * φ + r) / H) * Real.sin (Real.pi * (sgn * φ - r) / H)) := by ring
    rw [hmul, hneg1_sq, one_mul]
    rcases hsgn with rfl | rfl
    · simp only [one_mul]
    · rw [show Real.pi * (-1 * φ + r) / H = -(Real.pi * (φ - r) / H) by ring,
        show Real.pi * (-1 * φ - r) / H = -(Real.pi * (φ + r) / H) by ring,
        Real.sin_neg, Real.sin_neg]; ring
  have hsp1 : Real.sin (Real.pi * (θ + 1 / (2 * H))) * Real.sin (Real.pi * (θ - 1 / (2 * H))) =
      Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) := by
    rw [show (1 : ℝ) / (2 * (H : ℝ)) = (1 / 2 : ℝ) / H by ring]
    exact hsin_prod (1 / 2) (by linarith) (by linarith)
  have hsp3 : Real.sin (Real.pi * (θ + 3 / (2 * H))) * Real.sin (Real.pi * (θ - 3 / (2 * H))) =
      Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) := by
    rw [show (3 : ℝ) / (2 * (H : ℝ)) = (3 / 2 : ℝ) / H by ring]
    exact hsin_prod (3 / 2) (by linarith) (by linarith)
  have hpos1 : 0 < Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hHR]; nlinarith only [Real.pi_pos, hhi, hHge8]))
      (Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (by nlinarith only [Real.pi_pos, hlo]) hHR) (by rw [div_lt_iff₀ hHR]; nlinarith only [Real.pi_pos, hhi, hHge8]))
  have hpos3 : 0 < Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hHR]; nlinarith only [Real.pi_pos, hhi, hHge8]))
      (Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (by nlinarith only [Real.pi_pos, hlo]) hHR) (by rw [div_lt_iff₀ hHR]; nlinarith only [Real.pi_pos, hhi, hHge8]))
  have hp1_ne : Real.sin (Real.pi * (θ + 1 / (2 * H))) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsp1; linarith
  have hm1_ne : Real.sin (Real.pi * (θ - 1 / (2 * H))) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsp1; linarith
  have hp3_ne : Real.sin (Real.pi * (θ + 3 / (2 * H))) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsp3; linarith
  have hm3_ne : Real.sin (Real.pi * (θ - 3 / (2 * H))) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsp3; linarith
  have hdecomp : sineW3 h (eigenvalue θ) = win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (((Real.cos alpha3 : ℝ) : ℂ) *
          ((∑ u ∈ range H, (eigenvalue (1 / (2 * H)) * eigenvalue θ) ^ u) -
           (∑ u ∈ range H, (eigenvalue (-(1 / (2 * H))) * eigenvalue θ) ^ u)) -
       ((Real.sin alpha3 : ℝ) : ℂ) *
          ((∑ u ∈ range H, (eigenvalue (3 / (2 * H)) * eigenvalue θ) ^ u) -
           (∑ u ∈ range H, (eigenvalue (-(3 / (2 * H))) * eigenvalue θ) ^ u))) := by
    unfold sineW3
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    unfold sineWeight3Pi32; simp only [mul_pow, eigenvalue_pow_eq_eigenvalue_mul]; unfold eigenvalue
    have hH2 : (2 : ℝ) ^ h = (H : ℝ) := by dsimp [H]; push_cast; rfl
    rw [hH2]
    have h1p : Complex.I * ((2 * Real.pi * ((u : ℝ) * (1 / (2 * H))) : ℝ) : ℂ) =
        Complex.I * ((Real.pi * (u : ℝ) / H : ℝ) : ℂ) := by congr 1; exact_mod_cast (by field_simp [hHR.ne'] : 2 * Real.pi * ((u : ℝ) * (1 / (2 * H))) = Real.pi * (u : ℝ) / H)
    have h1m : Complex.I * ((2 * Real.pi * ((u : ℝ) * (-(1 / (2 * H)))) : ℝ) : ℂ) =
        -(Complex.I * ((Real.pi * (u : ℝ) / H : ℝ) : ℂ)) := by
      have : 2 * Real.pi * ((u : ℝ) * (-(1 / (2 * H)))) = -(Real.pi * (u : ℝ) / H) := by field_simp [hHR.ne']
      rw [this]; push_cast; ring
    have h3p : Complex.I * ((2 * Real.pi * ((u : ℝ) * (3 / (2 * H))) : ℝ) : ℂ) =
        Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ) := by congr 1; exact_mod_cast (by field_simp [hHR.ne'] : 2 * Real.pi * ((u : ℝ) * (3 / (2 * H))) = 3 * Real.pi * (u : ℝ) / H)
    have h3m : Complex.I * ((2 * Real.pi * ((u : ℝ) * (-(3 / (2 * H)))) : ℝ) : ℂ) =
        -(Complex.I * ((3 * Real.pi * (u : ℝ) / H : ℝ) : ℂ)) := by
      have : 2 * Real.pi * ((u : ℝ) * (-(3 / (2 * H)))) = -(3 * Real.pi * (u : ℝ) / H) := by field_simp [hHR.ne']
      rw [this]; push_cast; ring
    rw [h1p, h1m, h3p, h3m]; ring
  have hg1 := geom_odd_pair_H H hHpos (eigenvalue θ) θ rfl 1 (by decide) (by simpa using hp1_ne) (by simpa using hm1_ne)
  have hg3 := geom_odd_pair_H H hHpos (eigenvalue θ) θ rfl 3 (by decide) (by simpa using hp3_ne) (by simpa using hm3_ne)
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, show Real.pi * (3 : ℝ) / H = 3 * Real.pi / H by ring] at hg1 hg3
  have hW : Complex.normSq (sineW3 h (eigenvalue θ)) =
      (1 / 2 : ℝ) * Real.cos (Real.pi * (H * θ)) ^ 2 *
        (Real.cos alpha3 * Real.sin (Real.pi / H) /
          (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H)) -
         Real.sin alpha3 * Real.sin (3 * Real.pi / H) /
          (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H))) ^ 2 := by
    rw [hdecomp, hg1, hg3, hsp1, hsp3]
    set X : ℝ := Real.cos alpha3 * Real.sin (Real.pi / H) /
        (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H)) -
      Real.sin alpha3 * Real.sin (3 * Real.pi / H) /
        (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H))
    have hfact : win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((Real.cos alpha3 : ℝ) : ℂ) * ((eigenvalue θ ^ H + 1) * (-Complex.I / 2) *
          ((Real.sin (Real.pi / H) / (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H)) : ℝ) : ℂ)) -
         ((Real.sin alpha3 : ℝ) : ℂ) * ((eigenvalue θ ^ H + 1) * (-Complex.I / 2) *
          ((Real.sin (3 * Real.pi / H) / (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H)) : ℝ) : ℂ))) =
        win3GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (eigenvalue θ ^ H + 1) * (-Complex.I / 2) * (X : ℂ) := by
      dsimp [X]; push_cast; ring
    rw [hfact, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
      win3GPhase_normSq, one_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq,
      inv_pow, Real.sq_sqrt (by norm_num), Complex.normSq_div, Complex.normSq_neg, Complex.normSq_I,
      Complex.normSq_ofNat, eigenvalue_pow_eq_eigenvalue_mul, normSq_eigenvalue_add_one]
    ring
  have hω_ne : ω ≠ 1 := fun h1 => by
    have h0 := normSq_eigenvalue_sub_one (β - (a : ℝ) / N)
    change Complex.normSq (ω - 1) = _ at h0; rw [h1, sub_self, Complex.normSq_zero] at h0
    have hsin_eq : Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 = Real.sin (Real.pi * φ / N) ^ 2 := by
      have harg : Real.pi * (β - (a : ℝ) / N) = Real.pi * (sgn * φ / N) + (k : ℝ) * Real.pi := by
        have : (N : ℝ) * (β - (a : ℝ) / N) = sgn * φ + (k : ℝ) * (N : ℝ) := by
          rw [← hrel]; field_simp [hNR.ne']
        field_simp [hNR.ne'] at this ⊢; linarith
      rw [harg, hsin_sq_shift]; rcases hsgn with rfl | rfl
      · simp [mul_div_assoc]
      · rw [show Real.pi * (-1 * φ / N) = -(Real.pi * φ / N) by ring, Real.sin_neg, neg_sq]
    rw [hsin_eq] at h0
    have hsp : 0 < Real.sin (Real.pi * φ / N) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hNR]; nlinarith only [Real.pi_pos, hhi, hNbig, hHge8])
    nlinarith only [h0, sq_pos_of_pos hsp]
  have hfac := sinePhaseAmplitude3_factor h M hMh β a
  change sinePhaseAmplitude3 h M β a = ((N : ℂ)⁻¹) * sineW3 h (ω ^ B) * geomB B ω at hfac
  rw [hfac, hωB, geomB, geom_sum_eq hω_ne, hωB, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_inv, Complex.normSq_natCast, Complex.normSq_div,
    normSq_eigenvalue_sub_one, normSq_eigenvalue_sub_one, hW]
  have hcos_eq : Real.cos (Real.pi * ((H : ℝ) * θ)) ^ 2 = Real.cos (Real.pi * (N : ℝ) * β) ^ 2 := by
    have h1 : Real.pi * ((H : ℝ) * θ) = Real.pi * (N : ℝ) * β + (((-(a : ℤ)) : ℤ) : ℝ) * Real.pi := by
      dsimp [θ]
      rw [show Real.pi * ((H : ℝ) * ((B : ℝ) * (β - (a : ℝ) / N))) = Real.pi * (((H : ℝ) * (B : ℝ)) * (β - (a : ℝ) / N)) by ring,
        ← hNBR]
      push_cast; field_simp [hNR.ne']; ring
    rw [h1, hcos_sq_shift _ (-(a : ℤ))]
  have hsinB : Real.sin (Real.pi * θ) ^ 2 = Real.sin (Real.pi * φ / H) ^ 2 := by
    have h1 : Real.pi * θ = Real.pi * (sgn * φ / H) + ((k * B : ℤ) : ℝ) * Real.pi := by rw [hθ]; ring
    rw [h1, hsin_sq_shift]; rcases hsgn with rfl | rfl
    · simp [mul_div_assoc]
    · rw [show Real.pi * (-1 * φ / H) = -(Real.pi * φ / H) by ring, Real.sin_neg, neg_sq]
  have hsinN : Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 = Real.sin (Real.pi * φ / N) ^ 2 := by
    have h1 : Real.pi * (β - (a : ℝ) / N) = Real.pi * (sgn * φ / N) + (k : ℝ) * Real.pi := by
      have : (N : ℝ) * (β - (a : ℝ) / N) = sgn * φ + (k : ℝ) * (N : ℝ) := by
        rw [← hrel]; field_simp [hNR.ne']
      field_simp [hNR.ne'] at this ⊢; linarith
    rw [h1, hsin_sq_shift]; rcases hsgn with rfl | rfl
    · simp [mul_div_assoc]
    · rw [show Real.pi * (-1 * φ / N) = -(Real.pi * φ / N) by ring, Real.sin_neg, neg_sq]
  rw [hcos_eq, hsinB, hsinN]
  have hsn : Real.sin (Real.pi * φ / N) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hNR]; nlinarith only [Real.pi_pos, hhi, hNbig, hHge8])).ne'
  field_simp [hNR.ne', hsn]

/-- Sign-flip-safe rational envelope `max (k1Hi/(φ²-1/4) - k3Lo/(φ²-9/4)) (k3Hi/(φ²-9/4) - k1Lo/(φ²-1/4))`
    handling the sign change of `g(φ)` near `φ ≈ 4.7415`. -/
def g3AbsHi (k1Lo k1Hi k3Lo k3Hi φ : ℝ) : ℝ :=
  max (k1Hi / (φ ^ 2 - 1 / 4) - k3Lo / (φ ^ 2 - 9 / 4))
      (k3Hi / (φ ^ 2 - 9 / 4) - k1Lo / (φ ^ 2 - 1 / 4))

def ceilDivN (a b : ℕ) : ℕ := (a + b - 1) / b
private def natMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b
private def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  unfold natMin; cases h : Nat.ble a b
  · have hlt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
    simp [min_eq_right hlt.le]
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp [min_eq_left hle]

private theorem natMax_eq_max (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; cases h : Nat.ble a b
  · have hlt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
    simp [max_eq_left hlt.le]
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp [max_eq_right hle]

private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | s, n + 1 => f s && checkRange f (s + 1) n

private theorem checkRange_sound (f : ℕ → Bool) (s n : ℕ) (h : checkRange f s n = true) :
    ∀ j, s ≤ j → j < s + n → f j = true := by
  induction n generalizing s with
  | zero => intro j h1 h2; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro j h1 h2
    by_cases hj : j = s
    · rw [hj]; exact h.1
    · exact ih (s + 1) h.2 j (by omega) (by omega)

private theorem ceilDivN_sound (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivN a b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h : a ≤ ceilDivN a b * b := by
    unfold ceilDivN
    have hd := Nat.div_add_mod (a + b - 1) b
    have hm := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hd; omega
  exact_mod_cast h

private theorem floorDivN_sound (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h : a / b * b ≤ a := Nat.div_mul_le_self a b
  exact_mod_cast h

private theorem nat_sub_cast_ge (u v : ℕ) : (u : ℝ) - (v : ℝ) ≤ ((u - v : ℕ) : ℝ) := by
  by_cases h : v ≤ u
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : u ≤ v)
    linarith

private theorem nat_sub_cast_le_max (u v : ℕ) : ((u - v : ℕ) : ℝ) ≤ max (0 : ℝ) ((u : ℝ) - (v : ℝ)) := by
  by_cases h : v ≤ u
  · rw [Nat.cast_sub h]; exact le_max_right _ _
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; exact le_max_left (0 : ℝ) _

private theorem mulLo9_sound (u v : ℕ) {x y : ℝ} (hu : (u : ℝ) / 1000000000 ≤ x) (hv : (v : ℝ) / 1000000000 ≤ y) :
    (((u * v) / 1000000000 : ℕ) : ℝ) / 1000000000 ≤ x * y := by
  have hfl := floorDivN_sound (u * v) 1000000000 (by decide)
  rw [Nat.cast_mul] at hfl
  have h1 : (((u * v) / 1000000000 : ℕ) : ℝ) / 1000000000 ≤ ((u : ℝ) / 1000000000) * ((v : ℝ) / 1000000000) := by
    have : ((u : ℝ) * (v : ℝ)) / 1000000000 / 1000000000 = ((u : ℝ) / 1000000000) * ((v : ℝ) / 1000000000) := by ring
    rw [← this]; exact div_le_div_of_nonneg_right hfl (by norm_num)
  exact h1.trans (mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu))

private theorem mulHi9_sound (u v : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ (u : ℝ) / 1000000000) (hv : y ≤ (v : ℝ) / 1000000000) :
    x * y ≤ (ceilDivN (u * v) 1000000000 : ℝ) / 1000000000 := by
  have hcl := ceilDivN_sound (u * v) 1000000000 (by decide)
  rw [Nat.cast_mul] at hcl
  have h1 : x * y ≤ ((u : ℝ) / 1000000000) * ((v : ℝ) / 1000000000) := mul_le_mul hu hv hy (by positivity)
  have h2 : ((u : ℝ) / 1000000000) * ((v : ℝ) / 1000000000) ≤ (ceilDivN (u * v) 1000000000 : ℝ) / 1000000000 := by
    have : ((u : ℝ) * (v : ℝ)) / 1000000000 / 1000000000 = ((u : ℝ) / 1000000000) * ((v : ℝ) / 1000000000) := by ring
    rw [← this]; exact div_le_div_of_nonneg_right hcl (by norm_num)
  exact h1.trans h2

def cosHiN (D a : ℕ) : ℕ :=
  if Nat.ble (4 * a) D then
    let xLo := (3141592000 * a) / D
    let xHi := ceilDivN (3141593000 * a) D
    let x2Lo := (xLo * xLo) / 1000000000
    let x2Hi := ceilDivN (xHi * xHi) 1000000000
    let x4Hi := ceilDivN (x2Hi * x2Hi) 1000000000
    natMin 1000000000 (1000000000 + ceilDivN x4Hi 24 - x2Lo / 2)
  else
    let b := D - 2 * a
    let yLo := (3141592000 * b) / (2 * D)
    let yHi := ceilDivN (3141593000 * b) (2 * D)
    let y2Lo := (yLo * yLo) / 1000000000
    let y3Lo := (y2Lo * yLo) / 1000000000
    let y2Hi := ceilDivN (yHi * yHi) 1000000000
    let y4Hi := ceilDivN (y2Hi * y2Hi) 1000000000
    let y5Hi := ceilDivN (y4Hi * yHi) 1000000000
    natMin 1000000000 (yHi + ceilDivN y5Hi 120 - y3Lo / 6)

def cosLoN (D a : ℕ) : ℕ :=
  if Nat.ble (4 * a) D then
    let xLo := (3141592000 * a) / D
    let xHi := ceilDivN (3141593000 * a) D
    let x2Lo := (xLo * xLo) / 1000000000
    let x4Lo := (x2Lo * x2Lo) / 1000000000
    let x2Hi := ceilDivN (xHi * xHi) 1000000000
    let x4Hi := ceilDivN (x2Hi * x2Hi) 1000000000
    let x6Hi := ceilDivN (x4Hi * x2Hi) 1000000000
    (1000000000 + x4Lo / 24) - (ceilDivN x2Hi 2 + ceilDivN x6Hi 720)
  else
    let b := D - 2 * a
    let yLo := (3141592000 * b) / (2 * D)
    let yHi := ceilDivN (3141593000 * b) (2 * D)
    let y2Lo := (yLo * yLo) / 1000000000
    let y4Lo := (y2Lo * y2Lo) / 1000000000
    let y5Lo := (y4Lo * yLo) / 1000000000
    let y2Hi := ceilDivN (yHi * yHi) 1000000000
    let y3Hi := ceilDivN (y2Hi * yHi) 1000000000
    let y4Hi := ceilDivN (y2Hi * y2Hi) 1000000000
    let y7Hi := ceilDivN (y4Hi * y3Hi) 1000000000
    (yLo + y5Lo / 120) - (ceilDivN y3Hi 6 + ceilDivN y7Hi 5040)

private theorem cos_le_cosHiN (D a : ℕ) (hD : 0 < D) (ha : 2 * a ≤ D) :
    Real.cos (Real.pi * ((a : ℝ) / D)) ≤ (cosHiN D a : ℝ) / 1000000000 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  unfold cosHiN
  simp only [Nat.ble_eq, natMin_eq_min]
  split_ifs with hq
  · set x : ℝ := Real.pi * ((a : ℝ) / D)
    have hx0 : 0 ≤ x := by positivity
    set xLo := (3141592000 * a) / D
    set xHi := ceilDivN (3141593000 * a) D
    set x2Lo := (xLo * xLo) / 1000000000
    set x2Hi := ceilDivN (xHi * xHi) 1000000000
    set x4Hi := ceilDivN (x2Hi * x2Hi) 1000000000
    have hxLo : (xLo : ℝ) / 1000000000 ≤ x := by
      have h1 := floorDivN_sound (3141592000 * a) D hD; rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      have h2 : (3141592000 * (a : ℝ)) / D / 1000000000 = (3141592 / 1000000 : ℝ) * ((a : ℝ) / D) := by ring
      have h3 : (xLo : ℝ) / 1000000000 ≤ (3141592 / 1000000 : ℝ) * ((a : ℝ) / D) := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact h3.trans (mul_le_mul_of_nonneg_right hpi_lo.le (by positivity))
    have hxHi : x ≤ (xHi : ℝ) / 1000000000 := by
      have h1 := ceilDivN_sound (3141593000 * a) D hD; rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      have h2 : (3141593000 * (a : ℝ)) / D / 1000000000 = (3141593 / 1000000 : ℝ) * ((a : ℝ) / D) := by ring
      have h3 : (3141593 / 1000000 : ℝ) * ((a : ℝ) / D) ≤ (xHi : ℝ) / 1000000000 := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity)).trans h3
    have hx2Lo : (x2Lo : ℝ) / 1000000000 ≤ x ^ 2 := by rw [sq]; exact mulLo9_sound xLo xLo hxLo hxLo
    have hx2Hi : x ^ 2 ≤ (x2Hi : ℝ) / 1000000000 := by rw [sq]; exact mulHi9_sound xHi xHi hx0 hx0 hxHi hxHi
    have hx4Hi : x ^ 4 ≤ (x4Hi : ℝ) / 1000000000 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mulHi9_sound x2Hi x2Hi (sq_nonneg _) (sq_nonneg _) hx2Hi hx2Hi
    have hfl2 := floorDivN_sound x2Lo 2 (by decide)
    have hcl24 := ceilDivN_sound x4Hi 24 (by decide)
    have hq4 := cos_le_quartic hx0
    have hsub : Real.cos x ≤ ((1000000000 + ceilDivN x4Hi 24 - x2Lo / 2 : ℕ) : ℝ) / 1000000000 := by
      have hng := nat_sub_cast_ge (1000000000 + ceilDivN x4Hi 24) (x2Lo / 2)
      push_cast at hng hfl2 hcl24 ⊢; linarith
    have h1 : Real.cos x ≤ (1000000000 : ℝ) / 1000000000 := by norm_num; exact Real.cos_le_one _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000), Nat.cast_min]
    exact le_min (by push_cast; linarith) (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)] at hsub; exact hsub)
  · set b := D - 2 * a
    set y : ℝ := Real.pi * ((b : ℝ) / (2 * D))
    have hy0 : 0 ≤ y := by positivity
    have hcos_sin : Real.cos (Real.pi * ((a : ℝ) / D)) = Real.sin y := by
      have hbR : (b : ℝ) = (D : ℝ) - 2 * (a : ℝ) := by dsimp [b]; rw [Nat.cast_sub ha]; push_cast; ring
      have heq : Real.pi * ((a : ℝ) / D) = Real.pi / 2 - y := by dsimp [y]; rw [hbR]; field_simp [hDR.ne']; ring
      rw [heq, Real.cos_pi_div_two_sub]
    rw [hcos_sin]
    set yLo := (3141592000 * b) / (2 * D)
    set yHi := ceilDivN (3141593000 * b) (2 * D)
    set y2Lo := (yLo * yLo) / 1000000000
    set y3Lo := (y2Lo * yLo) / 1000000000
    set y2Hi := ceilDivN (yHi * yHi) 1000000000
    set y4Hi := ceilDivN (y2Hi * y2Hi) 1000000000
    set y5Hi := ceilDivN (y4Hi * yHi) 1000000000
    have hyLo : (yLo : ℝ) / 1000000000 ≤ y := by
      have h1 := floorDivN_sound (3141592000 * b) (2 * D) (by omega); push_cast at h1
      have h2 : (3141592000 * (b : ℝ)) / (2 * D) / 1000000000 = (3141592 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) := by ring
      have h3 : (yLo : ℝ) / 1000000000 ≤ (3141592 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact h3.trans (mul_le_mul_of_nonneg_right hpi_lo.le (by positivity))
    have hyHi : y ≤ (yHi : ℝ) / 1000000000 := by
      have h1 := ceilDivN_sound (3141593000 * b) (2 * D) (by omega); push_cast at h1
      have h2 : (3141593000 * (b : ℝ)) / (2 * D) / 1000000000 = (3141593 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) := by ring
      have h3 : (3141593 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) ≤ (yHi : ℝ) / 1000000000 := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity)).trans h3
    have hy2Lo : (y2Lo : ℝ) / 1000000000 ≤ y ^ 2 := by rw [sq]; exact mulLo9_sound yLo yLo hyLo hyLo
    have hy3Lo : (y3Lo : ℝ) / 1000000000 ≤ y ^ 3 := by rw [show y ^ 3 = y ^ 2 * y by ring]; exact mulLo9_sound y2Lo yLo hy2Lo hyLo
    have hy2Hi : y ^ 2 ≤ (y2Hi : ℝ) / 1000000000 := by rw [sq]; exact mulHi9_sound yHi yHi hy0 hy0 hyHi hyHi
    have hy4Hi : y ^ 4 ≤ (y4Hi : ℝ) / 1000000000 := by rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]; exact mulHi9_sound y2Hi y2Hi (sq_nonneg _) (sq_nonneg _) hy2Hi hy2Hi
    have hy5Hi : y ^ 5 ≤ (y5Hi : ℝ) / 1000000000 := by rw [show y ^ 5 = y ^ 4 * y by ring]; exact mulHi9_sound y4Hi yHi (by positivity) hy0 hy4Hi hyHi
    have hfl6 := floorDivN_sound y3Lo 6 (by decide)
    have hcl120 := ceilDivN_sound y5Hi 120 (by decide)
    have hq5 := sin_le_quintic hy0
    have hsub : Real.sin y ≤ ((yHi + ceilDivN y5Hi 120 - y3Lo / 6 : ℕ) : ℝ) / 1000000000 := by
      have hng := nat_sub_cast_ge (yHi + ceilDivN y5Hi 120) (y3Lo / 6)
      push_cast at hng hfl6 hcl120 ⊢; linarith
    have h1 : Real.sin y ≤ (1000000000 : ℝ) / 1000000000 := by norm_num; exact Real.sin_le_one _
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000), Nat.cast_min]
    exact le_min (by push_cast; linarith) (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)] at hsub; exact hsub)

private theorem cosLoN_le_cos (D a : ℕ) (hD : 0 < D) (ha : 2 * a ≤ D) :
    (cosLoN D a : ℝ) / 1000000000 ≤ Real.cos (Real.pi * ((a : ℝ) / D)) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have ha_half : (a : ℝ) / D ≤ 1 / 2 := by
    rw [div_le_iff₀ hDR]
    have : 2 * (a : ℝ) ≤ D := by exact_mod_cast ha
    linarith
  have hcos_nn : 0 ≤ Real.cos (Real.pi * ((a : ℝ) / D)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, show (0 : ℝ) ≤ (a : ℝ) / D by positivity], by nlinarith [Real.pi_pos]⟩
  unfold cosLoN
  simp only [Nat.ble_eq]
  split_ifs with hq
  · set x : ℝ := Real.pi * ((a : ℝ) / D)
    have hx0 : 0 ≤ x := by positivity
    set xLo := (3141592000 * a) / D
    set xHi := ceilDivN (3141593000 * a) D
    set x2Lo := (xLo * xLo) / 1000000000
    set x4Lo := (x2Lo * x2Lo) / 1000000000
    set x2Hi := ceilDivN (xHi * xHi) 1000000000
    set x4Hi := ceilDivN (x2Hi * x2Hi) 1000000000
    set x6Hi := ceilDivN (x4Hi * x2Hi) 1000000000
    have hxLo : (xLo : ℝ) / 1000000000 ≤ x := by
      have h1 := floorDivN_sound (3141592000 * a) D hD; rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      have h2 : (3141592000 * (a : ℝ)) / D / 1000000000 = (3141592 / 1000000 : ℝ) * ((a : ℝ) / D) := by ring
      have h3 : (xLo : ℝ) / 1000000000 ≤ (3141592 / 1000000 : ℝ) * ((a : ℝ) / D) := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact h3.trans (mul_le_mul_of_nonneg_right hpi_lo.le (by positivity))
    have hxHi : x ≤ (xHi : ℝ) / 1000000000 := by
      have h1 := ceilDivN_sound (3141593000 * a) D hD; rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      have h2 : (3141593000 * (a : ℝ)) / D / 1000000000 = (3141593 / 1000000 : ℝ) * ((a : ℝ) / D) := by ring
      have h3 : (3141593 / 1000000 : ℝ) * ((a : ℝ) / D) ≤ (xHi : ℝ) / 1000000000 := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity)).trans h3
    have hx2Lo : (x2Lo : ℝ) / 1000000000 ≤ x ^ 2 := by rw [sq]; exact mulLo9_sound xLo xLo hxLo hxLo
    have hx4Lo : (x4Lo : ℝ) / 1000000000 ≤ x ^ 4 := by rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mulLo9_sound x2Lo x2Lo hx2Lo hx2Lo
    have hx2Hi : x ^ 2 ≤ (x2Hi : ℝ) / 1000000000 := by rw [sq]; exact mulHi9_sound xHi xHi hx0 hx0 hxHi hxHi
    have hx4Hi : x ^ 4 ≤ (x4Hi : ℝ) / 1000000000 := by rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; exact mulHi9_sound x2Hi x2Hi (sq_nonneg _) (sq_nonneg _) hx2Hi hx2Hi
    have hx6Hi : x ^ 6 ≤ (x6Hi : ℝ) / 1000000000 := by rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring]; exact mulHi9_sound x4Hi x2Hi (by positivity) (sq_nonneg _) hx4Hi hx2Hi
    have hfl24 := floorDivN_sound x4Lo 24 (by decide)
    have hcl2 := ceilDivN_sound x2Hi 2 (by decide)
    have hcl720 := ceilDivN_sound x6Hi 720 (by decide)
    have hq6 := cos_ge_sextic hx0
    have hle := nat_sub_cast_le_max (1000000000 + x4Lo / 24) (ceilDivN x2Hi 2 + ceilDivN x6Hi 720)
    have hmax : max (0 : ℝ) (((1000000000 + x4Lo / 24 : ℕ) : ℝ) - ((ceilDivN x2Hi 2 + ceilDivN x6Hi 720 : ℕ) : ℝ)) ≤
        1000000000 * Real.cos x := by
      apply max_le (by positivity)
      push_cast at hfl24 hcl2 hcl720 ⊢; linarith
    have hcomb := hle.trans hmax
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]; linarith
  · set b := D - 2 * a
    set y : ℝ := Real.pi * ((b : ℝ) / (2 * D))
    have hy0 : 0 ≤ y := by positivity
    have hcos_sin : Real.cos (Real.pi * ((a : ℝ) / D)) = Real.sin y := by
      have hbR : (b : ℝ) = (D : ℝ) - 2 * (a : ℝ) := by dsimp [b]; rw [Nat.cast_sub ha]; push_cast; ring
      have heq : Real.pi * ((a : ℝ) / D) = Real.pi / 2 - y := by dsimp [y]; rw [hbR]; field_simp [hDR.ne']; ring
      rw [heq, Real.cos_pi_div_two_sub]
    rw [hcos_sin] at hcos_nn ⊢
    set yLo := (3141592000 * b) / (2 * D)
    set yHi := ceilDivN (3141593000 * b) (2 * D)
    set y2Lo := (yLo * yLo) / 1000000000
    set y4Lo := (y2Lo * y2Lo) / 1000000000
    set y5Lo := (y4Lo * yLo) / 1000000000
    set y2Hi := ceilDivN (yHi * yHi) 1000000000
    set y3Hi := ceilDivN (y2Hi * yHi) 1000000000
    set y4Hi := ceilDivN (y2Hi * y2Hi) 1000000000
    set y7Hi := ceilDivN (y4Hi * y3Hi) 1000000000
    have hyLo : (yLo : ℝ) / 1000000000 ≤ y := by
      have h1 := floorDivN_sound (3141592000 * b) (2 * D) (by omega); push_cast at h1
      have h2 : (3141592000 * (b : ℝ)) / (2 * D) / 1000000000 = (3141592 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) := by ring
      have h3 : (yLo : ℝ) / 1000000000 ≤ (3141592 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact h3.trans (mul_le_mul_of_nonneg_right hpi_lo.le (by positivity))
    have hyHi : y ≤ (yHi : ℝ) / 1000000000 := by
      have h1 := ceilDivN_sound (3141593000 * b) (2 * D) (by omega); push_cast at h1
      have h2 : (3141593000 * (b : ℝ)) / (2 * D) / 1000000000 = (3141593 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) := by ring
      have h3 : (3141593 / 1000000 : ℝ) * ((b : ℝ) / (2 * D)) ≤ (yHi : ℝ) / 1000000000 := by rw [← h2]; exact div_le_div_of_nonneg_right h1 (by norm_num)
      exact (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity)).trans h3
    have hy2Lo : (y2Lo : ℝ) / 1000000000 ≤ y ^ 2 := by rw [sq]; exact mulLo9_sound yLo yLo hyLo hyLo
    have hy4Lo : (y4Lo : ℝ) / 1000000000 ≤ y ^ 4 := by rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]; exact mulLo9_sound y2Lo y2Lo hy2Lo hy2Lo
    have hy5Lo : (y5Lo : ℝ) / 1000000000 ≤ y ^ 5 := by rw [show y ^ 5 = y ^ 4 * y by ring]; exact mulLo9_sound y4Lo yLo hy4Lo hyLo
    have hy2Hi : y ^ 2 ≤ (y2Hi : ℝ) / 1000000000 := by rw [sq]; exact mulHi9_sound yHi yHi hy0 hy0 hyHi hyHi
    have hy3Hi : y ^ 3 ≤ (y3Hi : ℝ) / 1000000000 := by rw [show y ^ 3 = y ^ 2 * y by ring]; exact mulHi9_sound y2Hi yHi (sq_nonneg _) hy0 hy2Hi hyHi
    have hy4Hi : y ^ 4 ≤ (y4Hi : ℝ) / 1000000000 := by rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]; exact mulHi9_sound y2Hi y2Hi (sq_nonneg _) (sq_nonneg _) hy2Hi hy2Hi
    have hy7Hi : y ^ 7 ≤ (y7Hi : ℝ) / 1000000000 := by rw [show y ^ 7 = y ^ 4 * y ^ 3 by ring]; exact mulHi9_sound y4Hi y3Hi (by positivity) (by positivity) hy4Hi hy3Hi
    have hfl120 := floorDivN_sound y5Lo 120 (by decide)
    have hcl6 := ceilDivN_sound y3Hi 6 (by decide)
    have hcl5040 := ceilDivN_sound y7Hi 5040 (by decide)
    have hq7 := sin_ge_septic hy0
    have hle := nat_sub_cast_le_max (yLo + y5Lo / 120) (ceilDivN y3Hi 6 + ceilDivN y7Hi 5040)
    have hmax : max (0 : ℝ) (((yLo + y5Lo / 120 : ℕ) : ℝ) - ((ceilDivN y3Hi 6 + ceilDivN y7Hi 5040 : ℕ) : ℝ)) ≤
        1000000000 * Real.sin y := by
      apply max_le (by positivity)
      push_cast at hfl120 hcl6 hcl5040 ⊢; linarith
    have hcomb := hle.trans hmax
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]; linarith

def g3AbsHiN (k1l k1h k3l k3h kden D a b : ℕ) : ℕ :=
  let hi1 := ceilDivN (4000000000 * k1h * D * D) (kden * (4 * a * a - D * D))
  let lo3 := (4000000000 * k3l * D * D) / (kden * (4 * b * b - 9 * D * D))
  let hi3 := ceilDivN (4000000000 * k3h * D * D) (kden * (4 * a * a - 9 * D * D))
  let lo1 := (4000000000 * k1l * D * D) / (kden * (4 * b * b - D * D))
  natMax (hi1 - lo3) (hi3 - lo1)

def g3SumN (k1l k1h k3l k3h kden D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, a, b =>
      let g := g3AbsHiN k1l k1h k3l k3h kden D (a + K * D) (b + K * D)
      g3SumN k1l k1h k3l k3h kden D K a b + g * g

private theorem g3SumN_succ_shift (k1l k1h k3l k3h kden D K a b : ℕ) :
    g3SumN k1l k1h k3l k3h kden D (K + 1) a b =
      g3SumN k1l k1h k3l k3h kden D K (a + D) (b + D) +
      g3AbsHiN k1l k1h k3l k3h kden D a b * g3AbsHiN k1l k1h k3l k3h kden D a b := by
  induction K with
  | zero => simp [g3SumN]
  | succ K ih =>
    conv_lhs => rw [g3SumN]
    rw [ih]
    conv_rhs => rw [g3SumN]
    have ha : a + (K + 1) * D = (a + D) + K * D := by ring
    have hb : b + (K + 1) * D = (b + D) + K * D := by ring
    rw [ha, hb]; ring

theorem g3AbsHi_sq_le_nat (k1l k1h k3l k3h kden D a b : ℕ) (x : ℝ)
    (hkden : 0 < kden) (hD : 0 < D) (h1 : k1l ≤ k1h) (h3 : k3l ≤ k3h)
    (hlo2 : 2 * D ≤ a) (hx1 : (a : ℝ) / (D : ℝ) ≤ x) (hx2 : x ≤ (b : ℝ) / (D : ℝ)) :
    g3AbsHi ((k1l : ℝ) / kden) ((k1h : ℝ) / kden) ((k3l : ℝ) / kden) ((k3h : ℝ) / kden) x ^ 2 ≤
      (((g3AbsHiN k1l k1h k3l k3h kden D a b ^ 2 : ℕ) : ℝ) / (1000000000000000000 : ℝ)) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hkdenR : (0 : ℝ) < kden := by exact_mod_cast hkden
  have h1R : (k1l : ℝ) ≤ k1h := by exact_mod_cast h1
  have h3R : (k3l : ℝ) ≤ k3h := by exact_mod_cast h3
  have ha_ge : (2 : ℝ) ≤ (a : ℝ) / D := by rw [le_div_iff₀ hDR]; exact_mod_cast hlo2
  have hab : a ≤ b := by
    have : (a : ℝ) / D ≤ (b : ℝ) / D := hx1.trans hx2
    rw [div_le_div_iff_of_pos_right hDR] at this
    exact Nat.cast_le.mp this
  have h4a_gt9 : 9 * D * D < 4 * a * a := by nlinarith only [hD, hlo2]
  have h4a_gt1 : D * D < 4 * a * a := by nlinarith only [hD, hlo2]
  have h4b_gt9 : 9 * D * D < 4 * b * b := by nlinarith only [hD, hlo2, hab]
  have h4b_gt1 : D * D < 4 * b * b := by nlinarith only [hD, hlo2, hab]
  have hq1_lo : 0 < ((a : ℝ) / D) ^ 2 - 1 / 4 := by nlinarith only [ha_ge]
  have hq1_x : 0 < x ^ 2 - 1 / 4 := by nlinarith only [ha_ge, hx1]
  have hq1_hi : 0 < ((b : ℝ) / D) ^ 2 - 1 / 4 := by nlinarith only [ha_ge, hx1, hx2]
  have hq3_lo : 0 < ((a : ℝ) / D) ^ 2 - 9 / 4 := by nlinarith only [ha_ge]
  have hq3_x : 0 < x ^ 2 - 9 / 4 := by nlinarith only [ha_ge, hx1]
  have hq3_hi : 0 < ((b : ℝ) / D) ^ 2 - 9 / 4 := by nlinarith only [ha_ge, hx1, hx2]
  have ht1_hi : ((k1h : ℝ) / kden) / (x ^ 2 - 1 / 4) ≤ ((k1h : ℝ) / kden) / (((a : ℝ) / D) ^ 2 - 1 / 4) :=
    div_le_div_of_nonneg_left (by positivity) hq1_lo (by nlinarith only [ha_ge, hx1])
  have ht1_lo : ((k1l : ℝ) / kden) / (((b : ℝ) / D) ^ 2 - 1 / 4) ≤ ((k1l : ℝ) / kden) / (x ^ 2 - 1 / 4) :=
    div_le_div_of_nonneg_left (by positivity) hq1_x (by nlinarith only [ha_ge, hx1, hx2])
  have ht3_hi : ((k3h : ℝ) / kden) / (x ^ 2 - 9 / 4) ≤ ((k3h : ℝ) / kden) / (((a : ℝ) / D) ^ 2 - 9 / 4) :=
    div_le_div_of_nonneg_left (by positivity) hq3_lo (by nlinarith only [ha_ge, hx1])
  have ht3_lo : ((k3l : ℝ) / kden) / (((b : ℝ) / D) ^ 2 - 9 / 4) ≤ ((k3l : ℝ) / kden) / (x ^ 2 - 9 / 4) :=
    div_le_div_of_nonneg_left (by positivity) hq3_x (by nlinarith only [ha_ge, hx1, hx2])
  have hnn : 0 ≤ g3AbsHi ((k1l : ℝ) / kden) ((k1h : ℝ) / kden) ((k3l : ℝ) / kden) ((k3h : ℝ) / kden) x := by
    unfold g3AbsHi
    have d1 : ((k1l : ℝ) / kden) / (x ^ 2 - 1 / 4) ≤ ((k1h : ℝ) / kden) / (x ^ 2 - 1 / 4) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1R hkdenR.le) hq1_x.le
    have d3 : ((k3l : ℝ) / kden) / (x ^ 2 - 9 / 4) ≤ ((k3h : ℝ) / kden) / (x ^ 2 - 9 / 4) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3R hkdenR.le) hq3_x.le
    rcases le_total (((k1h : ℝ) / kden) / (x ^ 2 - 1 / 4) - ((k3l : ℝ) / kden) / (x ^ 2 - 9 / 4))
        (((k3h : ℝ) / kden) / (x ^ 2 - 9 / 4) - ((k1l : ℝ) / kden) / (x ^ 2 - 1 / 4)) with hlt | hgt
    · rw [max_eq_right hlt]; linarith
    · rw [max_eq_left hgt]; linarith
  have heq_a1 : 1000000000 * (((k1h : ℝ) / kden) / (((a : ℝ) / D) ^ 2 - 1 / 4)) =
      ((4000000000 * k1h * D * D : ℕ) : ℝ) / ((kden * (4 * a * a - D * D) : ℕ) : ℝ) := by
    have hsub : ((4 * a * a - D * D : ℕ) : ℝ) = 4 * (a : ℝ) * (a : ℝ) - (D : ℝ) * (D : ℝ) := by
      rw [Nat.cast_sub h4a_gt1.le]; push_cast; ring
    have hne : (4 * (a : ℝ) * (a : ℝ) - (D : ℝ) * (D : ℝ)) ≠ 0 := by
      have : (D : ℝ) * (D : ℝ) < 4 * (a : ℝ) * (a : ℝ) := by exact_mod_cast h4a_gt1
      linarith
    simp only [Nat.cast_mul, hsub]; push_cast; field_simp [hDR.ne', hkdenR.ne', hne]; ring
  have heq_b3 : 1000000000 * (((k3l : ℝ) / kden) / (((b : ℝ) / D) ^ 2 - 9 / 4)) =
      ((4000000000 * k3l * D * D : ℕ) : ℝ) / ((kden * (4 * b * b - 9 * D * D) : ℕ) : ℝ) := by
    have hsub : ((4 * b * b - 9 * D * D : ℕ) : ℝ) = 4 * (b : ℝ) * (b : ℝ) - 9 * (D : ℝ) * (D : ℝ) := by
      rw [Nat.cast_sub h4b_gt9.le]; push_cast; ring
    have hne : (4 * (b : ℝ) * (b : ℝ) - 9 * (D : ℝ) * (D : ℝ)) ≠ 0 := by
      have : 9 * (D : ℝ) * (D : ℝ) < 4 * (b : ℝ) * (b : ℝ) := by exact_mod_cast h4b_gt9
      linarith
    simp only [Nat.cast_mul, hsub]; push_cast; field_simp [hDR.ne', hkdenR.ne', hne]; ring
  have heq_a3 : 1000000000 * (((k3h : ℝ) / kden) / (((a : ℝ) / D) ^ 2 - 9 / 4)) =
      ((4000000000 * k3h * D * D : ℕ) : ℝ) / ((kden * (4 * a * a - 9 * D * D) : ℕ) : ℝ) := by
    have hsub : ((4 * a * a - 9 * D * D : ℕ) : ℝ) = 4 * (a : ℝ) * (a : ℝ) - 9 * (D : ℝ) * (D : ℝ) := by
      rw [Nat.cast_sub h4a_gt9.le]; push_cast; ring
    have hne : (4 * (a : ℝ) * (a : ℝ) - 9 * (D : ℝ) * (D : ℝ)) ≠ 0 := by
      have : 9 * (D : ℝ) * (D : ℝ) < 4 * (a : ℝ) * (a : ℝ) := by exact_mod_cast h4a_gt9
      linarith
    simp only [Nat.cast_mul, hsub]; push_cast; field_simp [hDR.ne', hkdenR.ne', hne]; ring
  have heq_b1 : 1000000000 * (((k1l : ℝ) / kden) / (((b : ℝ) / D) ^ 2 - 1 / 4)) =
      ((4000000000 * k1l * D * D : ℕ) : ℝ) / ((kden * (4 * b * b - D * D) : ℕ) : ℝ) := by
    have hsub : ((4 * b * b - D * D : ℕ) : ℝ) = 4 * (b : ℝ) * (b : ℝ) - (D : ℝ) * (D : ℝ) := by
      rw [Nat.cast_sub h4b_gt1.le]; push_cast; ring
    have hne : (4 * (b : ℝ) * (b : ℝ) - (D : ℝ) * (D : ℝ)) ≠ 0 := by
      have : (D : ℝ) * (D : ℝ) < 4 * (b : ℝ) * (b : ℝ) := by exact_mod_cast h4b_gt1
      linarith
    simp only [Nat.cast_mul, hsub]; push_cast; field_simp [hDR.ne', hkdenR.ne', hne]; ring
  have hb_hi1 : 1000000000 * (((k1h : ℝ) / kden) / (x ^ 2 - 1 / 4)) ≤
      (ceilDivN (4000000000 * k1h * D * D) (kden * (4 * a * a - D * D)) : ℝ) := by
    have h1' : 1000000000 * (((k1h : ℝ) / kden) / (x ^ 2 - 1 / 4)) ≤
        1000000000 * (((k1h : ℝ) / kden) / (((a : ℝ) / D) ^ 2 - 1 / 4)) := by linarith only [ht1_hi]
    rw [heq_a1] at h1'
    exact h1'.trans (ceilDivN_sound _ _ (Nat.mul_pos hkden (by omega)))
  have hb_lo3 : (((4000000000 * k3l * D * D) / (kden * (4 * b * b - 9 * D * D)) : ℕ) : ℝ) ≤
      1000000000 * (((k3l : ℝ) / kden) / (x ^ 2 - 9 / 4)) := by
    have h1' : 1000000000 * (((k3l : ℝ) / kden) / (((b : ℝ) / D) ^ 2 - 9 / 4)) ≤
        1000000000 * (((k3l : ℝ) / kden) / (x ^ 2 - 9 / 4)) := by linarith only [ht3_lo]
    rw [heq_b3] at h1'
    exact (floorDivN_sound _ _ (Nat.mul_pos hkden (by omega))).trans h1'
  have hb_hi3 : 1000000000 * (((k3h : ℝ) / kden) / (x ^ 2 - 9 / 4)) ≤
      (ceilDivN (4000000000 * k3h * D * D) (kden * (4 * a * a - 9 * D * D)) : ℝ) := by
    have h1' : 1000000000 * (((k3h : ℝ) / kden) / (x ^ 2 - 9 / 4)) ≤
        1000000000 * (((k3h : ℝ) / kden) / (((a : ℝ) / D) ^ 2 - 9 / 4)) := by linarith only [ht3_hi]
    rw [heq_a3] at h1'
    exact h1'.trans (ceilDivN_sound _ _ (Nat.mul_pos hkden (by omega)))
  have hb_lo1 : (((4000000000 * k1l * D * D) / (kden * (4 * b * b - D * D)) : ℕ) : ℝ) ≤
      1000000000 * (((k1l : ℝ) / kden) / (x ^ 2 - 1 / 4)) := by
    have h1' : 1000000000 * (((k1l : ℝ) / kden) / (((b : ℝ) / D) ^ 2 - 1 / 4)) ≤
        1000000000 * (((k1l : ℝ) / kden) / (x ^ 2 - 1 / 4)) := by linarith only [ht1_lo]
    rw [heq_b1] at h1'
    exact (floorDivN_sound _ _ (Nat.mul_pos hkden (by omega))).trans h1'
  have hle : 1000000000 * g3AbsHi ((k1l : ℝ) / kden) ((k1h : ℝ) / kden) ((k3l : ℝ) / kden) ((k3h : ℝ) / kden) x ≤
      (g3AbsHiN k1l k1h k3l k3h kden D a b : ℝ) := by
    unfold g3AbsHi g3AbsHiN
    rw [natMax_eq_max, mul_max_of_nonneg _ _ (by norm_num), Nat.cast_max]
    apply max_le_max
    · exact (by linarith : 1000000000 * (((k1h : ℝ) / kden) / (x ^ 2 - 1 / 4) - ((k3l : ℝ) / kden) / (x ^ 2 - 9 / 4)) ≤
        (ceilDivN (4000000000 * k1h * D * D) (kden * (4 * a * a - D * D)) : ℝ) -
        (((4000000000 * k3l * D * D) / (kden * (4 * b * b - 9 * D * D)) : ℕ) : ℝ)).trans (nat_sub_cast_ge _ _)
    · exact (by linarith : 1000000000 * (((k3h : ℝ) / kden) / (x ^ 2 - 9 / 4) - ((k1l : ℝ) / kden) / (x ^ 2 - 1 / 4)) ≤
        (ceilDivN (4000000000 * k3h * D * D) (kden * (4 * a * a - 9 * D * D)) : ℝ) -
        (((4000000000 * k1l * D * D) / (kden * (4 * b * b - D * D)) : ℕ) : ℝ)).trans (nat_sub_cast_ge _ _)
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, ← Nat.cast_pow] at hsq
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000000000)]
  linarith [show (1000000000 : ℝ) ^ 2 = 1000000000000000000 by norm_num]

theorem g3Sum_le_nat (k1l k1h k3l k3h kden D K a b : ℕ) (x : ℝ)
    (hkden : 0 < kden) (hD : 0 < D) (h1 : k1l ≤ k1h) (h3 : k3l ≤ k3h)
    (hlo2 : 2 * D ≤ a) (hx1 : (a : ℝ) / (D : ℝ) ≤ x) (hx2 : x ≤ (b : ℝ) / (D : ℝ)) :
    ∑ k ∈ range K, g3AbsHi ((k1l : ℝ) / kden) ((k1h : ℝ) / kden) ((k3l : ℝ) / kden) ((k3h : ℝ) / kden) (x + k) ^ 2 ≤
      ((g3SumN k1l k1h k3l k3h kden D K a b : ℕ) : ℝ) / (1000000000000000000 : ℝ) := by
  induction K with
  | zero => simp [g3SumN]
  | succ K ih =>
    rw [Finset.sum_range_succ, g3SumN, ← sq, Nat.cast_add, add_div]
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hterm := g3AbsHi_sq_le_nat k1l k1h k3l k3h kden D (a + K * D) (b + K * D) (x + K) hkden hD h1 h3
      (by omega)
      (by push_cast; rw [add_div, mul_div_cancel_right₀ _ hDR.ne']; linarith)
      (by push_cast; rw [add_div, mul_div_cancel_right₀ _ hDR.ne']; linarith)
    linarith

private theorem sin_pi_mul_ge_sharp (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2 ^ 20) :
    (3141591 / 1000000 : ℝ) * u ≤ Real.sin (Real.pi * u) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hc := sin_ge_cubic (Real.pi * u) (by positivity)
  have hsq : (Real.pi * u) ^ 2 ≤ ((3141593 / 1000000 : ℝ) / 2 ^ 20) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); nlinarith
  have hcub : (Real.pi * u) ^ 2 / 6 ≤ 1 / 10000000000 := by
    have : ((3141593 / 1000000 : ℝ) / 2 ^ 20) ^ 2 / 6 ≤ 1 / 10000000000 := by norm_num
    linarith
  nlinarith [mul_nonneg Real.pi_pos.le hu0]

/-- Unified small-range pointwise bound (`2 ≤ φ ≤ phiMax`, `M ≥ 204`, sign-flip-safe). -/
private theorem sinePhaseAmplitude3_small_gen (h M : ℕ) (hh : 3 ≤ h) (hM : max 204 h ≤ M)
    (β : ℝ) (a : ℕ) (φ phiMax cLb k1Lo k1Hi k3Lo k3Hi : ℝ)
    (hlo : 2 ≤ φ) (hhi : φ ≤ phiMax) (hmax_half : phiMax ≤ (2 ^ h : ℕ) / 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a)
    (hcLb_pos : 0 < cLb)
    (hsin_lb : ∀ u : ℝ, 0 < u → u ≤ phiMax + 3 / 2 → cLb * (u / (2 ^ h : ℕ)) ≤ Real.sin (Real.pi * u / (2 ^ h : ℕ)))
    (hs1_fac : k1Lo ≤ (9637760 / 10000000 : ℝ) * (1 - ((3141593 / 1000000 : ℝ) / (2 ^ h : ℕ)) ^ 2 / 6))
    (hs3_fac : k3Lo ≤ 3 * (2667126 / 10000000 : ℝ) * (1 - (3 * (3141593 / 1000000 : ℝ) / (2 ^ h : ℕ)) ^ 2 / 6))
    (hk1_hi : (9637762 / 10000000 : ℝ) * (3141593 / 1000000 : ℝ) ^ 2 ≤ k1Hi * cLb ^ 2)
    (hk3_hi : 3 * (2667128 / 10000000 : ℝ) * (3141593 / 1000000 : ℝ) ^ 2 ≤ k3Hi * cLb ^ 2)
    (hphi_small : (2 : ℝ) ^ 20 * phiMax ≤ (2 : ℝ) ^ 204) :
    Complex.normSq (sinePhaseAmplitude3 h M β a) ≤
      (50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 *
        g3AbsHi k1Lo k1Hi k3Lo k3Hi φ ^ 2 := by
  set N := (2 ^ M : ℕ); set H := (2 ^ h : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (le_trans (le_max_left _ _) hM)
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  have hHR : (0 : ℝ) < H := by exact_mod_cast pow_pos (by decide : 0 < 2) h
  have hφ_pos : 0 < φ := by linarith
  have hφm1_pos : 0 < φ - 1 / 2 := by linarith
  have hφm3_pos : 0 < φ - 3 / 2 := by linarith
  rw [sinePhaseAmplitude3_closed_form h M hh hM β a φ (by linarith) (by linarith) hφ]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi2_hi : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
  have hca := cos_alpha3_bounds; have hsa := sin_alpha3_bounds
  have hq1_pos : 0 < φ ^ 2 - 1 / 4 := by nlinarith
  have hq3_pos : 0 < φ ^ 2 - 9 / 4 := by nlinarith
  have hpm1 : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
  have hpm3 : (φ + 3 / 2) * (φ - 3 / 2) = φ ^ 2 - 9 / 4 := by ring
  have hHge8 : (8 : ℝ) ≤ (H : ℝ) := by
    have : 2 ^ 3 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    exact_mod_cast this
  set T1 : ℝ := Real.cos alpha3 * Real.sin (Real.pi / H) /
    (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H))
  set T3 : ℝ := Real.sin alpha3 * Real.sin (3 * Real.pi / H) /
    (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H))
  have hT1_hi : T1 ≤ ((H : ℝ) / Real.pi) * (k1Hi / (φ ^ 2 - 1 / 4)) := by
    have hnum : Real.cos alpha3 * Real.sin (Real.pi / H) ≤ (9637762 / 10000000 : ℝ) * (Real.pi / H) :=
      mul_le_mul hca.2 (Real.sin_le (by positivity))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])) (by norm_num)
    have hsp := hsin_lb (φ + 1 / 2) (by linarith) (by linarith)
    have hsm := hsin_lb (φ - 1 / 2) (by linarith) (by linarith)
    have hden : cLb ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 ≤
        Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) := by
      have h12 := mul_le_mul hsp hsm (by positivity) (by linarith [show 0 < cLb * ((φ + 1 / 2) / H) by positivity])
      calc _ = (cLb * ((φ + 1 / 2) / H)) * (cLb * ((φ - 1 / 2) / H)) := by rw [← hpm1]; ring
        _ ≤ _ := h12
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (9637762 / 10000000 : ℝ) * (Real.pi / H) / (cLb ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2) =
        ((H : ℝ) / Real.pi) * (((9637762 / 10000000 : ℝ) * Real.pi ^ 2 / cLb ^ 2) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hHR.ne', hcLb_pos.ne', hq1_pos.ne']]
    have hkc : (9637762 / 10000000 : ℝ) * Real.pi ^ 2 / cLb ^ 2 ≤ k1Hi := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq1_pos.le) (by positivity)
  have hT3_hi : T3 ≤ ((H : ℝ) / Real.pi) * (k3Hi / (φ ^ 2 - 9 / 4)) := by
    have hnum : Real.sin alpha3 * Real.sin (3 * Real.pi / H) ≤ (2667128 / 10000000 : ℝ) * (3 * Real.pi / H) :=
      mul_le_mul hsa.2 (Real.sin_le (by positivity))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])) (by norm_num)
    have hsp := hsin_lb (φ + 3 / 2) (by linarith) (by linarith)
    have hsm := hsin_lb (φ - 3 / 2) (by linarith) (by linarith)
    have hden : cLb ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2 ≤
        Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) := by
      have h12 := mul_le_mul hsp hsm (by positivity) (by linarith [show 0 < cLb * ((φ + 3 / 2) / H) by positivity])
      calc _ = (cLb * ((φ + 3 / 2) / H)) * (cLb * ((φ - 3 / 2) / H)) := by rw [← hpm3]; ring
        _ ≤ _ := h12
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (2667128 / 10000000 : ℝ) * (3 * Real.pi / H) / (cLb ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2) =
        ((H : ℝ) / Real.pi) * ((3 * (2667128 / 10000000 : ℝ) * Real.pi ^ 2 / cLb ^ 2) / (φ ^ 2 - 9 / 4)) by
      field_simp [Real.pi_pos.ne', hHR.ne', hcLb_pos.ne', hq3_pos.ne']]
    have hkc : 3 * (2667128 / 10000000 : ℝ) * Real.pi ^ 2 / cLb ^ 2 ≤ k3Hi := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq3_pos.le) (by positivity)
  have hT1_lo : ((H : ℝ) / Real.pi) * (k1Lo / (φ ^ 2 - 1 / 4)) ≤ T1 := by
    have hs1 : (1 - ((3141593 / 1000000 : ℝ) / H) ^ 2 / 6) * (Real.pi / H) ≤ Real.sin (Real.pi / H) := by
      have hx_hi : Real.pi / H ≤ (3141593 / 1000000 : ℝ) / H := div_le_div_of_nonneg_right hpi_hi.le hHR.le
      have hsq : (Real.pi / H) ^ 2 ≤ ((3141593 / 1000000 : ℝ) / H) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
      have hc := sin_ge_cubic (Real.pi / H) (by positivity)
      nlinarith [show (0 : ℝ) < Real.pi / H by positivity]
    have hfac1_nn : 0 ≤ 1 - ((3141593 / 1000000 : ℝ) / H) ^ 2 / 6 := by
      have : (3141593 / 1000000 : ℝ) / H ≤ 3141593 / 8000000 := by rw [div_le_div_iff₀ hHR (by norm_num)]; linarith
      have hsq := pow_le_pow_left₀ (by positivity) this 2
      linarith [show (3141593 / 8000000 : ℝ) ^ 2 / 6 ≤ 1 by norm_num]
    have hnum : (9637760 / 10000000 : ℝ) * ((1 - ((3141593 / 1000000 : ℝ) / H) ^ 2 / 6) * (Real.pi / H)) ≤
        Real.cos alpha3 * Real.sin (Real.pi / H) :=
      mul_le_mul hca.1 hs1 (by positivity) (by linarith [hca.1])
    have hp1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hm1_pos : 0 < Real.sin (Real.pi * (φ - 1 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (by nlinarith [Real.pi_pos]) hHR) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hden : Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) ≤
        Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 := by
      have h12 := mul_le_mul (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ + 1 / 2) / H))
        (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ - 1 / 2) / H)) hm1_pos.le (by positivity)
      calc _ ≤ (Real.pi * (φ + 1 / 2) / H) * (Real.pi * (φ - 1 / 2) / H) := h12
        _ = Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 := by rw [← hpm1]; ring
    refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp1_pos hm1_pos) hden)
    rw [show (9637760 / 10000000 : ℝ) * ((1 - ((3141593 / 1000000 : ℝ) / H) ^ 2 / 6) * (Real.pi / H)) /
        (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2) =
        ((H : ℝ) / Real.pi) * (((9637760 / 10000000 : ℝ) * (1 - ((3141593 / 1000000 : ℝ) / H) ^ 2 / 6)) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hHR.ne', hq1_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs1_fac hq1_pos.le) (by positivity)
  have hT3_lo : ((H : ℝ) / Real.pi) * (k3Lo / (φ ^ 2 - 9 / 4)) ≤ T3 := by
    have hs3 : (1 - (3 * (3141593 / 1000000 : ℝ) / H) ^ 2 / 6) * (3 * Real.pi / H) ≤ Real.sin (3 * Real.pi / H) := by
      have hx_hi : 3 * Real.pi / H ≤ 3 * (3141593 / 1000000 : ℝ) / H := div_le_div_of_nonneg_right (by linarith) hHR.le
      have hsq : (3 * Real.pi / H) ^ 2 ≤ (3 * (3141593 / 1000000 : ℝ) / H) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
      have hc := sin_ge_cubic (3 * Real.pi / H) (by positivity)
      nlinarith [show (0 : ℝ) < 3 * Real.pi / H by positivity]
    have hfac3_nn : 0 ≤ 1 - (3 * (3141593 / 1000000 : ℝ) / H) ^ 2 / 6 := by
      have : 3 * (3141593 / 1000000 : ℝ) / H ≤ 3 * 3141593 / 8000000 := by rw [div_le_div_iff₀ hHR (by norm_num)]; linarith
      have hsq := pow_le_pow_left₀ (by positivity) this 2
      linarith [show (3 * 3141593 / 8000000 : ℝ) ^ 2 / 6 ≤ 1 by norm_num]
    have hnum : (2667126 / 10000000 : ℝ) * ((1 - (3 * (3141593 / 1000000 : ℝ) / H) ^ 2 / 6) * (3 * Real.pi / H)) ≤
        Real.sin alpha3 * Real.sin (3 * Real.pi / H) :=
      mul_le_mul hsa.1 hs3 (by positivity) (by linarith [hsa.1])
    have hp3_pos : 0 < Real.sin (Real.pi * (φ + 3 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hm3_pos : 0 < Real.sin (Real.pi * (φ - 3 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (by nlinarith [Real.pi_pos]) hHR) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hden : Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) ≤
        Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2 := by
      have h12 := mul_le_mul (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ + 3 / 2) / H))
        (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ - 3 / 2) / H)) hm3_pos.le (by positivity)
      calc _ ≤ (Real.pi * (φ + 3 / 2) / H) * (Real.pi * (φ - 3 / 2) / H) := h12
        _ = Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2 := by rw [← hpm3]; ring
    refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp3_pos hm3_pos) hden)
    rw [show (2667126 / 10000000 : ℝ) * ((1 - (3 * (3141593 / 1000000 : ℝ) / H) ^ 2 / 6) * (3 * Real.pi / H)) /
        (Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2) =
        ((H : ℝ) / Real.pi) * ((3 * (2667126 / 10000000 : ℝ) * (1 - (3 * (3141593 / 1000000 : ℝ) / H) ^ 2 / 6)) / (φ ^ 2 - 9 / 4)) by
      field_simp [Real.pi_pos.ne', hHR.ne', hq3_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs3_fac hq3_pos.le) (by positivity)
  have habs_le : |T1 - T3| ≤ ((H : ℝ) / Real.pi) * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ := by
    rw [abs_le]
    have h1 : T1 - T3 ≤ ((H : ℝ) / Real.pi) * (k1Hi / (φ ^ 2 - 1 / 4) - k3Lo / (φ ^ 2 - 9 / 4)) := by
      have := mul_sub ((H : ℝ) / Real.pi) (k1Hi / (φ ^ 2 - 1 / 4)) (k3Lo / (φ ^ 2 - 9 / 4)); linarith
    have h2 : T3 - T1 ≤ ((H : ℝ) / Real.pi) * (k3Hi / (φ ^ 2 - 9 / 4) - k1Lo / (φ ^ 2 - 1 / 4)) := by
      have := mul_sub ((H : ℝ) / Real.pi) (k3Hi / (φ ^ 2 - 9 / 4)) (k1Lo / (φ ^ 2 - 1 / 4)); linarith
    have hm1 : ((H : ℝ) / Real.pi) * (k1Hi / (φ ^ 2 - 1 / 4) - k3Lo / (φ ^ 2 - 9 / 4)) ≤
        ((H : ℝ) / Real.pi) * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hm2 : ((H : ℝ) / Real.pi) * (k3Hi / (φ ^ 2 - 9 / 4) - k1Lo / (φ ^ 2 - 1 / 4)) ≤
        ((H : ℝ) / Real.pi) * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    constructor <;> linarith
  have hsq_le : (T1 - T3) ^ 2 ≤ (((H : ℝ) / Real.pi) * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
    have hu : φ / N ≤ 1 / 2 ^ 20 := by
      have h20 : (2 : ℝ) ^ 20 * φ ≤ (N : ℝ) := by nlinarith
      rw [div_le_div_iff₀ hNR (by positivity)]; linarith
    have h' := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
    have hm := mul_le_mul_of_nonneg_left h' hNR.le
    rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
    calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
      _ ≤ _ := hm
  have hnum2 : Real.sin (Real.pi * φ / H) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ / H) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi * φ / H) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 ((Real.sin_le (by positivity)).trans (div_le_div_of_nonneg_right (by nlinarith) hHR.le)) 2
  have houter : Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      ((H : ℝ) / Real.pi) ^ 2 ≤ 50662 / 1000000 := by
    have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hNsin 2
      linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
    have hdiv := div_le_div₀ (by positivity) hnum2 (by positivity) hbot
    have hφ_pos : 0 < φ := by linarith
    have hpi2 : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
    refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans ?_
    rw [show ((3141593 / 1000000 : ℝ) * φ / H) ^ 2 / (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) * ((H : ℝ) / Real.pi) ^ 2 =
        (3141593 / 1000000 : ℝ) ^ 2 / (2 * (3141591 / 1000000 : ℝ) ^ 2 * Real.pi ^ 2) by
      field_simp [hφ_pos.ne', hHR.ne', Real.pi_pos.ne']]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc _ ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / H) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * (((H : ℝ) / Real.pi) * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ) ^ 2 := h1
    _ = (Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * ((H : ℝ) / Real.pi) ^ 2) *
        (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ ^ 2) := by ring
    _ ≤ (50662 / 1000000 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g3AbsHi k1Lo k1Hi k3Lo k3Hi φ ^ 2) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = _ := by ring

/-- Unified medium-range pointwise bound (`phiMedLo ≤ φ ≤ phiMedHi`, `h ≥ 10`, `T1 ≥ T3` since `phiMedLo ≥ 16`). -/
private theorem sinePhaseAmplitude3_med_gen (h M : ℕ) (hh : 10 ≤ h) (hM : max 204 h ≤ M)
    (β : ℝ) (a : ℕ) (φ phiMedLo phiMedHi : ℝ)
    (h15 : 15 ≤ phiMedLo) (hlo : phiMedLo ≤ φ) (hhi : φ ≤ phiMedHi) (hmax_half : phiMedHi ≤ (2 ^ h : ℕ) / 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a)
    (hsin_lb : ∀ u : ℝ, 0 < u → u ≤ phiMedHi + 3 / 2 → (312 / 100 : ℝ) * (u / (2 ^ h : ℕ)) ≤ Real.sin (Real.pi * u / (2 ^ h : ℕ)))
    (hphi_small : (2 : ℝ) ^ 20 * phiMedHi ≤ (2 : ℝ) ^ 204) :
    Complex.normSq (sinePhaseAmplitude3 h M β a) ≤
      (17 / 10000 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2 := by
  set N := (2 ^ M : ℕ); set H := (2 ^ h : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (le_trans (le_max_left _ _) hM)
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  have hHge : (1024 : ℝ) ≤ (H : ℝ) := by
    have : 2 ^ 10 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    exact_mod_cast this
  have hHR : (0 : ℝ) < H := by linarith
  have hφ_pos : 0 < φ := by linarith
  have hφm1_pos : 0 < φ - 1 / 2 := by linarith
  have hφm3_pos : 0 < φ - 3 / 2 := by linarith
  rw [sinePhaseAmplitude3_closed_form h M (by omega) hM β a φ (by linarith) (by linarith) hφ]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi2_hi : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
  have hca := cos_alpha3_bounds; have hsa := sin_alpha3_bounds
  have hq1_pos : 0 < φ ^ 2 - 1 / 4 := by nlinarith
  have hq3_pos : 0 < φ ^ 2 - 9 / 4 := by nlinarith
  have hpm1 : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
  have hpm3 : (φ + 3 / 2) * (φ - 3 / 2) = φ ^ 2 - 9 / 4 := by ring
  set T1 : ℝ := Real.cos alpha3 * Real.sin (Real.pi / H) /
    (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H))
  set T3 : ℝ := Real.sin alpha3 * Real.sin (3 * Real.pi / H) /
    (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H))
  have hs1 : (99998 / 100000 : ℝ) * (Real.pi / H) ≤ Real.sin (Real.pi / H) := by
    have hx_hi : Real.pi / H ≤ (3141593 / 1000000 : ℝ) / 1024 := by
      rw [div_le_div_iff₀ hHR (by norm_num)]; nlinarith [Real.pi_pos]
    have hsq : (Real.pi / H) ^ 2 ≤ ((3141593 / 1000000 : ℝ) / 1024) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
    have hc := sin_ge_cubic (Real.pi / H) (by positivity)
    have : ((3141593 / 1000000 : ℝ) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
    nlinarith [show (0 : ℝ) < Real.pi / H by positivity]
  have hs3 : (99998 / 100000 : ℝ) * (3 * Real.pi / H) ≤ Real.sin (3 * Real.pi / H) := by
    have hx_hi : 3 * Real.pi / H ≤ 3 * (3141593 / 1000000 : ℝ) / 1024 := by
      rw [div_le_div_iff₀ hHR (by norm_num)]; nlinarith [Real.pi_pos]
    have hsq : (3 * Real.pi / H) ^ 2 ≤ (3 * (3141593 / 1000000 : ℝ) / 1024) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
    have hc := sin_ge_cubic (3 * Real.pi / H) (by positivity)
    have : (3 * (3141593 / 1000000 : ℝ) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
    nlinarith [show (0 : ℝ) < 3 * Real.pi / H by positivity]
  have hT1_hi : T1 ≤ ((H : ℝ) / Real.pi) * ((978 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) := by
    have hnum : Real.cos alpha3 * Real.sin (Real.pi / H) ≤ (9637762 / 10000000 : ℝ) * (Real.pi / H) :=
      mul_le_mul hca.2 (Real.sin_le (by positivity))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])) (by norm_num)
    have hsp := hsin_lb (φ + 1 / 2) (by linarith) (by linarith)
    have hsm := hsin_lb (φ - 1 / 2) (by linarith) (by linarith)
    have hden : (312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 ≤
        Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) := by
      have h12 := mul_le_mul hsp hsm (by positivity) (by linarith [show 0 < (312 / 100 : ℝ) * ((φ + 1 / 2) / H) by positivity])
      calc _ = ((312 / 100 : ℝ) * ((φ + 1 / 2) / H)) * ((312 / 100 : ℝ) * ((φ - 1 / 2) / H)) := by rw [← hpm1]; ring
        _ ≤ _ := h12
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (9637762 / 10000000 : ℝ) * (Real.pi / H) / ((312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2) =
        ((H : ℝ) / Real.pi) * (((9637762 / 10000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hHR.ne', hq1_pos.ne']]
    have hkc : (9637762 / 10000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2 ≤ 978 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq1_pos.le) (by positivity)
  have hT3_lo : ((H : ℝ) / Real.pi) * ((800 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) ≤ T3 := by
    have hnum : (2667126 / 10000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / H)) ≤
        Real.sin alpha3 * Real.sin (3 * Real.pi / H) := mul_le_mul hsa.1 hs3 (by positivity) (by linarith)
    have hp3_pos : 0 < Real.sin (Real.pi * (φ + 3 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hm3_pos : 0 < Real.sin (Real.pi * (φ - 3 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (by nlinarith [Real.pi_pos]) hHR) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hden : Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) ≤
        Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 := by
      have h12 := mul_le_mul (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ + 3 / 2) / H))
        (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ - 3 / 2) / H)) hm3_pos.le (by positivity)
      have hle : φ ^ 2 - 9 / 4 ≤ φ ^ 2 - 1 / 4 := by linarith
      calc _ ≤ (Real.pi * (φ + 3 / 2) / H) * (Real.pi * (φ - 3 / 2) / H) := h12
        _ = Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2 := by rw [← hpm3]; ring
        _ ≤ Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 := by gcongr
    refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp3_pos hm3_pos) hden)
    rw [show (2667126 / 10000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / H)) / (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2) =
        ((H : ℝ) / Real.pi) * ((3 * (2667126 / 10000000 : ℝ) * (99998 / 100000 : ℝ)) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hHR.ne', hq1_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) (by positivity)
  have hT_nn : 0 ≤ T1 - T3 := by
    have hp1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hm1_pos : 0 < Real.sin (Real.pi * (φ - 1 / 2) / H) :=
      Real.sin_pos_of_pos_of_lt_pi (by apply div_pos (by nlinarith [Real.pi_pos]) hHR) (by rw [div_lt_iff₀ hHR]; nlinarith [Real.pi_pos])
    have hT1_lo : ((H : ℝ) / Real.pi) * ((963 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) ≤ T1 := by
      have hnum : (9637760 / 10000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / H)) ≤
          Real.cos alpha3 * Real.sin (Real.pi / H) := mul_le_mul hca.1 hs1 (by positivity) (by linarith)
      have hden : Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) ≤
          Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 := by
        have h12 := mul_le_mul (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ + 1 / 2) / H))
          (Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (φ - 1 / 2) / H)) hm1_pos.le (by positivity)
        calc _ ≤ (Real.pi * (φ + 1 / 2) / H) * (Real.pi * (φ - 1 / 2) / H) := h12
          _ = Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2 := by rw [← hpm1]; ring
      refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp1_pos hm1_pos) hden)
      rw [show (9637760 / 10000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / H)) / (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / (H : ℝ) ^ 2) =
          ((H : ℝ) / Real.pi) * (((9637760 / 10000000 : ℝ) * (99998 / 100000 : ℝ)) / (φ ^ 2 - 1 / 4)) by
        field_simp [Real.pi_pos.ne', hHR.ne', hq1_pos.ne']]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) (by positivity)
    have hT3_hi : T3 ≤ ((H : ℝ) / Real.pi) * ((812 / 1000 : ℝ) / (φ ^ 2 - 9 / 4)) := by
      have hnum : Real.sin alpha3 * Real.sin (3 * Real.pi / H) ≤ (2667128 / 10000000 : ℝ) * (3 * Real.pi / H) :=
        mul_le_mul hsa.2 (Real.sin_le (by positivity))
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])) (by norm_num)
      have hsp := hsin_lb (φ + 3 / 2) (by linarith) (by linarith)
      have hsm := hsin_lb (φ - 3 / 2) (by linarith) (by linarith)
      have hden : (312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2 ≤
          Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) := by
        have h12 := mul_le_mul hsp hsm (by positivity) (by linarith [show 0 < (312 / 100 : ℝ) * ((φ + 3 / 2) / H) by positivity])
        calc _ = ((312 / 100 : ℝ) * ((φ + 3 / 2) / H)) * ((312 / 100 : ℝ) * ((φ - 3 / 2) / H)) := by rw [← hpm3]; ring
          _ ≤ _ := h12
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
      rw [show (2667128 / 10000000 : ℝ) * (3 * Real.pi / H) / ((312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 9 / 4) / (H : ℝ) ^ 2) =
          ((H : ℝ) / Real.pi) * ((3 * (2667128 / 10000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2) / (φ ^ 2 - 9 / 4)) by
        field_simp [Real.pi_pos.ne', hHR.ne', hq3_pos.ne']]
      have hkc : 3 * (2667128 / 10000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2 ≤ 812 / 1000 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq3_pos.le) (by positivity)
    have hdiff_nn : (812 / 1000 : ℝ) / (φ ^ 2 - 9 / 4) ≤ (963 / 1000 : ℝ) / (φ ^ 2 - 1 / 4) := by
      rw [div_le_div_iff₀ hq3_pos hq1_pos]; nlinarith
    have := mul_le_mul_of_nonneg_left hdiff_nn (by positivity : (0 : ℝ) ≤ (H : ℝ) / Real.pi)
    linarith
  have hdiff_le : T1 - T3 ≤ ((H : ℝ) / Real.pi) * ((178 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) := by
    have : ((H : ℝ) / Real.pi) * ((978 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) -
        ((H : ℝ) / Real.pi) * ((800 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) =
        ((H : ℝ) / Real.pi) * ((178 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) := by ring
    linarith
  have hsq_le : (T1 - T3) ^ 2 ≤ (((H : ℝ) / Real.pi) * ((178 / 1000 : ℝ) / (φ ^ 2 - 1 / 4))) ^ 2 :=
    pow_le_pow_left₀ hT_nn hdiff_le 2
  have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
    have hu : φ / N ≤ 1 / 2 ^ 20 := by
      have h20 : (2 : ℝ) ^ 20 * φ ≤ (N : ℝ) := by nlinarith
      rw [div_le_div_iff₀ hNR (by positivity)]; linarith
    have h' := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
    have hm := mul_le_mul_of_nonneg_left h' hNR.le
    rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
    calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
      _ ≤ _ := hm
  have hnum2 : Real.sin (Real.pi * φ / H) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ / H) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi * φ / H) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 ((Real.sin_le (by positivity)).trans (div_le_div_of_nonneg_right (by nlinarith) hHR.le)) 2
  have houter : Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      (((H : ℝ) / Real.pi) * (178 / 1000 : ℝ)) ^ 2 ≤ 17 / 10000 := by
    have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hNsin 2
      linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
    have hdiv := div_le_div₀ (by positivity) hnum2 (by positivity) hbot
    have hφ_pos : 0 < φ := by linarith
    have hpi2 : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
    refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans ?_
    rw [show ((3141593 / 1000000 : ℝ) * φ / H) ^ 2 / (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) *
        (((H : ℝ) / Real.pi) * (178 / 1000 : ℝ)) ^ 2 =
        ((3141593 / 1000000 : ℝ) * (178 / 1000 : ℝ)) ^ 2 / (2 * (3141591 / 1000000 : ℝ) ^ 2 * Real.pi ^ 2) by
      field_simp [hφ_pos.ne', hHR.ne', Real.pi_pos.ne']]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc _ ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / H) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
        (((H : ℝ) / Real.pi) * ((178 / 1000 : ℝ) / (φ ^ 2 - 1 / 4))) ^ 2 := h1
    _ = (Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
          (((H : ℝ) / Real.pi) * (178 / 1000 : ℝ)) ^ 2) *
        (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2) := by simp only [mul_pow, div_pow]; ring
    _ ≤ (17 / 10000 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = _ := by ring

/-- Unified far-medium pointwise bound (`64 ≤ φ ≤ 2^(h-1)`): using `0 ≤ T1, T3 ≤ U` so `|T1 - T3| ≤ U`. -/
private theorem sinePhaseAmplitude3_far_gen (h M : ℕ) (hh : 10 ≤ h) (hM : max 204 h ≤ M)
    (β : ℝ) (a : ℕ) (φ : ℝ) (hlo : 64 ≤ φ) (hhi : φ ≤ (2 ^ h : ℕ) / 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a)
    (hH_small : (2 : ℝ) ^ 20 * ((2 ^ h : ℕ) / 2) ≤ (2 : ℝ) ^ 204) :
    Complex.normSq (sinePhaseAmplitude3 h M β a) ≤
      (32 / 100 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 / (φ - 1 / 2) ^ 4 := by
  set N := (2 ^ M : ℕ); set H := (2 ^ h : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (le_trans (le_max_left _ _) hM)
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  have hHge : (1024 : ℝ) ≤ (H : ℝ) := by
    have : 2 ^ 10 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    exact_mod_cast this
  have hHR : (0 : ℝ) < H := by linarith
  have hφ_pos : 0 < φ := by linarith
  rw [sinePhaseAmplitude3_closed_form h M (by omega) hM β a φ (by linarith) hhi hφ]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hca := cos_alpha3_bounds; have hsa := sin_alpha3_bounds
  have hm_pos : 0 < φ - 1 / 2 := by linarith
  have hsm1 : 2 * ((φ - 1 / 2) / H) ≤ Real.sin (Real.pi * (φ - 1 / 2) / H) := by
    rw [show Real.pi * (φ - 1 / 2) / H = Real.pi * ((φ - 1 / 2) / H) by ring]
    exact sin_jordan ((φ - 1 / 2) / H) (by positivity) ((div_le_iff₀ hHR).mpr (by linarith))
  have hsp1 : 2 * ((φ - 1 / 2) / H) ≤ Real.sin (Real.pi * (φ + 1 / 2) / H) := by
    by_cases hhalf : φ + 1 / 2 ≤ (H : ℝ) / 2
    · have hj := sin_jordan ((φ + 1 / 2) / H) (by positivity) ((div_le_iff₀ hHR).mpr (by linarith))
      rw [show Real.pi * ((φ + 1 / 2) / H) = Real.pi * (φ + 1 / 2) / H by ring] at hj
      have : (φ - 1 / 2) / H ≤ (φ + 1 / 2) / H := div_le_div_of_nonneg_right (by linarith) hHR.le
      linarith
    · rw [show Real.pi * (φ + 1 / 2) / H = Real.pi - Real.pi * (((H : ℝ) - φ - 1 / 2) / H) by field_simp [hHR.ne']; ring, Real.sin_pi_sub]
      have hj := sin_jordan (((H : ℝ) - φ - 1 / 2) / H) (div_nonneg (by linarith) hHR.le) ((div_le_iff₀ hHR).mpr (by linarith))
      have : (φ - 1 / 2) / H ≤ ((H : ℝ) - φ - 1 / 2) / H := div_le_div_of_nonneg_right (by linarith) hHR.le
      linarith
  have hsm3 : 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / H) ≤ Real.sin (Real.pi * (φ - 3 / 2) / H) := by
    have hj := sin_jordan ((φ - 3 / 2) / H) (div_nonneg (by linarith) hHR.le) ((div_le_iff₀ hHR).mpr (by linarith))
    rw [show Real.pi * ((φ - 3 / 2) / H) = Real.pi * (φ - 3 / 2) / H by ring] at hj
    have : (98 / 100 : ℝ) * (φ - 1 / 2) ≤ φ - 3 / 2 := by linarith
    have : (98 / 100 : ℝ) * ((φ - 1 / 2) / H) ≤ (φ - 3 / 2) / H := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this hHR.le
    linarith
  have hsp3 : 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / H) ≤ Real.sin (Real.pi * (φ + 3 / 2) / H) := by
    by_cases hhalf : φ + 3 / 2 ≤ (H : ℝ) / 2
    · have hj := sin_jordan ((φ + 3 / 2) / H) (by positivity) ((div_le_iff₀ hHR).mpr (by linarith))
      rw [show Real.pi * ((φ + 3 / 2) / H) = Real.pi * (φ + 3 / 2) / H by ring] at hj
      have : (98 / 100 : ℝ) * ((φ - 1 / 2) / H) ≤ (φ + 3 / 2) / H := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hHR.le
      linarith
    · rw [show Real.pi * (φ + 3 / 2) / H = Real.pi - Real.pi * (((H : ℝ) - φ - 3 / 2) / H) by field_simp [hHR.ne']; ring, Real.sin_pi_sub]
      have hj := sin_jordan (((H : ℝ) - φ - 3 / 2) / H) (div_nonneg (by linarith) hHR.le) ((div_le_iff₀ hHR).mpr (by linarith))
      have : (98 / 100 : ℝ) * ((φ - 1 / 2) / H) ≤ ((H : ℝ) - φ - 3 / 2) / H := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hHR.le
      linarith
  set T1 : ℝ := Real.cos alpha3 * Real.sin (Real.pi / H) /
    (Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H))
  set T3 : ℝ := Real.sin alpha3 * Real.sin (3 * Real.pi / H) /
    (Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H))
  have hT1_nn : 0 ≤ T1 := div_nonneg
    (mul_nonneg (by linarith [hca.1]) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])))
    (mul_nonneg (by linarith [show 0 < 2 * ((φ - 1 / 2) / H) by positivity]) (by linarith [show 0 < 2 * ((φ - 1 / 2) / H) by positivity]))
  have hT3_nn : 0 ≤ T3 := div_nonneg
    (mul_nonneg (by linarith [hsa.1]) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])))
    (mul_nonneg (by linarith [show 0 < 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / H) by positivity]) (by linarith [show 0 < 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / H) by positivity]))
  have hT1_ub : T1 ≤ ((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2 := by
    have hnum : Real.cos alpha3 * Real.sin (Real.pi / H) ≤ Real.pi / H := by
      have h1 := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / H)
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos] : Real.pi / H ≤ Real.pi)
      nlinarith [hca.1, hca.2]
    have hden : 4 * ((φ - 1 / 2) / H) ^ 2 ≤ Real.sin (Real.pi * (φ + 1 / 2) / H) * Real.sin (Real.pi * (φ - 1 / 2) / H) := by
      have := mul_le_mul hsp1 hsm1 (by positivity) (by linarith [show 0 < 2 * ((φ - 1 / 2) / H) by positivity]); linarith
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show Real.pi / H / (4 * ((φ - 1 / 2) / H) ^ 2) = ((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2 by
      field_simp [hHR.ne', hm_pos.ne']]
  have hT3_ub : T3 ≤ ((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2 := by
    have hnum : Real.sin alpha3 * Real.sin (3 * Real.pi / H) ≤ (9 / 10 : ℝ) * (Real.pi / H) := by
      have h1 := Real.sin_le (by positivity : (0 : ℝ) ≤ 3 * Real.pi / H)
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith only [Real.pi_pos, hHge] : 3 * Real.pi / H ≤ Real.pi)
      have hmul := mul_le_mul hsa.2 h1 h2 (by norm_num)
      have hrew : (2667128 / 10000000 : ℝ) * (3 * Real.pi / H) = (3 * 2667128 / 10000000 : ℝ) * (Real.pi / H) := by ring
      have hpiH : (0 : ℝ) ≤ Real.pi / H := by positivity
      linarith
    have hden : 4 * (98 / 100 : ℝ) ^ 2 * ((φ - 1 / 2) / H) ^ 2 ≤
        Real.sin (Real.pi * (φ + 3 / 2) / H) * Real.sin (Real.pi * (φ - 3 / 2) / H) := by
      have := mul_le_mul hsp3 hsm3 (by positivity) (by linarith [show 0 < 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / H) by positivity]); linarith
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (9 / 10 : ℝ) * (Real.pi / H) / (4 * (98 / 100 : ℝ) ^ 2 * ((φ - 1 / 2) / H) ^ 2) =
        ((9 / 10 : ℝ) / (98 / 100 : ℝ) ^ 2) * ((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2 by
      field_simp [hHR.ne', hm_pos.ne']]
    have : (9 / 10 : ℝ) / (98 / 100 : ℝ) ^ 2 ≤ 1 := by norm_num
    have h1 := mul_le_mul_of_nonneg_right this (show 0 ≤ (H : ℝ) * Real.pi / 4 by positivity)
    rw [one_mul] at h1
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hsq_le : (T1 - T3) ^ 2 ≤ (((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2) ^ 2 := by
    have habs : |T1 - T3| ≤ ((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2 := by rw [abs_le]; constructor <;> linarith
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
    have hu : φ / N ≤ 1 / 2 ^ 20 := by
      have h20 : (2 : ℝ) ^ 20 * φ ≤ (N : ℝ) := by nlinarith
      rw [div_le_div_iff₀ hNR (by positivity)]; linarith
    have h' := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
    have hm := mul_le_mul_of_nonneg_left h' hNR.le
    rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
    calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
      _ ≤ _ := hm
  have hnum2 : Real.sin (Real.pi * φ / H) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ / H) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi * φ / H) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ hHR]; nlinarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 ((Real.sin_le (by positivity)).trans (div_le_div_of_nonneg_right (by nlinarith) hHR.le)) 2
  have houter : Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      ((H : ℝ) * Real.pi / 4) ^ 2 ≤ 32 / 100 := by
    have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hNsin 2
      linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
    have hdiv := div_le_div₀ (by positivity) hnum2 (by positivity) hbot
    have hφ_pos : 0 < φ := by linarith
    have hpi2 : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans ?_
    rw [show ((3141593 / 1000000 : ℝ) * φ / H) ^ 2 / (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) * ((H : ℝ) * Real.pi / 4) ^ 2 =
        (3141593 / 1000000 : ℝ) ^ 2 * Real.pi ^ 2 / (32 * (3141591 / 1000000 : ℝ) ^ 2) by
      field_simp [hφ_pos.ne', hHR.ne']; ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc _ ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / H) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * (((H : ℝ) * Real.pi / 4) / (φ - 1 / 2) ^ 2) ^ 2 := h1
    _ = (Real.sin (Real.pi * φ / H) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * ((H : ℝ) * Real.pi / 4) ^ 2) *
        (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ - 1 / 2) ^ 4) := by
          rw [div_pow, show ((φ - 1 / 2) ^ 2) ^ 2 = (φ - 1 / 2) ^ 4 by ring]; ring
    _ ≤ (32 / 100 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ - 1 / 2) ^ 4) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = _ := by ring

/-! ### Instantiations for `h = 10` (`small [2, 17], med [16, 64], far [64, 512]`) and `h = 12` (`small [2, 32], med [31, 256], far [256, 2048]`) -/

def k1Lo10Q : ℚ := 9637 / 10000
def k1Hi10Q : ℚ := 9649 / 10000
def k3Lo10Q : ℚ := 8001 / 10000
def k3Hi10Q : ℚ := 8011 / 10000

private theorem sin_lb_cubic_H (H : ℕ) (hH : 0 < H) (uMax cLb : ℝ) (hcLb : 0 ≤ cLb)
    (hfac : cLb ≤ (3141592 / 1000000 : ℝ) * (1 - ((3141593 / 1000000 : ℝ) * uMax / H) ^ 2 / 6))
    (u : ℝ) (hu0 : 0 < u) (hu : u ≤ uMax) :
    cLb * (u / H) ≤ Real.sin (Real.pi * u / H) := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hx0 : 0 ≤ Real.pi * u / H := by positivity
  have hx_le : Real.pi * u / H ≤ (3141593 / 1000000 : ℝ) * uMax / H := by
    apply div_le_div_of_nonneg_right _ hHR.le; nlinarith
  have hx_ge : (3141592 / 1000000 : ℝ) * (u / H) ≤ Real.pi * u / H := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) hHR.le
  have hsq : (Real.pi * u / H) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * uMax / H) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
  have hc := sin_ge_cubic (Real.pi * u / H) hx0
  have h1 : (Real.pi * u / H) * (1 - ((3141593 / 1000000 : ℝ) * uMax / H) ^ 2 / 6) ≤
      Real.pi * u / H - (Real.pi * u / H) ^ 3 / 6 := by nlinarith
  have hf_nn : 0 ≤ 1 - ((3141593 / 1000000 : ℝ) * uMax / H) ^ 2 / 6 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hx_ge hf_nn
  have h3 := mul_le_mul_of_nonneg_right hfac (show 0 ≤ u / H by positivity)
  linarith [show (3141592 / 1000000 : ℝ) * (u / H) * (1 - ((3141593 / 1000000 : ℝ) * uMax / H) ^ 2 / 6) =
    (3141592 / 1000000 : ℝ) * (1 - ((3141593 / 1000000 : ℝ) * uMax / H) ^ 2 / 6) * (u / H) by ring]

/-- Master 1D circular-mass lower bound for `h = 10` (`R1, R2 ≥ 2`, `R1 + K1, R2 + K2 ∈ [31/2, 17]`). -/
theorem sine3_circular_mass_h10 (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (m1 m2 K1 K2 : ℕ)
    (hR1_lo : 2 ≤ (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)))
    (hR2_lo : 2 ≤ (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)))
    (hR1_hi : (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K1 ≤ 17)
    (hR2_hi : (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K2 ≤ 17)
    (hM1 : 31 / 2 ≤ (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K1)
    (hM2 : 31 / 2 ≤ (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K2) :
    let R1 := (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β))
    let R2 := (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β))
    1 - (Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 *
        ((50662 / 1000000 : ℝ) *
          ((∑ k ∈ range K1, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (R1 + k) ^ 2) +
           (∑ k ∈ range K2, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (R2 + k) ^ 2)) +
          122 / 100000000) + 241 / 100000000) ≤
      ∑ a ∈ range (2 ^ M),
        if phiR (2 ^ M) ((2 ^ M : ℕ) * β) a < R1 ∨ phiL (2 ^ M) ((2 ^ M : ℕ) * β) a < R2
        then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0 := by
  dsimp only
  set N := 2 ^ M; set c := ((N : ℕ) : ℝ) * β; set r0 : ℤ := round c; set σ : ℝ := c - (r0 : ℝ)
  set R1 : ℝ := (m1 : ℝ) - σ; set R2 : ℝ := (m2 : ℝ) + σ
  set cs := Real.cos (Real.pi * (N : ℝ) * β) ^ 2
  have hcs0 : 0 ≤ cs := sq_nonneg _
  have hsmall (a : ℕ) (φ : ℝ) (h1 : 2 ≤ φ) (h2 : φ ≤ 17)
      (hφ : φ = phiR N c a ∨ φ = phiL N c a) :
      Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤
        (50662 / 1000000 : ℝ) * cs * g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) φ ^ 2 :=
    sinePhaseAmplitude3_small_gen 10 M (by decide) (by omega) β a φ 17 (31399 / 10000)
      (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) h1 h2 (by norm_num) hφ (by norm_num)
      (fun u hu0 hu => sin_lb_cubic_H (2 ^ 10) (by decide) (17 + 3 / 2) (31399 / 10000) (by norm_num) (by norm_num) u hu0 hu)
      (by unfold k1Lo10Q; push_cast; norm_num) (by unfold k3Lo10Q; push_cast; norm_num)
      (by unfold k1Hi10Q; push_cast; norm_num) (by unfold k3Hi10Q; push_cast; norm_num) (by norm_num)
  have hmed (a : ℕ) (φ : ℝ) (h1 : 31 / 2 ≤ φ) (h2 : φ ≤ 64) (hφ : φ = phiR N c a ∨ φ = phiL N c a) :
      Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (17 / 10000 : ℝ) * cs / (φ ^ 2 - 1 / 4) ^ 2 :=
    sinePhaseAmplitude3_med_gen 10 M (by decide) (by omega) β a φ (31 / 2) 64 (by norm_num) h1 h2 (by norm_num) hφ
      (fun u hu0 hu => sin_lb_cubic_H (2 ^ 10) (by decide) (64 + 3 / 2) (312 / 100) (by norm_num) (by norm_num) u hu0 hu)
      (by norm_num)
  have hfar2 (a : ℕ) (φ : ℝ) (h1 : 64 ≤ φ) (h2 : φ ≤ 512) (hφ : φ = phiR N c a ∨ φ = phiL N c a) :
      Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (32 / 100 : ℝ) * cs / (φ - 1 / 2) ^ 4 :=
    sinePhaseAmplitude3_far_gen 10 M (by decide) (by omega) β a φ h1 (by norm_num; exact h2) hφ (by norm_num)
  have hgridR : ∀ a : ℕ, ∃ z : ℤ, phiR N c a - R1 = (z : ℝ) := fun a => by
    unfold phiR; dsimp only [R1, σ]; split_ifs
    · exact ⟨(a : ℤ) - r0 - (m1 : ℤ), by push_cast; ring⟩
    · exact ⟨(N : ℤ) + (a : ℤ) - r0 - (m1 : ℤ), by push_cast; ring⟩
  have hgridL : ∀ a : ℕ, ∃ z : ℤ, phiL N c a - R2 = (z : ℝ) := fun a => by
    unfold phiL; dsimp only [R2, σ]; split_ifs
    · exact ⟨r0 - (a : ℤ) - (m2 : ℤ), by push_cast; ring⟩
    · exact ⟨(N : ℤ) + r0 - (a : ℤ) - (m2 : ℤ), by push_cast; ring⟩
  let RSs := (range N).filter (fun a => R1 ≤ phiR N c a ∧ phiR N c a < R1 + K1)
  let RSm := (range N).filter (fun a => R1 + K1 ≤ phiR N c a ∧ phiR N c a ≤ 512)
  let LSs := (range N).filter (fun a => R2 ≤ phiL N c a ∧ phiL N c a < R2 + K2)
  let LSm := (range N).filter (fun a => R2 + K2 ≤ phiL N c a ∧ phiL N c a ≤ 512)
  have hRSs : ∑ a ∈ RSs, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤
      (50662 / 1000000 : ℝ) * cs * ∑ k ∈ range K1, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (R1 + k) ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_small_exact RSs (phiR N c) (fun a => Complex.normSq (sinePhaseAmplitude3 10 M β a)) R1 K1
      (fun x => (50662 / 1000000 : ℝ) * cs * g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) x ^ 2)
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ => hgridR a)
      (fun a ha b hb => phiR_sep N c a b (mem_range.mp (Finset.mem_filter.mp ha).1) (mem_range.mp (Finset.mem_filter.mp hb).1))
      (fun k _ => by positivity)
      (fun a ha => hsmall a (phiR N c a) (by linarith [(Finset.mem_filter.mp ha).2.1]) (by linarith [(Finset.mem_filter.mp ha).2.2]) (Or.inl rfl))
  have hLSs : ∑ a ∈ LSs, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤
      (50662 / 1000000 : ℝ) * cs * ∑ k ∈ range K2, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (R2 + k) ^ 2 := by
    rw [Finset.mul_sum]
    exact sum_small_exact LSs (phiL N c) (fun a => Complex.normSq (sinePhaseAmplitude3 10 M β a)) R2 K2
      (fun x => (50662 / 1000000 : ℝ) * cs * g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) x ^ 2)
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ => hgridL a)
      (fun a ha b hb => phiL_sep N c a b (mem_range.mp (Finset.mem_filter.mp ha).1) (mem_range.mp (Finset.mem_filter.mp hb).1))
      (fun k _ => by positivity)
      (fun a ha => hsmall a (phiL N c a) (by linarith [(Finset.mem_filter.mp ha).2.1]) (by linarith [(Finset.mem_filter.mp ha).2.2]) (Or.inr rfl))
  have hside (S : Finset ℕ) (φf : ℕ → ℝ) (hsub : ∀ a ∈ S, a ∈ range N)
      (hsep : ∀ a ∈ S, ∀ b ∈ S, |φf a - φf b| < 1 → a = b)
      (hloS : ∀ a ∈ S, 31 / 2 ≤ φf a) (hhiS : ∀ a ∈ S, φf a ≤ 512)
      (hside_eq : ∀ a ∈ S, φf a = phiR N c a ∨ φf a = phiL N c a) :
      ∑ a ∈ S, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (61 / 100000000 : ℝ) * cs := by
    let Sa := S.filter (fun a => φf a ≤ 64)
    let Sb := S.filter (fun a => ¬ φf a ≤ 64)
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun a => φf a ≤ 64) (fun a => Complex.normSq (sinePhaseAmplitude3 10 M β a))
    have hA : ∑ a ∈ Sa, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (17 / 10000 : ℝ) * cs * (1 / (3 * (31 / 2 - 1 / 2 : ℝ) ^ 3)) := by
      have hpt : ∀ a ∈ Sa, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ ((17 / 10000 : ℝ) * cs) * (1 / (φf a ^ 2 - 1 / 4) ^ 2) := fun a ha => by
        have h1 := hmed a (φf a) (hloS a (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2 (hside_eq a (Finset.mem_filter.mp ha).1)
        linarith [show ((17 / 10000 : ℝ) * cs) * (1 / (φf a ^ 2 - 1 / 4) ^ 2) = (17 / 10000 : ℝ) * cs / (φf a ^ 2 - 1 / 4) ^ 2 by ring]
      have hsum := sum_small_tail Sa φf (31 / 2) 49 (by norm_num)
        (fun a ha => ⟨hloS a (Finset.mem_filter.mp ha).1, by have := (Finset.mem_filter.mp ha).2; push_cast; linarith⟩)
        (fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      have htele := sum_range_quarter_tele (31 / 2) (by norm_num) 49
      have hpos : 0 ≤ 1 / (3 * ((31 / 2 : ℝ) - 1 / 2 + ((49 : ℕ) : ℝ)) ^ 3) := by positivity
      calc _ ≤ ((17 / 10000 : ℝ) * cs) * ∑ a ∈ Sa, 1 / (φf a ^ 2 - 1 / 4) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hB : ∑ a ∈ Sb, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (32 / 100 : ℝ) * cs * (1 / (3 * (64 - 3 / 2 : ℝ) ^ 3)) := by
      have hpt : ∀ a ∈ Sb, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ ((32 / 100 : ℝ) * cs) * (1 / (φf a - 1 / 2) ^ 4) := fun a ha => by
        have hgt : 64 < φf a := lt_of_not_ge (Finset.mem_filter.mp ha).2
        have h1 := hfar2 a (φf a) hgt.le (hhiS a (Finset.mem_filter.mp ha).1) (hside_eq a (Finset.mem_filter.mp ha).1)
        linarith [show ((32 / 100 : ℝ) * cs) * (1 / (φf a - 1 / 2) ^ 4) = (32 / 100 : ℝ) * cs / (φf a - 1 / 2) ^ 4 by ring]
      have hsum := sum_inv_fourth_ge Sb φf 64 (by norm_num)
        (fun a ha => by have := (Finset.mem_filter.mp ha).2; push_neg at this; linarith)
        (fun a ha b hb => hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
      calc _ ≤ ((32 / 100 : ℝ) * cs) * ∑ a ∈ Sb, 1 / (φf a - 1 / 2) ^ 4 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hc : (17 / 10000 : ℝ) * (1 / (3 * (31 / 2 - 1 / 2 : ℝ) ^ 3)) + (32 / 100 : ℝ) * (1 / (3 * (64 - 3 / 2 : ℝ) ^ 3)) ≤ 61 / 100000000 := by
      norm_num
    rw [← hsplit]; nlinarith
  have hRSm : ∑ a ∈ RSm, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (61 / 100000000 : ℝ) * cs :=
    hside RSm (phiR N c) (fun a ha => (Finset.mem_filter.mp ha).1)
      (fun a ha b hb => phiR_sep N c a b (mem_range.mp (Finset.mem_filter.mp ha).1) (mem_range.mp (Finset.mem_filter.mp hb).1))
      (fun a ha => by linarith [(Finset.mem_filter.mp ha).2.1]) (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun _ _ => Or.inl rfl)
  have hLSm : ∑ a ∈ LSm, Complex.normSq (sinePhaseAmplitude3 10 M β a) ≤ (61 / 100000000 : ℝ) * cs :=
    hside LSm (phiL N c) (fun a ha => (Finset.mem_filter.mp ha).1)
      (fun a ha b hb => phiL_sep N c a b (mem_range.mp (Finset.mem_filter.mp ha).1) (mem_range.mp (Finset.mem_filter.mp hb).1))
      (fun a ha => by linarith [(Finset.mem_filter.mp ha).2.1]) (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun _ _ => Or.inr rfl)
  have hfar := sinePhaseAmplitude3_far_tail_h10 M (by omega) β
  have hcov (a : ℕ) :
      (if ¬ (phiR N c a < R1 ∨ phiL N c a < R2) then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) ≤
      (if R1 ≤ phiR N c a ∧ phiR N c a < R1 + K1 then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) +
      (if R1 + K1 ≤ phiR N c a ∧ phiR N c a ≤ 512 then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) +
      (if R2 ≤ phiL N c a ∧ phiL N c a < R2 + K2 then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) +
      (if R2 + K2 ≤ phiL N c a ∧ phiL N c a ≤ 512 then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) +
      (if 512 < phiR N c a ∧ 512 < phiL N c a then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) := by
    have ha0 : 0 ≤ Complex.normSq (sinePhaseAmplitude3 10 M β a) := Complex.normSq_nonneg _
    by_cases hb : ¬ (phiR N c a < R1 ∨ phiL N c a < R2)
    · rw [if_pos hb]
      have hr : R1 ≤ phiR N c a := le_of_not_gt (fun h => hb (Or.inl h))
      have hl : R2 ≤ phiL N c a := le_of_not_gt (fun h => hb (Or.inr h))
      by_cases h1 : phiR N c a < R1 + K1
      · rw [if_pos ⟨hr, h1⟩]; split_ifs <;> linarith
      · rw [if_neg (fun h => h1 h.2)]
        by_cases h2 : phiR N c a ≤ 512
        · rw [if_pos ⟨le_of_not_gt h1, h2⟩]; split_ifs <;> linarith
        · rw [if_neg (fun h => h2 h.2)]
          by_cases h3 : phiL N c a < R2 + K2
          · rw [if_pos ⟨hl, h3⟩]; split_ifs <;> linarith
          · rw [if_neg (fun h => h3 h.2)]
            by_cases h4 : phiL N c a ≤ 512
            · rw [if_pos ⟨le_of_not_gt h3, h4⟩]; split_ifs <;> linarith
            · rw [if_neg (fun h => h4 h.2), if_pos ⟨lt_of_not_ge h2, lt_of_not_ge h4⟩]; linarith
    · rw [if_neg hb]; split_ifs <;> linarith
  have hbad : (∑ a ∈ range N,
      if ¬ (phiR N c a < R1 ∨ phiL N c a < R2) then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) ≤
      cs * ((50662 / 1000000 : ℝ) *
          ((∑ k ∈ range K1, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (R1 + k) ^ 2) +
           (∑ k ∈ range K2, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (R2 + k) ^ 2)) +
          122 / 100000000) + 241 / 100000000 := by
    have hsum := Finset.sum_le_sum (fun a (_ : a ∈ range N) => hcov a)
    simp only [Finset.sum_add_distrib] at hsum
    have h1 := hRSs; simp only [RSs, Finset.sum_filter] at h1
    have h2 := hRSm; simp only [RSm, Finset.sum_filter] at h2
    have h3 := hLSs; simp only [LSs, Finset.sum_filter] at h3
    have h4 := hLSm; simp only [LSm, Finset.sum_filter] at h4
    linarith
  have htot : (∑ a ∈ range N, if phiR N c a < R1 ∨ phiL N c a < R2 then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) +
      (∑ a ∈ range N, if ¬ (phiR N c a < R1 ∨ phiL N c a < R2) then Complex.normSq (sinePhaseAmplitude3 10 M β a) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    convert sinePhaseAmplitude3_parseval 10 M (by decide) (by omega) β using 1
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
  linarith

/-! ## Section 4. Option A (`rb = 207`, `K = 28`, `h = 10`, flips 1 window `k = 16 → 17`) -/

def params256_207 : DecoderParams := ⟨256, 207, by decide, by decide, by decide, by decide⟩

/-- 28-trial offset set: full `[-2, 2]²` box (`25` trials) plus `(-3, 0), (3, 0), (0, 3)`. -/
def offsets28 : List (ℤ × ℤ) :=
  [(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2),
   (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2),
   ( 0, -2), ( 0, -1), ( 0, 0), ( 0, 1), ( 0, 2),
   ( 1, -2), ( 1, -1), ( 1, 0), ( 1, 1), ( 1, 2),
   ( 2, -2), ( 2, -1), ( 2, 0), ( 2, 1), ( 2, 2),
   (-3, 0), (3, 0), (0, 3)]

theorem offsets28_length : offsets28.length = 28 := rfl

theorem offsets28_bounds : ∀ p ∈ offsets28, (-3 ≤ p.1 ∧ p.1 ≤ 3) ∧ (-2 ≤ p.2 ∧ p.2 ≤ 3) := by decide +kernel

private theorem mem_offsets28_box (i j : ℤ) (hi1 : -2 ≤ i) (hi2 : i ≤ 2) (hj1 : -2 ≤ j) (hj2 : j ≤ 2) :
    (i, j) ∈ offsets28 := by
  have hall : ∀ a b : Fin 5, (((a.val : ℤ) - 2, (b.val : ℤ) - 2) ∈ offsets28) := by decide +kernel
  have hi : (((i + 2).toNat : ℤ) - 2) = i := by omega
  have hj : (((j + 2).toNat : ℤ) - 2) = j := by omega
  rw [← hi, ← hj]
  exact hall ⟨(i + 2).toNat, by omega⟩ ⟨(j + 2).toNat, by omega⟩

theorem decoder_budget28 : 28 * (2 * (order / 2 ^ 207 + 2)) ≤ 56 * (2 ^ 49 + 2) := by
  norm_num [order]

def pairRecovered28 (d a b : ℕ) : Bool :=
  decide (∃ p ∈ offsets28, (d : ZMod order) ∈
    fixedCandidates params256_207 (neighborWord 256 a p.1) (neighborWord 207 b p.2))

theorem pairRecovered28_of_pair (d : ℕ) (k : Fin order) (hk : k.val ≠ 0)
    (a : Fin (2 ^ 256)) (b : Fin (2 ^ 207)) (i j : ℤ)
    (hp : (i, j) ∈ offsets28)
    (ha : neighborWord 256 a.val i = (reducedPeak order 256 k).val)
    (hb : neighborWord 207 b.val j = (reducedPeak order 207 ⟨d * k.val % order, Nat.mod_lt _ order_prime.pos⟩).val) :
    pairRecovered28 d a.val b.val = true := by
  haveI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have hk0 : ((k.val : ℕ) : ZMod order) ≠ 0 := fun h => by
    rw [ZMod.natCast_eq_zero_iff] at h; exact hk (Nat.eq_zero_of_dvd_of_lt h k.isLt)
  apply decide_eq_true; refine ⟨(i, j), hp, ?_⟩
  unfold fixedCandidates; apply Finset.mem_image.mpr
  refine ⟨d * k.val % order, ?_, ?_⟩
  · change d * k.val % order ∈ wrappedNumeratorCandidates order 207 (neighborWord 207 b.val j)
    rw [hb]; exact reducedPeak_mem_candidates order 207 _
  · change ((d * k.val % order : ℕ) : ZMod order) *
        (ShorECDLP.Challenge.nearestNumerator order 256 (neighborWord 256 a.val i) : ZMod order)⁻¹ = d
    rw [ha, nearestNumerator_reducedPeak_256 k]; simp only [ZMod.natCast_mod, Nat.cast_mul]; field_simp

private def cellOK64_h10 (R K boundE8 j : ℕ) : Bool :=
  let ch : ℕ := cosHiN 128 j
  let ch2 : ℕ := ceilDivN (ch * ch) 1000000000
  let sN : ℕ := g3SumN 9637 9649 8001 8011 10000 128 K ((R + 1) * 128 - (j + 1)) ((R + 1) * 128 - j) +
                g3SumN 9637 9649 8001 8011 10000 128 K ((R + 1) * 128 + j) ((R + 1) * 128 + j + 1)
  Nat.ble (ch2 * (50662 * sN + 1220000000000000000) + 2410000000000000000000000000) (boundE8 * 10000000000000000000000000)

private theorem all_cellOK64_h10_r2_raw : checkRange (cellOK64_h10 2 13 4800) 0 64 = true := by decide +kernel
private theorem all_cellOK64_h10_r3_raw : checkRange (cellOK64_h10 3 12 980) 0 64 = true := by decide +kernel

private theorem all_cellOK64_h10_r2 : ∀ j : Fin 64, cellOK64_h10 2 13 4800 j.val = true := fun j =>
  checkRange_sound (cellOK64_h10 2 13 4800) 0 64 all_cellOK64_h10_r2_raw j.val (Nat.zero_le _) j.isLt

private theorem all_cellOK64_h10_r3 : ∀ j : Fin 64, cellOK64_h10 3 12 980 j.val = true := fun j =>
  checkRange_sound (cellOK64_h10 3 12 980) 0 64 all_cellOK64_h10_r3_raw j.val (Nat.zero_le _) j.isLt

private theorem exists_cell (N : ℕ) (hN : 0 < N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∃ j : Fin N, ((j.val : ℚ) / (2 * N : ℚ) : ℝ) ≤ t ∧ t ≤ (((j.val + 1 : ℕ) : ℚ) / (2 * N : ℚ) : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set k : ℕ := min (N - 1) (Nat.floor ((2 * N : ℝ) * t))
  have hk_lt : k < N := by dsimp [k]; omega
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · push_cast
    have hk_le : (k : ℝ) ≤ (2 * N : ℝ) * t := by
      have h1 : k ≤ Nat.floor ((2 * N : ℝ) * t) := Nat.min_le_right _ _
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    rw [div_le_iff₀ (by positivity)]; linarith
  · push_cast
    rw [le_div_iff₀ (by positivity)]
    by_cases hfl : Nat.floor ((2 * N : ℝ) * t) ≤ N - 1
    · have hkeq : k = Nat.floor ((2 * N : ℝ) * t) := Nat.min_eq_right hfl
      rw [hkeq]; have := Nat.lt_floor_add_one ((2 * N : ℝ) * t); linarith
    · have hkeq : k = N - 1 := Nat.min_eq_left (by omega)
      rw [hkeq, show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by rw [← Nat.cast_add_one, Nat.sub_add_cancel hN]]
      nlinarith

private theorem cos_sq_le_cellHiN (D a : ℕ) {t : ℝ} (hD : 0 < D) (ha : 2 * a ≤ D)
    (ht0_t : (a : ℝ) / D ≤ t) (ht_half : t ≤ 1 / 2) :
    Real.cos (Real.pi * t) ^ 2 ≤
      ((ceilDivN (cosHiN D a * cosHiN D a) 1000000000 : ℕ) : ℝ) / 1000000000 := by
  have hpi := Real.pi_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have ha_half : (a : ℝ) / D ≤ 1 / 2 := by
    rw [div_le_iff₀ hDR]
    have : 2 * (a : ℝ) ≤ D := by exact_mod_cast ha
    linarith
  have hcos_anti : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * ((a : ℝ) / D)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith [show (0 : ℝ) ≤ (a : ℝ) / D by positivity], by nlinarith⟩
      ⟨by nlinarith [show (0 : ℝ) ≤ (a : ℝ) / D by positivity], by nlinarith⟩ (by nlinarith)
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [show (0 : ℝ) ≤ (a : ℝ) / D by positivity], by nlinarith⟩
  have hq := hcos_anti.trans (cos_le_cosHiN D a hD ha)
  rw [sq]; exact mulHi9_sound (cosHiN D a) (cosHiN D a) hcos_nn hcos_nn hq hq

private theorem cellLoN_le_cos_sq (D a : ℕ) {t : ℝ} (hD : 0 < D) (ha : 2 * a ≤ D)
    (ht0 : 0 ≤ t) (ht_t1 : t ≤ (a : ℝ) / D) :
    (((cosLoN D a * cosLoN D a) / 1000000000 : ℕ) : ℝ) / 1000000000 ≤
      Real.cos (Real.pi * t) ^ 2 := by
  have hpi := Real.pi_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have ha_half : (a : ℝ) / D ≤ 1 / 2 := by
    rw [div_le_iff₀ hDR]
    have : 2 * (a : ℝ) ≤ D := by exact_mod_cast ha
    linarith
  have hcos_anti : Real.cos (Real.pi * ((a : ℝ) / D)) ≤ Real.cos (Real.pi * t) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
  have hq := (cosLoN_le_cos D a hD ha).trans hcos_anti
  rw [sq]; exact mulLo9_sound (cosLoN D a) (cosLoN D a) hq hq

private theorem sine3_neighbor_mass_h10_unif (m : ℕ) (hm : 204 ≤ m) (r R K boundE8 : ℕ) (hr : 0 < r)
    (hR : 2 ≤ R) (hRK : R + 1 + K = 16)
    (hok : ∀ j : Fin 64, cellOK64_h10 R K boundE8 j.val = true) (k : Fin r) :
    1 - (boundE8 : ℝ) / 100000000 ≤ sineNeighborMass3 10 m r R k := by
  classical
  set β : ℝ := (k.val : ℝ) / r
  set x : ℝ := ((2 ^ m : ℕ) : ℝ) * β
  set σ : ℝ := x - round x
  have hσ := abs_le.mp (abs_sub_round x)
  have hcos_eq : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * |σ|) ^ 2 := by
    rw [mul_assoc]; exact cos_sq_eq_abs_round x
  set t : ℝ := |σ|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 / 2 := abs_le.mpr hσ
  obtain ⟨j, hjt0, hjt1⟩ := exists_cell 64 (by decide) t ht0 ht1
  set ch2 : ℕ := ceilDivN (cosHiN 128 j.val * cosHiN 128 j.val) 1000000000
  have hjt0' : (j.val : ℝ) / 128 ≤ t := by push_cast at hjt0 ⊢; linarith
  have hjt1' : t ≤ (((j.val + 1 : ℕ) : ℝ) / 128) := by push_cast at hjt1 ⊢; linarith
  have hcs_le : Real.cos (Real.pi * t) ^ 2 ≤ (ch2 : ℝ) / 1000000000 :=
    cos_sq_le_cellHiN 128 j.val (by decide) (by omega) hjt0' ht1
  have hR_R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRK_R : (R : ℝ) + 1 + (K : ℝ) = 16 := by exact_mod_cast hRK
  have hσ1 : -(1 / 2 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * β - ↑(round (((2 ^ m : ℕ) : ℝ) * β)) := hσ.1
  have hσ2 : ((2 ^ m : ℕ) : ℝ) * β - ↑(round (((2 ^ m : ℕ) : ℝ) * β)) ≤ 1 / 2 := hσ.2
  have hcirc := sine3_circular_mass_h10 m hm β (R + 1) (R + 1) K K
    (by rw [Nat.cast_add, Nat.cast_one]; linarith [hσ1, hσ2])
    (by rw [Nat.cast_add, Nat.cast_one]; linarith [hσ1, hσ2])
    (by rw [Nat.cast_add, Nat.cast_one]; linarith [hσ1, hσ2])
    (by rw [Nat.cast_add, Nat.cast_one]; linarith [hσ1, hσ2])
    (by rw [Nat.cast_add, Nat.cast_one]; linarith [hσ1, hσ2])
    (by rw [Nat.cast_add, Nat.cast_one]; linarith [hσ1, hσ2])
  dsimp only at hcirc
  have hcov_le :
      (∑ a ∈ range (2 ^ m),
        if phiR (2 ^ m) ((2 ^ m : ℕ) * β) a < ((R + 1 : ℕ) : ℝ) - σ ∨
           phiL (2 ^ m) ((2 ^ m : ℕ) * β) a < ((R + 1 : ℕ) : ℝ) + σ
        then Complex.normSq (sinePhaseAmplitude3 10 m β a) else 0) ≤
      sineNeighborMass3 10 m r R k := by
    unfold sineNeighborMass3; dsimp only [β]
    have hrew : (∑ x : Fin (2 ^ m), if goodNeighbor m r R k x then Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) x.val) else 0) =
        ∑ a ∈ range (2 ^ m), if hlt : a < 2 ^ m then
          if goodNeighbor m r R k ⟨a, hlt⟩ then Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) a) else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro x _; rw [dif_pos x.isLt]
    rw [hrew]
    apply Finset.sum_le_sum; intro a ha
    have halt : a < 2 ^ m := mem_range.mp ha
    rw [dif_pos halt]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (neighbor_coverage_gen m r R hr k ⟨a, halt⟩ h1)).elim
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  set sN : ℕ := g3SumN 9637 9649 8001 8011 10000 128 K ((R + 1) * 128 - (j.val + 1)) ((R + 1) * 128 - j.val) +
                g3SumN 9637 9649 8001 8011 10000 128 K ((R + 1) * 128 + j.val) ((R + 1) * 128 + j.val + 1)
  have hk10 : (k1Lo10Q : ℝ) = (9637 : ℝ) / 10000 ∧ (k1Hi10Q : ℝ) = (9649 : ℝ) / 10000 ∧
      (k3Lo10Q : ℝ) = (8001 : ℝ) / 10000 ∧ (k3Hi10Q : ℝ) = (8011 : ℝ) / 10000 := by
    unfold k1Lo10Q k1Hi10Q k3Lo10Q k3Hi10Q; push_cast; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsum_le :
      (∑ k0 ∈ range K, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((R + 1 : ℕ) : ℝ) - σ + k0) ^ 2) +
      (∑ k0 ∈ range K, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((R + 1 : ℕ) : ℝ) + σ + k0) ^ 2) ≤
      (sN : ℝ) / 1000000000000000000 := by
    rw [hk10.1, hk10.2.1, hk10.2.2.1, hk10.2.2.2]
    have hM := g3Sum_le_nat 9637 9649 8001 8011 10000 128 K ((R + 1) * 128 - (j.val + 1)) ((R + 1) * 128 - j.val)
      (((R + 1 : ℕ) : ℝ) - t) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by rw [Nat.cast_sub (by omega)]; push_cast at hjt1' ⊢; linarith)
      (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    have hP := g3Sum_le_nat 9637 9649 8001 8011 10000 128 K ((R + 1) * 128 + j.val) ((R + 1) * 128 + j.val + 1)
      (((R + 1 : ℕ) : ℝ) + t) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by push_cast; linarith)
      (by push_cast at hjt1' ⊢; linarith)
    dsimp only [sN, t] at hM hP ⊢
    simp only [Nat.cast_ofNat] at hM hP
    conv_rhs => rw [Nat.cast_add, add_div]
    rcases le_or_gt 0 σ with hσ0 | hσ0
    · rw [abs_of_nonneg hσ0] at hM hP; linarith
    · rw [abs_of_neg hσ0] at hM hP
      have h1 : ((R + 1 : ℕ) : ℝ) - (-σ) = ((R + 1 : ℕ) : ℝ) + σ := by ring
      have h2 : ((R + 1 : ℕ) : ℝ) + (-σ) = ((R + 1 : ℕ) : ℝ) - σ := by ring
      rw [h1] at hM; rw [h2] at hP; linarith
  have hj := hok j
  unfold cellOK64_h10 at hj; simp only [Nat.ble_eq] at hj
  have hjR : ((ch2 : ℝ) / 1000000000) * ((50662 / 1000000 : ℝ) * ((sN : ℝ) / 1000000000000000000) + 122 / 100000000) +
      241 / 100000000 ≤ (boundE8 : ℝ) / 100000000 := by
    have hcast : ((ch2 * (50662 * sN + 1220000000000000000) + 2410000000000000000000000000 : ℕ) : ℝ) ≤
        ((boundE8 * 10000000000000000000000000 : ℕ) : ℝ) := by
      exact_mod_cast hj
    push_cast at hcast
    linarith
  have hsum_nn : 0 ≤ (50662 / 1000000 : ℝ) *
      ((∑ k0 ∈ range K, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((R + 1 : ℕ) : ℝ) - σ + k0) ^ 2) +
       (∑ k0 ∈ range K, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((R + 1 : ℕ) : ℝ) + σ + k0) ^ 2)) +
      122 / 100000000 := by positivity
  have hprod : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 *
      ((50662 / 1000000 : ℝ) *
        ((∑ k0 ∈ range K, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((R + 1 : ℕ) : ℝ) - σ + k0) ^ 2) +
         (∑ k0 ∈ range K, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((R + 1 : ℕ) : ℝ) + σ + k0) ^ 2)) +
        122 / 100000000) ≤
      ((ch2 : ℝ) / 1000000000) * ((50662 / 1000000 : ℝ) * ((sN : ℝ) / 1000000000000000000) + 122 / 100000000) := by
    rw [hcos_eq]
    exact mul_le_mul hcs_le (by linarith) hsum_nn (by positivity)
  linarith

/-- Option A (`rb = 207`, `K = 28`, `h = 10`, arbitrary prime `r ≥ 10^12`):
    ideal success `≥ 999903 / 1000000` (`ideal_fail ≤ 9.7e-5 < 0.00011`, `ideal_sqrt ≤ 0.00985 < 0.0105`). -/
theorem sine3Pi32_pair_success_256_207_aux28 (r d : ℕ) (hr : r.Prime) (hrbig : 1000000000000 ≤ r)
    (hrec_pair : ∀ (k : Fin r), k.val ≠ 0 → ∀ (a : Fin (2 ^ 256)) (b : Fin (2 ^ 207)) (i j : ℤ),
      (i, j) ∈ offsets28 →
      neighborWord 256 a.val i = (reducedPeak r 256 k).val →
      neighborWord 207 b.val j = (reducedPeak r 207 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩).val →
      pairRecovered28 d a.val b.val = true) :
    (999903 / 1000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
      if pairRecovered28 d a.val b.val then sinePairMass3 10 r 256 207 d (a, b) else 0 := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hrinv : (0 : ℝ) ≤ (r : ℝ)⁻¹ := by positivity
  let kR : Fin r → Fin r := fun k => ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩
  let A : Fin r → Fin (2 ^ 256) → ℝ := fun k a => Complex.normSq (sinePhaseAmplitude3 10 256 ((k.val : ℝ) / r) a.val)
  let B : Fin r → Fin (2 ^ 207) → ℝ := fun k b => Complex.normSq (sinePhaseAmplitude3 10 207 (((kR k).val : ℝ) / r) b.val)
  let good : Fin r → Fin (2 ^ 256) → Fin (2 ^ 207) → Prop := fun k a b =>
    k.val ≠ 0 ∧ goodNeighbor 256 r 2 k a ∧ goodNeighbor 207 r 2 (kR k) b
  let F : Fin r → Fin (2 ^ 256) → Fin (2 ^ 207) → ℝ := fun k a b => if good k a b then A k a * B k b else 0
  have hrec : ∀ k a b, good k a b → pairRecovered28 d a.val b.val = true := by
    intro k a b ⟨hk, ⟨i, hi1, hi2, hi⟩, ⟨j, hj1, hj2, hj⟩⟩
    exact hrec_pair k hk a b i j (mem_offsets28_box i j hi1 hi2 hj1 hj2) hi hj
  have step1 :
      ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
          if pairRecovered28 d a.val b.val then sinePairMass3 10 r 256 207 d (a, b) else 0 := by
    apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
    by_cases hp : pairRecovered28 d a.val b.val = true
    · rw [if_pos hp]; unfold sinePairMass3
      apply mul_le_mul_of_nonneg_left _ hrinv; apply Finset.sum_le_sum; intro k _
      dsimp only [F, A, B, kR]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · rw [if_neg hp]
      have hz : ∀ k, F k a b = 0 := fun k => by dsimp only [F]; rw [if_neg (fun hg => hp (hrec k a b hg))]
      simp [hz]
  have step2 :
      (r : ℝ)⁻¹ * ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b =
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
  have hper_k (k : Fin r) (hk : k.val ≠ 0) :
      (1 - 960 / 10000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := by
    have hfac : ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b =
        sineNeighborMass3 10 256 r 2 k * sineNeighborMass3 10 207 r 2 (kR k) := by
      unfold sineNeighborMass3; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
      dsimp only [F, good, A, B]; by_cases ha : goodNeighbor 256 r 2 k a <;> by_cases hb : goodNeighbor 207 r 2 (kR k) b <;> simp [hk, ha, hb]
    rw [hfac]
    have hA := sine3_neighbor_mass_h10_unif 256 (by decide) r 2 13 4800 hr.pos (by decide) rfl all_cellOK64_h10_r2 k
    have hB := sine3_neighbor_mass_h10_unif 207 (by decide) r 2 13 4800 hr.pos (by decide) rfl all_cellOK64_h10_r2 (kR k)
    norm_num at hA hB; nlinarith
  have hsum_k : ((r : ℝ) - 1) * (1 - 960 / 10000000 : ℝ) ≤ ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := by
    have hterm : ∀ k : Fin r, (if k.val ≠ 0 then (1 - 960 / 10000000 : ℝ) else 0) ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := fun k => by
      split_ifs with hk
      · exact hper_k k hk
      · apply Finset.sum_nonneg; intro a _; apply Finset.sum_nonneg; intro b _
        dsimp only [F]; split_ifs; exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _); exact le_rfl
    have h1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hterm k)
    have hcnt : ∑ k : Fin r, (if k.val ≠ 0 then (1 - 960 / 10000000 : ℝ) else 0) = ((r : ℝ) - 1) * (1 - 960 / 10000000 : ℝ) := by
      have h0 : (⟨0, hr.pos⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hall : ∀ k ∈ Finset.univ.erase (⟨0, hr.pos⟩ : Fin r), (if k.val ≠ 0 then (1 - 960 / 10000000 : ℝ) else 0) = 1 - 960 / 10000000 := by
        intro k hk; rw [if_pos]; intro hz; exact (Finset.mem_erase.mp hk).1 (Fin.ext hz)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    linarith
  have hrbigR : (1000000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrbig
  have hinv : (r : ℝ)⁻¹ ≤ (1 : ℝ) / 1000000000000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hrbigR
  have hnum : (999903 / 1000000 : ℝ) ≤ (r : ℝ)⁻¹ * (((r : ℝ) - 1) * (1 - 960 / 10000000 : ℝ)) := by
    have heq : (r : ℝ)⁻¹ * (((r : ℝ) - 1) * (1 - 960 / 10000000 : ℝ)) =
        (1 - 960 / 10000000 : ℝ) - (r : ℝ)⁻¹ * (1 - 960 / 10000000 : ℝ) := by field_simp [hrR.ne']
    rw [heq]; norm_num at hinv ⊢; linarith
  exact hnum.trans ((mul_le_mul_of_nonneg_left hsum_k hrinv).trans (by rw [step2]; exact step1))

/-- Option A secp256k1 theorem (`rb = 207`, `K = 28`, `h = 10`, `ideal_fail ≤ 9.7e-5 < 0.00011`). -/
theorem sine3Pi32_pair_success_256_207_tight28_old (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    (999903 / 1000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
      if pairRecovered28 d a.val b.val then sinePairMass3 10 order 256 207 d (a, b) else 0 :=
  sine3Pi32_pair_success_256_207_aux28 order d order_prime (by norm_num [order])
    (fun k hk a b i j hp hi hj => pairRecovered28_of_pair d k hk a b i j hp hi hj)

/-! ### Round 5 Tightening: `N = 256` Riemann-Averaged Ideal Recovery + 3-Axial Credit (`ideal_fail ≤ 430 / 10^7`) -/

private def goodNeighborAsym (m r lo hi : ℕ) (k : Fin r) (x : Fin (2 ^ m)) : Prop :=
  ∃ j : ℤ, -(lo : ℤ) ≤ j ∧ j ≤ (hi : ℤ) ∧ neighborWord m x.val j = (reducedPeak r m k).val

private def sineNeighborMass3Asym (h m r lo hi : ℕ) (k : Fin r) : ℝ := by
  classical
  exact ∑ x : Fin (2 ^ m), if goodNeighborAsym m r lo hi k x then
    Complex.normSq (sinePhaseAmplitude3 h m ((k.val : ℝ) / r) x.val) else 0

private theorem neighbor_coverage_asym (m r lo hi : ℕ) (hr : 0 < r) (k : Fin r) (x : Fin (2 ^ m))
    (hc : phiR (2 ^ m) (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) x.val <
        ((lo + 1 : ℕ) : ℝ) -
          (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r))) ∨
      phiL (2 ^ m) (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) x.val <
        ((hi + 1 : ℕ) : ℝ) +
          (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)))) :
    goodNeighborAsym m r lo hi k x := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set c : ℝ := ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)
  set mm : ℤ := round c
  have hround := abs_le.mp (abs_sub_round c)
  have hlo1 : (1 : ℝ) ≤ ((lo + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) lo]
  have hhi1 : (1 : ℝ) ≤ ((hi + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) hi]
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hc_lt : c < ((2 ^ m : ℕ) : ℝ) := by
    dsimp only [c]
    have hlt1 : (k.val : ℝ) / r < 1 := (div_lt_one hrR).mpr (by exact_mod_cast k.isLt)
    nlinarith [show (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) by positivity]
  have hx0 : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
  have hx_lt : (x.val : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast x.isLt
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, -((lo + 1 : ℕ) : ℝ) <
      (mm : ℝ) - ((x.val : ℝ) + z * ((2 ^ m : ℕ) : ℝ)) ∧
      (mm : ℝ) - ((x.val : ℝ) + z * ((2 ^ m : ℕ) : ℝ)) < ((hi + 1 : ℕ) : ℝ) := by
    rcases hc with hc | hc
    · unfold phiR at hc
      split_ifs at hc with h
      · exact ⟨0, by simp only [Int.cast_zero, zero_mul, add_zero]; linarith,
          by simp only [Int.cast_zero, zero_mul, add_zero]; linarith [hround.1, hround.2, hhi1]⟩
      · exact ⟨1, by simp only [Int.cast_one, one_mul]; linarith,
          by simp only [Int.cast_one, one_mul]; linarith [hround.1, hround.2, hhi1, hc_lt, hx0]⟩
    · unfold phiL at hc
      split_ifs at hc with h
      · exact ⟨0, by simp only [Int.cast_zero, zero_mul, add_zero]; linarith [hround.1, hround.2, hlo1],
          by simp only [Int.cast_zero, zero_mul, add_zero]; linarith⟩
      · exact ⟨-1, by simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; linarith [hround.1, hround.2, hlo1, hc0, hx_lt],
          by simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; linarith⟩
  set j : ℤ := mm - ((x.val : ℤ) + z * ((2 ^ m : ℕ) : ℤ))
  have hjR : (j : ℝ) = (mm : ℝ) - ((x.val : ℝ) + z * ((2 ^ m : ℕ) : ℝ)) := by
    dsimp only [j]; push_cast; ring
  have hj1 : -((lo + 1 : ℕ) : ℤ) < j := by
    exact_mod_cast (show -((lo + 1 : ℕ) : ℝ) < (j : ℝ) by rw [hjR]; exact hz1)
  have hj2 : j < ((hi + 1 : ℕ) : ℤ) := by
    exact_mod_cast (show (j : ℝ) < ((hi + 1 : ℕ) : ℝ) by rw [hjR]; exact hz2)
  refine ⟨j, by omega, by omega, ?_⟩
  have he : mm = (reducedPeakRaw r m k : ℤ) := by
    have hc' : c = ((2 ^ m * k.val : ℕ) : ℝ) / r := by dsimp only [c]; push_cast; ring
    rw [show mm = round c from rfl, hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hr]
    simp only [reducedPeakRaw, Nat.mul_assoc]
  have hmod : (reducedPeakRaw r m k : ℤ) % (2 ^ m : ℕ) = ((x.val : ℤ) + j) % (2 ^ m : ℕ) := by
    rw [← he]; dsimp only [j]
    rw [show (x.val : ℤ) + (mm - ((x.val : ℤ) + z * ((2 ^ m : ℕ) : ℤ))) =
      mm + (-z) * ((2 ^ m : ℕ) : ℤ) by ring, Int.add_mul_emod_self_right]
  have ht := congrArg Int.toNat hmod
  unfold neighborWord reducedPeak; dsimp only; rw [← ht, ← Int.natCast_emod, Int.toNat_natCast]

private theorem sine3_peak_mass_h10_lb (m r : ℕ) (hm : 204 ≤ m) (hr : 0 < r) (k : Fin r) :
    (460 / 1000 : ℝ) ≤
      Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) (reducedPeak r m k).val) := by
  set H : ℕ := 2 ^ 10
  set B : ℕ := 2 ^ (m - 10)
  set N : ℕ := 2 ^ m
  set β : ℝ := (k.val : ℝ) / r
  set a : ℕ := (reducedPeak r m k).val
  set c : ℝ := (N : ℝ) * β
  set mm : ℤ := round c
  set δ : ℝ := c - (mm : ℝ)
  have hHpos : (0 : ℝ) < H := by positivity
  have hBpos : (0 : ℝ) < B := by positivity
  have hNpos : (0 : ℝ) < N := by positivity
  have hNB : N = H * B := by dsimp only [N, H, B]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hNBR : (N : ℝ) = (H : ℝ) * (B : ℝ) := by exact_mod_cast hNB
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round c
  have hmm : mm = (reducedPeakRaw r m k : ℤ) := by
    have hc' : c = ((2 ^ m * k.val : ℕ) : ℝ) / r := by dsimp only [c, N, β]; push_cast; ring
    rw [show mm = round c from rfl, hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hr]
    simp only [reducedPeakRaw, Nat.mul_assoc]
  have ha_eq : (a : ℤ) % (N : ℤ) = mm % (N : ℤ) := by
    dsimp only [a, reducedPeak, N]; rw [hmm, Int.natCast_emod, Int.emod_emod]
  obtain ⟨qZ, hqZ⟩ : ∃ qZ : ℤ, mm - (a : ℤ) = qZ * (N : ℤ) := by
    have hdvd : (N : ℤ) ∣ (mm - (a : ℤ)) := Int.ModEq.dvd ha_eq
    obtain ⟨qZ, hq⟩ := hdvd; exact ⟨qZ, by linarith⟩
  have hβ_sub : β - (a : ℝ) / (N : ℝ) = δ / (N : ℝ) + (qZ : ℝ) := by
    have h1 : (mm : ℝ) - (a : ℝ) = (qZ : ℝ) * (N : ℝ) := by exact_mod_cast hqZ
    dsimp only [δ, c]; field_simp [hNpos.ne']; linarith
  have heig (x : ℕ) : eigenvalue (β - (a : ℝ) / (N : ℝ)) ^ x = eigenvalue (δ * (x : ℝ) / (N : ℝ)) := by
    rw [hβ_sub, eigenvalue_pow_eq_eigenvalue_mul]
    have hadd : (x : ℝ) * (δ / (N : ℝ) + (qZ : ℝ)) = δ * (x : ℝ) / (N : ℝ) + ((x : ℤ) * qZ : ℤ) := by
      push_cast; ring
    rw [hadd, eigenvalue_add_int]
  -- Define nonnegative real weight wR u = sqrt 2 * (cos α sin(πu/H) - sin α sin(3πu/H))
  let wR : ℕ → ℝ := fun u => Real.sqrt 2 *
    (Real.cos alpha3 * Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) -
     Real.sin alpha3 * Real.sin (3 * Real.pi * (u : ℝ) / (H : ℝ)))
  have hwR_nn : ∀ u ∈ range H, 0 ≤ wR u := by
    intro u hu
    have hult : u < H := mem_range.mp hu
    set θ : ℝ := Real.pi * (u : ℝ) / (H : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθpi : θ ≤ Real.pi := by
      dsimp only [θ]; rw [div_le_iff₀ hHpos]
      have : (u : ℝ) ≤ (H : ℝ) := by exact_mod_cast hult.le
      nlinarith [Real.pi_pos]
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
    have h3 : 3 * Real.pi * (u : ℝ) / (H : ℝ) = 3 * θ := by dsimp only [θ]; ring
    have hsin3 : Real.sin (3 * θ) ≤ 3 * Real.sin θ := by
      rw [Real.sin_three_mul]; nlinarith [sq_nonneg (Real.sin θ)]
    have hc := cos_alpha3_bounds.1
    have hs := sin_alpha3_bounds.2
    dsimp only [wR]; rw [h3]
    apply mul_nonneg (Real.sqrt_nonneg 2)
    change 0 ≤ Real.cos alpha3 * Real.sin θ - Real.sin alpha3 * Real.sin (3 * θ)
    nlinarith [sin_alpha3_bounds.1]
  have hwC (u : ℕ) : sineWeight3Pi32 10 u = (win3GPhase * Complex.I) * (wR u : ℂ) := by
    rw [sineWeight3Pi32_eq_sin]; dsimp only [wR, H]
    rw [Complex.ofReal_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  -- Rotate amplitude by unit-norm phase uPhase = (win3GPhase * I)⁻¹ * eigenvalue (-δ/2)
  let rot : ℂ := (win3GPhase * Complex.I)⁻¹ * eigenvalue (-(δ / 2))
  have hrot_ns : Complex.normSq rot = 1 := by
    dsimp only [rot]
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_mul, win3GPhase_normSq, Complex.normSq_I,
      mul_one, inv_one, one_mul, eigenvalue_normSq]
  have hamp_rot : rot * sinePhaseAmplitude3 10 m β a =
      ((N : ℂ)⁻¹) * ∑ x ∈ range N, (wR (x / B) : ℂ) * eigenvalue (δ * ((x : ℝ) / (N : ℝ) - 1 / 2)) := by
    unfold sinePhaseAmplitude3
    change rot * (((N : ℂ)⁻¹) * ∑ x ∈ range N, sineWeight3Pi32 10 (x / B) * eigenvalue (β - (a : ℝ) / (N : ℝ)) ^ x) = _
    rw [mul_left_comm, Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro x _
    rw [heig x, hwC (x / B)]
    have hne : win3GPhase * Complex.I ≠ 0 := by
      intro hz; have := congrArg Complex.normSq hz
      rw [Complex.normSq_mul, win3GPhase_normSq, Complex.normSq_I, Complex.normSq_zero] at this; norm_num at this
    have heig_mul : eigenvalue (-(δ / 2)) * eigenvalue (δ * (x : ℝ) / (N : ℝ)) =
        eigenvalue (δ * ((x : ℝ) / (N : ℝ) - 1 / 2)) := by
      rw [← eigenvalue_add]; congr 1; ring
    calc rot * (win3GPhase * Complex.I * (wR (x / B) : ℂ) * eigenvalue (δ * (x : ℝ) / (N : ℝ)))
        = ((win3GPhase * Complex.I)⁻¹ * (win3GPhase * Complex.I)) * (wR (x / B) : ℂ) *
            (eigenvalue (-(δ / 2)) * eigenvalue (δ * (x : ℝ) / (N : ℝ))) := by dsimp only [rot]; ring
      _ = (wR (x / B) : ℂ) * eigenvalue (δ * ((x : ℝ) / (N : ℝ) - 1 / 2)) := by
            rw [inv_mul_cancel₀ hne, one_mul, heig_mul]
  have hre_eq : (rot * sinePhaseAmplitude3 10 m β a).re =
      (N : ℝ)⁻¹ * ∑ x ∈ range N, wR (x / B) * Real.cos (2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2))) := by
    rw [hamp_rot]
    have hNinv : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hNinv, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [Complex.re_ofReal_mul]; unfold eigenvalue
    rw [show Complex.I * ((2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2)) : ℝ) : ℂ) =
      ((2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2)) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re]
  -- Pointwise lower bound: cos(2π δ (x/N - 1/2)) ≥ sin(π x/N) ≥ sin(π (x/B)/H) - π/H
  have hcos_lb (x : ℕ) (hx : x ∈ range N) :
      Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ) ≤
        Real.cos (2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2))) := by
    have hxlt : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_range.mp hx).le
    have ht_abs : |(x : ℝ) / (N : ℝ) - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;>
        (have h0 : 0 ≤ (x : ℝ) / (N : ℝ) := by positivity;
         have h1 : (x : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hxlt; linarith)
    have harg_le : |2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2))| ≤ Real.pi * |(x : ℝ) / (N : ℝ) - 1 / 2| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul]
      have h1 := mul_le_mul_of_nonneg_right hδ (abs_nonneg ((x : ℝ) / (N : ℝ) - 1 / 2))
      nlinarith [Real.pi_pos]
    have harg_pi2 : Real.pi * |(x : ℝ) / (N : ℝ) - 1 / 2| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos1 : Real.cos (Real.pi * |(x : ℝ) / (N : ℝ) - 1 / 2|) ≤
        Real.cos (2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2))) := by
      rw [← Real.cos_abs (2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2)))]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, harg_le.trans (harg_pi2.trans (by linarith [Real.pi_pos]))⟩
        ⟨by positivity, harg_pi2.trans (by linarith [Real.pi_pos])⟩ harg_le
    have hcos_sin : Real.cos (Real.pi * |(x : ℝ) / (N : ℝ) - 1 / 2|) = Real.sin (Real.pi * (x : ℝ) / (N : ℝ)) := by
      rw [show Real.pi * |(x : ℝ) / (N : ℝ) - 1 / 2| = |Real.pi * ((x : ℝ) / (N : ℝ) - 1 / 2)| by
        rw [abs_mul, abs_of_pos Real.pi_pos], Real.cos_abs,
        show Real.pi * ((x : ℝ) / (N : ℝ) - 1 / 2) = Real.pi * (x : ℝ) / (N : ℝ) - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]
    have hlip : Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ)) - Real.sin (Real.pi * (x : ℝ) / (N : ℝ)) ≤ Real.pi / (H : ℝ) := by
      have h1 := Real.abs_sin_sub_sin_le (Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ)) (Real.pi * (x : ℝ) / (N : ℝ))
      have hdiff_nn : 0 ≤ (x : ℝ) - ((x / B : ℕ) : ℝ) * (B : ℝ) := by
        have hR : ((x / B : ℕ) : ℝ) * (B : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.div_mul_le_self x B
        linarith
      have hdiff_lt : (x : ℝ) - ((x / B : ℕ) : ℝ) * (B : ℝ) ≤ (B : ℝ) := by
        have hdm := Nat.div_add_mod x B
        have hml := Nat.mod_lt x (by positivity : 0 < B)
        have hR : (B : ℝ) * ((x / B : ℕ) : ℝ) + ((x % B : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast hdm
        have hmR : ((x % B : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hml.le
        linarith
      have harg_diff : |Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ) - Real.pi * (x : ℝ) / (N : ℝ)| ≤ Real.pi / (H : ℝ) := by
        have heq : Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ) - Real.pi * (x : ℝ) / (N : ℝ) =
            -(Real.pi / (N : ℝ) * ((x : ℝ) - ((x / B : ℕ) : ℝ) * (B : ℝ))) := by
          rw [hNBR]; field_simp [hHpos.ne', hBpos.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        calc Real.pi / (N : ℝ) * ((x : ℝ) - ((x / B : ℕ) : ℝ) * (B : ℝ))
            ≤ Real.pi / (N : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hdiff_lt (by positivity)
          _ = Real.pi / (H : ℝ) := by rw [hNBR]; field_simp [hHpos.ne', hBpos.ne']
      exact (le_abs_self _).trans (h1.trans harg_diff)
    linarith
  -- Sum over x = u * B + j:
  have hsum_lb : (H : ℝ)⁻¹ * ∑ u ∈ range H, wR u * (Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ)) ≤
      (rot * sinePhaseAmplitude3 10 m β a).re := by
    rw [hre_eq]
    have hstep1 : (N : ℝ)⁻¹ * ∑ x ∈ range N, wR (x / B) * (Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ)) ≤
        (N : ℝ)⁻¹ * ∑ x ∈ range N, wR (x / B) * Real.cos (2 * Real.pi * (δ * ((x : ℝ) / (N : ℝ) - 1 / 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro x hx
      have hdiv_lt : x / B ∈ range H := mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hNB]; exact mem_range.mp hx))
      exact mul_le_mul_of_nonneg_left (hcos_lb x hx) (hwR_nn _ hdiv_lt)
    have hcollapse : (N : ℝ)⁻¹ * ∑ x ∈ range N, wR (x / B) * (Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ)) =
        (H : ℝ)⁻¹ * ∑ u ∈ range H, wR u * (Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ)) := by
      rw [hNB, range_mul_sum H B]
      have hinner : ∀ u ∈ range H, ∑ j ∈ range B,
          wR ((u * B + j) / B) * (Real.sin (Real.pi * (((u * B + j) / B : ℕ) : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ)) =
          (B : ℝ) * (wR u * (Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ))) := by
        intro u _
        have hcongr : ∀ j ∈ range B, (u * B + j) / B = u := fun j hj => by
          rw [Nat.mul_comm u B, Nat.mul_add_div (by positivity : 0 < B), Nat.div_eq_of_lt (mem_range.mp hj), Nat.add_zero]
        rw [Finset.sum_congr rfl (fun j hj => by rw [hcongr j hj]), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Nat.cast_mul]
      field_simp [hHpos.ne', hBpos.ne']
    linarith
  -- Exact orthogonality: (1/H) ∑ wR u * sin(πu/H) = cos(α) / √2
  have horth : (H : ℝ)⁻¹ * ∑ u ∈ range H, wR u * Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) = Real.cos alpha3 / Real.sqrt 2 := by
    have hpt (u : ℕ) : wR u * Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) =
        (Real.sqrt 2 / 2) * (Real.cos alpha3 * (1 - Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 0)) -
          Real.sin alpha3 * (Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 0) -
                             Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 0))) := by
      set x : ℝ := Real.pi * (u : ℝ) / (H : ℝ)
      have hx3 : 3 * Real.pi * (u : ℝ) / (H : ℝ) = 3 * x := by dsimp only [x]; ring
      have ha1 : 2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 0 = 2 * x := by dsimp only [x]; push_cast; ring
      have ha2 : 2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (H : ℝ) + 0 = 4 * x := by dsimp only [x]; push_cast; ring
      have hs1 : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by rw [Real.sin_sq_eq_half_sub]; ring
      have hprod : 2 * Real.sin (3 * x) * Real.sin x = Real.cos (2 * x) - Real.cos (4 * x) := by
        have hsub := Real.cos_sub (3 * x) x; have hadd := Real.cos_add (3 * x) x
        rw [show 3 * x - x = 2 * x by ring] at hsub; rw [show 3 * x + x = 4 * x by ring] at hadd; linarith
      dsimp only [wR]; rw [hx3, ha1, ha2]
      calc Real.sqrt 2 * (Real.cos alpha3 * Real.sin x - Real.sin alpha3 * Real.sin (3 * x)) * Real.sin x
          = (Real.sqrt 2 / 2) * (Real.cos alpha3 * (2 * Real.sin x ^ 2) - Real.sin alpha3 * (2 * Real.sin (3 * x) * Real.sin x)) := by ring
        _ = _ := by rw [hs1, hprod]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    rw [sum_cos_shift_eq_zero H 1 (by decide) (by decide) 0, sum_cos_shift_eq_zero H 2 (by decide) (by decide) 0]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hHpos.ne', hsq2_ne]; rw [hsq2]; ring
  -- Cauchy-Schwarz via Parseval: (1/H) ∑ wR u ≤ 1
  have hsum_wR : (H : ℝ)⁻¹ * ∑ u ∈ range H, wR u ≤ 1 := by
    have hsq_eq : ∑ u ∈ range H, (wR u) ^ 2 = (H : ℝ) := by
      have hpt : ∀ u ∈ range H, (wR u) ^ 2 = Complex.normSq (sineWeight3Pi32 10 u) := fun u _ => by
        rw [hwC u, Complex.normSq_mul, Complex.normSq_mul, win3GPhase_normSq, Complex.normSq_I,
          mul_one, one_mul, Complex.normSq_ofReal, sq]
      rw [Finset.sum_congr rfl hpt]
      simpa [H] using sineWeight3Pi32_sum_normSq 10 (by decide)
    have hnn_sq : 0 ≤ ∑ u ∈ range H, (wR u - 1) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ u ∈ range H, (wR u - 1) ^ 2 =
        (∑ u ∈ range H, (wR u) ^ 2) - 2 * (∑ u ∈ range H, wR u) + (H : ℝ) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_pow, mul_one]
    rw [hexp, hsq_eq] at hnn_sq
    rw [inv_mul_le_iff₀ hHpos]; linarith
  have hre_num : (6784 / 10000 : ℝ) ≤ (rot * sinePhaseAmplitude3 10 m β a).re := by
    have hsplit : (H : ℝ)⁻¹ * ∑ u ∈ range H, wR u * (Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) - Real.pi / (H : ℝ)) =
        (H : ℝ)⁻¹ * ∑ u ∈ range H, wR u * Real.sin (Real.pi * (u : ℝ) / (H : ℝ)) -
        (Real.pi / (H : ℝ)) * ((H : ℝ)⁻¹ * ∑ u ∈ range H, wR u) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hsplit, horth] at hsum_lb
    have hpi_hi : Real.pi < 3141593 / 1000000 := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    have hsq2_hi : Real.sqrt 2 ≤ 1414214 / 1000000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmain : (9637760 / 10000000 : ℝ) / (1414214 / 1000000) ≤ Real.cos alpha3 / Real.sqrt 2 :=
      div_le_div₀ (by linarith [cos_alpha3_bounds.1]) cos_alpha3_bounds.1 (by positivity) hsq2_hi
    have herr : (Real.pi / (H : ℝ)) * ((H : ℝ)⁻¹ * ∑ u ∈ range H, wR u) ≤ (3141593 / 1000000 : ℝ) / 1024 := by
      have h1 : (Real.pi / (H : ℝ)) * ((H : ℝ)⁻¹ * ∑ u ∈ range H, wR u) ≤ Real.pi / (H : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hsum_wR (by positivity)
      have hHval : (H : ℝ) = 1024 := by norm_num [H]
      rw [hHval] at h1; linarith
    have harith : (6784 / 10000 : ℝ) ≤
        (9637760 / 10000000 : ℝ) / (1414214 / 1000000) - (3141593 / 1000000 : ℝ) / 1024 := by norm_num
    linarith
  have hns_eq : Complex.normSq (rot * sinePhaseAmplitude3 10 m β a) =
      Complex.normSq (sinePhaseAmplitude3 10 m β a) := by
    rw [Complex.normSq_mul, hrot_ns, one_mul]
  have hre_sq : (rot * sinePhaseAmplitude3 10 m β a).re ^ 2 ≤ Complex.normSq (rot * sinePhaseAmplitude3 10 m β a) := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg (rot * sinePhaseAmplitude3 10 m β a).im]
  have hsq_num : (460 / 1000 : ℝ) ≤ (6784 / 10000 : ℝ) ^ 2 := by norm_num
  have hpow := pow_le_pow_left₀ (by norm_num) hre_num 2
  linarith

private def cellErrRaw256_h10 (m1 m2 K1 K2 j : ℕ) : ℕ :=
  let ch : ℕ := cosHiN 512 j
  let ch2 : ℕ := ceilDivN (ch * ch) 1000000000
  let sN : ℕ := g3SumN 9637 9649 8001 8011 10000 512 K1 (m1 * 512 - (j + 1)) (m1 * 512 - j) +
                g3SumN 9637 9649 8001 8011 10000 512 K2 (m2 * 512 + j) (m2 * 512 + j + 1)
  ch2 * (50662 * sN + 1220000000000000000) + 2410000000000000000000000000

private def sumCellRaw256 (m1 m2 K1 K2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumCellRaw256 m1 m2 K1 K2 n + cellErrRaw256_h10 m1 m2 K1 K2 n

private theorem sumCellRaw256_eq_finset (m1 m2 K1 K2 n : ℕ) :
    ∑ j ∈ range n, cellErrRaw256_h10 m1 m2 K1 K2 j = sumCellRaw256 m1 m2 K1 K2 n := by
  induction n with
  | zero => simp [sumCellRaw256]
  | succ n ih => rw [Finset.sum_range_succ, ih, sumCellRaw256]

private theorem sumCellRaw256_r2_le :
    sumCellRaw256 3 3 13 13 256 ≤ 3330000000000000000000000000000 := by decide +kernel

private theorem sumCellRaw256_r3_le :
    sumCellRaw256 4 4 12 12 256 ≤ 1520000000000000000000000000000 := by decide +kernel

private theorem cellErrRaw256_asym_pair (j : ℕ) :
    cellErrRaw256_h10 3 4 13 12 j + cellErrRaw256_h10 4 3 12 13 j =
      cellErrRaw256_h10 3 3 13 13 j + cellErrRaw256_h10 4 4 12 12 j := by
  unfold cellErrRaw256_h10; dsimp only; ring

private theorem sine3_asym_mass_cell256 (m r lo hi K1 K2 : ℕ) (hm : 204 ≤ m) (hr : 0 < r)
    (hlo : 2 ≤ lo) (hhi : 2 ≤ hi) (hK1 : lo + 1 + K1 = 16) (hK2 : hi + 1 + K2 = 16)
    (k : Fin r) (j : Fin 256)
    (hσ_lo : (j.val : ℝ) / 512 ≤ |((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r))|)
    (hσ_hi : |((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r))| ≤ ((j.val + 1 : ℕ) : ℝ) / 512) :
    1 - sineNeighborMass3Asym 10 m r lo hi k ≤
      ((if 0 ≤ ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r))
        then cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 j.val
        else cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 j.val : ℕ) : ℝ) / 1000000000000000000000000000000000 := by
  classical
  set β : ℝ := (k.val : ℝ) / r
  set x : ℝ := ((2 ^ m : ℕ) : ℝ) * β
  set σ : ℝ := x - round x
  set t : ℝ := |σ|
  have hσ := abs_le.mp (abs_sub_round x)
  have ht1 : t ≤ 1 / 2 := abs_le.mpr hσ
  have hcos_eq : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
    rw [mul_assoc]; exact cos_sq_eq_abs_round x
  set ch2 : ℕ := ceilDivN (cosHiN 512 j.val * cosHiN 512 j.val) 1000000000
  have hcs_le : Real.cos (Real.pi * t) ^ 2 ≤ (ch2 : ℝ) / 1000000000 :=
    cos_sq_le_cellHiN 512 j.val (by decide) (by omega) hσ_lo ht1
  have hlo_R : (2 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hhi_R : (2 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  have hK1_R : (lo : ℝ) + 1 + (K1 : ℝ) = 16 := by exact_mod_cast hK1
  have hK2_R : (hi : ℝ) + 1 + (K2 : ℝ) = 16 := by exact_mod_cast hK2
  have hσ1 : -(1 / 2 : ℝ) ≤ σ := hσ.1
  have hσ2 : σ ≤ 1 / 2 := hσ.2
  have hcirc := sine3_circular_mass_h10 m hm β (lo + 1) (hi + 1) K1 K2
    (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [Nat.cast_add, Nat.cast_one]; linarith)
  dsimp only at hcirc
  have hcov_le :
      (∑ a ∈ range (2 ^ m),
        if phiR (2 ^ m) ((2 ^ m : ℕ) * β) a < ((lo + 1 : ℕ) : ℝ) - σ ∨
           phiL (2 ^ m) ((2 ^ m : ℕ) * β) a < ((hi + 1 : ℕ) : ℝ) + σ
        then Complex.normSq (sinePhaseAmplitude3 10 m β a) else 0) ≤
      sineNeighborMass3Asym 10 m r lo hi k := by
    unfold sineNeighborMass3Asym; dsimp only [β]
    have hrew : (∑ x : Fin (2 ^ m), if goodNeighborAsym m r lo hi k x then Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) x.val) else 0) =
        ∑ a ∈ range (2 ^ m), if hlt : a < 2 ^ m then
          if goodNeighborAsym m r lo hi k ⟨a, hlt⟩ then Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) a) else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro x _; rw [dif_pos x.isLt]
    rw [hrew]
    apply Finset.sum_le_sum; intro a ha
    have halt : a < 2 ^ m := mem_range.mp ha
    rw [dif_pos halt]; split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (neighbor_coverage_asym m r lo hi hr k ⟨a, halt⟩ h1)).elim
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hk10 : (k1Lo10Q : ℝ) = (9637 : ℝ) / 10000 ∧ (k1Hi10Q : ℝ) = (9649 : ℝ) / 10000 ∧
      (k3Lo10Q : ℝ) = (8001 : ℝ) / 10000 ∧ (k3Hi10Q : ℝ) = (8011 : ℝ) / 10000 := by
    unfold k1Lo10Q k1Hi10Q k3Lo10Q k3Hi10Q; push_cast; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsum_nn : 0 ≤ (50662 / 1000000 : ℝ) *
      ((∑ k0 ∈ range K1, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((lo + 1 : ℕ) : ℝ) - σ + k0) ^ 2) +
       (∑ k0 ∈ range K2, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((hi + 1 : ℕ) : ℝ) + σ + k0) ^ 2)) +
      122 / 100000000 := by positivity
  by_cases hσ0 : 0 ≤ σ
  · rw [if_pos hσ0]
    have ht_eq : t = σ := abs_of_nonneg hσ0
    set sN : ℕ := g3SumN 9637 9649 8001 8011 10000 512 K1 ((lo + 1) * 512 - (j.val + 1)) ((lo + 1) * 512 - j.val) +
                  g3SumN 9637 9649 8001 8011 10000 512 K2 ((hi + 1) * 512 + j.val) ((hi + 1) * 512 + j.val + 1)
    have hsum_le :
        (∑ k0 ∈ range K1, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((lo + 1 : ℕ) : ℝ) - σ + k0) ^ 2) +
        (∑ k0 ∈ range K2, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((hi + 1 : ℕ) : ℝ) + σ + k0) ^ 2) ≤
        (sN : ℝ) / 1000000000000000000 := by
      rw [hk10.1, hk10.2.1, hk10.2.2.1, hk10.2.2.2]
      have hM := g3Sum_le_nat 9637 9649 8001 8011 10000 512 K1 ((lo + 1) * 512 - (j.val + 1)) ((lo + 1) * 512 - j.val)
        (((lo + 1 : ℕ) : ℝ) - σ) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by rw [Nat.cast_sub (by omega)]; push_cast at hσ_hi ⊢; rw [← ht_eq]; linarith)
        (by rw [Nat.cast_sub (by omega)]; push_cast at hσ_lo ⊢; rw [← ht_eq]; linarith)
      have hP := g3Sum_le_nat 9637 9649 8001 8011 10000 512 K2 ((hi + 1) * 512 + j.val) ((hi + 1) * 512 + j.val + 1)
        (((hi + 1 : ℕ) : ℝ) + σ) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast at hσ_lo ⊢; rw [← ht_eq]; linarith)
        (by push_cast at hσ_hi ⊢; rw [← ht_eq]; linarith)
      have hsN : (sN : ℝ) / 1000000000000000000 =
          ((g3SumN 9637 9649 8001 8011 10000 512 K1 ((lo + 1) * 512 - (j.val + 1)) ((lo + 1) * 512 - j.val) : ℕ) : ℝ) / 1000000000000000000 +
          ((g3SumN 9637 9649 8001 8011 10000 512 K2 ((hi + 1) * 512 + j.val) ((hi + 1) * 512 + j.val + 1) : ℕ) : ℝ) / 1000000000000000000 := by
        dsimp only [sN]; rw [Nat.cast_add, add_div]
      simp only [Nat.cast_ofNat] at hM hP; rw [hsN]; linarith
    have hprod := mul_le_mul hcs_le (show (50662 / 1000000 : ℝ) * _ + 122 / 100000000 ≤
        (50662 / 1000000 : ℝ) * ((sN : ℝ) / 1000000000000000000) + 122 / 100000000 by linarith) hsum_nn (by positivity)
    rw [← hcos_eq] at hprod
    have hraw : ((cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 j.val : ℕ) : ℝ) / 1000000000000000000000000000000000 =
        ((ch2 : ℝ) / 1000000000) * ((50662 / 1000000 : ℝ) * ((sN : ℝ) / 1000000000000000000) + 122 / 100000000) +
        241 / 100000000 := by
      unfold cellErrRaw256_h10; dsimp only [ch2, sN]; push_cast; ring
    linarith
  · rw [if_neg hσ0]
    have ht_eq : t = -σ := abs_of_neg (lt_of_not_ge hσ0)
    set sN : ℕ := g3SumN 9637 9649 8001 8011 10000 512 K2 ((hi + 1) * 512 - (j.val + 1)) ((hi + 1) * 512 - j.val) +
                  g3SumN 9637 9649 8001 8011 10000 512 K1 ((lo + 1) * 512 + j.val) ((lo + 1) * 512 + j.val + 1)
    have hsum_le :
        (∑ k0 ∈ range K1, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((lo + 1 : ℕ) : ℝ) - σ + k0) ^ 2) +
        (∑ k0 ∈ range K2, g3AbsHi (k1Lo10Q : ℝ) (k1Hi10Q : ℝ) (k3Lo10Q : ℝ) (k3Hi10Q : ℝ) (((hi + 1 : ℕ) : ℝ) + σ + k0) ^ 2) ≤
        (sN : ℝ) / 1000000000000000000 := by
      rw [hk10.1, hk10.2.1, hk10.2.2.1, hk10.2.2.2]
      have hM := g3Sum_le_nat 9637 9649 8001 8011 10000 512 K2 ((hi + 1) * 512 - (j.val + 1)) ((hi + 1) * 512 - j.val)
        (((hi + 1 : ℕ) : ℝ) + σ) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by rw [Nat.cast_sub (by omega)]; push_cast at hσ_hi ⊢; linarith)
        (by rw [Nat.cast_sub (by omega)]; push_cast at hσ_lo ⊢; linarith)
      have hP := g3Sum_le_nat 9637 9649 8001 8011 10000 512 K1 ((lo + 1) * 512 + j.val) ((lo + 1) * 512 + j.val + 1)
        (((lo + 1 : ℕ) : ℝ) - σ) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast at hσ_lo ⊢; linarith)
        (by push_cast at hσ_hi ⊢; linarith)
      have hsN : (sN : ℝ) / 1000000000000000000 =
          ((g3SumN 9637 9649 8001 8011 10000 512 K2 ((hi + 1) * 512 - (j.val + 1)) ((hi + 1) * 512 - j.val) : ℕ) : ℝ) / 1000000000000000000 +
          ((g3SumN 9637 9649 8001 8011 10000 512 K1 ((lo + 1) * 512 + j.val) ((lo + 1) * 512 + j.val + 1) : ℕ) : ℝ) / 1000000000000000000 := by
        dsimp only [sN]; rw [Nat.cast_add, add_div]
      simp only [Nat.cast_ofNat] at hM hP; rw [hsN]; linarith
    have hprod := mul_le_mul hcs_le (show (50662 / 1000000 : ℝ) * _ + 122 / 100000000 ≤
        (50662 / 1000000 : ℝ) * ((sN : ℝ) / 1000000000000000000) + 122 / 100000000 by linarith) hsum_nn (by positivity)
    rw [← hcos_eq] at hprod
    have hraw : ((cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 j.val : ℕ) : ℝ) / 1000000000000000000000000000000000 =
        ((ch2 : ℝ) / 1000000000) * ((50662 / 1000000 : ℝ) * ((sN : ℝ) / 1000000000000000000) + 122 / 100000000) +
        241 / 100000000 := by
      unfold cellErrRaw256_h10; dsimp only [ch2, sN]; push_cast; ring
    linarith

private theorem fin_mul_mod_bij (r a : ℕ) (hr : r.Prime) (hndvd : ¬ r ∣ a) :
    Function.Bijective (fun k : Fin r => (⟨a * k.val % r, Nat.mod_lt _ hr.pos⟩ : Fin r)) := by
  haveI : Fact r.Prime := ⟨hr⟩
  have ha0 : (a : ZMod r) ≠ 0 := fun h => hndvd ((ZMod.natCast_eq_zero_iff a r).mp h)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun k1 k2 heq => ?_, rfl⟩
  have hv : a * k1.val % r = a * k2.val % r := congrArg Fin.val heq
  have hz : (a : ZMod r) * (k1.val : ZMod r) = (a : ZMod r) * (k2.val : ZMod r) := by
    have h1 := congrArg (fun n : ℕ => (n : ZMod r)) hv
    simpa only [ZMod.natCast_mod, Nat.cast_mul] using h1
  have hk := mul_left_cancel₀ ha0 hz
  have hkv := congrArg ZMod.val hk
  rw [ZMod.val_natCast_of_lt k1.isLt, ZMod.val_natCast_of_lt k2.isLt] at hkv
  exact Fin.ext hkv

private theorem riemann_sum_asym_h10 (m r cMul lo hi K1 K2 : ℕ) (hm : 204 ≤ m) (hr : r.Prime)
    (hodd : r % 2 = 1) (hndvd : ¬ r ∣ cMul)
    (hlo : 2 ≤ lo) (hhi : 2 ≤ hi) (hK1 : lo + 1 + K1 = 16) (hK2 : hi + 1 + K2 = 16) :
    ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 m r lo hi ⟨cMul * k.val % r, Nat.mod_lt _ hr.pos⟩) ≤
      (((r / 512 + 1 : ℕ) : ℝ) *
        (((sumCellRaw256 (lo + 1) (hi + 1) K1 K2 256 + sumCellRaw256 (hi + 1) (lo + 1) K2 K1 256 : ℕ) : ℝ) /
          1000000000000000000000000000000000)) := by
  have h2m_ndvd : ¬ r ∣ 2 ^ m := fun h => by
    have h2 : r ∣ 2 := hr.dvd_of_dvd_pow h
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) h2
    have h2le : 2 ≤ r := hr.two_le
    omega
  have ha_ndvd : ¬ r ∣ 2 ^ m * cMul := fun h =>
    (hr.dvd_mul.mp h).elim h2m_ndvd hndvd
  have hbij := fin_mul_mod_bij r (2 ^ m * cMul) hr ha_ndvd
  -- Map k ↦ u = (2^m * cMul * k) % r; split into pos (2*u < r) and neg (r < 2*u)
  let phi : Fin r → Fin r := fun k => ⟨(2 ^ m * cMul) * k.val % r, Nat.mod_lt _ hr.pos⟩
  let cellOf (u : Fin r) : Fin 256 :=
    if h2 : 2 * u.val < r then ⟨512 * u.val / r, Nat.div_lt_of_lt_mul (by omega)⟩
    else ⟨512 * (r - u.val) / r, Nat.div_lt_of_lt_mul (by have := u.isLt; omega)⟩
  have hpt : ∀ k : Fin r,
      1 - sineNeighborMass3Asym 10 m r lo hi ⟨cMul * k.val % r, Nat.mod_lt _ hr.pos⟩ ≤
      ((if 2 * (phi k).val < r
        then cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 (cellOf (phi k)).val
        else cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 (cellOf (phi k)).val : ℕ) : ℝ) /
        1000000000000000000000000000000000 := by
    intro k
    set k' : Fin r := ⟨cMul * k.val % r, Nat.mod_lt _ hr.pos⟩
    set u : Fin r := phi k
    have hu_eq : 2 ^ m * k'.val % r = u.val := by
      dsimp only [u, phi, k']; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
    set q : ℕ := 2 ^ m * k'.val / r
    have hdm : r * q + u.val = 2 ^ m * k'.val := by
      rw [← hu_eq]; exact Nat.div_add_mod (2 ^ m * k'.val) r
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
    have hx_eq : ((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r) = (q : ℝ) + (u.val : ℝ) / r := by
      have hdmR : (r : ℝ) * (q : ℝ) + (u.val : ℝ) = ((2 ^ m : ℕ) : ℝ) * (k'.val : ℝ) := by exact_mod_cast hdm
      field_simp [hrR.ne']; linarith
    by_cases h2 : 2 * u.val < r
    · have hlt_half : (u.val : ℝ) / r < 1 / 2 := by
        rw [div_lt_iff₀ hrR]
        have h2R : 2 * (u.val : ℝ) < (r : ℝ) := by exact_mod_cast h2
        linarith
      have hround : round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r)) = (q : ℤ) := by
        rw [hx_eq, show (q : ℝ) + (u.val : ℝ) / r = ((q : ℤ) : ℝ) + (u.val : ℝ) / r by push_cast; rfl,
          round_eq_iff]
        constructor <;> linarith [show (0 : ℝ) ≤ (u.val : ℝ) / r by positivity]
      have hσ_eq : ((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r)) = (u.val : ℝ) / r := by
        rw [hround, hx_eq]; push_cast; ring
      have hσ0 : 0 ≤ ((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r)) := by
        rw [hσ_eq]; positivity
      have hcell : (cellOf u).val = 512 * u.val / r := by simp [cellOf, h2]
      have hlo_c : ((cellOf u).val : ℝ) / 512 ≤ (u.val : ℝ) / r := by
        rw [hcell, div_le_div_iff₀ (by norm_num) hrR]
        have : (512 * u.val / r) * r ≤ 512 * u.val := Nat.div_mul_le_self _ _
        have hR : ((512 * u.val / r : ℕ) : ℝ) * (r : ℝ) ≤ 512 * (u.val : ℝ) := by exact_mod_cast this
        linarith
      have hhi_c : (u.val : ℝ) / r ≤ (((cellOf u).val + 1 : ℕ) : ℝ) / 512 := by
        rw [hcell, div_le_div_iff₀ hrR (by norm_num)]
        have : 512 * u.val < (512 * u.val / r + 1) * r := by
          have := Nat.div_add_mod (512 * u.val) r; have := Nat.mod_lt (512 * u.val) hr.pos; nlinarith
        have hR : 512 * (u.val : ℝ) ≤ ((512 * u.val / r + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast this.le
        linarith
      have hres := sine3_asym_mass_cell256 m r lo hi K1 K2 hm hr.pos hlo hhi hK1 hK2 k' (cellOf u)
        (by rw [hσ_eq, abs_of_nonneg (by positivity)]; exact hlo_c)
        (by rw [hσ_eq, abs_of_nonneg (by positivity)]; exact hhi_c)
      rw [if_pos hσ0] at hres; simpa [h2] using hres
    · have hgt : r < 2 * u.val := by omega
      have hult : u.val < r := u.isLt
      have hgt_half : 1 / 2 < (u.val : ℝ) / r := by
        rw [lt_div_iff₀ hrR]
        have hgtR : (r : ℝ) < 2 * (u.val : ℝ) := by exact_mod_cast hgt
        linarith
      have hlt_one : (u.val : ℝ) / r < 1 := (div_lt_one hrR).mpr (by exact_mod_cast hult)
      have hround : round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r)) = ((q + 1 : ℕ) : ℤ) := by
        rw [hx_eq, round_eq_iff]; push_cast; constructor <;> linarith
      have hσ_eq : ((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r)) =
          -(((r - u.val : ℕ) : ℝ) / r) := by
        rw [hround, hx_eq, Nat.cast_sub hult.le]; push_cast; field_simp [hrR.ne']; ring
      have hσ_neg : ¬ 0 ≤ ((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r)) := by
        rw [hσ_eq]; push_neg
        have : (0 : ℝ) < ((r - u.val : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - u.val by omega)
        have : (0 : ℝ) < ((r - u.val : ℕ) : ℝ) / r := div_pos this hrR
        linarith
      have hcell : (cellOf u).val = 512 * (r - u.val) / r := by simp [cellOf, h2]
      have hlo_c : ((cellOf u).val : ℝ) / 512 ≤ ((r - u.val : ℕ) : ℝ) / r := by
        rw [hcell, div_le_div_iff₀ (by norm_num) hrR]
        have : (512 * (r - u.val) / r) * r ≤ 512 * (r - u.val) := Nat.div_mul_le_self _ _
        have hR : ((512 * (r - u.val) / r : ℕ) : ℝ) * (r : ℝ) ≤ 512 * ((r - u.val : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hhi_c : ((r - u.val : ℕ) : ℝ) / r ≤ (((cellOf u).val + 1 : ℕ) : ℝ) / 512 := by
        rw [hcell, div_le_div_iff₀ hrR (by norm_num)]
        have : 512 * (r - u.val) < (512 * (r - u.val) / r + 1) * r := by
          have := Nat.div_add_mod (512 * (r - u.val)) r; have := Nat.mod_lt (512 * (r - u.val)) hr.pos; nlinarith
        have hR : 512 * ((r - u.val : ℕ) : ℝ) ≤ ((512 * (r - u.val) / r + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast this.le
        linarith
      have habs_eq : |((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k'.val : ℝ) / r))| =
          ((r - u.val : ℕ) : ℝ) / r := by
        rw [hσ_eq, abs_neg, abs_of_nonneg (by positivity)]
      have hres := sine3_asym_mass_cell256 m r lo hi K1 K2 hm hr.pos hlo hhi hK1 hK2 k' (cellOf u)
        (by rw [habs_eq]; exact hlo_c) (by rw [habs_eq]; exact hhi_c)
      rw [if_neg hσ_neg] at hres; simpa [h2] using hres
  have hsum1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt k)
  -- Reindex sum over k : Fin r by bijection phi : Fin r → Fin r
  let gU : Fin r → ℝ := fun u =>
    ((if 2 * u.val < r
      then cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 (cellOf u).val
      else cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 (cellOf u).val : ℕ) : ℝ) /
      1000000000000000000000000000000000
  have hbij_sum : ∑ k : Fin r, gU (phi k) = ∑ u : Fin r, gU u :=
    Fintype.sum_bijective phi hbij (fun k => gU (phi k)) gU (fun _ => rfl)
  -- Split Fin r into pos (2*u < r) and neg (¬ 2*u < r) and group each by cellOf u ∈ Fin 256
  have hcard_pos (j : Fin 256) :
      (Finset.univ.filter (fun u : Fin r => 2 * u.val < r ∧ cellOf u = j)).card ≤ r / 512 + 1 := by
    let S := Finset.univ.filter (fun u : Fin r => 2 * u.val < r ∧ cellOf u = j)
    let loB := (j.val * r + 511) / 512
    have hmaps : Set.MapsTo (fun u : Fin r => u.val) (S : Set (Fin r))
        (Finset.Ico loB (loB + (r / 512 + 1)) : Set ℕ) := by
      intro u hu
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hu ⊢
      have hcj : 512 * u.val / r = j.val := by
        have := congrArg Fin.val hu.2; simpa [cellOf, hu.1] using this
      have h1 : j.val * r ≤ 512 * u.val := by
        have := Nat.div_mul_le_self (512 * u.val) r; rw [hcj] at this; exact this
      have h2 : 512 * u.val < j.val * r + r := by
        have := Nat.div_add_mod (512 * u.val) r; have := Nat.mod_lt (512 * u.val) hr.pos; rw [hcj] at *; nlinarith
      dsimp only [loB]; omega
    exact (Finset.card_le_card_of_injOn _ hmaps (fun _ _ _ _ h => Fin.ext h)).trans (by rw [Nat.card_Ico]; omega)
  have hcard_neg (j : Fin 256) :
      (Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r ∧ cellOf u = j)).card ≤ r / 512 + 1 := by
    let S := Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r ∧ cellOf u = j)
    let loB := (j.val * r + 511) / 512
    have hmaps : Set.MapsTo (fun u : Fin r => r - u.val) (S : Set (Fin r))
        (Finset.Ico loB (loB + (r / 512 + 1)) : Set ℕ) := by
      intro u hu
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hu ⊢
      have hcj : 512 * (r - u.val) / r = j.val := by
        have := congrArg Fin.val hu.2; simpa [cellOf, hu.1] using this
      have h1 : j.val * r ≤ 512 * (r - u.val) := by
        have := Nat.div_mul_le_self (512 * (r - u.val)) r; rw [hcj] at this; exact this
      have h2 : 512 * (r - u.val) < j.val * r + r := by
        have := Nat.div_add_mod (512 * (r - u.val)) r; have := Nat.mod_lt (512 * (r - u.val)) hr.pos; rw [hcj] at *; nlinarith
      dsimp only [loB]; omega
    have hinj : Set.InjOn (fun u : Fin r => r - u.val) (S : Set (Fin r)) := fun a _ b _ h => by
      dsimp only at h; exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by rw [Nat.card_Ico]; omega)
  have hgroup : ∑ u : Fin r, gU u ≤
      ((r / 512 + 1 : ℕ) : ℝ) *
        (((sumCellRaw256 (lo + 1) (hi + 1) K1 K2 256 + sumCellRaw256 (hi + 1) (lo + 1) K2 K1 256 : ℕ) : ℝ) /
          1000000000000000000000000000000000) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin r => 2 * u.val < r) gU]
    have hP : ∑ u ∈ Finset.univ.filter (fun u : Fin r => 2 * u.val < r), gU u ≤
        ((r / 512 + 1 : ℕ) : ℝ) * (((sumCellRaw256 (lo + 1) (hi + 1) K1 K2 256 : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun u : Fin r => 2 * u.val < r))
        (t := (Finset.univ : Finset (Fin 256))) (g := cellOf) (f := gU) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      have hper_j : ∀ j : Fin 256,
          ∑ u ∈ (Finset.univ.filter (fun u : Fin r => 2 * u.val < r)).filter (fun u => cellOf u = j), gU u ≤
          ((r / 512 + 1 : ℕ) : ℝ) * ((cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 j.val : ℝ) / 1000000000000000000000000000000000) := by
        intro j
        have hcongr : ∀ u ∈ (Finset.univ.filter (fun u : Fin r => 2 * u.val < r)).filter (fun u => cellOf u = j),
            gU u = (cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 j.val : ℝ) / 1000000000000000000000000000000000 := by
          intro u hu
          have h1 := (Finset.mem_filter.mp hu).1; have h2 := (Finset.mem_filter.mp hu).2
          have hlt := (Finset.mem_filter.mp h1).2
          simp only [gU, hlt, ↓reduceIte, h2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hfeq : (Finset.univ.filter (fun u : Fin r => 2 * u.val < r)).filter (fun u => cellOf u = j) =
            Finset.univ.filter (fun u : Fin r => 2 * u.val < r ∧ cellOf u = j) := by
          ext u; simp
        rw [hfeq]; exact_mod_cast hcard_pos j
      calc ∑ j : Fin 256, ∑ u ∈ (Finset.univ.filter (fun u : Fin r => 2 * u.val < r)).filter (fun u => cellOf u = j), gU u
          ≤ ∑ j : Fin 256, ((r / 512 + 1 : ℕ) : ℝ) * ((cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 j.val : ℝ) / 1000000000000000000000000000000000) :=
            Finset.sum_le_sum (fun j _ => hper_j j)
        _ = ((r / 512 + 1 : ℕ) : ℝ) * (((∑ j ∈ range 256, cellErrRaw256_h10 (lo + 1) (hi + 1) K1 K2 j : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
        _ = _ := by rw [sumCellRaw256_eq_finset]
    have hN : ∑ u ∈ Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r), gU u ≤
        ((r / 512 + 1 : ℕ) : ℝ) * (((sumCellRaw256 (hi + 1) (lo + 1) K2 K1 256 : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r))
        (t := (Finset.univ : Finset (Fin 256))) (g := cellOf) (f := gU) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      have hper_j : ∀ j : Fin 256,
          ∑ u ∈ (Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r)).filter (fun u => cellOf u = j), gU u ≤
          ((r / 512 + 1 : ℕ) : ℝ) * ((cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 j.val : ℝ) / 1000000000000000000000000000000000) := by
        intro j
        have hcongr : ∀ u ∈ (Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r)).filter (fun u => cellOf u = j),
            gU u = (cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 j.val : ℝ) / 1000000000000000000000000000000000 := by
          intro u hu
          have h1 := (Finset.mem_filter.mp hu).1; have h2 := (Finset.mem_filter.mp hu).2
          have hlt := (Finset.mem_filter.mp h1).2
          simp only [gU, hlt, ↓reduceIte, h2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hfeq : (Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r)).filter (fun u => cellOf u = j) =
            Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r ∧ cellOf u = j) := by
          ext u; simp
        rw [hfeq]; exact_mod_cast hcard_neg j
      calc ∑ j : Fin 256, ∑ u ∈ (Finset.univ.filter (fun u : Fin r => ¬ 2 * u.val < r)).filter (fun u => cellOf u = j), gU u
          ≤ ∑ j : Fin 256, ((r / 512 + 1 : ℕ) : ℝ) * ((cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 j.val : ℝ) / 1000000000000000000000000000000000) :=
            Finset.sum_le_sum (fun j _ => hper_j j)
        _ = ((r / 512 + 1 : ℕ) : ℝ) * (((∑ j ∈ range 256, cellErrRaw256_h10 (hi + 1) (lo + 1) K2 K1 j : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
        _ = _ := by rw [sumCellRaw256_eq_finset]
    have hsum_eq :
        (((sumCellRaw256 (lo + 1) (hi + 1) K1 K2 256 + sumCellRaw256 (hi + 1) (lo + 1) K2 K1 256 : ℕ) : ℝ) /
          1000000000000000000000000000000000) =
        ((sumCellRaw256 (lo + 1) (hi + 1) K1 K2 256 : ℕ) : ℝ) / 1000000000000000000000000000000000 +
        ((sumCellRaw256 (hi + 1) (lo + 1) K2 K1 256 : ℕ) : ℝ) / 1000000000000000000000000000000000 := by
      rw [Nat.cast_add, add_div]
    rw [hsum_eq, mul_add]; linarith
  exact hsum1.trans (hbij_sum.le.trans hgroup)

private theorem sineNeighborMass3Asym_le_one (m r lo hi : ℕ) (hm : 10 ≤ m) (k : Fin r) :
    sineNeighborMass3Asym 10 m r lo hi k ≤ 1 := by
  classical
  unfold sineNeighborMass3Asym
  calc ∑ x : Fin (2 ^ m), (if goodNeighborAsym m r lo hi k x then
        Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) x.val) else 0)
      ≤ ∑ x : Fin (2 ^ m), Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) x.val) := by
        apply Finset.sum_le_sum; intro x _; split_ifs; exact le_rfl; exact Complex.normSq_nonneg _
    _ = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun a => Complex.normSq (sinePhaseAmplitude3 10 m ((k.val : ℝ) / r) a))]
        exact sinePhaseAmplitude3_parseval 10 m (by decide) hm _

/-- Round 5 tight ideal recovery (`rb = 207`, `K = 28`, `h = 10`, `N = 256` Riemann average + 3-axial credit):
    generic odd prime `r ≥ 10^12`, `¬ r ∣ d`. -/
theorem sine3Pi32_pair_success_256_207_avg28 (r d : ℕ) (hr : r.Prime) (hodd : r % 2 = 1)
    (hrbig : 1000000000000 ≤ r) (hd_ndvd : ¬ r ∣ d)
    (hrec_pair : ∀ (k : Fin r), k.val ≠ 0 → ∀ (a : Fin (2 ^ 256)) (b : Fin (2 ^ 207)) (i j : ℤ),
      (i, j) ∈ offsets28 →
      neighborWord 256 a.val i = (reducedPeak r 256 k).val →
      neighborWord 207 b.val j = (reducedPeak r 207 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩).val →
      pairRecovered28 d a.val b.val = true) :
    (9999788 / 10000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
      if pairRecovered28 d a.val b.val then sinePairMass3 10 r 256 207 d (a, b) else 0 := by
  classical
  have h1_ndvd : ¬ r ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hrinv : (0 : ℝ) ≤ (r : ℝ)⁻¹ := by positivity
  let kR : Fin r → Fin r := fun k => ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩
  let A : Fin r → Fin (2 ^ 256) → ℝ := fun k a => Complex.normSq (sinePhaseAmplitude3 10 256 ((k.val : ℝ) / r) a.val)
  let B : Fin r → Fin (2 ^ 207) → ℝ := fun k b => Complex.normSq (sinePhaseAmplitude3 10 207 (((kR k).val : ℝ) / r) b.val)
  let E_A2 (k : Fin r) (a : Fin (2 ^ 256)) : Prop := goodNeighborAsym 256 r 2 2 k a
  let E_A3 (k : Fin r) (a : Fin (2 ^ 256)) : Prop := goodNeighborAsym 256 r 3 3 k a
  let E_A0 (k : Fin r) (a : Fin (2 ^ 256)) : Prop := a = reducedPeak r 256 k
  let E_B2 (k : Fin r) (b : Fin (2 ^ 207)) : Prop := goodNeighborAsym 207 r 2 2 (kR k) b
  let E_B23 (k : Fin r) (b : Fin (2 ^ 207)) : Prop := goodNeighborAsym 207 r 2 3 (kR k) b
  let E_B0 (k : Fin r) (b : Fin (2 ^ 207)) : Prop := b = reducedPeak r 207 (kR k)
  let good : Fin r → Fin (2 ^ 256) → Fin (2 ^ 207) → Prop := fun k a b =>
    k.val ≠ 0 ∧ ((E_A2 k a ∧ E_B2 k b) ∨ ((E_A3 k a ∧ ¬ E_A2 k a) ∧ E_B0 k b) ∨ (E_A0 k a ∧ (E_B23 k b ∧ ¬ E_B2 k b)))
  let F : Fin r → Fin (2 ^ 256) → Fin (2 ^ 207) → ℝ := fun k a b => if good k a b then A k a * B k b else 0
  have hnw0 : ∀ (m0 : ℕ) (x : Fin (2 ^ m0)), neighborWord m0 x.val 0 = x.val := fun m0 x => by
    unfold neighborWord
    rw [add_zero, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt x.isLt]
  have hrec : ∀ k a b, good k a b → pairRecovered28 d a.val b.val = true := by
    intro k a b ⟨hk, hcase⟩
    rcases hcase with ⟨⟨i, hi1, hi2, hi⟩, ⟨j, hj1, hj2, hj⟩⟩ | ⟨⟨⟨i, hi1, hi2, hi⟩, hna2⟩, rfl⟩ | ⟨rfl, ⟨⟨j, hj1, hj2, hj⟩, hnb2⟩⟩
    · exact hrec_pair k hk a b i j (mem_offsets28_box i j hi1 hi2 hj1 hj2) hi hj
    · have hi3 : i = -3 ∨ i = 3 := by
        by_contra hne; push_neg at hne
        exact hna2 ⟨i, by omega, by omega, hi⟩
      have hmem : (i, (0 : ℤ)) ∈ offsets28 := by rcases hi3 with rfl | rfl <;> decide
      exact hrec_pair k hk a (reducedPeak r 207 (kR k)) i 0 hmem hi (hnw0 207 (reducedPeak r 207 (kR k)))
    · have hj3 : j = 3 := by
        by_contra hne; exact hnb2 ⟨j, by omega, by omega, hj⟩
      have hmem : ((0 : ℤ), j) ∈ offsets28 := by rw [hj3]; decide
      exact hrec_pair k hk (reducedPeak r 256 k) b 0 j hmem (hnw0 256 (reducedPeak r 256 k)) hj
  have step1 :
      ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
          if pairRecovered28 d a.val b.val then sinePairMass3 10 r 256 207 d (a, b) else 0 := by
    apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
    by_cases hp : pairRecovered28 d a.val b.val = true
    · rw [if_pos hp]; unfold sinePairMass3
      apply mul_le_mul_of_nonneg_left _ hrinv; apply Finset.sum_le_sum; intro k _
      dsimp only [F, A, B, kR]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · rw [if_neg hp]
      have hz : ∀ k, F k a b = 0 := fun k => by dsimp only [F]; rw [if_neg (fun hg => hp (hrec k a b hg))]
      simp [hz]
  have step2 :
      (r : ℝ)⁻¹ * ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b =
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
  -- Per-k separable lower bound using 3 disjoint events + peak mass ≥ 460/1000
  have hper_k (k : Fin r) (hk : k.val ≠ 0) :
      1 - (540 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 256 r 2 2 k) -
          (460 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 256 r 3 3 k) -
          (540 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k)) -
          (460 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k)) ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := by
    have hA0_imp_A2 : ∀ a, E_A0 k a → E_A2 k a := fun a ha => by
      subst ha; exact ⟨0, by decide, by decide, hnw0 256 (reducedPeak r 256 k)⟩
    have hB0_imp_B2 : ∀ b, E_B0 k b → E_B2 k b := fun b hb => by
      subst hb; exact ⟨0, by decide, by decide, hnw0 207 (reducedPeak r 207 (kR k))⟩
    have hA2_imp_A3 : ∀ a, E_A2 k a → E_A3 k a := fun a ⟨i, h1, h2, hi⟩ => ⟨i, by omega, by omega, hi⟩
    have hB2_imp_B23 : ∀ b, E_B2 k b → E_B23 k b := fun b ⟨j, h1, h2, hj⟩ => ⟨j, by omega, by omega, hj⟩
    have hdecomp : ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b =
        sineNeighborMass3Asym 10 256 r 2 2 k * sineNeighborMass3Asym 10 207 r 2 2 (kR k) +
        (sineNeighborMass3Asym 10 256 r 3 3 k - sineNeighborMass3Asym 10 256 r 2 2 k) *
          B k (reducedPeak r 207 (kR k)) +
        A k (reducedPeak r 256 k) *
          (sineNeighborMass3Asym 10 207 r 2 3 (kR k) - sineNeighborMass3Asym 10 207 r 2 2 (kR k)) := by
      have hterm : ∀ (a : Fin (2 ^ 256)) (b : Fin (2 ^ 207)),
          F k a b =
          (if E_A2 k a then A k a else 0) * (if E_B2 k b then B k b else 0) +
          ((if E_A3 k a then A k a else 0) - (if E_A2 k a then A k a else 0)) * (if E_B0 k b then B k b else 0) +
          (if E_A0 k a then A k a else 0) * ((if E_B23 k b then B k b else 0) - (if E_B2 k b then B k b else 0)) := by
        intro a b
        dsimp only [F, good]
        by_cases ha2 : E_A2 k a <;> by_cases hb2 : E_B2 k b
        · have ha3 := hA2_imp_A3 a ha2; have hb23 := hB2_imp_B23 b hb2
          simp [hk, ha2, hb2, ha3, hb23]
        · have hb0 : ¬ E_B0 k b := fun h => hb2 (hB0_imp_B2 b h)
          by_cases ha0 : E_A0 k a <;> by_cases hb23 : E_B23 k b <;> simp [hk, ha2, hb2, hb0, ha0, hb23, hA2_imp_A3 a ha2]
        · have ha0 : ¬ E_A0 k a := fun h => ha2 (hA0_imp_A2 a h)
          by_cases ha3 : E_A3 k a <;> by_cases hb0 : E_B0 k b <;> simp [hk, ha2, hb2, ha0, ha3, hb0, hB2_imp_B23 b hb2]
        · have ha0 : ¬ E_A0 k a := fun h => ha2 (hA0_imp_A2 a h)
          have hb0 : ¬ E_B0 k b := fun h => hb2 (hB0_imp_B2 b h)
          simp [hk, ha2, hb2, ha0, hb0]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
      have hB0_sum : ∑ b : Fin (2 ^ 207), (if E_B0 k b then B k b else 0) = B k (reducedPeak r 207 (kR k)) := by
        dsimp only [E_B0]; simp
      have hA0_sum : ∑ a : Fin (2 ^ 256), (if E_A0 k a then A k a else 0) = A k (reducedPeak r 256 k) := by
        dsimp only [E_A0]; simp
      rw [hB0_sum, hA0_sum]; rfl
    rw [hdecomp]
    set a2 := sineNeighborMass3Asym 10 256 r 2 2 k
    set a3 := sineNeighborMass3Asym 10 256 r 3 3 k
    set b2 := sineNeighborMass3Asym 10 207 r 2 2 (kR k)
    set b23 := sineNeighborMass3Asym 10 207 r 2 3 (kR k)
    have ha2_le1 : a2 ≤ 1 := sineNeighborMass3Asym_le_one 256 r 2 2 (by decide) k
    have hb2_le1 : b2 ≤ 1 := sineNeighborMass3Asym_le_one 207 r 2 2 (by decide) (kR k)
    have ha_mono : a2 ≤ a3 := by
      unfold a2 a3 sineNeighborMass3Asym; apply Finset.sum_le_sum; intro a _
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hA2_imp_A3 a h1)).elim
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    have hb_mono : b2 ≤ b23 := by
      unfold b2 b23 sineNeighborMass3Asym; apply Finset.sum_le_sum; intro b _
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hB2_imp_B23 b h1)).elim
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    have hA0_lb : (460 / 1000 : ℝ) ≤ A k (reducedPeak r 256 k) :=
      sine3_peak_mass_h10_lb 256 r (by decide) hr.pos k
    have hB0_lb : (460 / 1000 : ℝ) ≤ B k (reducedPeak r 207 (kR k)) :=
      sine3_peak_mass_h10_lb 207 r (by decide) hr.pos (kR k)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2_le1) (sub_nonneg.mpr hb2_le1)]
  -- Sum over k : Fin r (including k = 0 drops by 1/r!)
  have h1_nonneg (m0 lo hi : ℕ) (hm0 : 10 ≤ m0) (k0 : Fin r) :
      0 ≤ 1 - sineNeighborMass3Asym 10 m0 r lo hi k0 :=
    sub_nonneg.mpr (sineNeighborMass3Asym_le_one m0 r lo hi hm0 k0)
  have hsum_k :
      ((r : ℝ) - 1) -
        (540 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 k)) -
        (460 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 k)) -
        (540 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k))) -
        (460 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k))) ≤
      ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := by
    have hpt_k : ∀ k : Fin r,
        (if k.val ≠ 0 then (1 : ℝ) else 0) -
          (540 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 256 r 2 2 k) -
          (460 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 256 r 3 3 k) -
          (540 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k)) -
          (460 / 1000 : ℝ) * (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k)) ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := by
      intro k
      split_ifs with hk
      · exact hper_k k hk
      · have hnn : 0 ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b :=
          Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by
            dsimp only [F]; split_ifs; exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _); exact le_rfl))
        have h1 := h1_nonneg 256 2 2 (by decide) k
        have h2 := h1_nonneg 256 3 3 (by decide) k
        have h3 := h1_nonneg 207 2 2 (by decide) (kR k)
        have h4 := h1_nonneg 207 2 3 (by decide) (kR k)
        linarith
    have hsum_all := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpt_k k)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hcnt : ∑ k : Fin r, (if k.val ≠ 0 then (1 : ℝ) else 0) = (r : ℝ) - 1 := by
      have h0 : (⟨0, hr.pos⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hall : ∀ k ∈ Finset.univ.erase (⟨0, hr.pos⟩ : Fin r), (if k.val ≠ 0 then (1 : ℝ) else 0) = 1 := by
        intro k hk; rw [if_pos]; intro hz; exact (Finset.mem_erase.mp hk).1 (Fin.ext hz)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    linarith
  -- Apply Riemann sum bounds to each of the 4 sums!
  have hS_A2 : ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 k) ≤
      ((r / 512 + 1 : ℕ) : ℝ) * (((sumCellRaw256 3 3 13 13 256 + sumCellRaw256 3 3 13 13 256 : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
    have heq : (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 k)) =
        ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 ⟨1 * k.val % r, Nat.mod_lt _ hr.pos⟩) :=
      Finset.sum_congr rfl (fun k _ => by congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
    rw [heq]
    exact riemann_sum_asym_h10 256 r 1 2 2 13 13 (by decide) hr hodd h1_ndvd (by decide) (by decide) rfl rfl
  have hS_A3 : ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 k) ≤
      ((r / 512 + 1 : ℕ) : ℝ) * (((sumCellRaw256 4 4 12 12 256 + sumCellRaw256 4 4 12 12 256 : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
    have heq : (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 k)) =
        ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 ⟨1 * k.val % r, Nat.mod_lt _ hr.pos⟩) :=
      Finset.sum_congr rfl (fun k _ => by congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
    rw [heq]
    exact riemann_sum_asym_h10 256 r 1 3 3 12 12 (by decide) hr hodd h1_ndvd (by decide) (by decide) rfl rfl
  have hS_B2 : ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k)) ≤
      ((r / 512 + 1 : ℕ) : ℝ) * (((sumCellRaw256 3 3 13 13 256 + sumCellRaw256 3 3 13 13 256 : ℕ) : ℝ) / 1000000000000000000000000000000000) :=
    riemann_sum_asym_h10 207 r d 2 2 13 13 (by decide) hr hodd hd_ndvd (by decide) (by decide) rfl rfl
  have hS_B23 : ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k)) ≤
      ((r / 512 + 1 : ℕ) : ℝ) * (((sumCellRaw256 3 3 13 13 256 + sumCellRaw256 4 4 12 12 256 : ℕ) : ℝ) / 1000000000000000000000000000000000) := by
    have h := riemann_sum_asym_h10 207 r d 2 3 13 12 (by decide) hr hodd hd_ndvd (by decide) (by decide) rfl rfl
    have heq : sumCellRaw256 3 4 13 12 256 + sumCellRaw256 4 3 12 13 256 =
        sumCellRaw256 3 3 13 13 256 + sumCellRaw256 4 4 12 12 256 := by
      rw [← sumCellRaw256_eq_finset, ← sumCellRaw256_eq_finset, ← sumCellRaw256_eq_finset, ← sumCellRaw256_eq_finset,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => cellErrRaw256_asym_pair j)
    rwa [heq] at h
  have hC2 : (sumCellRaw256 3 3 13 13 256 : ℝ) ≤ 3330000000000000000000000000000 := by
    exact_mod_cast sumCellRaw256_r2_le
  have hC3 : (sumCellRaw256 4 4 12 12 256 : ℝ) ≤ 1520000000000000000000000000000 := by
    exact_mod_cast sumCellRaw256_r3_le
  have hrbigR : (1000000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrbig
  have hinv : (r : ℝ)⁻¹ ≤ (1 : ℝ) / 1000000000000 := by rw [one_div]; exact inv_anti₀ (by norm_num) hrbigR
  have hdiv512 : ((r / 512 + 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 / 512 + 1 / 1000000000000 := by
    have h1 : ((r / 512 : ℕ) : ℝ) * 512 ≤ (r : ℝ) := by exact_mod_cast Nat.div_mul_le_self r 512
    have h2 : ((r / 512 + 1 : ℕ) : ℝ) ≤ (r : ℝ) / 512 + 1 := by push_cast; linarith
    calc ((r / 512 + 1 : ℕ) : ℝ) / (r : ℝ) ≤ ((r : ℝ) / 512 + 1) / (r : ℝ) := div_le_div_of_nonneg_right h2 hrR.le
      _ = 1 / 512 + (r : ℝ)⁻¹ := by field_simp [hrR.ne']
      _ ≤ 1 / 512 + 1 / 1000000000000 := by linarith
  have hnum : (9999788 / 10000000 : ℝ) ≤ (r : ℝ)⁻¹ * ∑ k : Fin r, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), F k a b := by
    have hmul := mul_le_mul_of_nonneg_left hsum_k hrinv
    have hr1 : (r : ℝ)⁻¹ * ((r : ℝ) - 1) = 1 - (r : ℝ)⁻¹ := by field_simp [hrR.ne']
    have hcoeff : (r : ℝ)⁻¹ * ((r / 512 + 1 : ℕ) : ℝ) = ((r / 512 + 1 : ℕ) : ℝ) / (r : ℝ) := by ring
    have hSA2' : (r : ℝ)⁻¹ * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 k)) ≤
        (1 / 512 + 1 / 1000000000000 : ℝ) * (2 * 3330000000000000000000000000000 / 1000000000000000000000000000000000) := by
      have h1 := mul_le_mul_of_nonneg_left hS_A2 hrinv
      rw [← mul_assoc, hcoeff] at h1
      refine h1.trans (mul_le_mul hdiv512 ?_ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num))
      rw [Nat.cast_add]; linarith
    have hSA3' : (r : ℝ)⁻¹ * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 k)) ≤
        (1 / 512 + 1 / 1000000000000 : ℝ) * (2 * 1520000000000000000000000000000 / 1000000000000000000000000000000000) := by
      have h1 := mul_le_mul_of_nonneg_left hS_A3 hrinv
      rw [← mul_assoc, hcoeff] at h1
      refine h1.trans (mul_le_mul hdiv512 ?_ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num))
      rw [Nat.cast_add]; linarith
    have hSB2' : (r : ℝ)⁻¹ * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k))) ≤
        (1 / 512 + 1 / 1000000000000 : ℝ) * (2 * 3330000000000000000000000000000 / 1000000000000000000000000000000000) := by
      have h1 := mul_le_mul_of_nonneg_left hS_B2 hrinv
      rw [← mul_assoc, hcoeff] at h1
      refine h1.trans (mul_le_mul hdiv512 ?_ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num))
      rw [Nat.cast_add]; linarith
    have hSB23' : (r : ℝ)⁻¹ * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k))) ≤
        (1 / 512 + 1 / 1000000000000 : ℝ) * ((3330000000000000000000000000000 + 1520000000000000000000000000000) / 1000000000000000000000000000000000) := by
      have h1 := mul_le_mul_of_nonneg_left hS_B23 hrinv
      rw [← mul_assoc, hcoeff] at h1
      refine h1.trans (mul_le_mul hdiv512 ?_ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num))
      rw [Nat.cast_add]; linarith
    have hexp : (r : ℝ)⁻¹ * (((r : ℝ) - 1) -
        (540 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 k)) -
        (460 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 k)) -
        (540 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k))) -
        (460 / 1000 : ℝ) * (∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k)))) =
      (1 - (r : ℝ)⁻¹) -
        (540 / 1000 : ℝ) * ((r : ℝ)⁻¹ * ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 2 2 k)) -
        (460 / 1000 : ℝ) * ((r : ℝ)⁻¹ * ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 256 r 3 3 k)) -
        (540 / 1000 : ℝ) * ((r : ℝ)⁻¹ * ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 2 (kR k))) -
        (460 / 1000 : ℝ) * ((r : ℝ)⁻¹ * ∑ k : Fin r, (1 - sineNeighborMass3Asym 10 207 r 2 3 (kR k))) := by
      rw [← hr1]; ring
    rw [hexp] at hmul
    have harith : (9999788 / 10000000 : ℝ) ≤
        (1 - (1 : ℝ) / 1000000000000) -
        (540 / 1000 : ℝ) * ((1 / 512 + 1 / 1000000000000 : ℝ) * (2 * 3330000000000000000000000000000 / 1000000000000000000000000000000000)) -
        (460 / 1000 : ℝ) * ((1 / 512 + 1 / 1000000000000 : ℝ) * (2 * 1520000000000000000000000000000 / 1000000000000000000000000000000000)) -
        (540 / 1000 : ℝ) * ((1 / 512 + 1 / 1000000000000 : ℝ) * (2 * 3330000000000000000000000000000 / 1000000000000000000000000000000000)) -
        (460 / 1000 : ℝ) * ((1 / 512 + 1 / 1000000000000 : ℝ) * ((3330000000000000000000000000000 + 1520000000000000000000000000000) / 1000000000000000000000000000000000)) := by
      norm_num
    linarith
  exact hnum.trans (by rw [step2]; exact step1)

/-- Round 7 secp256k1 theorem (`α = 11π/128`, `rb = 207`, `K = 28`, `h = 10`, `ideal_fail ≤ 212 / 10^7 = 21.2e-6`). -/
theorem sine3Pi32_pair_success_256_207_tight28 (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    (9999788 / 10000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
      if pairRecovered28 d a.val b.val then sinePairMass3 10 order 256 207 d (a, b) else 0 :=
  sine3Pi32_pair_success_256_207_avg28 order d order_prime (by norm_num [order]) (by norm_num [order])
    (fun ⟨q, hq⟩ => hn (by rw [hd, hq, mul_comm, mul_smul, generator_nsmul_eq_zero, nsmul_zero]))
    (fun k hk a b i j hp hi hj => pairRecovered28_of_pair d k hk a b i j hp hi hj)

end
end ShorECDLP.Entrant.Window3Pi32
end MergePart_Window3Pi32

/-! ## Section 6. Zero-T Readout Suffixes (`Readout7` for `[-3, 3]` / `offsets28` & `Readout9` for `[-4, 4]` / `offsets54`) -/

section
namespace ShorECDLP.Entrant.Readout7
open Quantum ShorECDLP.Challenge ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Readout5
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Zero-T 7-neighbor readout suffix (`-3 ≤ j ≤ 3`), covering both axes of `offsets28`. -/
def suffix7 (n start width : Nat) (bits : Vector (Fin start) width) :
    Straight n start (start + 2 + 20 * width) :=
  let c := initialCursor bits
  let q := c.lift (3 * (2 * width))
  castFinish (by omega)
    ((constantStep n start).append
      ((positiveWords n 3 (start + 2) width c).append
        ((complementStep n q).append
          (negativeWords n 3 (start + 2 + 3 * (2 * width) + 2 * width) width q.next))))

def wordAt7 {start width : Nat} (bits : Vector (Fin start) width) (j : ℤ) : Vector Nat width :=
  if j = 0 then bits.map Fin.val
  else if j = 1 then sumPositions (start + 2) width
  else if j = 2 then sumPositions (start + 2 + 2 * width) width
  else if j = 3 then sumPositions (start + 2 + 4 * width) width
  else if j = -1 then sumPositions (start + 2 + 10 * width) width
  else if j = -2 then sumPositions (start + 2 + 14 * width) width
  else if j = -3 then sumPositions (start + 2 + 18 * width) width
  else bits.map Fin.val

theorem wordAt7_lt {start width : Nat} (bits : Vector (Fin start) width) (j : ℤ)
    (x : Nat) (hx : x ∈ (wordAt7 bits j).toList) : x < start + 2 + 20 * width := by
  unfold wordAt7 at hx
  split_ifs at hx
  · simp only [Vector.toList_map, List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx; have hk := k.isLt; omega
  · have h := sumPositions_bound (start + 2) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 2 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 4 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 10 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 14 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 18 * width) width x hx; omega
  · simp only [Vector.toList_map, List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx; have hk := k.isLt; omega

attribute [local irreducible] positiveWords negativeWords incrementStep complementStep

theorem suffix7_wellFormed (n start width : Nat) (bits : Vector (Fin start) width) :
    (suffix7 n start width bits).WellFormed := by
  unfold suffix7; rw [castFinish_wellFormed]
  apply straight_append_wellFormed _ _ (constantStep_wellFormed _ _)
  apply straight_append_wellFormed _ _ (positiveWords_wellFormed _ _ _ _ _)
  exact straight_append_wellFormed _ _ (complementStep_wellFormed _ _) (negativeWords_wellFormed _ _ _ _ _)

theorem suffix7_slots (n start width : Nat) (bits : Vector (Fin start) width) :
    (suffix7 n start width bits).gateSlots = 7 + 70 * width := by
  simp only [suffix7, castFinish_gateSlots, Straight.gateSlots_append,
    constantStep_slots, positiveWords_slots, complementStep_slots, negativeWords_slots]; ring

theorem suffix7_t (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((suffix7 n start width bits).instantiate read history).tCount = 0 := by
  unfold suffix7; rw [castFinish_instantiate]
  apply Readout56.append_t_zero _ _ read (constantStep_t _ _ _)
  intro h; apply Readout56.append_t_zero _ _ read (positiveWords_t _ _ _ _ _ _)
  intro h; exact Readout56.append_t_zero _ _ read (complementStep_t _ _ _) (negativeWords_t _ _ _ _ _ _) h

theorem suffix7_support (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((suffix7 n start width bits).instantiate read history).wires ⊆ [0, 1] := by
  unfold suffix7; rw [castFinish_instantiate]
  apply outer_append_support _ _ read history ([0, 1] : List Wire) (constantStep_support _ _ _ _)
  intro h; apply outer_append_support _ _ read h ([0, 1] : List Wire) (positiveWords_support _ _ _ _ _ _ _)
  intro h; exact outer_append_support _ _ read h ([0, 1] : List Wire) (complementStep_support _ _ _ _)
    (fun hh => negativeWords_support _ _ _ _ _ _ hh)

theorem residue_suffix7 (n start width : Nat) (bits : Vector (Fin start) width) :
    AndGadget.residue (suffix7 n start width bits) = 0 := by
  simp [suffix7, AndGadget.residue_cast, AndGadget.residue_append,
    ApproximatePhase34.residue_positive, ApproximatePhase34.residue_negative,
    ApproximatePhase34.residue_complement]; rfl

theorem suffix7_branch (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix7 n start width bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) :
    b.kraus ψ = ψ ∧
      (∀ i : Fin 3, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + i.val * (2 * width)) width).toList =
        some ((i.val + 1 + inputValue bits history) % 2 ^ width)) ∧
      (∀ i : Fin 3, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + 8 * width + i.val * (4 * width) + 2 * width) width).toList =
        some (2 ^ width - 1 - ((i.val + 1 + (2 ^ width - 1 - inputValue bits history)) % 2 ^ width))) := by
  unfold suffix7 at hb; rw [castFinish_instantiate] at hb
  obtain ⟨h₁, a, u, ha, hu, he₁, rfl⟩ := straight_append_branch _ _ read history b hb
  have han : a.kraus ψ ≠ 0 := fun h => hn (by simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero])
  have hc := constantStep_branch n start read history ψ hψ a ha han
  have hun : u.kraus ψ ≠ 0 := by simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1] using hn
  have hcarr := initial_carry bits history h₁ (he₁.trans (by rw [hc.2]))
  have hval := initial_value bits history h₁ a.history he₁
  obtain ⟨h₂, p, v, hp, hv, he₂, rfl⟩ := straight_append_branch _ _ read h₁ u hu
  have hpn : p.kraus ψ ≠ 0 := fun h => hun (by simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero])
  have hpos := positiveWords_branch n 3 (start + 2) width (initialCursor bits) read h₁ hcarr ψ hψ p hp hpn
  have hvn : v.kraus ψ ≠ 0 := by simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hpos.1] using hun
  let q := (initialCursor bits).lift (3 * (2 * width))
  have hqc : h₂ q.carry = true := (lift_carry (initialCursor bits) _ h₁ h₂ p.history he₂).trans hcarr
  have hqv : cursorValue q h₂ = inputValue bits history := (lift_value (initialCursor bits) _ h₁ h₂ p.history he₂).trans hval
  obtain ⟨h₃, c, t, hc', ht, he₃, rfl⟩ := straight_append_branch _ _ read h₂ v hv
  have hcn : c.kraus ψ ≠ 0 := fun h => hvn (by simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero])
  have hcomp := complementStep_post n q read h₂ hqc ψ hψ c hc' hcn h₃ he₃
  have htn : t.kraus ψ ≠ 0 := by simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hcomp.1] using hvn
  have hneg := negativeWords_branch n 3 (start + 2 + 3 * (2 * width) + 2 * width) width q.next read h₃ hcomp.2.1 ψ hψ t ht htn
  have hfull₁ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history = List.ofFn h₁ ++ (p.seq (c.seq t)).history := by
    rw [he₁]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₂ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history = List.ofFn h₂ ++ (c.seq t).history := by
    rw [hfull₁, he₂]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₃ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history = List.ofFn h₃ ++ t.history := by
    rw [hfull₂, he₃]; simp only [InstrumentBranch.seq, List.append_assoc]
  refine ⟨by simp only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1, hpos.1, hcomp.1, hneg.1], ?_, ?_⟩
  · intro i
    rw [hfull₂, readWord_append_left (List.ofFn h₂) (c.seq t).history _ (by
      intro j hj; have hj' := sumPositions_bound (start + 2 + i.val * (2 * width)) width j hj
      have hi := i.isLt; have hmul : i.val * (2 * width) ≤ 2 * (2 * width) := Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_ofFn]; omega), he₂]
    simpa only [hval] using hpos.2 i
  · intro i; rw [hfull₃]
    have hidx : start + 2 + 8 * width + i.val * (4 * width) + 2 * width =
        start + 2 + 3 * (2 * width) + 2 * width + i.val * (4 * width) + 2 * width := by ring
    rw [hidx]; simpa only [hcomp.2.2, hqv] using hneg.2 i

theorem suffix7_reads (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix7 n start width bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) (j : ℤ) (hj : -3 ≤ j ∧ j ≤ 3) :
    b.kraus ψ = ψ ∧
      readWord (List.ofFn history ++ b.history) (wordAt7 bits j).toList =
        some ((((inputValue bits history : Nat) : ℤ) + j) % (2 ^ width : Nat)).toNat := by
  have hs := suffix7_branch n start width bits read history ψ hψ b hb hn
  refine ⟨hs.1, ?_⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = -1 ∨ j = -2 ∨ j = -3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [wordAt7, ↓reduceIte]
    rw [readWord_append_left (List.ofFn history) b.history _ (by
      intro i hi; simp only [Vector.toList_map, List.mem_map] at hi; obtain ⟨k, _, rfl⟩ := hi
      simpa only [List.length_ofFn] using k.isLt), input_read]
    congr 1; simpa only [Nat.zero_add, Int.natCast_zero, Nat.mod_eq_of_lt (input_lt bits history)] using
      (positive_word_mod_gen width (inputValue bits history) 0)
  · simp only [wordAt7, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨0, by decide⟩; simp only [Nat.zero_mul, Nat.add_zero] at h; rw [h, positive_word_mod_gen]; rfl
  · simp only [wordAt7, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨1, by decide⟩; simp only [Nat.one_mul] at h; rw [h, positive_word_mod_gen]; rfl
  · simp only [wordAt7, show (3 : ℤ) ≠ 0 by decide, show (3 : ℤ) ≠ 1 by decide, show (3 : ℤ) ≠ 2 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨2, by decide⟩
    rw [show start + 2 + 2 * (2 * width) = start + 2 + 4 * width by ring] at h
    rw [h, positive_word_mod_gen]; rfl
  · simp only [wordAt7, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide, show (-1 : ℤ) ≠ 3 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨0, by decide⟩
    rw [show start + 2 + 8 * width + 0 * (4 * width) + 2 * width = start + 2 + 10 * width by ring] at h
    rw [h, negative_word_mod_gen width _ 1 (input_lt bits history)]; rfl
  · simp only [wordAt7, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide, show (-2 : ℤ) ≠ 3 by decide, show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨1, by decide⟩
    rw [show start + 2 + 8 * width + 1 * (4 * width) + 2 * width = start + 2 + 14 * width by ring] at h
    rw [h, negative_word_mod_gen width _ 2 (input_lt bits history)]; rfl
  · simp only [wordAt7, show (-3 : ℤ) ≠ 0 by decide, show (-3 : ℤ) ≠ 1 by decide, show (-3 : ℤ) ≠ 2 by decide, show (-3 : ℤ) ≠ 3 by decide, show (-3 : ℤ) ≠ -1 by decide, show (-3 : ℤ) ≠ -2 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨2, by decide⟩
    rw [show start + 2 + 8 * width + 2 * (4 * width) + 2 * width = start + 2 + 18 * width by ring] at h
    rw [h, negative_word_mod_gen width _ 3 (input_lt bits history)]; rfl

end
end ShorECDLP.Entrant.Readout7
end


/-! ## Section 7. `3π/32` Windowed Semiclassical Bridge (`Window3Pi32Bridge`) -/

section MergePart_Window3Pi32Bridge
namespace ShorECDLP.Entrant.Window3Pi32Bridge
open Classical Quantum Secp256k1 Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open Quantum.PhaseEstimation Quantum.OrderFinding Single Single.Distribution
open ShorECDLP.Entrant.SineCircuit ShorECDLP.Entrant.Schedule26Bridge ShorECDLP.Entrant.Window3Pi32
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
attribute [local irreducible] fourierOutcomes

theorem sinePhaseAmplitude3_mod (h precision r x value : Nat) (hr : 0 < r) :
    sinePhaseAmplitude3 h precision ((x : ℝ) / r) value =
      sinePhaseAmplitude3 h precision (((x % r : Nat) : ℝ) / r) value := by
  unfold sinePhaseAmplitude3
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hdiv : (x : ℝ) / r - (value : ℝ) / (2 ^ precision : Nat) =
      (((x % r : Nat) : ℝ) / r - (value : ℝ) / (2 ^ precision : Nat)) + ((x / r : Nat) : ℝ) := by
    have h1 := Nat.mod_add_div x r
    have hR : (x : ℝ) = ((x % r : Nat) : ℝ) + r * ((x / r : Nat) : ℝ) := by exact_mod_cast h1.symm
    rw [hR]; field_simp [hr0]; ring
  rw [hdiv]
  have he : ∀ (θ : ℝ) (m : Nat), eigenvalue (θ + (m : ℝ)) = eigenvalue θ := by
    intro θ m
    rw [eigenvalue_add]
    have hm : eigenvalue (m : ℝ) = 1 := by
      unfold eigenvalue
      have : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    rw [hm, mul_one]
  rw [he]

def windowedPointState3 (Q : Point) (root : BasisState) (n m : Nat) (x y : List Bool) : State :=
  let c : ℂ := ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (n + m)
  c • ((fourierOutcomes n).map (fun a =>
    ((fourierOutcomes m).map (fun b =>
      (c * (sineWeight3Pi32 10 (boolWordToNat a / 2 ^ (n - 10)) *
            dyadicFourierKernel .inverse n (boolWordToNat a) (fourierWordLSB x)) *
           (sineWeight3Pi32 10 (boolWordToNat b / 2 ^ (m - 10)) *
            dyadicFourierKernel .inverse m (boolWordToNat b) (fourierWordLSB y))) •
      ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q) root))).sum)).sum

def windowedEventMass3 (Q : Point) (root : BasisState) (n m : Nat)
    (accept : Nat → Nat → Bool) : ℝ :=
  ((fourierOutcomes n).map (fun x => ((fourierOutcomes m).map (fun y =>
    if accept (fourierWordLSB x) (fourierWordLSB y) then
      normSq (windowedPointState3 Q root n m x y) else 0)).sum)).sum

private theorem outcome_words_perm3 (n : Nat) :
    ((fourierOutcomes n).map boolWordToNat).Perm (List.range (2 ^ n)) := by
  have hbw : ∀ bs : List Bool, boolWordToNat bs = fourierWordLSB bs := by
    intro bs; induction bs with
    | nil => rfl
    | cons x xs ih => simp [boolWordToNat, fourierWordLSB, ih]
  have hn : ((fourierOutcomes n).map boolWordToNat).Nodup :=
    (fourierOutcomes_nodup n).map_on (by
      intro a ha b hb hv
      rw [hbw a, hbw b] at hv
      exact fourierWordLSB_injective a b
        (((fourierOutcomes_mem _ _).mp ha).trans ((fourierOutcomes_mem _ _).mp hb).symm) hv)
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro k
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨bs, hbs, rfl⟩
    rw [hbw bs]
    simpa only [(fourierOutcomes_mem _ _).mp hbs] using fourierWordLSB_lt bs
  · intro hk
    obtain ⟨bs, hlen, hv⟩ := fourierWordLSB_surjective n k hk
    exact ⟨bs, (fourierOutcomes_mem _ _).mpr hlen, (hbw bs).trans hv⟩

private theorem sum_map_range3 (n : Nat) (f : Nat → ℂ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem norm_sq_half3 (n : Nat) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) = ((2 ^ n : Nat) : ℂ)⁻¹ := by
  have hh : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) = (2 : ℂ)⁻¹ := by
    have h : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [← Complex.ofReal_pow, h, Complex.ofReal_inv]
    norm_num
  rw [← pow_two, ← pow_mul, Nat.mul_comm n 2, pow_mul, hh, inv_pow]
  norm_cast

private theorem kernel_mul_eigenvalue3 (phase : ℝ) (n v : Nat) (out : List Bool) (hlen : out.length = n) :
    dyadicFourierKernel .inverse n v (fourierWordLSB out) * eigenvalue (phase * v) =
      eigenvalue (phase - (fourierWordLSB out : ℝ) / (2 ^ n : Nat)) ^ v := by
  rw [dyadicFourierKernel, eigenvalue_pow_eq_eigenvalue_mul]
  unfold phaseCoeff phaseAngle eigenvalue
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem sineWord3_weighted_sum (phase : ℝ) (n : Nat) (out : List Bool) (hlen : out.length = n) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
      ((fourierOutcomes n).map (fun bs =>
        (sineWeight3Pi32 10 (boolWordToNat bs / 2 ^ (n - 10)) *
          dyadicFourierKernel .inverse n (boolWordToNat bs) (fourierWordLSB out)) *
          eigenvalue (phase * boolWordToNat bs))).sum =
      sinePhaseAmplitude3 10 n phase (fourierWordLSB out) := by
  rw [norm_sq_half3]
  have hperm := ((outcome_words_perm3 n).map (fun v =>
    sineWeight3Pi32 10 (v / 2 ^ (n - 10)) *
      (dyadicFourierKernel .inverse n v (fourierWordLSB out) * eigenvalue (phase * v)))).sum_eq
  simp only [List.map_map, Function.comp_def, sum_map_range3] at hperm
  have hre : ((fourierOutcomes n).map (fun bs =>
      (sineWeight3Pi32 10 (boolWordToNat bs / 2 ^ (n - 10)) *
        dyadicFourierKernel .inverse n (boolWordToNat bs) (fourierWordLSB out)) *
        eigenvalue (phase * boolWordToNat bs))).sum =
      ∑ x ∈ Finset.range (2 ^ n),
        sineWeight3Pi32 10 (x / 2 ^ (n - 10)) *
          eigenvalue (phase - (fourierWordLSB out : ℝ) / (2 ^ n : Nat)) ^ x := by
    calc
      _ = ((fourierOutcomes n).map (fun bs =>
            sineWeight3Pi32 10 (boolWordToNat bs / 2 ^ (n - 10)) *
              (dyadicFourierKernel .inverse n (boolWordToNat bs) (fourierWordLSB out) *
                eigenvalue (phase * boolWordToNat bs)))).sum := by
        congr 1; apply List.map_congr_left; intro bs _; ring
      _ = ∑ x ∈ Finset.range (2 ^ n),
            sineWeight3Pi32 10 (x / 2 ^ (n - 10)) *
              (dyadicFourierKernel .inverse n x (fourierWordLSB out) * eigenvalue (phase * x)) := hperm
      _ = _ := by
        apply Finset.sum_congr rfl; intro x _
        rw [kernel_mul_eigenvalue3 phase n x out hlen]
  rw [hre]; rfl

theorem windowedPointState3_mass (Q : Point) (d : Nat) (hd : Q = d • G)
    (root : BasisState) (n m : Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = m)
    (out : Fin (2 ^ n) × Fin (2 ^ m))
    (hox : fourierWordLSB x = out.1.val) (hoy : fourierWordLSB y = out.2.val) :
    normSq (windowedPointState3 Q root n m x y) = sinePairMass3 10 order n m d out := by
  unfold windowedPointState3
  rw [pointDoubleSum_normalize _ _ _ _ _ G Q d hd root, pow_add]
  have hw := weighted_point_character_sum order_prime G generator_order root
    ((fourierOutcomes n).map boolWordToNat) ((fourierOutcomes m).map boolWordToNat)
    (fun a => sineWeight3Pi32 10 (a / 2 ^ (n - 10)) * dyadicFourierKernel .inverse n a (fourierWordLSB x))
    (fun b => sineWeight3Pi32 10 (b / 2 ^ (m - 10)) * dyadicFourierKernel .inverse m b (fourierWordLSB y)) d
  simp only [List.map_map, Function.comp_def] at hw
  rw [hw, smul_comm, Finset.smul_sum]
  have hterm (k : Fin order) :
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m)) •
      ((((fourierOutcomes n).map (fun a =>
          sineWeight3Pi32 10 (boolWordToNat a / 2 ^ (n - 10)) *
            dyadicFourierKernel .inverse n (boolWordToNat a) (fourierWordLSB x) *
            eigenvalue ((k.val : ℝ) / (order : ℝ) * boolWordToNat a))).sum *
        ((fourierOutcomes m).map (fun b =>
          sineWeight3Pi32 10 (boolWordToNat b / 2 ^ (m - 10)) *
            dyadicFourierKernel .inverse m (boolWordToNat b) (fourierWordLSB y) *
            eigenvalue (((k.val * d : Nat) : ℝ) / (order : ℝ) * boolWordToNat b))).sum) •
        pointCyclicState G root k) =
      (sinePhaseAmplitude3 10 n ((k.val : ℝ) / (order : ℝ)) out.1.val *
       sinePhaseAmplitude3 10 m (((d * k.val % order : Nat) : ℝ) / (order : ℝ)) out.2.val) •
        pointCyclicState G root k := by
    rw [smul_smul]; congr 1
    have ha := sineWord3_weighted_sum ((k.val : ℝ) / (order : ℝ)) n x hx
    have hb := sineWord3_weighted_sum (((k.val * d : Nat) : ℝ) / (order : ℝ)) m y hy
    rw [hox] at ha; rw [hoy] at hb
    have hbm : sinePhaseAmplitude3 10 m (((k.val * d : Nat) : ℝ) / (order : ℝ)) out.2.val =
        sinePhaseAmplitude3 10 m (((d * k.val % order : Nat) : ℝ) / (order : ℝ)) out.2.val := by
      rw [Nat.mul_comm k.val d]
      exact sinePhaseAmplitude3_mod 10 m order (d * k.val) out.2.val order_prime.pos
    rw [hox, hoy, ← ha, ← hbm, ← hb]; ring
  simp_rw [hterm]
  rw [Finset.smul_sum]
  simp only [smul_smul, pointCyclicState]
  rw [cyclicState_mass order_prime _ (pointCyclicBasis_orthonormal G root generator_order)]
  have hn : Complex.normSq ((((Real.sqrt order)⁻¹ : ℝ) : ℂ)) = 1 / (order : ℝ) := by
    simp [Complex.normSq_ofReal]
  simp_rw [Complex.normSq_mul, hn]
  rw [← Finset.mul_sum]
  simp [sinePairMass3, one_div]

private theorem outcome_sum3 (n : Nat) (f : List Bool → ℝ) :
    ((fourierOutcomes n).map f).sum = ∑ v : Fin (2 ^ n), f (paperOutcomeBits n v) := by
  rw [← List.sum_toFinset _ (fourierOutcomes_nodup n)]
  symm
  apply Finset.sum_bij (fun v _ => paperOutcomeBits n v)
  · intro v _; exact List.mem_toFinset.mpr ((fourierOutcomes_mem n _).mpr (paperOutcomeBits_length n v))
  · intro u _ v _ huv; apply Fin.ext
    rw [← paperOutcomeBits_word n u, ← paperOutcomeBits_word n v, huv]
  · intro bs hbs
    have hlen : bs.length = n := (fourierOutcomes_mem n bs).mp (List.mem_toFinset.mp hbs)
    refine ⟨⟨fourierWordLSB bs, by simpa only [hlen] using fourierWordLSB_lt bs⟩, Finset.mem_univ _, ?_⟩
    exact fourierWordLSB_injective _ _ ((paperOutcomeBits_length n _).trans hlen.symm)
      (paperOutcomeBits_word n _)
  · intro _ _; rfl

theorem windowedEventMass3_distribution (Q : Point) (d : Nat) (hd : Q = d • G)
    (root : BasisState) (n m : Nat) (accept : Nat → Nat → Bool) :
    windowedEventMass3 Q root n m accept =
      ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ m),
        if accept a.val b.val then sinePairMass3 10 order n m d (a, b) else 0 := by
  unfold windowedEventMass3
  rw [outcome_sum3 n]
  apply Finset.sum_congr rfl; intro a _
  rw [outcome_sum3 m]
  apply Finset.sum_congr rfl; intro b _
  simp only [paperOutcomeBits_word]
  split_ifs
  · exact windowedPointState3_mass Q d hd root n m _ _ (paperOutcomeBits_length n a)
      (paperOutcomeBits_length m b) (a, b) (paperOutcomeBits_word n a) (paperOutcomeBits_word m b)
  · rfl

section TwoAxes3
variable [body : Single.WindowBody] [ledger : Single.ProducerResources body]

def WindowedFirstRule3 {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (ψ : State) (w : WindowModel read) : Prop :=
  10 ≤ w.physical.wires.length ∧
  ∀ prior bits, w.step prior bits ψ =
    (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ w.physical.wires.length) •
      ((fourierOutcomes w.physical.wires.length).map (fun input =>
        (sineWeight3Pi32 10 (boolWordToNat input / 2 ^ (w.physical.wires.length - 10)) *
          fourierBitAmplitude .inverse input.reverse prior bits) •
          ket (pointWrite (w.point (boolWordToNat input)) root))).sum

def WindowedPointRule3 {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (w : WindowModel read) : Prop :=
  10 ≤ w.physical.wires.length ∧
  ∀ prior bits P, w.step prior bits (ket (pointWrite P root)) =
    (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ w.physical.wires.length) •
      ((fourierOutcomes w.physical.wires.length).map (fun input =>
        (sineWeight3Pi32 10 (boolWordToNat input / 2 ^ (w.physical.wires.length - 10)) *
          fourierBitAmplitude .inverse input.reverse prior bits) •
          ket (pointWrite (P + w.point (boolWordToNat input)) root))).sum

theorem windowed_axis_expand3 {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (f : WindowModel read) (fBits : List Bool) (rest : List (WindowModel read × List Bool))
    (hrest : ∀ w ∈ rest, PointRule root w.1) (A : Point)
    (hstep : f.step List.nil fBits (ket (pointWrite A root)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ f.physical.wires.length) •
        ((fourierOutcomes f.physical.wires.length).map (fun input =>
          (sineWeight3Pi32 10 (boolWordToNat input / 2 ^ (f.physical.wires.length - 10)) *
            fourierBitAmplitude .inverse input.reverse List.nil fBits) •
            ket (pointWrite (A + f.point (boolWordToNat input)) root))).sum) :
    let path := logicalPath modelDigit ((f, fBits) :: rest)
    modelBranch ((f, fBits) :: rest) List.nil (ket (pointWrite A root)) =
      ((inputWords (pathWidths path)).map (fun inputs =>
        (sineWeight3Pi32 10 (boolWordToNat (inputs.headD []) / 2 ^ (f.physical.wires.length - 10)) *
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

theorem windowed_two_modelBranches3_anyBias {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule3 root ψ fL)
    (hfR : WindowedPointRule3 root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (lbp : List (WindowModel read × List Bool)) (hlbp : lbp ∈ outputPaths (fL :: restL))
    (rbp : List (WindowModel read × List Bool)) (hrbp : rbp ∈ outputPaths (fR :: restR)) :
    let S := -(((fL :: restL).map WindowModel.bias).sum + ((fR :: restR).map WindowModel.bias).sum)
    modelBranch rbp List.nil (modelBranch lbp List.nil ψ) =
      Finsupp.lmapDomain ℂ ℂ (shiftBasis S root)
        (windowedPointState3 Q root (precision (fL :: restL)) (precision (fR :: restR))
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
        (sineWeight3Pi32 10 (boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10)) *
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
        (sineWeight3Pi32 10 (boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10)) *
          inputWeight pathR List.nil inputsR) •
          ket (pointWrite (pathEnd pathR inputsR A) root))).sum :=
    windowed_axis_expand3 root fR bR rtail hruleR A (hfR.2 List.nil bR A)
  simp only [Function.comp_def, map_smul, hR_exp, List.smul_sum, List.map_map, smul_smul]
  have hlenL := outputPath_lengths (fL :: restL) ((fL, bL) :: ltail) hlbp
  have hlenR := outputPath_lengths (fR :: restR) ((fR, bR) :: rtail) hrbp
  have hdescL := outputPath_weights G (fL :: restL) hwL ((fL, bL) :: ltail) hlbp
  have hdescR := outputPath_weights Q (fR :: restR) hwR ((fR, bR) :: rtail) hrbp
  have hS : S = -(biasSum DigitWindow.bias pathL + biasSum DigitWindow.bias pathR) := by
    have h1 := outputPath_bias (fL :: restL) ((fL, bL) :: ltail) hlbp
    have h2 := outputPath_bias (fR :: restR) ((fR, bR) :: rtail) hrbp
    dsimp only [pathL, pathR, S]; rw [h1, h2]
  have hwl : (pathWidths pathL).sum = precision (fL :: restL) := by rw [outputPath_widths (fL :: restL) _ hlbp]; rfl
  have hwr : (pathWidths pathR).sum = precision (fR :: restR) := by rw [outputPath_widths (fR :: restR) _ hrbp]; rfl
  let nL := (pathWidths pathL).sum
  let nR := (pathWidths pathR).sum
  let c : ℂ := ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (nL + nR)
  let F (a b : List Bool) : State :=
    (c * (c * (sineWeight3Pi32 10 (boolWordToNat a / 2 ^ (nL - 10)) *
              dyadicFourierKernel .inverse nL (boolWordToNat a) (fourierWordLSB (pathL.map Prod.snd).flatten)) *
             (sineWeight3Pi32 10 (boolWordToNat b / 2 ^ (nR - 10)) *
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
        simp only [List.map_cons, List.sum_cons, ← hm.1]; rw [hxs]; rfl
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
        simp only [List.map_cons, List.sum_cons, ← hm.1]; rw [hxs]; rfl
      rw [hnR, ← hm.1, List.headD_cons]
      exact (scalarWord_head_div x xs (by rw [hm.1]; exact hfR.1)).symm
  have hmatch : ((inputWords (pathWidths pathL)).map (fun inputsL =>
        ((inputWords (pathWidths pathR)).map (fun inputsR =>
          ((sineWeight3Pi32 10 (boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10)) *
              inputWeight pathL List.nil inputsL) *
           (sineWeight3Pi32 10 (boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10)) *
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
    unfold F c; congr 1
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
  unfold windowedPointState3
  simp only [map_smul, stateLinear_list_sum, List.map_map, Function.comp_def, List.smul_sum, smul_smul]
  rw [← hwl, ← hwr, ← hsl, ← hsr]
  apply congrArg List.sum; apply List.map_congr_left; intro a _
  apply congrArg List.sum; apply List.map_congr_left; intro b _
  have hket : Finsupp.lmapDomain ℂ ℂ (shiftBasis S root)
      (ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q) root)) =
      ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q + S) root) := by
    simp only [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, shiftBasis_pointWrite]
  rw [hket]

theorem windowed_idealTwoAxes_event_mass3_anyBias {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule3 root ψ fL)
    (hfR : WindowedPointRule3 root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (J : Instrument) (hJ : ∀ φ, J.bornMass φ = normSq φ) (accept : Nat → Nat → Bool) :
    (idealTwoAxes (fL :: restL) (fR :: restR) (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass ψ =
      windowedEventMass3 Q root (precision (fL :: restL)) (precision (fR :: restR)) accept := by
  unfold idealTwoAxes
  rw [idealAxis_paths_mass]
  have h1 : ((outputPaths (fL :: restL)).map (fun lbp =>
      (idealAxis (fR :: restR) List.nil (fun rhs =>
        if accept (fourierWordLSB ((lbp.map Prod.snd).flatten.reverse ++ List.nil).reverse)
            (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass (modelBranch lbp List.nil ψ))).sum =
      ((outputPaths (fL :: restL)).map (fun lbp =>
        ((outputPaths (fR :: restR)).map (fun rbp =>
          if accept (fourierWordLSB (lbp.map Prod.snd).flatten) (fourierWordLSB (rbp.map Prod.snd).flatten) then
            normSq (windowedPointState3 Q root (precision (fL :: restL)) (precision (fR :: restR))
              (lbp.map Prod.snd).flatten (rbp.map Prod.snd).flatten) else 0)).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro lbp hlbp
    rw [idealAxis_paths_mass]
    apply congrArg List.sum; apply List.map_congr_left; intro rbp hrbp
    rw [windowed_two_modelBranches3_anyBias Q root ψ fL restL fR restR hfL hfR hrest hwL hwR lbp hlbp rbp hrbp]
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
          normSq (windowedPointState3 Q root (precision (fL :: restL)) (precision (fR :: restR))
            x (rbp.map Prod.snd).flatten) else 0)).sum =
      ((fourierOutcomes (precision (fR :: restR))).map (fun y =>
        if accept (fourierWordLSB x) (fourierWordLSB y) then
          normSq (windowedPointState3 Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)).sum :=
    hsum_out (fR :: restR) (fun y =>
      if accept (fourierWordLSB x) (fourierWordLSB y) then
        normSq (windowedPointState3 Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)
  simp_rw [hinner]
  exact hsum_out (fL :: restL) (fun x =>
    ((fourierOutcomes (precision (fR :: restR))).map (fun y =>
      if accept (fourierWordLSB x) (fourierWordLSB y) then
        normSq (windowedPointState3 Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)).sum)

end TwoAxes3
end
end ShorECDLP.Entrant.Window3Pi32Bridge
end MergePart_Window3Pi32Bridge
