import ShorECDLP.Submission.Entrant.First20Signed

set_option Elab.async false

/-! Early part of the final assembly (`Width16Schedule`, `Trim18`, `SineBoundsTight`, `Schedule26Bridge`);
split out of `Main` so that it builds in parallel with `CornerWire`. -/

/-! Certified 25-body-window `(256, 206)` sine-windowed Shor ECDLP schedule (`Schedule25`, Wave 8B):
- First window: signed 20-bit 5-pass SelectSwap loader (`First20Signed`, `193,625` Toffolis,
  `524,288` `G`-only rows, all frozen during specialization), locally compiled onto scratch wire `0`
  and catalyst wire `1` inside `List.range 1610`, with internal `X 836` bracketing.
- Left body: `14` signed 17-bit windows (`14 × 17 = 238`, total left precision `20 + 238 = 258`),
  locally compiled via `Generic16.compiledProgram` (`≤ 4 × 2,238,256` T-gates/window, `0` global
  ancilla overhead, catalyst on `compact1610 14833 = 1`), all `G`-only rows frozen during specialization.
- Right body: `12` signed 17-bit windows (`12 × 17 = 204`, `786,432` retained `Q`-rows + 1 sentinel
  `= 786,433 ≤ 983,040`), locally compiled identically via `Generic16.compiledProgram`.
- Approximate catalyst bridge: exact on `First20` + first `13` left body windows (`OddSupport` invariant),
  exception mass `≤ 52 · 2⁻²⁴⁰` across the remaining `13` windows (`MaxBound` convexity),
  yielding pre-trim recovery `≥ 99109 / 100000`.
- Top-10 centered sine window prepended to the left head (`First20Signed`) and right head (`right17 0`),
  `2 × 28 = 56` T-model gates (`k ≤ 11`, untouched by `trim 26`), compiled against catalyst wire `1`.
- `K = 3` neighbour readout (`Readout3`, `-1, 0, +1`, `1,634` records, `0` T-gates).
- Exact `trim 26` affine loss: `cost18 ≤ 425 * unit18 ≤ 51 / 10000`, `46,311` Fourier phase gates
  dropped (`7,088` kept), recovery probability `≥ 99 / 100`.
- Certified resource bounds: `1,610` qubits, `233,560,269` T-model gates (`Q×T = 376,032,033,090`),
  `≤ 105,000,000` measurements. -/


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
  | .P _ k _ => if 26 < k then (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) else 0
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

theorem charge18_false (g : Gate) (h : largePhase 26 g = false) : charge18 g = 0 := by
  cases g <;> simp_all [largePhase, charge18]




def potential18 (k : Nat) : ℝ := (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ (max 27 k)
def unit18 : ℝ := (6283186 / 1000000 : ℝ) / 2 ^ 27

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

theorem cost18_literal_zero {n s} (c : Circuit) (h : ∀ g ∈ c, largePhase 26 g = false) :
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
  by_cases hk : 26 < k
  · have h1 : max 27 k = k := max_eq_right (by omega)
    have h2 : max 27 (k + 1) = k + 1 := max_eq_right (by omega)
    simp only [charge18, hk, if_true, potential18, h1, h2, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp; ring
  · have h1 : max 27 k = 27 := max_eq_left (by omega)
    have h2 : max 27 (k + 1) = 27 := max_eq_left (by omega)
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

theorem potential18_half (k : Nat) (hk : 27 ≤ k) :
    2 * potential18 (k + 1) = potential18 k := by
  have h1 : max 27 k = k := max_eq_right hk
  have h2 : max 27 (k + 1) = k + 1 := max_eq_right (by omega)
  simp only [potential18, h1, h2, pow_succ]; ring

theorem account18_geometric (n p : Nat) (hp : 25 ≤ p) :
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
    (g : Gate) (hg : largePhase 26 g = true) :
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
    Real.sqrt (expectation read (trim 26 p) history psi accept) ≤
      Real.sqrt (expectation read p history psi accept) + cost18 p * Real.sqrt (normSq psi) := by
  induction p generalizing psi with
  | done => simp [trim, cost18, expectation]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    have hc := cost18_nonneg p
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
    by_cases hg : largePhase 26 g = true
    · have hi := ih history psi accept hp.2
      have hs := dropped_sqrt18 read p history psi accept hp.2 g hg
      have hc := charge18_nonneg g
      simp only [trim, hg, if_true, cost18, expectation]
      by_cases hr : history i = v
      · simp only [hr, if_true, run_singleton]; linarith
      · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
        have : 0 ≤ charge18 g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
        linarith
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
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
      by_cases hg : largePhase 26 g = true
      · have hi := ih history psi accept hp.2
        have hs := dropped_sqrt18 read p history psi accept hp.2 g hg
        simp only [trim, hg, if_true, cost18, expectation, TemplateGate.instantiate, run_singleton]
        linarith
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge18_false g hgf
        have hi := ih history (Quantum.run [g] psi) accept hp.2
        have hn : normSq (Quantum.run [g] psi) = normSq psi := by
          apply normSq_run; simpa [CircuitWellFormed] using hp.1
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · have hi := ih history psi accept hp.2
        have hs := dropped_sqrt18 read p history psi accept hp.2 g hg
        have hc := charge18_nonneg g
        simp only [trim, hg, if_true, cost18, expectation, TemplateGate.instantiate]
        by_cases hr : read r = v
        · simp only [hr, if_true, run_singleton]; linarith
        · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
          have : 0 ≤ charge18 g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
          linarith
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge18_false g hgf
        have hi := ih history (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) accept hp.2
        have hn : normSq (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) = normSq psi :=
          normSq_template read (.whenBit r v g) hp.1 psi
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi

theorem joint_error18_256_206_tight : account18 256 0 + account18 206 0 ≤ 20 / 1000000 := by
  have hz : account18 25 0 = 0 := by norm_num [account18, potential18, unit18]
  rw [show 256 = 25 + 231 from rfl, show 206 = 25 + 181 from rfl,
    account18_append, account18_append, hz]
  norm_num only [zero_add]
  have h1 := account18_geometric 231 25 (by decide)
  have h2 := account18_geometric 181 25 (by decide)
  have hp1 : potential18 (25 + 231 + 2) ≤ unit18 / 16 := by
    unfold potential18 unit18
    rw [show max 27 (25 + 231 + 2) = 258 by decide]
    have h31 : (2 : ℝ) ^ 31 ≤ (2 : ℝ) ^ 258 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 27 / 16 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 31 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h31
  have hp2 : potential18 (25 + 181 + 2) ≤ unit18 / 16 := by
    unfold potential18 unit18
    rw [show max 27 (25 + 181 + 2) = 208 by decide]
    have h31 : (2 : ℝ) ^ 31 ≤ (2 : ℝ) ^ 208 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 27 / 16 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 31 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h31
  have hp27 : potential18 (25 + 2) = unit18 := by norm_num [potential18, unit18]
  rw [hp27] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  have hu : (408 + 1 / 4 : ℝ) * unit18 ≤ 20 / 1000000 := by norm_num [unit18]
  linarith


def droppedSlots18 : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, prior => (prior - 25) + droppedSlots18 width (prior + 1)

def metadataDropped18 : List Nat → Nat → Nat
  | [], _ => 0
  | width :: ws, prior => droppedSlots18 width prior + metadataDropped18 ws (prior + width)


theorem removed18_cast {n s e f} (p : Straight n s e) (h : e = f) :
    removed 26 (castFinish h p) = removed 26 p := by subst f; rfl

theorem removed18_reindex {n m s e} (p : Straight n s e) (f : Fin n → Fin m) :
    removed 26 (reindexStraight f p) = removed 26 p := by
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
    removed 26 (feedbackProgram dir w indices k p) =
      (indices.length - min indices.length (27 - k)) + removed 26 p := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, removed, largePhase, ih, List.length_cons]
    by_cases hk : 26 < k
    · simp only [hk, decide_true, Bool.toNat_true]; omega
    · simp only [hk, decide_false, Bool.toNat_false]; omega


theorem removed_fourier18 (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    removed 26 (fourierProgram n dir ws start prior) = droppedSlots18 ws.length prior.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp [fourierProgram, removed18_cast, removed18_feedback, removed, ih, droppedSlots18]; omega



theorem dropped_weight18 (g : Gate) (hg : largePhase 26 g = true) :
    ConditionalCatalyst.weightedGate g = 1 ∧ ConditionalCatalyst.weightedLiteral g = 1 := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hk : k ≠ 2 := by omega
    simp [ConditionalCatalyst.weightedGate, ConditionalCatalyst.weightedLiteral,
      ConditionalCatalyst.phaseTwoGate_P, hk, tCost]


theorem trim18_t {n s e} (p : Straight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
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


theorem trim18_slots {n s e} (p : Straight n s e) : (trim 26 p).gateSlots ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
    | whenBit r v g => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | recordGate i v g p ih => simp only [trim]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | measure w p ih => exact ih

theorem trim18_wellFormed {n s e} (p : Straight n s e) (hp : p.WellFormed) :
    (trim 26 p).WellFormed := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
    | whenBit r v g => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | recordGate i v g p ih => simp only [trim]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | measure w p ih => exact ih hp

theorem trim18_within {n s e} (p : Straight n s e) (ws : List Wire) (hp : Within ws p) :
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

/-! ### Part 1b: Tight deg-2 sine-windowed ideal recovery (`SineBoundsTight`, `≥ 995038 / 1000000`) -/

namespace ShorECDLP.Entrant.SineBoundsTight


set_option maxHeartbeats 16000000 in
theorem aux5_core (r : ℕ) (S : ℕ → ℕ → ℝ)
    (hSb : ∀ i j : ℕ, 0 < i → i < 1000 → 0 ≤ S i j ∧ S i j ≤ (r : ℝ) / 2)
    (hpair : ∀ (i j i' j' : ℕ), 0 < i → i ≤ 10 → 0 < j → j ≤ 10 → 0 < i' → i' ≤ 10 → 0 < j' → j' ≤ 10 →
      i * j' ≠ i' * j → S i j ≠ 0 → S i' j' ≠ 0 → False) :
    (r : ℝ) / 2 * (-5062412198689913460859 / 33554432000000000000000000 : ℝ) ≤ (4167080265760971198289 / 4194304000000000000000000 : ℝ) * S 1 1 + (-6002043107258488779107 / 41943040000000000000000000 : ℝ) * S 1 2 + (1102373461711102223717 / 20971520000000000000000000 : ℝ) * S 1 3 + (-54479122445019260879 / 2097152000000000000000000 : ℝ) * S 1 4 + (18165050157207118981 / 1048576000000000000000000 : ℝ) * S 1 5 + (-39332357113026345283 / 3355443200000000000000000 : ℝ) * S 1 6 + (7096330756107321181 / 838860800000000000000000 : ℝ) * S 1 7 + (-51953087914880552373 / 8388608000000000000000000 : ℝ) * S 1 8 + (19414453601642975161 / 4194304000000000000000000 : ℝ) * S 1 9 + (-36937117546999604139 / 16777216000000000000000000 : ℝ) * S 1 10 + (-2528194683557361820663 / 16777216000000000000000000 : ℝ) * S 2 1 + (154359595576849624807 / 8388608000000000000000000 : ℝ) * S 2 2 + (-95485672422745540233 / 16777216000000000000000000 : ℝ) * S 2 3 + (2523813602987504641 / 1048576000000000000000000 : ℝ) * S 2 4 + (-841518707133672299 / 524288000000000000000000 : ℝ) * S 2 5 + (1822120721926087757 / 1677721600000000000000000 : ℝ) * S 2 6 + (-328746413117006099 / 419430400000000000000000 : ℝ) * S 2 7 + (2406791888564439867 / 4194304000000000000000000 : ℝ) * S 2 8 + (-899398887047894519 / 2097152000000000000000000 : ℝ) * S 2 9 + (1711158248085710181 / 8388608000000000000000000 : ℝ) * S 2 10 + (59216573504793543939 / 1048576000000000000000000 : ℝ) * S 3 1 + (-48405075001373680581 / 8388608000000000000000000 : ℝ) * S 3 2 + (2842800201431083433 / 2097152000000000000000000 : ℝ) * S 3 3 + (-796052659985048961 / 2097152000000000000000000 : ℝ) * S 3 4 + (265428954201676779 / 1048576000000000000000000 : ℝ) * S 3 5 + (-574727089903208397 / 3355443200000000000000000 : ℝ) * S 3 6 + (103692069934386579 / 838860800000000000000000 : ℝ) * S 3 7 + (-759142070814667707 / 8388608000000000000000000 : ℝ) * S 3 8 + (283685322709473399 / 4194304000000000000000000 : ℝ) * S 3 9 + (-539727685686275301 / 16777216000000000000000000 : ℝ) * S 3 10 + (-23831618006244265767 / 838860800000000000000000 : ℝ) * S 4 1 + (26123990013166849221 / 10485760000000000000000000 : ℝ) * S 4 2 + (-8342204813904376129 / 20971520000000000000000000 : ℝ) * S 4 3 + (7946209795279208013 / 419430400000000000000000 : ℝ) * S 5 1 + (-8710558606638104919 / 5242880000000000000000000 : ℝ) * S 5 2 + (2781553043905938731 / 10485760000000000000000000 : ℝ) * S 5 3 + (-17205741721497308859 / 1342177280000000000000000 : ℝ) * S 6 1 + (18860768277829572417 / 16777216000000000000000000 : ℝ) * S 6 2 + (-6022831575189819533 / 33554432000000000000000000 : ℝ) * S 6 3 + (3104254184640848613 / 335544320000000000000000 : ℝ) * S 7 1 + (-3402853524114082719 / 4194304000000000000000000 : ℝ) * S 7 2 + (1086637264658590931 / 8388608000000000000000000 : ℝ) * S 7 3 + (-22726616910574962429 / 3355443200000000000000000 : ℝ) * S 8 1 + (24912698460061236327 / 41943040000000000000000000 : ℝ) * S 8 2 + (-7955401641025104123 / 83886080000000000000000000 : ℝ) * S 8 3 + (8492755045774581153 / 1677721600000000000000000 : ℝ) * S 9 1 + (-9309676243633790739 / 20971520000000000000000000 : ℝ) * S 9 2 + (2972869991773449911 / 41943040000000000000000000 : ℝ) * S 9 3 + (-16157956224794427747 / 6710886400000000000000000 : ℝ) * S 10 1 + (17712195912972299961 / 83886080000000000000000000 : ℝ) * S 10 2 + (-5656056595318804389 / 167772160000000000000000000 : ℝ) * S 10 3 := by
  have hr2R : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
  have b1_1 := hSb 1 1 (by norm_num) (by norm_num)
  have b1_2 := hSb 1 2 (by norm_num) (by norm_num)
  have b1_3 := hSb 1 3 (by norm_num) (by norm_num)
  have b1_4 := hSb 1 4 (by norm_num) (by norm_num)
  have b1_5 := hSb 1 5 (by norm_num) (by norm_num)
  have b1_6 := hSb 1 6 (by norm_num) (by norm_num)
  have b1_7 := hSb 1 7 (by norm_num) (by norm_num)
  have b1_8 := hSb 1 8 (by norm_num) (by norm_num)
  have b1_9 := hSb 1 9 (by norm_num) (by norm_num)
  have b1_10 := hSb 1 10 (by norm_num) (by norm_num)
  have b2_1 := hSb 2 1 (by norm_num) (by norm_num)
  have b2_2 := hSb 2 2 (by norm_num) (by norm_num)
  have b2_3 := hSb 2 3 (by norm_num) (by norm_num)
  have b2_4 := hSb 2 4 (by norm_num) (by norm_num)
  have b2_5 := hSb 2 5 (by norm_num) (by norm_num)
  have b2_6 := hSb 2 6 (by norm_num) (by norm_num)
  have b2_7 := hSb 2 7 (by norm_num) (by norm_num)
  have b2_8 := hSb 2 8 (by norm_num) (by norm_num)
  have b2_9 := hSb 2 9 (by norm_num) (by norm_num)
  have b2_10 := hSb 2 10 (by norm_num) (by norm_num)
  have b3_1 := hSb 3 1 (by norm_num) (by norm_num)
  have b3_2 := hSb 3 2 (by norm_num) (by norm_num)
  have b3_3 := hSb 3 3 (by norm_num) (by norm_num)
  have b3_4 := hSb 3 4 (by norm_num) (by norm_num)
  have b3_5 := hSb 3 5 (by norm_num) (by norm_num)
  have b3_6 := hSb 3 6 (by norm_num) (by norm_num)
  have b3_7 := hSb 3 7 (by norm_num) (by norm_num)
  have b3_8 := hSb 3 8 (by norm_num) (by norm_num)
  have b3_9 := hSb 3 9 (by norm_num) (by norm_num)
  have b3_10 := hSb 3 10 (by norm_num) (by norm_num)
  have b4_1 := hSb 4 1 (by norm_num) (by norm_num)
  have b4_2 := hSb 4 2 (by norm_num) (by norm_num)
  have b4_3 := hSb 4 3 (by norm_num) (by norm_num)
  have b5_1 := hSb 5 1 (by norm_num) (by norm_num)
  have b5_2 := hSb 5 2 (by norm_num) (by norm_num)
  have b5_3 := hSb 5 3 (by norm_num) (by norm_num)
  have b6_1 := hSb 6 1 (by norm_num) (by norm_num)
  have b6_2 := hSb 6 2 (by norm_num) (by norm_num)
  have b6_3 := hSb 6 3 (by norm_num) (by norm_num)
  have b7_1 := hSb 7 1 (by norm_num) (by norm_num)
  have b7_2 := hSb 7 2 (by norm_num) (by norm_num)
  have b7_3 := hSb 7 3 (by norm_num) (by norm_num)
  have b8_1 := hSb 8 1 (by norm_num) (by norm_num)
  have b8_2 := hSb 8 2 (by norm_num) (by norm_num)
  have b8_3 := hSb 8 3 (by norm_num) (by norm_num)
  have b9_1 := hSb 9 1 (by norm_num) (by norm_num)
  have b9_2 := hSb 9 2 (by norm_num) (by norm_num)
  have b9_3 := hSb 9 3 (by norm_num) (by norm_num)
  have b10_1 := hSb 10 1 (by norm_num) (by norm_num)
  have b10_2 := hSb 10 2 (by norm_num) (by norm_num)
  have b10_3 := hSb 10 3 (by norm_num) (by norm_num)
  rcases ne_or_eq (S 1 2) 0 with n1_2 | n1_2
  · have y1_4 : S 1 4 = 0 := by
      by_contra hq; exact hpair 1 2 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y1_6 : S 1 6 = 0 := by
      by_contra hq; exact hpair 1 2 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y1_8 : S 1 8 = 0 := by
      by_contra hq; exact hpair 1 2 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 2 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 2 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 2 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 2 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 2 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 2 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 2 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 2 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_2.2, b3_6.2, y1_4, y1_6, y1_8, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, hr2R]
  rcases ne_or_eq (S 1 4) 0 with n1_4 | n1_4
  · have y1_6 : S 1 6 = 0 := by
      by_contra hq; exact hpair 1 4 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y1_8 : S 1 8 = 0 := by
      by_contra hq; exact hpair 1 4 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 4 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 4 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 4 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 4 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 4 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 4 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 4 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 4 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 4 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 4 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 4 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 4 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 4 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 4 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 4 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 4 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 4 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 4 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 4 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 4 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_4.2, y1_6, y1_8, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, hr2R]
  rcases ne_or_eq (S 1 6) 0 with n1_6 | n1_6
  · have y1_8 : S 1 8 = 0 := by
      by_contra hq; exact hpair 1 6 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 6 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 6 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 6 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 6 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 6 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 6 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 6 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 6 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 6 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 6 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 6 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 6 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 6 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 6 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 6 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 6 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 6 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 6 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 6 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 6 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_6.2, y1_8, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, hr2R]
  rcases ne_or_eq (S 1 8) 0 with n1_8 | n1_8
  · have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 8 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 8 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 8 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 8 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 8 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 8 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 8 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 8 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 8 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 8 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 8 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 8 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 8 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 8 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 8 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 8 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 8 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 8 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 8 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 8 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 8 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_8.2, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, hr2R]
  rcases ne_or_eq (S 1 10) 0 with n1_10 | n1_10
  · have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 10 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 10 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 10 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 10 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 10 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 10 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 10 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 10 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 10 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 10 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 10 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 10 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 10 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 10 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 10 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 10 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 10 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 10 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 10 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_10.2, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, hr2R]
  rcases ne_or_eq (S 2 1) 0 with n2_1 | n2_1
  · have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 2 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 1 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 1 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 1 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 1 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_1.2, b6_3.2, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, hr2R]
  rcases ne_or_eq (S 2 3) 0 with n2_3 | n2_3
  · have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 3 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 3 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 3 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 3 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 3 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 3 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 3 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 3 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_3.2, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, hr2R]
  rcases ne_or_eq (S 2 5) 0 with n2_5 | n2_5
  · have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 2 5 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 5 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 5 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 5 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 5 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 5 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 5 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 5 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 5 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 5 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 5 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 5 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 5 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 5 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 5 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_5.2, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, hr2R]
  rcases ne_or_eq (S 2 7) 0 with n2_7 | n2_7
  · have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 7 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 7 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 7 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 7 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 7 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 7 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 7 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 7 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 7 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 7 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 7 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 7 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 7 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 7 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 7 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 7 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 7 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_7.2, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, hr2R]
  rcases ne_or_eq (S 2 9) 0 with n2_9 | n2_9
  · have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 9 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 9 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 9 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 9 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 9 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 9 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 9 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 9 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 9 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 9 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 9 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 9 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 9 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 9 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 9 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 9 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_9.2, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, hr2R]
  rcases ne_or_eq (S 3 2) 0 with n3_2 | n3_2
  · have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 3 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 3 2 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 3 2 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 2 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 2 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 2 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_2.2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, hr2R]
  rcases ne_or_eq (S 3 4) 0 with n3_4 | n3_4
  · have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 3 4 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 3 4 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 4 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 4 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 4 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 4 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 4 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 4 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 4 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 4 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 4 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 4 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 4 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_4.2, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, hr2R]
  rcases ne_or_eq (S 3 6) 0 with n3_6 | n3_6
  · have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 3 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 6 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 6 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 6 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 6 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 6 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 6 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 6 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 6 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 6 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 6 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 6 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 6 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_6.2, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, hr2R]
  rcases ne_or_eq (S 3 8) 0 with n3_8 | n3_8
  · have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 8 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 8 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 8 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 8 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 8 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 8 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 8 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 8 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 8 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 8 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 8 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_8.2, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, hr2R]
  rcases ne_or_eq (S 3 10) 0 with n3_10 | n3_10
  · have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 10 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 10 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 10 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 10 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 10 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 10 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 10 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 10 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 10 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_10.2, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, hr2R]
  rcases ne_or_eq (S 4 1) 0 with n4_1 | n4_1
  · have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 4 1 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 4 1 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 4 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 4 1 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 4 1 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 4 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 4 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 4 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 4 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 4 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b4_1.2, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, hr2R]
  rcases ne_or_eq (S 4 3) 0 with n4_3 | n4_3
  · have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 4 3 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 4 3 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 4 3 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 4 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 4 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 4 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 4 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 4 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 4 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b4_3.2, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, hr2R]
  rcases ne_or_eq (S 5 2) 0 with n5_2 | n5_2
  · have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 5 2 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 5 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 5 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 5 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 5 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 5 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 5 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 5 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b5_2.2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, hr2R]
  rcases ne_or_eq (S 6 1) 0 with n6_1 | n6_1
  · have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 6 1 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 6 1 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 6 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 6 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 6 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 6 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 6 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b6_1.2, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, hr2R]
  rcases ne_or_eq (S 6 3) 0 with n6_3 | n6_3
  · have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 6 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 6 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 6 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 6 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 6 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 6 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b6_3.2, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, hr2R]
  rcases ne_or_eq (S 7 2) 0 with n7_2 | n7_2
  · have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 7 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 7 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 7 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 7 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 7 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b7_2.2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, hr2R]
  rcases ne_or_eq (S 8 1) 0 with n8_1 | n8_1
  · have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 8 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 8 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 8 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 8 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b8_1.2, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, hr2R]
  rcases ne_or_eq (S 8 3) 0 with n8_3 | n8_3
  · have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 8 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 8 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 8 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b8_3.2, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, hr2R]
  rcases ne_or_eq (S 9 2) 0 with n9_2 | n9_2
  · have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 9 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n9_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 9 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n9_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b9_2.2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, hr2R]
  rcases ne_or_eq (S 10 1) 0 with n10_1 | n10_1
  · have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 10 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n10_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b10_1.2, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, n9_2, hr2R]
  rcases ne_or_eq (S 10 3) 0 with n10_3 | n10_3
  · linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b10_3.2, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, n9_2, n10_1, hr2R]
  have hMV : (-5062412198689913460859 / 33554432000000000000000000 : ℝ) ≤ 0 := by norm_num
  linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, n9_2, n10_1, n10_3, mul_nonneg hr2R (neg_nonneg.mpr hMV)]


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

/-! ### Part 2: Rational 64-subinterval evaluator and tight deg-2 bounds (`U3`, `U5`, `L1`) -/

def piLoQ : ℚ := 314159 / 100000
def piHiQ : ℚ := 31416 / 10000
def sqrt2LoQ : ℚ := 141421 / 100000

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

def reLoQ (t : ℚ) : ℚ :=
  if t = 1 / 2 then
    sqrt2LoQ * (1 / 2 - piHiQ * (652 / 1048576))
  else
    (2 * sqrt2LoQ / piHiQ) * cosLoQ t / (1 - 4 * t ^ 2) -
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
    (hp3_le : p3 ≤ p5) (hp5_le : p5 ≤ 1) (hq3_le : q3 ≤ q5) (hq5_le : q5 ≤ 1)
    (hp3 : 1 - u3L ≤ p3) (hp5 : 1 - u5L ≤ p5) (hp1 : l1L ≤ p1)
    (hq3 : 1 - u3R ≤ q3) (hq5 : 1 - u5R ≤ q5) (hq1 : l1R ≤ q1)
    (hl1L : 0 ≤ l1L ∧ l1L ≤ 1) (hl1R : 0 ≤ l1R ∧ l1R ≤ 1) :
    1 - (u3L - (u3L - u5L) * l1R) - (u3R - (u3R - u5R) * l1L) ≤
      p3 * q3 + (p5 - p3) * q1 + p1 * (q5 - q3) := by
  have h1 : 0 ≤ (1 - p3) * (1 - q3) := mul_nonneg (by linarith) (by linarith)
  have h2 : (p5 - p3) * l1R ≤ (p5 - p3) * q1 := mul_le_mul_of_nonneg_left hq1 (by linarith)
  have h3 : l1L * (q5 - q3) ≤ p1 * (q5 - q3) := mul_le_mul_of_nonneg_right hp1 (by linarith)
  have h4 : (1 - p3) * (1 - l1R) + (1 - p5) * l1R ≤ u3L * (1 - l1R) + u5L * l1R :=
    add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) hl1R.1)
  have h5 : (1 - q3) * (1 - l1L) + (1 - q5) * l1L ≤ u3R * (1 - l1L) + u5R * l1L :=
    add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) hl1L.1)
  nlinarith

def U3c0Q : ℚ := 62783 / 500000000
def U3c1Q : ℚ := 12946223 / 1000000000
def U3c2Q : ℚ := 221083 / 40000000
def U3c3Q : ℚ := 179119 / 100000000

def U5c0Q : ℚ := 5831 / 1000000000
def U5c1Q : ℚ := 2418097 / 1000000000
def U5c2Q : ℚ := 471593 / 1000000000
def U5c3Q : ℚ := 152569 / 1000000000

def L1c0Q : ℚ := 496091 / 1000000
def L1c1Q : ℚ := 19278121 / 25000000
def L1c2Q : ℚ := 17172697 / 20000000
def L1c3Q : ℚ := 5024041 / 12500000

/-- `1 / (R² - 1/4)²` over `ℚ` (first-window correction terms). -/
def fQ (R : ℚ) : ℚ := 1 / (R ^ 2 - 1 / 4) ^ 2

def subOK512 (j : Fin 512) : Bool :=
  let t0 : ℚ := (j.val : ℚ) / 1024
  let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  let clo : ℚ := (cosLoQ t1) ^ 2
  let chi : ℚ := (cosHiQ t0) ^ 2
  let k3 : ℚ := (50761 / 1000000) * (smallSumQ 15 (2 - t1) + smallSumQ 14 (2 + t0)) -
    (92 / 1000000) * (fQ (2 - t0) + fQ (2 + t1)) - (88 / 1000000) * (fQ (2 - t0 + 1) + fQ (2 + t1 + 1)) -
    (84 / 1000000) * (fQ (2 - t0 + 2) + fQ (2 + t1 + 2)) + 102 / 10000000
  let k5 : ℚ := (50761 / 1000000) * (smallSumQ 14 (3 - t1) + smallSumQ 13 (3 + t0)) -
    (92 / 1000000) * (fQ (3 - t0) + fQ (3 + t1)) - (88 / 1000000) * (fQ (3 - t0 + 1) + fQ (3 + t1 + 1)) -
    (84 / 1000000) * (fQ (3 - t0 + 2) + fQ (3 + t1 + 2)) + 102 / 10000000
  let rlo : ℚ := reLoQ t1
  decide (0 ≤ cosLoQ t1 ∧ cosHiQ t0 ≤ 1 ∧ 0 ≤ rlo ∧
    k3 * clo ≤ U3c0Q + U3c1Q * clo - U3c2Q * clo ^ 2 + U3c3Q * clo ^ 3 ∧
    k3 * chi ≤ U3c0Q + U3c1Q * chi - U3c2Q * chi ^ 2 + U3c3Q * chi ^ 3 ∧
    k5 * clo ≤ U5c0Q + U5c1Q * clo - U5c2Q * clo ^ 2 + U5c3Q * clo ^ 3 ∧
    k5 * chi ≤ U5c0Q + U5c1Q * chi - U5c2Q * chi ^ 2 + U5c3Q * chi ^ 3 ∧
    L1c0Q + L1c1Q * chi - L1c2Q * chi ^ 2 + L1c3Q * chi ^ 3 ≤ rlo ^ 2)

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

theorem box3_tight_c3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((50761 / 1000000 : ℝ) *
      ((∑ k ∈ range 15, 1 / ((2 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 14, 1 / ((2 + t + k) ^ 2 - 1 / 4) ^ 2)) -
      (92 / 1000000 : ℝ) * (1 / ((2 - t) ^ 2 - 1 / 4) ^ 2 + 1 / ((2 + t) ^ 2 - 1 / 4) ^ 2) -
      (88 / 1000000 : ℝ) * (1 / ((2 - t + 1) ^ 2 - 1 / 4) ^ 2 + 1 / ((2 + t + 1) ^ 2 - 1 / 4) ^ 2) -
      (84 / 1000000 : ℝ) * (1 / ((2 - t + 2) ^ 2 - 1 / 4) ^ 2 + 1 / ((2 + t + 2) ^ 2 - 1 / 4) ^ 2) +
      102 / 10000000) *
      Real.cos (Real.pi * t) ^ 2 ≤
    (62783 / 500000000 : ℝ) + (12946223 / 1000000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 - (221083 / 40000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2 + (179119 / 100000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 := by
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by
    have ht1_le : t1q ≤ 1 / 2 := by
      dsimp [t1q]
      have h64 : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
      linarith
    simpa using Rat.cast_le (K := ℝ).mpr ht1_le
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by
    have : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
    simpa using Rat.cast_le (K := ℝ).mpr this
  have hA := smallSum_antitone 15 ((2 - t1q : ℚ) : ℝ) (2 - t) (by push_cast; linarith) (by push_cast; linarith)
  have hB := smallSum_antitone 14 ((2 + t0q : ℚ) : ℝ) (2 + t) (by push_cast; linarith) (by push_cast; linarith)
  rw [smallSum_cast] at hA hB
  set K3q : ℚ := (50761 / 1000000) * (smallSumQ 15 (2 - t1q) + smallSumQ 14 (2 + t0q)) -
    (92 / 1000000) * (fQ (2 - t0q) + fQ (2 + t1q)) - (88 / 1000000) * (fQ (2 - t0q + 1) + fQ (2 + t1q + 1)) -
    (84 / 1000000) * (fQ (2 - t0q + 2) + fQ (2 + t1q + 2)) + 102 / 10000000
  have hKle : (50761 / 1000000 : ℝ) *
      ((∑ k ∈ range 15, 1 / ((2 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 14, 1 / ((2 + t + k) ^ 2 - 1 / 4) ^ 2)) -
      (92 / 1000000 : ℝ) * (1 / ((2 - t) ^ 2 - 1 / 4) ^ 2 + 1 / ((2 + t) ^ 2 - 1 / 4) ^ 2) -
      (88 / 1000000 : ℝ) * (1 / ((2 - t + 1) ^ 2 - 1 / 4) ^ 2 + 1 / ((2 + t + 1) ^ 2 - 1 / 4) ^ 2) -
      (84 / 1000000 : ℝ) * (1 / ((2 - t + 2) ^ 2 - 1 / 4) ^ 2 + 1 / ((2 + t + 2) ^ 2 - 1 / 4) ^ 2) +
      102 / 10000000 ≤ (K3q : ℝ) := by
    have hf1 := inv_sq_quarter_anti (R := 2 - t) (x := ((2 - t0q : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf2 := inv_sq_quarter_anti (R := 2 + t) (x := ((2 + t1q : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf3 := inv_sq_quarter_anti (R := 2 - t + 1) (x := ((2 - t0q + 1 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf4 := inv_sq_quarter_anti (R := 2 + t + 1) (x := ((2 + t1q + 1 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf5 := inv_sq_quarter_anti (R := 2 - t + 2) (x := ((2 - t0q + 2 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf6 := inv_sq_quarter_anti (R := 2 + t + 2) (x := ((2 + t1q + 2 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    push_cast at hf1 hf2 hf3 hf4 hf5 hf6
    dsimp only [K3q, fQ]; push_cast; linarith
  have h1 : (K3q : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ≤
      (62783 / 500000000 : ℝ) + (12946223 / 1000000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) - (221083 / 40000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 2 + (179119 / 100000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.1
    dsimp only [U3c0Q, U3c1Q, U3c2Q, U3c3Q] at h; push_cast at h ⊢; exact h
  have h2 : (K3q : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ≤
      (62783 / 500000000 : ℝ) + (12946223 / 1000000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) - (221083 / 40000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (179119 / 100000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.1
    dsimp only [U3c0Q, U3c1Q, U3c2Q, U3c3Q] at h; push_cast at h ⊢; exact h
  have hq := concave_cubic_ge_lin (by norm_num : (0 : ℝ) ≤ 221083 / 40000000) (by norm_num : 3 * (179119 / 100000000 : ℝ) ≤ 221083 / 40000000)
    (by rw [Rat.cast_pow]; positivity) (chi_le_one512 j) hcs.1 hcs.2 h1 h2
  exact (mul_le_mul_of_nonneg_right hKle (sq_nonneg _)).trans hq

theorem box5_tight_c3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((50761 / 1000000 : ℝ) *
      ((∑ k ∈ range 14, 1 / ((3 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 13, 1 / ((3 + t + k) ^ 2 - 1 / 4) ^ 2)) -
      (92 / 1000000 : ℝ) * (1 / ((3 - t) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 + t) ^ 2 - 1 / 4) ^ 2) -
      (88 / 1000000 : ℝ) * (1 / ((3 - t + 1) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 + t + 1) ^ 2 - 1 / 4) ^ 2) -
      (84 / 1000000 : ℝ) * (1 / ((3 - t + 2) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 + t + 2) ^ 2 - 1 / 4) ^ 2) +
      102 / 10000000) *
      Real.cos (Real.pi * t) ^ 2 ≤
    (5831 / 1000000000 : ℝ) + (2418097 / 1000000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 - (471593 / 1000000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2 + (152569 / 1000000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 := by
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK512 j
  unfold subOK512 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by
    have ht1_le : t1q ≤ 1 / 2 := by
      dsimp [t1q]
      have h64 : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
      linarith
    simpa using Rat.cast_le (K := ℝ).mpr ht1_le
  have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by
    have : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
    simpa using Rat.cast_le (K := ℝ).mpr this
  have hA := smallSum_antitone 14 ((3 - t1q : ℚ) : ℝ) (3 - t) (by push_cast; linarith) (by push_cast; linarith)
  have hB := smallSum_antitone 13 ((3 + t0q : ℚ) : ℝ) (3 + t) (by push_cast; linarith) (by push_cast; linarith)
  rw [smallSum_cast] at hA hB
  set K5q : ℚ := (50761 / 1000000) * (smallSumQ 14 (3 - t1q) + smallSumQ 13 (3 + t0q)) -
    (92 / 1000000) * (fQ (3 - t0q) + fQ (3 + t1q)) - (88 / 1000000) * (fQ (3 - t0q + 1) + fQ (3 + t1q + 1)) -
    (84 / 1000000) * (fQ (3 - t0q + 2) + fQ (3 + t1q + 2)) + 102 / 10000000
  have hKle : (50761 / 1000000 : ℝ) *
      ((∑ k ∈ range 14, 1 / ((3 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 13, 1 / ((3 + t + k) ^ 2 - 1 / 4) ^ 2)) -
      (92 / 1000000 : ℝ) * (1 / ((3 - t) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 + t) ^ 2 - 1 / 4) ^ 2) -
      (88 / 1000000 : ℝ) * (1 / ((3 - t + 1) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 + t + 1) ^ 2 - 1 / 4) ^ 2) -
      (84 / 1000000 : ℝ) * (1 / ((3 - t + 2) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 + t + 2) ^ 2 - 1 / 4) ^ 2) +
      102 / 10000000 ≤ (K5q : ℝ) := by
    have hf1 := inv_sq_quarter_anti (R := 3 - t) (x := ((3 - t0q : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf2 := inv_sq_quarter_anti (R := 3 + t) (x := ((3 + t1q : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf3 := inv_sq_quarter_anti (R := 3 - t + 1) (x := ((3 - t0q + 1 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf4 := inv_sq_quarter_anti (R := 3 + t + 1) (x := ((3 + t1q + 1 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf5 := inv_sq_quarter_anti (R := 3 - t + 2) (x := ((3 - t0q + 2 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    have hf6 := inv_sq_quarter_anti (R := 3 + t + 2) (x := ((3 + t1q + 2 : ℚ) : ℝ)) (by linarith) (by push_cast; linarith)
    push_cast at hf1 hf2 hf3 hf4 hf5 hf6
    dsimp only [K5q, fQ]; push_cast; linarith
  have h1 : (K5q : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ≤
      (5831 / 1000000000 : ℝ) + (2418097 / 1000000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) - (471593 / 1000000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 2 + (152569 / 1000000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.2.1
    dsimp only [U5c0Q, U5c1Q, U5c2Q, U5c3Q] at h; push_cast at h ⊢; exact h
  have h2 : (K5q : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ≤
      (5831 / 1000000000 : ℝ) + (2418097 / 1000000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) - (471593 / 1000000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (152569 / 1000000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.2.2.1
    dsimp only [U5c0Q, U5c1Q, U5c2Q, U5c3Q] at h; push_cast at h ⊢; exact h
  have hq := concave_cubic_ge_lin (by norm_num : (0 : ℝ) ≤ 471593 / 1000000000) (by norm_num : 3 * (152569 / 1000000000 : ℝ) ≤ 471593 / 1000000000)
    (by rw [Rat.cast_pow]; positivity) (chi_le_one512 j) hcs.1 hcs.2 h1 h2
  exact (mul_le_mul_of_nonneg_right hKle (sq_nonneg _)).trans hq

theorem sine_neighbor_mass3_c3 (m : ℕ) (hm : 204 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    let c := Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
    1 - ((64233 / 500000000 : ℝ) + (12946223 / 1000000000 : ℝ) * c - (221083 / 40000000 : ℝ) * c ^ 2 + (179119 / 100000000 : ℝ) * c ^ 3) ≤
      sineNeighborMass m r 1 k := by
  classical
  dsimp only
  set β : ℝ := (k.val : ℝ) / r
  set x : ℝ := ((2 ^ m : ℕ) : ℝ) * β
  set σ : ℝ := x - round x
  have hσ := abs_le.mp (abs_sub_round x)
  have hcos_eq : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * |σ|) ^ 2 := by
    rw [mul_assoc]; exact cos_sq_eq_abs_round x
  have hstep :
      1 - ((64233 / 500000000 : ℝ) + (12946223 / 1000000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 - (221083 / 40000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 2 + (179119 / 100000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 3) ≤
      ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 := by
    by_cases hs : 0 ≤ σ
    · have hcirc := sine_circular_mass_two_tight m hm β (2 - σ) (2 + σ) 15 14
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
        (by linarith) (by linarith)
      have hbox := box3_tight_c3 σ hs hσ.2
      rw [hcos_eq, abs_of_nonneg hs] at hcirc ⊢
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      linarith
    · have hcirc := sine_circular_mass_two_tight m hm β (2 - σ) (2 + σ) 14 15
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
        (by linarith) (by linarith)
      have hbox := box3_tight_c3 (-σ) (by linarith) (by linarith)
      rw [hcos_eq, abs_of_neg (lt_of_not_ge hs)] at hcirc ⊢
      have he1 : 2 - -σ = 2 + σ := by ring
      have he2 : 2 + -σ = 2 - σ := by ring
      rw [he1, he2, add_comm (∑ j ∈ range 15, 1 / ((2 + σ + ↑j) ^ 2 - 1 / 4) ^ 2)] at hbox
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      linarith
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
    1 - ((8731 / 1000000000 : ℝ) + (2418097 / 1000000000 : ℝ) * c - (471593 / 1000000000 : ℝ) * c ^ 2 + (152569 / 1000000000 : ℝ) * c ^ 3) ≤
      sineNeighborMass m r 2 k := by
  classical
  dsimp only
  set β : ℝ := (k.val : ℝ) / r
  set x : ℝ := ((2 ^ m : ℕ) : ℝ) * β
  set σ : ℝ := x - round x
  have hσ := abs_le.mp (abs_sub_round x)
  have hcos_eq : Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 = Real.cos (Real.pi * |σ|) ^ 2 := by
    rw [mul_assoc]; exact cos_sq_eq_abs_round x
  have hstep :
      1 - ((8731 / 1000000000 : ℝ) + (2418097 / 1000000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 - (471593 / 1000000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 2 + (152569 / 1000000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 3) ≤
      ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 := by
    by_cases hs : 0 ≤ σ
    · have hcirc := sine_circular_mass_two_tight m hm β (3 - σ) (3 + σ) 14 13
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
        (by linarith) (by linarith)
      have hbox := box5_tight_c3 σ hs hσ.2
      rw [hcos_eq, abs_of_nonneg hs] at hcirc ⊢
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      linarith
    · have hcirc := sine_circular_mass_two_tight m hm β (3 - σ) (3 + σ) 13 14
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
        (by linarith) (by linarith)
      have hbox := box5_tight_c3 (-σ) (by linarith) (by linarith)
      rw [hcos_eq, abs_of_neg (lt_of_not_ge hs)] at hcirc ⊢
      have he1 : 3 - -σ = 3 + σ := by ring
      have he2 : 3 + -σ = 3 - σ := by ring
      rw [he1, he2, add_comm (∑ j ∈ range 14, 1 / ((3 + σ + ↑j) ^ 2 - 1 / 4) ^ 2)] at hbox
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      linarith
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
  set u₀ : ℂ := (-Complex.I) * eigenvalue (-(N : ℝ) * δ / 2)
  have hu₀ : Complex.normSq u₀ = 1 := by
    simp only [u₀, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, eigenvalue_normSq, mul_one]
  have hre_le : (u₀ * sinePhaseAmplitude m β a).re ^ 2 ≤ Complex.normSq (sinePhaseAmplitude m β a) := by
    have hns : Complex.normSq (u₀ * sinePhaseAmplitude m β a) = Complex.normSq (sinePhaseAmplitude m β a) := by
      rw [Complex.normSq_mul, hu₀, one_mul]
    rw [← hns, Complex.normSq_apply, ← sq]
    nlinarith [sq_nonneg (u₀ * sinePhaseAmplitude m β a).im]
  have hre_expr : (u₀ * sinePhaseAmplitude m β a).re =
      (N : ℝ)⁻¹ * ∑ x ∈ range N,
        Real.sqrt 2 * Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) *
          Real.cos (2 * Real.pi * t * ((x : ℝ) / N - 1 / 2)) := by
    have hmul : u₀ * sinePhaseAmplitude m β a =
        ((N : ℝ)⁻¹ : ℂ) * ∑ x ∈ range N,
          (((Real.sqrt 2 * Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) : ℝ) : ℂ) *
            eigenvalue (δ * ((x : ℝ) - (N : ℝ) / 2))) := by
      unfold sinePhaseAmplitude
      change u₀ * (((N : ℕ) : ℂ)⁻¹ * ∑ x ∈ range N, sineWeight 10 (x / B) * eigenvalue (β - (a : ℝ) / N) ^ x) = _
      rw [← mul_assoc, mul_comm u₀ ((N : ℕ) : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
      simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      apply Finset.sum_congr rfl; intro x _
      rw [hω_eq, sineWeight_eq_sin, eigenvalue_pow_eq_eigenvalue_mul]
      have harg10 : Real.pi * ((x / B : ℕ) : ℝ) / (2 : ℝ) ^ 10 = Real.pi * ((x / B : ℕ) : ℝ) / 1024 := by
        norm_num
      rw [harg10]
      have heig : eigenvalue (-(N : ℝ) * δ / 2) * eigenvalue ((x : ℝ) * δ) =
          eigenvalue (δ * ((x : ℝ) - (N : ℝ) / 2)) := by
        unfold eigenvalue
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      dsimp only [u₀]
      have hI2 : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_sq]
      calc (-Complex.I) * eigenvalue (-(N : ℝ) * δ / 2) *
            (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I * ((Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) : ℝ) : ℂ) *
              eigenvalue ((x : ℝ) * δ))
          = ((-Complex.I) * Complex.I) *
              (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) : ℝ) : ℂ)) *
              (eigenvalue (-(N : ℝ) * δ / 2) * eigenvalue ((x : ℝ) * δ)) := by ring
        _ = _ := by rw [hI2, one_mul, heig, Complex.ofReal_mul]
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
    dsimp [t1q]
    have h64 : ((j.val + 1 : ℕ) : ℚ) ≤ 512 := by exact_mod_cast j.isLt
    linarith
  have ht1R_nn : (0 : ℝ) ≤ (t1q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_nn
  have ht1R_le : (t1q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht1q_le
  have ht_le_t1 : t ≤ (t1q : ℝ) := hjt1
  have hre_ge_t1 : (N : ℝ)⁻¹ * ∑ x ∈ range N,
      Real.sqrt 2 * Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) *
        Real.cos (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)) ≤
      (u₀ * sinePhaseAmplitude m β a).re := by
    rw [hre_expr]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro x hx
    have hxlt : (x : ℝ) < N := by exact_mod_cast mem_range.mp hx
    have hdivlt : x / B < 1024 := by
      have hxN := mem_range.mp hx; rw [hNB] at hxN
      exact (Nat.div_lt_iff_lt_mul hBpos).mpr (by linarith)
    have hsin_nn : 0 ≤ Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have : ((x / B : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast hdivlt.le
      nlinarith [Real.pi_pos]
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
        Real.sqrt 2 * Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) *
          Real.cos (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2)) := by
    have hreidx :
        (∑ x ∈ range N,
          Real.sqrt 2 * Real.sin (Real.pi * ((x / B : ℕ) : ℝ) / 1024) *
            Real.cos (2 * Real.pi * (t1q : ℝ) * ((x : ℝ) / N - 1 / 2))) =
        ∑ u ∈ range 1024, ∑ k0 ∈ range B,
          Real.sqrt 2 * Real.sin (Real.pi * (((u * B + k0) / B : ℕ) : ℝ) / 1024) *
            Real.cos (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2)) := by
      rw [congrArg range hNB]; exact range_mul_sum 1024 B _
    rw [hreidx]
    have hinner (u : ℕ) (hu : u ∈ range 1024) :
        (B : ℝ) * (Real.sqrt 2 * Real.sin (Real.pi * (u : ℝ) / 1024) *
          (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024)) ≤
        ∑ k0 ∈ range B,
          Real.sqrt 2 * Real.sin (Real.pi * (((u * B + k0) / B : ℕ) : ℝ) / 1024) *
            Real.cos (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2)) := by
      have hult : u < 1024 := mem_range.mp hu
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (u : ℝ) / 1024) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have : (u : ℝ) ≤ 1024 := by exact_mod_cast hult.le
        nlinarith [Real.pi_pos]
      have hterm (k0 : ℕ) (hk0 : k0 ∈ range B) :
          Real.sqrt 2 * Real.sin (Real.pi * (u : ℝ) / 1024) *
            (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024) ≤
          Real.sqrt 2 * Real.sin (Real.pi * (((u * B + k0) / B : ℕ) : ℝ) / 1024) *
            Real.cos (2 * Real.pi * (t1q : ℝ) * (((u * B + k0 : ℕ) : ℝ) / N - 1 / 2)) := by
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
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith [(abs_le.mp hlip).1]
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hsum1 := Finset.sum_le_sum hinner
    rw [← Finset.mul_sum] at hsum1
    have hscale := mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hNR.le)
    have hcancel : (N : ℝ)⁻¹ * ((B : ℝ) * ∑ u ∈ range 1024,
        Real.sqrt 2 * Real.sin (Real.pi * (u : ℝ) / 1024) *
          (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024)) =
        (Real.sqrt 2 / 1024) * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
          Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) -
        Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ)) * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) / 1048576 := by
      have hdist : ∑ u ∈ range 1024,
          Real.sqrt 2 * Real.sin (Real.pi * (u : ℝ) / 1024) *
            (Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) - 2 * Real.pi * (t1q : ℝ) / 1024) =
          Real.sqrt 2 * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
            Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) -
          Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ) / 1024) *
            (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [hdist, hNBR]
      generalize (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
        Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2))) = S1
      generalize (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) = S2
      field_simp [hBR.ne']; ring
    rw [hcancel] at hscale
    refine le_trans ?_ hscale
    have hsq2_lo : ((sqrt2LoQ : ℚ) : ℝ) ≤ Real.sqrt 2 := by
      unfold sqrt2LoQ; push_cast
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq2_hi : Real.sqrt 2 ≤ 15 / 10 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpi_hi : Real.pi ≤ ((piHiQ : ℚ) : ℝ) := by
      unfold piHiQ; push_cast; linarith [Real.pi_lt_d6]
    have hsum_sin := sum_sin_1024_le
    have hsum_sin_nn : 0 ≤ ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) :=
      Finset.sum_nonneg (fun u hu => Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by have : (u : ℝ) ≤ 1024 := by exact_mod_cast (mem_range.mp hu).le
            nlinarith [Real.pi_pos]))
    unfold reLoQ
    split_ifs with hhalf
    · have ht1_half : (t1q : ℝ) = 1 / 2 := by simpa using congrArg (Rat.cast (K := ℝ)) hhalf
      have hcos_sin : ∀ u ∈ range 1024,
          Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) =
            Real.sin (Real.pi * (u : ℝ) / 1024) := by
        intro u _
        rw [ht1_half, show 2 * Real.pi * (1 / 2 : ℝ) * ((u : ℝ) / 1024 - 1 / 2) =
          Real.pi * (u : ℝ) / 1024 - Real.pi / 2 by ring,
          Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hsin2 : ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) ^ 2 = 512 := by
        have h := sineWeight_sum_normSq
        have hterm : ∀ u ∈ range 1024, Complex.normSq (sineWeight 10 u) =
            2 * Real.sin (Real.pi * (u : ℝ) / 1024) ^ 2 := fun u _ => by
          rw [sineWeight_normSq]; norm_num
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h; linarith
      have heq_main : ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) *
          Real.cos (2 * Real.pi * (t1q : ℝ) * ((u : ℝ) / 1024 - 1 / 2)) = 512 := by
        rw [Finset.sum_congr rfl (fun u hu => by rw [hcos_sin u hu, ← sq]), hsin2]
      rw [heq_main, ht1_half]
      have hterm2 : Real.pi * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) / 1048576 ≤
          ((piHiQ : ℚ) : ℝ) * (652 / 1048576) := by
        have h1 : Real.pi * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) ≤
            ((piHiQ : ℚ) : ℝ) * 652 := mul_le_mul hpi_hi hsum_sin hsum_sin_nn (by unfold piHiQ; push_cast; positivity)
        linarith
      have hbracket_nn : 0 ≤ (1 / 2 : ℝ) - ((piHiQ : ℚ) : ℝ) * (652 / 1048576) := by
        unfold piHiQ; push_cast; norm_num
      have hfact : Real.sqrt 2 / 1024 * 512 -
          Real.sqrt 2 * (2 * Real.pi * (1 / 2)) * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) / 1048576 =
          Real.sqrt 2 * (1 / 2 - Real.pi * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) / 1048576) := by ring
      rw [hfact]; push_cast
      exact mul_le_mul hsq2_lo (by linarith) hbracket_nn (Real.sqrt_nonneg 2)
    · have ht1_lt : (t1q : ℝ) < 1 / 2 := lt_of_le_of_ne ht1R_le (by
        intro h; apply hhalf; exact Rat.cast_injective (α := ℝ) (by simpa using h))
      have hmain := sum_sin_cos_1024_ge (t1q : ℝ) ht1R_nn ht1_lt
      have hcos_lb := cosLoQ_le_cos t1q ht1q_nn ht1q_le
      have hcos_nn : 0 ≤ ((cosLoQ t1q : ℚ) : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hj.1
      have h1m4_pos : 0 < 1 - 4 * (t1q : ℝ) ^ 2 := by nlinarith
      have hcoef : (2 * ((sqrt2LoQ : ℚ) : ℝ) / ((piHiQ : ℚ) : ℝ)) * ((cosLoQ t1q : ℚ) : ℝ) / (1 - 4 * (t1q : ℝ) ^ 2) ≤
          (Real.sqrt 2 / 1024) * ((2048 / Real.pi) * Real.cos (Real.pi * (t1q : ℝ)) / (1 - 4 * (t1q : ℝ) ^ 2)) := by
        have h1 : 2 * ((sqrt2LoQ : ℚ) : ℝ) / ((piHiQ : ℚ) : ℝ) ≤ 2 * Real.sqrt 2 / Real.pi := by
          have hnum : 2 * ((sqrt2LoQ : ℚ) : ℝ) ≤ 2 * Real.sqrt 2 := by linarith
          exact (div_le_div_of_nonneg_right hnum (by unfold piHiQ; push_cast; positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) Real.pi_pos hpi_hi)
        have h2 : (2 * ((sqrt2LoQ : ℚ) : ℝ) / ((piHiQ : ℚ) : ℝ)) * ((cosLoQ t1q : ℚ) : ℝ) ≤
            (2 * Real.sqrt 2 / Real.pi) * Real.cos (Real.pi * (t1q : ℝ)) :=
          mul_le_mul h1 hcos_lb hcos_nn (by positivity)
        have h3 := div_le_div_of_nonneg_right h2 h1m4_pos.le
        exact h3.trans_eq (by ring)
      have herr1 : (Real.sqrt 2 / 1024) * (Real.pi / 4096) ≤ (15 / 10 : ℝ) * ((piHiQ : ℚ) : ℝ) / 4194304 := by
        have h1 : Real.sqrt 2 * Real.pi ≤ (15 / 10 : ℝ) * ((piHiQ : ℚ) : ℝ) :=
          mul_le_mul hsq2_hi hpi_hi Real.pi_pos.le (by norm_num)
        linarith
      have herr2 : Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ)) * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) / 1048576 ≤
          (15 / 10 : ℝ) * (2 * ((piHiQ : ℚ) : ℝ) * (t1q : ℝ)) * (652 / 1048576) := by
        have h1 : Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ)) ≤ (15 / 10 : ℝ) * (2 * ((piHiQ : ℚ) : ℝ) * (t1q : ℝ)) :=
          mul_le_mul hsq2_hi (by nlinarith) (by positivity) (by norm_num)
        have h2 : Real.sqrt 2 * (2 * Real.pi * (t1q : ℝ)) * (∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024)) ≤
            (15 / 10 : ℝ) * (2 * ((piHiQ : ℚ) : ℝ) * (t1q : ℝ)) * 652 :=
          mul_le_mul h1 hsum_sin hsum_sin_nn (by unfold piHiQ; push_cast; positivity)
        linarith
      have hscale_m := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 1024)
      push_cast; linarith
  have hrlo_nn : (0 : ℝ) ≤ ((reLoQ t1q : ℚ) : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr hj.2.2.1
  have hsq : ((reLoQ t1q : ℚ) : ℝ) ^ 2 ≤ (u₀ * sinePhaseAmplitude m β a).re ^ 2 :=
    pow_le_pow_left₀ hrlo_nn (hre_t1_ge.trans hre_ge_t1) 2
  have hchi_le1 : (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ≤ 1 := by
    have h1 : ((cosHiQ t0q : ℚ) : ℝ) ≤ 1 := by simpa using Rat.cast_le (K := ℝ).mpr hj.2.1
    have ht0q_nn : (0 : ℚ) ≤ t0q := by dsimp [t0q]; positivity
    have ht0q_le : t0q ≤ 1 / 2 := by
      dsimp [t0q]
      have h64 : (j.val : ℚ) ≤ 512 := by exact_mod_cast j.isLt.le
      linarith
    have ht0R_nn : (0 : ℝ) ≤ (t0q : ℝ) := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_nn
    have ht0R_le : (t0q : ℝ) ≤ 1 / 2 := by simpa using Rat.cast_le (K := ℝ).mpr ht0q_le
    have h0 : 0 ≤ Real.cos (Real.pi * (t0q : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have h2 : 0 ≤ ((cosHiQ t0q : ℚ) : ℝ) := h0.trans (cos_le_cosHiQ t0q ht0q_nn ht0q_le)
    rw [Rat.cast_pow]; nlinarith
  refine ⟨j, ?_, hchi_le1, hsq.trans hre_le⟩
  rw [hcos_eq]; exact hcs.2


/-! ### Degree-10 lower bound for the peak-bin mass (512-cell certificate + Bernstein monotonicity).
The names `L6*` are kept from the earlier degree-6 version. -/
def L6Q (c : ℚ) : ℚ := (9921541 / 20000000 : ℚ) + (2253885671 / 1000000000 : ℚ) * c + (-25204234669 / 1000000000 : ℚ) * c ^ 2 + (192205332907 / 1000000000 : ℚ) * c ^ 3 + (-178167877949 / 200000000 : ℚ) * c ^ 4 + (2595035268157 / 1000000000 : ℚ) * c ^ 5 + (-2428273476951 / 500000000 : ℚ) * c ^ 6 + (2914696500503 / 500000000 : ℚ) * c ^ 7 + (-271039008237 / 62500000 : ℚ) * c ^ 8 + (113751278939 / 62500000 : ℚ) * c ^ 9 + (-329379207081 / 1000000000 : ℚ) * c ^ 10
def L6R (c : ℝ) : ℝ := (9921541 / 20000000 : ℝ) + (2253885671 / 1000000000 : ℝ) * c + (-25204234669 / 1000000000 : ℝ) * c ^ 2 + (192205332907 / 1000000000 : ℝ) * c ^ 3 + (-178167877949 / 200000000 : ℝ) * c ^ 4 + (2595035268157 / 1000000000 : ℝ) * c ^ 5 + (-2428273476951 / 500000000 : ℝ) * c ^ 6 + (2914696500503 / 500000000 : ℝ) * c ^ 7 + (-271039008237 / 62500000 : ℝ) * c ^ 8 + (113751278939 / 62500000 : ℝ) * c ^ 9 + (-329379207081 / 1000000000 : ℝ) * c ^ 10
def L6D (c : ℝ) : ℝ := (2253885671 / 1000000000 : ℝ) + (-25204234669 / 500000000 : ℝ) * c + (576615998721 / 1000000000 : ℝ) * c ^ 2 + (-178167877949 / 50000000 : ℝ) * c ^ 3 + (2595035268157 / 200000000 : ℝ) * c ^ 4 + (-7284820430853 / 250000000 : ℝ) * c ^ 5 + (20402875503521 / 500000000 : ℝ) * c ^ 6 + (-271039008237 / 7812500 : ℝ) * c ^ 7 + (1023761510451 / 62500000 : ℝ) * c ^ 8 + (-329379207081 / 100000000 : ℝ) * c ^ 9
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
  have h := ((((((((((hasDerivAt_const x (9921541 / 20000000 : ℝ)).add ((hasDerivAt_id x).const_mul (2253885671 / 1000000000 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-25204234669 / 1000000000 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (192205332907 / 1000000000 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-178167877949 / 200000000 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (2595035268157 / 1000000000 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-2428273476951 / 500000000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (2914696500503 / 500000000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (-271039008237 / 62500000 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul (113751278939 / 62500000 : ℝ))).add ((hasDerivAt_pow 10 x).const_mul (-329379207081 / 1000000000 : ℝ))
  have hf : L6R = fun y => (9921541 / 20000000 : ℝ) + (2253885671 / 1000000000 : ℝ) * id y + (-25204234669 / 1000000000 : ℝ) * y ^ 2 + (192205332907 / 1000000000 : ℝ) * y ^ 3 + (-178167877949 / 200000000 : ℝ) * y ^ 4 + (2595035268157 / 1000000000 : ℝ) * y ^ 5 + (-2428273476951 / 500000000 : ℝ) * y ^ 6 + (2914696500503 / 500000000 : ℝ) * y ^ 7 + (-271039008237 / 62500000 : ℝ) * y ^ 8 + (113751278939 / 62500000 : ℝ) * y ^ 9 + (-329379207081 / 1000000000 : ℝ) * y ^ 10 := by
    funext y; unfold L6R; simp only [id]
  rw [hf]
  convert h using 1
  unfold L6D; simp only [id, Nat.cast_ofNat]; ring

theorem L6D_nonneg (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ L6D c := by
  by_cases hc0 : c ≤ 1 / 3
  · have hu : 0 ≤ (3 * c) := by linarith
    have hv : 0 ≤ (1 - 3 * c) := by linarith
    have he : L6D c = (2253885671 / 1000000000 : ℝ) * (3 * c) ^ 0 * (1 - 3 * c) ^ 9 + (10446443779 / 3000000000 : ℝ) * (3 * c) ^ 1 * (1 - 3 * c) ^ 8 + (10785743557 / 1000000000 : ℝ) * (3 * c) ^ 2 * (1 - 3 * c) ^ 7 + (954456842813 / 27000000000 : ℝ) * (3 * c) ^ 3 * (1 - 3 * c) ^ 6 + (575089444573 / 10125000000 : ℝ) * (3 * c) ^ 4 * (1 - 3 * c) ^ 5 + (2088443674271 / 40500000000 : ℝ) * (3 * c) ^ 5 * (1 - 3 * c) ^ 4 + (4290801543887 / 145800000000 : ℝ) * (3 * c) ^ 6 * (1 - 3 * c) ^ 3 + (7947474263741 / 729000000000 : ℝ) * (3 * c) ^ 7 * (1 - 3 * c) ^ 2 + (597064105571 / 243000000000 : ℝ) * (3 * c) ^ 8 * (1 - 3 * c) ^ 1 + (1685308129471 / 6561000000000 : ℝ) * (3 * c) ^ 9 * (1 - 3 * c) ^ 0 := by unfold L6D; ring
    rw [he]
    have t0 : 0 ≤ (2253885671 / 1000000000 : ℝ) * (3 * c) ^ 0 * (1 - 3 * c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
    have t1 : 0 ≤ (10446443779 / 3000000000 : ℝ) * (3 * c) ^ 1 * (1 - 3 * c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
    have t2 : 0 ≤ (10785743557 / 1000000000 : ℝ) * (3 * c) ^ 2 * (1 - 3 * c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
    have t3 : 0 ≤ (954456842813 / 27000000000 : ℝ) * (3 * c) ^ 3 * (1 - 3 * c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
    have t4 : 0 ≤ (575089444573 / 10125000000 : ℝ) * (3 * c) ^ 4 * (1 - 3 * c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
    have t5 : 0 ≤ (2088443674271 / 40500000000 : ℝ) * (3 * c) ^ 5 * (1 - 3 * c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
    have t6 : 0 ≤ (4290801543887 / 145800000000 : ℝ) * (3 * c) ^ 6 * (1 - 3 * c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
    have t7 : 0 ≤ (7947474263741 / 729000000000 : ℝ) * (3 * c) ^ 7 * (1 - 3 * c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
    have t8 : 0 ≤ (597064105571 / 243000000000 : ℝ) * (3 * c) ^ 8 * (1 - 3 * c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
    have t9 : 0 ≤ (1685308129471 / 6561000000000 : ℝ) * (3 * c) ^ 9 * (1 - 3 * c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
    linarith
  · by_cases hc1 : c ≤ 2 / 3
    · have hu : 0 ≤ (3 * c - 1) := by linarith
      have hv : 0 ≤ (2 - 3 * c) := by linarith
      have he : L6D c = (1685308129471 / 6561000000000 : ℝ) * (3 * c - 1) ^ 0 * (2 - 3 * c) ^ 9 + (1579423942229 / 729000000000 : ℝ) * (3 * c - 1) ^ 1 * (2 - 3 * c) ^ 8 + (2084442422623 / 243000000000 : ℝ) * (3 * c - 1) ^ 2 * (2 - 3 * c) ^ 7 + (45100298504753 / 2187000000000 : ℝ) * (3 * c - 1) ^ 3 * (2 - 3 * c) ^ 6 + (11393297385991 / 364500000000 : ℝ) * (3 * c - 1) ^ 4 * (2 - 3 * c) ^ 5 + (893683305223 / 30375000000 : ℝ) * (3 * c - 1) ^ 5 * (2 - 3 * c) ^ 4 + (39050111590093 / 2187000000000 : ℝ) * (3 * c - 1) ^ 6 * (2 - 3 * c) ^ 3 + (5165515519757 / 729000000000 : ℝ) * (3 * c - 1) ^ 7 * (2 - 3 * c) ^ 2 + (137891356273 / 81000000000 : ℝ) * (3 * c - 1) ^ 8 * (2 - 3 * c) ^ 1 + (1225265825951 / 6561000000000 : ℝ) * (3 * c - 1) ^ 9 * (2 - 3 * c) ^ 0 := by unfold L6D; ring
      rw [he]
      have t0 : 0 ≤ (1685308129471 / 6561000000000 : ℝ) * (3 * c - 1) ^ 0 * (2 - 3 * c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
      have t1 : 0 ≤ (1579423942229 / 729000000000 : ℝ) * (3 * c - 1) ^ 1 * (2 - 3 * c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
      have t2 : 0 ≤ (2084442422623 / 243000000000 : ℝ) * (3 * c - 1) ^ 2 * (2 - 3 * c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
      have t3 : 0 ≤ (45100298504753 / 2187000000000 : ℝ) * (3 * c - 1) ^ 3 * (2 - 3 * c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
      have t4 : 0 ≤ (11393297385991 / 364500000000 : ℝ) * (3 * c - 1) ^ 4 * (2 - 3 * c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
      have t5 : 0 ≤ (893683305223 / 30375000000 : ℝ) * (3 * c - 1) ^ 5 * (2 - 3 * c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
      have t6 : 0 ≤ (39050111590093 / 2187000000000 : ℝ) * (3 * c - 1) ^ 6 * (2 - 3 * c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
      have t7 : 0 ≤ (5165515519757 / 729000000000 : ℝ) * (3 * c - 1) ^ 7 * (2 - 3 * c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
      have t8 : 0 ≤ (137891356273 / 81000000000 : ℝ) * (3 * c - 1) ^ 8 * (2 - 3 * c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
      have t9 : 0 ≤ (1225265825951 / 6561000000000 : ℝ) * (3 * c - 1) ^ 9 * (2 - 3 * c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
      linarith
    · have hu : 0 ≤ (3 * c - 2) := by linarith
      have hv : 0 ≤ (3 - 3 * c) := by linarith
      have he : L6D c = (1225265825951 / 6561000000000 : ℝ) * (3 * c - 2) ^ 0 * (3 - 3 * c) ^ 9 + (241901889089 / 145800000000 : ℝ) * (3 * c - 2) ^ 1 * (3 - 3 * c) ^ 8 + (4913413431661 / 729000000000 : ℝ) * (3 * c - 2) ^ 2 * (3 - 3 * c) ^ 7 + (11792541294391 / 729000000000 : ℝ) * (3 * c - 2) ^ 3 * (3 - 3 * c) ^ 6 + (244900738123 / 10125000000 : ℝ) * (3 * c - 2) ^ 4 * (3 - 3 * c) ^ 5 + (889651722547 / 40500000000 : ℝ) * (3 * c - 2) ^ 5 * (3 - 3 * c) ^ 4 + (21414930031 / 1800000000 : ℝ) * (3 * c - 2) ^ 6 * (3 - 3 * c) ^ 3 + (4914612109 / 1000000000 : ℝ) * (3 * c - 2) ^ 7 * (3 - 3 * c) ^ 2 + (2021049837 / 1000000000 : ℝ) * (3 * c - 2) ^ 8 * (3 - 3 * c) ^ 1 + (148522559 / 1000000000 : ℝ) * (3 * c - 2) ^ 9 * (3 - 3 * c) ^ 0 := by unfold L6D; ring
      rw [he]
      have t0 : 0 ≤ (1225265825951 / 6561000000000 : ℝ) * (3 * c - 2) ^ 0 * (3 - 3 * c) ^ 9 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 0)) (pow_nonneg hv 9)
      have t1 : 0 ≤ (241901889089 / 145800000000 : ℝ) * (3 * c - 2) ^ 1 * (3 - 3 * c) ^ 8 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 1)) (pow_nonneg hv 8)
      have t2 : 0 ≤ (4913413431661 / 729000000000 : ℝ) * (3 * c - 2) ^ 2 * (3 - 3 * c) ^ 7 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 2)) (pow_nonneg hv 7)
      have t3 : 0 ≤ (11792541294391 / 729000000000 : ℝ) * (3 * c - 2) ^ 3 * (3 - 3 * c) ^ 6 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 3)) (pow_nonneg hv 6)
      have t4 : 0 ≤ (244900738123 / 10125000000 : ℝ) * (3 * c - 2) ^ 4 * (3 - 3 * c) ^ 5 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 4)) (pow_nonneg hv 5)
      have t5 : 0 ≤ (889651722547 / 40500000000 : ℝ) * (3 * c - 2) ^ 5 * (3 - 3 * c) ^ 4 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 5)) (pow_nonneg hv 4)
      have t6 : 0 ≤ (21414930031 / 1800000000 : ℝ) * (3 * c - 2) ^ 6 * (3 - 3 * c) ^ 3 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 6)) (pow_nonneg hv 3)
      have t7 : 0 ≤ (4914612109 / 1000000000 : ℝ) * (3 * c - 2) ^ 7 * (3 - 3 * c) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 7)) (pow_nonneg hv 2)
      have t8 : 0 ≤ (2021049837 / 1000000000 : ℝ) * (3 * c - 2) ^ 8 * (3 - 3 * c) ^ 1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 8)) (pow_nonneg hv 1)
      have t9 : 0 ≤ (148522559 / 1000000000 : ℝ) * (3 * c - 2) ^ 9 * (3 - 3 * c) ^ 0 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu 9)) (pow_nonneg hv 0)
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
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

theorem L6R_range (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ L6R c ∧ L6R c ≤ 1 := by
  have hm0 := L6R_mono (le_refl 0) h0 h1
  have hm1 := L6R_mono h0 h1 (le_refl 1)
  have e0 : L6R 0 = (9921541 / 20000000 : ℝ) := by unfold L6R; norm_num
  have e1 : L6R 1 = (405055313 / 500000000 : ℝ) := by unfold L6R; norm_num
  constructor
  · rw [e0] at hm0; linarith
  · rw [e1] at hm1; norm_num at hm1; linarith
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

set_option maxHeartbeats 1000000 in
/-- Lower bound for a single neighbour at distance `φ ∈ [5/2, 7/2]`. -/
theorem sinePhaseAmplitude_lower_far (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 5 / 2 ≤ φ) (hhi : φ ≤ 7 / 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    (50650 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2 ≤
      Complex.normSq (sinePhaseAmplitude M β a) := by
  rw [sinePhaseAmplitude_closed_form M hM β a φ (by linarith) (by linarith) hφ]
  set N := (2 ^ M : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  set X := Real.cos (Real.pi * (N : ℝ) * β) ^ 2
  have hX : 0 ≤ X := sq_nonneg _
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hφ0 : 0 < φ := by linarith
  -- numerator sines
  set x1 := Real.pi / 1024
  set x2 := Real.pi * φ / 1024
  have hx1 : 0 < x1 := by positivity
  have hx2 : 0 < x2 := by positivity
  have hx2le : x2 ≤ 11 / 1000 := by
    have : Real.pi * φ ≤ (3141593 / 1000000) * (7 / 2) := by nlinarith
    dsimp only [x2]; linarith
  have hx1le : x1 ≤ 11 / 1000 := by dsimp only [x1]; linarith
  have hs1 : x1 * (99997 / 100000) ≤ Real.sin x1 := by
    have h := sin_ge_sub_cube hx1.le
    nlinarith [sq_nonneg x1, mul_pos hx1 hx1]
  have hs2 : x2 * (99997 / 100000) ≤ Real.sin x2 := by
    have h := sin_ge_sub_cube hx2.le
    nlinarith [sq_nonneg x2, mul_pos hx2 hx2]
  -- denominator sines
  have hsN : Real.sin (Real.pi * φ / N) ≤ Real.pi * φ / N := Real.sin_le (by positivity)
  have hsN0 : 0 < Real.sin (Real.pi * φ / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have h1 : φ / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by nlinarith)
      have h2 : Real.pi * φ / N = Real.pi * (φ / N) := by ring
      nlinarith [Real.pi_pos])
  have hNs : (N : ℝ) * Real.sin (Real.pi * φ / N) ≤ Real.pi * φ := by
    have := mul_le_mul_of_nonneg_left hsN hNR.le
    rwa [mul_div_cancel₀ _ hNR.ne'] at this
  set yp := Real.pi * (φ + 1 / 2) / 1024
  set ym := Real.pi * (φ - 1 / 2) / 1024
  have hyp : 0 < yp := by positivity
  have hym : 0 < ym := by dsimp only [ym]; have : 0 < φ - 1 / 2 := by linarith
                          positivity
  have hsp : Real.sin yp ≤ yp := Real.sin_le hyp.le
  have hsm : Real.sin ym ≤ ym := Real.sin_le hym.le
  have hsp0 : 0 < Real.sin yp := Real.sin_pos_of_pos_of_lt_pi hyp (by dsimp only [yp]; nlinarith [Real.pi_pos])
  have hsm0 : 0 < Real.sin ym := Real.sin_pos_of_pos_of_lt_pi hym (by dsimp only [ym]; nlinarith [Real.pi_pos])
  -- assemble: num ≥ X * (x1 c)^2 (x2 c)^2, den ≤ 2 (π φ)^2 yp^2 ym^2
  have hnum : X * (x1 * (99997 / 100000)) ^ 2 * (x2 * (99997 / 100000)) ^ 2 ≤
      X * Real.sin x1 ^ 2 * Real.sin x2 ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hs1 2
    have h2 := pow_le_pow_left₀ (by positivity) hs2 2
    have h12 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hX
    calc X * (x1 * (99997 / 100000)) ^ 2 * (x2 * (99997 / 100000)) ^ 2
        = X * ((x1 * (99997 / 100000)) ^ 2 * (x2 * (99997 / 100000)) ^ 2) := by ring
      _ ≤ X * (Real.sin x1 ^ 2 * Real.sin x2 ^ 2) := h12
      _ = X * Real.sin x1 ^ 2 * Real.sin x2 ^ 2 := by ring
  have hden : 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 * Real.sin yp ^ 2 * Real.sin ym ^ 2 ≤
      2 * (Real.pi * φ) ^ 2 * yp ^ 2 * ym ^ 2 := by
    have h1 : ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 ≤ (Real.pi * φ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hNs 2
    have h2 := pow_le_pow_left₀ hsp0.le hsp 2
    have h3 := pow_le_pow_left₀ hsm0.le hsm 2
    have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h123 (by norm_num : (0:ℝ) ≤ 2)
    calc 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 * Real.sin yp ^ 2 * Real.sin ym ^ 2
        = 2 * (((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 * Real.sin yp ^ 2 * Real.sin ym ^ 2) := by ring
      _ ≤ 2 * ((Real.pi * φ) ^ 2 * yp ^ 2 * ym ^ 2) := h4
      _ = _ := by ring
  have hden_pos : 0 < 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 * Real.sin yp ^ 2 * Real.sin ym ^ 2 := by
    positivity
  have hD'pos : 0 < 2 * (Real.pi * φ) ^ 2 * yp ^ 2 * ym ^ 2 := by positivity
  have hstep : X * (x1 * (99997 / 100000)) ^ 2 * (x2 * (99997 / 100000)) ^ 2 /
      (2 * (Real.pi * φ) ^ 2 * yp ^ 2 * ym ^ 2) ≤
      X * Real.sin x1 ^ 2 * Real.sin x2 ^ 2 /
      (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 * Real.sin yp ^ 2 * Real.sin ym ^ 2) :=
    div_le_div₀ (by positivity) hnum hden_pos hden
  refine le_trans ?_ hstep
  have hsimp : X * (x1 * (99997 / 100000)) ^ 2 * (x2 * (99997 / 100000)) ^ 2 /
      (2 * (Real.pi * φ) ^ 2 * yp ^ 2 * ym ^ 2) =
      ((99997 / 100000 : ℝ) ^ 4 / (2 * Real.pi ^ 2)) * X / (φ ^ 2 - 1 / 4) ^ 2 := by
    have hpm : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
    have h1 : φ + 1 / 2 ≠ 0 := by linarith
    have h2 : φ - 1 / 2 ≠ 0 := by linarith
    dsimp only [x1, x2, yp, ym]
    rw [← hpm]
    field_simp [Real.pi_pos.ne', hφ0.ne', h1, h2]
    try ring
  rw [hsimp]
  have hK : (50650 / 1000000 : ℝ) ≤ (99997 / 100000 : ℝ) ^ 4 / (2 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    nlinarith
  have hD : 0 < (φ ^ 2 - 1 / 4) ^ 2 := by
    have : 0 < φ ^ 2 - 1 / 4 := by nlinarith
    positivity
  apply div_le_div_of_nonneg_right _ hD.le
  exact mul_le_mul_of_nonneg_right hK hX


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
    (50650 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2 /
      ((3 + (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)))) ^ 2
        - 1 / 4) ^ 2 ≤ offsetMass m r 3 k := by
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
    rw [h1, ← Int.natCast_mod, Int.toNat_natCast]
    rw [← hNdef]
    have : (R + N - 3) % N + 3 ≡ R [MOD N] := by
      have h2 : (R + N - 3) % N + 3 ≡ (R + N - 3) + 3 [MOD N] := Nat.ModEq.add_right 3 (Nat.mod_modEq _ _)
      have h3 : R + N - 3 + 3 = R + N := by omega
      rw [h3] at h2
      exact h2.trans (by simp [Nat.ModEq])
    exact this
  have hsingle : Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) a.val) ≤ offsetMass m r 3 k := by
    unfold offsetMass
    have hle := Finset.single_le_sum (f := fun x : Fin (2 ^ m) =>
        if neighborWord m x.val 3 = (reducedPeak r m k).val then
          Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0)
      (fun x _ => by dsimp only; split_ifs; exact Complex.normSq_nonneg _; exact le_rfl) (Finset.mem_univ a)
    simpa only [if_pos hnw] using hle
  refine le_trans ?_ hsingle
  have hφ : 3 + (c - (R : ℝ)) = phiL (2 ^ m) (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) a.val := by
    rw [← hc]
    unfold phiL
    have hNR : ((2 ^ m : ℕ) : ℝ) = (N : ℝ) := by rw [hNdef]
    by_cases h3 : 3 ≤ R
    · have hav : a.val = R - 3 := by
        simp only [ha]; rw [show R + N - 3 = (R - 3) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hav]
      have hle : ((R - 3 : ℕ) : ℝ) ≤ c := by
        rw [Nat.cast_sub h3]; push_cast; linarith [hσ.1]
      rw [if_pos hle, Nat.cast_sub h3]; push_cast; ring
    · have hav : a.val = R + N - 3 := by
        simp only [ha]; exact Nat.mod_eq_of_lt (by omega)
      rw [hav]
      have hnle : ¬ (((R + N - 3 : ℕ) : ℝ) ≤ c) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have : (R : ℝ) ≤ 2 := by exact_mod_cast (show R ≤ 2 by omega)
        have hN8' : (8 : ℝ) ≤ N := by exact_mod_cast hN8
        linarith [hσ.2]
      rw [if_neg hnle, Nat.cast_sub (by omega)]; push_cast
      have hN2 : (N : ℝ) = 2 ^ m := by rw [hNdef]; push_cast; ring
      rw [hN2]; ring
  have h := sinePhaseAmplitude_lower_far m hm ((k.val : ℝ) / r) a.val (3 + (c - (R : ℝ)))
    (by linarith [hσ.1]) (by linarith [hσ.2]) (Or.inr hφ)
  exact h


def P2c0Q : ℚ := -1589 / 10000000000
def P2c1Q : ℚ := 989353 / 1250000000
def P2c2Q : ℚ := 130639 / 625000000
def P2c3Q : ℚ := 785659 / 10000000000

def farAQ (t : ℚ) : ℚ := 1 / ((3 + t) ^ 2 - 1 / 4) ^ 2
def farBQ (t : ℚ) : ℚ := 1 / ((3 - t) ^ 2 - 1 / 4) ^ 2

def subOK3 (j : Fin 512) : Bool :=
  let t0 : ℚ := (j.val : ℚ) / 1024
  let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  let clo : ℚ := (cosLoQ t1) ^ 2
  let chi : ℚ := (cosHiQ t0) ^ 2
  decide (P2c0Q + P2c1Q * chi - P2c2Q * chi ^ 2 + P2c3Q * chi ^ 3 ≤
    (50650 / 1000000) * clo * (farAQ t1 + farBQ t0) / 2)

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

theorem far_e3_ge_P2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (-1589 / 10000000000 : ℝ) + (989353 / 1250000000 : ℝ) * Real.cos (Real.pi * t) ^ 2
      - (130639 / 625000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2
      + (785659 / 10000000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 ≤
    (50650 / 1000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 *
      (1 / ((3 + t) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - t) ^ 2 - 1 / 4) ^ 2) / 2 := by
  obtain ⟨j, hjt0, hjt1⟩ := exists_sub512 t ht0 ht1
  have hcs := cos_sq_bounds_sub512 j hjt0 hjt1
  have hj := all_subOK3 j
  unfold subOK3 at hj
  simp only [decide_eq_true_eq] at hj
  set t0q : ℚ := (j.val : ℚ) / 1024
  set t1q : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  have hjR := Rat.cast_le (K := ℝ).mpr hj
  simp only [P2c0Q, P2c1Q, P2c2Q, P2c3Q, farAQ, farBQ] at hjR
  push_cast at hjR hcs
  set c := Real.cos (Real.pi * t) ^ 2
  set clo := (cosLoQ t1q : ℝ) ^ 2
  set chi := (cosHiQ t0q : ℝ) ^ 2
  have hmono : (-1589 / 10000000000 : ℝ) + (989353 / 1250000000 : ℝ) * c - (130639 / 625000000 : ℝ) * c ^ 2
      + (785659 / 10000000000 : ℝ) * c ^ 3 ≤
      (-1589 / 10000000000 : ℝ) + (989353 / 1250000000 : ℝ) * chi - (130639 / 625000000 : ℝ) * chi ^ 2
      + (785659 / 10000000000 : ℝ) * chi ^ 3 :=
    cubic_mono (by norm_num) (by norm_num) hcs.2
  have ht1R : t ≤ (t1q : ℝ) := by simpa [t1q] using hjt1
  have ht0R : (t0q : ℝ) ≤ t := by simpa [t0q] using hjt0
  have ht1le : (t1q : ℝ) ≤ 1 / 2 := by
    have : ((j.val + 1 : ℕ) : ℝ) ≤ 512 := by exact_mod_cast j.isLt
    simp only [t1q]; push_cast at this ⊢; linarith
  have ht0nn : (0 : ℝ) ≤ (t0q : ℝ) := by simp only [t0q]; positivity
  have hA : 1 / ((3 + (t1q : ℝ)) ^ 2 - 1 / 4) ^ 2 ≤ 1 / ((3 + t) ^ 2 - 1 / 4) ^ 2 := by
    apply one_div_le_one_div_of_le
    · have : 0 < (3 + t) ^ 2 - 1 / 4 := by nlinarith
      positivity
    · apply pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  have hB : 1 / ((3 - (t0q : ℝ)) ^ 2 - 1 / 4) ^ 2 ≤ 1 / ((3 - t) ^ 2 - 1 / 4) ^ 2 := by
    apply one_div_le_one_div_of_le
    · have : 0 < (3 - t) ^ 2 - 1 / 4 := by nlinarith
      positivity
    · apply pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
  have hclo : 0 ≤ clo := sq_nonneg _
  have hsum : 1 / ((3 + (t1q : ℝ)) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - (t0q : ℝ)) ^ 2 - 1 / 4) ^ 2 ≤
      1 / ((3 + t) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - t) ^ 2 - 1 / 4) ^ 2 := add_le_add hA hB
  have hs0 : 0 ≤ 1 / ((3 + (t1q : ℝ)) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - (t0q : ℝ)) ^ 2 - 1 / 4) ^ 2 := by positivity
  have hfin : (50650 / 1000000 : ℝ) * clo * (1 / ((3 + (t1q : ℝ)) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - (t0q : ℝ)) ^ 2 - 1 / 4) ^ 2) ≤
      (50650 / 1000000 : ℝ) * c * (1 / ((3 + t) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - t) ^ 2 - 1 / 4) ^ 2) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hcs.1 (by norm_num)) hsum hs0 (by positivity)
  have hjR' : (-1589 / 10000000000 : ℝ) + (989353 / 1250000000 : ℝ) * chi - (130639 / 625000000 : ℝ) * chi ^ 2
      + (785659 / 10000000000 : ℝ) * chi ^ 3 ≤ (50650 / 1000000 : ℝ) * clo *
        (1 / ((3 + (t1q : ℝ)) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - (t0q : ℝ)) ^ 2 - 1 / 4) ^ 2) / 2 := by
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
    let P2 : ℝ → ℝ := fun c => (-1589 / 10000000000 : ℝ) + (989353 / 1250000000 : ℝ) * c - (130639 / 625000000 : ℝ) * c ^ 2 + (785659 / 10000000000 : ℝ) * c ^ 3
    ∑ k : Fin r, L1 (cL k) * P2 (cR k) ≤ ∑ k : Fin r, L1 (cL k) * offsetMass 206 r 3 (kR k) := by
  intro kR cL cR L1 P2
  have hrpos := hr.pos
  have hL1nn : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ L1 c := fun c hc0 hc1 => (L6R_range c hc0 hc1).1
  have hcL01 : ∀ k, 0 ≤ cL k ∧ cL k ≤ 1 := fun k =>
    ⟨sq_nonneg _, by dsimp only [cL]; nlinarith [Real.cos_sq_le_one (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r))]⟩
  set σ : Fin r → ℝ := fun k => ((2 ^ 206 : ℕ) : ℝ) * (((d * k.val % r : ℕ) : ℝ) / r) -
    (reducedPeakRaw r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩ : ℝ) with hσdef
  let g : ℝ → ℝ := fun s => (50650 / 1000000 : ℝ) * Real.cos (Real.pi * s) ^ 2 / ((3 + s) ^ 2 - 1 / 4) ^ 2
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
  -- step 1: pointwise lower bound by g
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
  -- step 2: symmetrise
  have hrefl := reflect_sum r d hr hr2 hndvdd (fun c s => L1 c * g s)
  simp only at hrefl
  have hsym : ∑ k : Fin r, L1 (cL k) * g (σ k) =
      ∑ k : Fin r, L1 (cL k) * ((g (σ k) + g (-σ k)) / 2) := by
    have h2 : ∑ k : Fin r, L1 (cL k) * g (σ k) = ∑ k : Fin r, L1 (cL k) * g (-σ k) := hrefl
    rw [show ∑ k : Fin r, L1 (cL k) * ((g (σ k) + g (-σ k)) / 2) =
      (∑ k : Fin r, L1 (cL k) * g (σ k) + ∑ k : Fin r, L1 (cL k) * g (-σ k)) / 2 by
        rw [← Finset.sum_add_distrib, Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring]
    rw [← h2]; ring
  -- step 3: e3 ≥ P2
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
      dsimp only [t]
      rcases abs_choice (σ k) with h | h <;> rw [h]
      rw [mul_neg, Real.cos_neg]
    have hgg : (g (σ k) + g (-σ k)) / 2 = (50650 / 1000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 *
        (1 / ((3 + t) ^ 2 - 1 / 4) ^ 2 + 1 / ((3 - t) ^ 2 - 1 / 4) ^ 2) / 2 := by
      have hc1 : Real.cos (Real.pi * σ k) ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
        dsimp only [t]; rcases abs_choice (σ k) with h | h <;> rw [h]
        rw [mul_neg, Real.cos_neg]
      have hc2 : Real.cos (Real.pi * -σ k) ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
        rw [mul_neg, Real.cos_neg, hc1]
      dsimp only [g]; rw [hc1, hc2]
      dsimp only [t]
      rcases abs_choice (σ k) with h | h <;> rw [h]
      · ring
      · ring
    rw [hcR, hgg]
    exact hP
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

set_option maxHeartbeats 40000000 in
theorem sine_pair_success_256_206_aux5 (r d : ℕ) (hr : r.Prime) (hrbig : 1000000000000 ≤ r)
    (hndvdd : ¬ r ∣ d)
    (hrec_pair : ∀ (k : Fin r), k.val ≠ 0 → ∀ (a : Fin (2 ^ 256)) (b : Fin (2 ^ 206)) (i j : ℤ),
      (i, j) ∈ offsets14 →
      neighborWord 256 a.val i = (reducedPeak r 256 k).val →
      neighborWord 206 b.val j = (reducedPeak r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩).val →
      pairRecovered14 d a.val b.val = true) :
    (995537 / 1000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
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
  let U3 : ℝ → ℝ := fun c => (64233 / 500000000 : ℝ) + (12946223 / 1000000000 : ℝ) * c - (221083 / 40000000 : ℝ) * c ^ 2 + (179119 / 100000000 : ℝ) * c ^ 3
  let U5 : ℝ → ℝ := fun c => (8731 / 1000000000 : ℝ) + (2418097 / 1000000000 : ℝ) * c - (471593 / 1000000000 : ℝ) * c ^ 2 + (152569 / 1000000000 : ℝ) * c ^ 3
  let L1 : ℝ → ℝ := L6R
  let P2 : ℝ → ℝ := fun c => (-1589 / 10000000000 : ℝ) + (989353 / 1250000000 : ℝ) * c - (130639 / 625000000 : ℝ) * c ^ 2 + (785659 / 10000000000 : ℝ) * c ^ 3
  let Old : Fin r → ℝ := fun k => 1 - (U3 (cL k) - (U3 (cL k) - U5 (cL k)) * L1 (cR k)) -
      (U3 (cR k) - (U3 (cR k) - U5 (cR k)) * L1 (cL k))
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
      have hU3L : 0 ≤ U3 (cL k) := by
        have hm := cubic_mono (b0 := (64233 / 500000000 : ℝ)) (b1 := (12946223 / 1000000000 : ℝ)) (b2 := (221083 / 40000000 : ℝ)) (b3 := (179119 / 100000000 : ℝ)) (by norm_num) (by norm_num) hcL0
        dsimp only [U3]; nlinarith [hm]
      have hU5L : 0 ≤ U5 (cL k) := by
        have hm := cubic_mono (b0 := (8731 / 1000000000 : ℝ)) (b1 := (2418097 / 1000000000 : ℝ)) (b2 := (471593 / 1000000000 : ℝ)) (b3 := (152569 / 1000000000 : ℝ)) (by norm_num) (by norm_num) hcL0
        dsimp only [U5]; nlinarith [hm]
      have hU3R : 0 ≤ U3 (cR k) := by
        have hm := cubic_mono (b0 := (64233 / 500000000 : ℝ)) (b1 := (12946223 / 1000000000 : ℝ)) (b2 := (221083 / 40000000 : ℝ)) (b3 := (179119 / 100000000 : ℝ)) (by norm_num) (by norm_num) hcR0
        dsimp only [U3]; nlinarith [hm]
      have hU5R : 0 ≤ U5 (cR k) := by
        have hm := cubic_mono (b0 := (8731 / 1000000000 : ℝ)) (b1 := (2418097 / 1000000000 : ℝ)) (b2 := (471593 / 1000000000 : ℝ)) (b3 := (152569 / 1000000000 : ℝ)) (by norm_num) (by norm_num) hcR0
        dsimp only [U5]; nlinarith [hm]
      have ha1 := mul_nonneg hU3L (sub_nonneg.mpr hL1R.2)
      have ha2 := mul_nonneg hU5L hL1R.1
      have ha3 := mul_nonneg hU3R (sub_nonneg.mpr hL1L.2)
      have ha4 := mul_nonneg hU5R hL1L.1
      have hold : Old k ≤ 1 := by dsimp only [Old]; linarith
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
        (sineNeighborMass_mono 256 r 1 2 (by decide) k) (sineNeighborMass_le_one 256 (by decide) r 2 k)
        (sineNeighborMass_mono 206 r 1 2 (by decide) (kR k)) (sineNeighborMass_le_one 206 (by decide) r 2 (kR k))
        (sine_neighbor_mass3_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass5_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass1_L6 256 (by decide) r hr.pos k)
        (sine_neighbor_mass3_c3 206 (by decide) r hr.pos (kR k))
        (sine_neighbor_mass5_c3 206 (by decide) r hr.pos (kR k))
        (sine_neighbor_mass1_L6 206 (by decide) r hr.pos (kR k))
        (hL1_range (cL k) hcL0 hcL1) (hL1_range (cR k) hcR0 hcR1)
      have hN0 : L1 (cL k) ≤ sineNeighborMass 256 r 0 k := sine_neighbor_mass1_L6 256 (by decide) r hr.pos k
      have hprod := mul_le_mul_of_nonneg_right hN0 hO0
      dsimp only [Old]
      linarith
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
  have hcheb : ∀ (A : ℤ) (k : ℕ),
        Real.cos (2 * Real.pi * ((((2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 - 1 ∧
        Real.cos (2 * Real.pi * ((((3 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 4 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 - 3 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ∧
        Real.cos (2 * Real.pi * ((((4 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 8 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 - 8 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 + 1 ∧
        Real.cos (2 * Real.pi * ((((5 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 16 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 5 - 20 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 + 5 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ∧
        Real.cos (2 * Real.pi * ((((6 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 32 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 6 - 48 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 + 18 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 - 1 ∧
        Real.cos (2 * Real.pi * ((((7 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 64 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 7 - 112 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 5 + 56 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 - 7 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ∧
        Real.cos (2 * Real.pi * ((((8 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 128 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 8 - 256 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 6 + 160 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 - 32 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 + 1 ∧
        Real.cos (2 * Real.pi * ((((9 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 256 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 9 - 576 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 7 + 432 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 5 - 120 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 + 9 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ∧
        Real.cos (2 * Real.pi * ((((10 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 512 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 10 - 1280 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 8 + 1120 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 6 - 400 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 + 50 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 - 1 := by
    intro A k
    have h0 : Real.cos (2 * Real.pi * ((((0 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 1 := by simp
    have r2 : Real.cos (2 * Real.pi * ((((2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((0 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 0 k
    have r3 : Real.cos (2 * Real.pi * ((((3 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 1 k
    have r4 : Real.cos (2 * Real.pi * ((((4 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((3 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 2 k
    have r5 : Real.cos (2 * Real.pi * ((((5 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((4 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((3 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 3 k
    have r6 : Real.cos (2 * Real.pi * ((((6 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((5 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((4 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 4 k
    have r7 : Real.cos (2 * Real.pi * ((((7 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((6 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((5 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 5 k
    have r8 : Real.cos (2 * Real.pi * ((((8 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((7 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((6 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 6 k
    have r9 : Real.cos (2 * Real.pi * ((((9 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((8 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((7 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 7 k
    have r10 : Real.cos (2 * Real.pi * ((((10 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * ((((9 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) - Real.cos (2 * Real.pi * ((((8 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) := hrecE A 8 k
    rw [h0] at r2
    have t2 : Real.cos (2 * Real.pi * ((((2 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 - 1 := by linear_combination r2
    have t3 : Real.cos (2 * Real.pi * ((((3 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 4 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 - 3 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) := by linear_combination r3 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t2
    have t4 : Real.cos (2 * Real.pi * ((((4 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 8 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 - 8 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 + 1 := by linear_combination r4 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t3 - t2
    have t5 : Real.cos (2 * Real.pi * ((((5 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 16 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 5 - 20 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 + 5 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) := by linear_combination r5 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t4 - t3
    have t6 : Real.cos (2 * Real.pi * ((((6 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 32 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 6 - 48 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 + 18 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 - 1 := by linear_combination r6 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t5 - t4
    have t7 : Real.cos (2 * Real.pi * ((((7 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 64 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 7 - 112 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 5 + 56 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 - 7 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) := by linear_combination r7 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t6 - t5
    have t8 : Real.cos (2 * Real.pi * ((((8 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 128 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 8 - 256 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 6 + 160 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 - 32 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 + 1 := by linear_combination r8 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t7 - t6
    have t9 : Real.cos (2 * Real.pi * ((((9 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 256 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 9 - 576 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 7 + 432 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 5 - 120 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 3 + 9 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) := by linear_combination r9 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t8 - t7
    have t10 : Real.cos (2 * Real.pi * ((((10 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r) = 512 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 10 - 1280 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 8 + 1120 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 6 - 400 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 4 + 50 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) ^ 2 - 1 := by linear_combination r10 + 2 * (Real.cos (2 * Real.pi * ((((1 : ℕ) : ℤ) * A : ℤ) : ℝ) * (k : ℝ) / r)) * t9 - t8
    exact ⟨t2, t3, t4, t5, t6, t7, t8, t9, t10⟩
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
      rw [he, dvd_neg] at h
      exact hndvd_cL m (by omega) (by omega) h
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
  have hlhs_eval : ∑ k : Fin r, (Old k + L1 (cL k) * P2 (cR k) - (if k.val = 0 then (2 : ℝ) else 0)) =
      (r : ℝ) * (41759023525791120728620969 / 41943040000000000000000000 : ℝ) + (4167080265760971198289 / 4194304000000000000000000 : ℝ) * S 1 1 + (-6002043107258488779107 / 41943040000000000000000000 : ℝ) * S 1 2 + (1102373461711102223717 / 20971520000000000000000000 : ℝ) * S 1 3 + (-54479122445019260879 / 2097152000000000000000000 : ℝ) * S 1 4 + (18165050157207118981 / 1048576000000000000000000 : ℝ) * S 1 5 + (-39332357113026345283 / 3355443200000000000000000 : ℝ) * S 1 6 + (7096330756107321181 / 838860800000000000000000 : ℝ) * S 1 7 + (-51953087914880552373 / 8388608000000000000000000 : ℝ) * S 1 8 + (19414453601642975161 / 4194304000000000000000000 : ℝ) * S 1 9 + (-36937117546999604139 / 16777216000000000000000000 : ℝ) * S 1 10 + (-2528194683557361820663 / 16777216000000000000000000 : ℝ) * S 2 1 + (154359595576849624807 / 8388608000000000000000000 : ℝ) * S 2 2 + (-95485672422745540233 / 16777216000000000000000000 : ℝ) * S 2 3 + (2523813602987504641 / 1048576000000000000000000 : ℝ) * S 2 4 + (-841518707133672299 / 524288000000000000000000 : ℝ) * S 2 5 + (1822120721926087757 / 1677721600000000000000000 : ℝ) * S 2 6 + (-328746413117006099 / 419430400000000000000000 : ℝ) * S 2 7 + (2406791888564439867 / 4194304000000000000000000 : ℝ) * S 2 8 + (-899398887047894519 / 2097152000000000000000000 : ℝ) * S 2 9 + (1711158248085710181 / 8388608000000000000000000 : ℝ) * S 2 10 + (59216573504793543939 / 1048576000000000000000000 : ℝ) * S 3 1 + (-48405075001373680581 / 8388608000000000000000000 : ℝ) * S 3 2 + (2842800201431083433 / 2097152000000000000000000 : ℝ) * S 3 3 + (-796052659985048961 / 2097152000000000000000000 : ℝ) * S 3 4 + (265428954201676779 / 1048576000000000000000000 : ℝ) * S 3 5 + (-574727089903208397 / 3355443200000000000000000 : ℝ) * S 3 6 + (103692069934386579 / 838860800000000000000000 : ℝ) * S 3 7 + (-759142070814667707 / 8388608000000000000000000 : ℝ) * S 3 8 + (283685322709473399 / 4194304000000000000000000 : ℝ) * S 3 9 + (-539727685686275301 / 16777216000000000000000000 : ℝ) * S 3 10 + (-23831618006244265767 / 838860800000000000000000 : ℝ) * S 4 1 + (26123990013166849221 / 10485760000000000000000000 : ℝ) * S 4 2 + (-8342204813904376129 / 20971520000000000000000000 : ℝ) * S 4 3 + (7946209795279208013 / 419430400000000000000000 : ℝ) * S 5 1 + (-8710558606638104919 / 5242880000000000000000000 : ℝ) * S 5 2 + (2781553043905938731 / 10485760000000000000000000 : ℝ) * S 5 3 + (-17205741721497308859 / 1342177280000000000000000 : ℝ) * S 6 1 + (18860768277829572417 / 16777216000000000000000000 : ℝ) * S 6 2 + (-6022831575189819533 / 33554432000000000000000000 : ℝ) * S 6 3 + (3104254184640848613 / 335544320000000000000000 : ℝ) * S 7 1 + (-3402853524114082719 / 4194304000000000000000000 : ℝ) * S 7 2 + (1086637264658590931 / 8388608000000000000000000 : ℝ) * S 7 3 + (-22726616910574962429 / 3355443200000000000000000 : ℝ) * S 8 1 + (24912698460061236327 / 41943040000000000000000000 : ℝ) * S 8 2 + (-7955401641025104123 / 83886080000000000000000000 : ℝ) * S 8 3 + (8492755045774581153 / 1677721600000000000000000 : ℝ) * S 9 1 + (-9309676243633790739 / 20971520000000000000000000 : ℝ) * S 9 2 + (2972869991773449911 / 41943040000000000000000000 : ℝ) * S 9 3 + (-16157956224794427747 / 6710886400000000000000000 : ℝ) * S 10 1 + (17712195912972299961 / 83886080000000000000000000 : ℝ) * S 10 2 + (-5656056595318804389 / 167772160000000000000000000 : ℝ) * S 10 3 - 2 := by
    have hz : (∑ k : Fin r, if k.val = 0 then (2 : ℝ) else 0) = 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 then (2 : ℝ) else 0)]; simp [hr.pos]
    rw [Finset.sum_sub_distrib, hz]
    apply congrArg (· - 2)
    have hrew : ∀ k : Fin r, Old k + L1 (cL k) * P2 (cR k) = (41759023525791120728620969 / 41943040000000000000000000 : ℝ) + (-64124880475524789263767 / 41943040000000000000000000 : ℝ) * eL 1 k.val + (587879415815537057 / 67108864000000000000000 : ℝ) * eL 2 k.val + (59879009562658177931 / 1677721600000000000000000 : ℝ) * eL 3 k.val + (-337484852107518946589 / 10485760000000000000000000 : ℝ) * eL 4 k.val + (112528047272009264671 / 5242880000000000000000000 : ℝ) * eL 5 k.val + (-243654341839410368953 / 16777216000000000000000000 : ℝ) * eL 6 k.val + (43960035115247544871 / 4194304000000000000000000 : ℝ) * eL 7 k.val + (-321836685405078100143 / 41943040000000000000000000 : ℝ) * eL 8 k.val + (120267796330808749051 / 20971520000000000000000000 : ℝ) * eL 9 k.val + (-228816417981176187249 / 83886080000000000000000000 : ℝ) * eL 10 k.val + (-22606133390546657695987 / 16777216000000000000000000 : ℝ) * eR 1 k.val + (434805027278140364499 / 41943040000000000000000000 : ℝ) * eR 2 k.val + (2766334590551429656799 / 83886080000000000000000000 : ℝ) * eR 3 k.val + (-31092089730756885721 / 1048576000000000000000000 : ℝ) * eR 4 k.val + (10367079058983978419 / 524288000000000000000000 : ℝ) * eR 5 k.val + (-22447593165887982917 / 1677721600000000000000000 : ℝ) * eR 6 k.val + (4049987274495656219 / 419430400000000000000000 : ℝ) * eR 7 k.val + (-29650442201406061827 / 4194304000000000000000000 : ℝ) * eR 8 k.val + (11080133202679494239 / 2097152000000000000000000 : ℝ) * eR 9 k.val + (-21080592374186146461 / 8388608000000000000000000 : ℝ) * eR 10 k.val + (4167080265760971198289 / 4194304000000000000000000 : ℝ) * (eL 1 k.val * eR 1 k.val) + (-6002043107258488779107 / 41943040000000000000000000 : ℝ) * (eL 1 k.val * eR 2 k.val) + (1102373461711102223717 / 20971520000000000000000000 : ℝ) * (eL 1 k.val * eR 3 k.val) + (-54479122445019260879 / 2097152000000000000000000 : ℝ) * (eL 1 k.val * eR 4 k.val) + (18165050157207118981 / 1048576000000000000000000 : ℝ) * (eL 1 k.val * eR 5 k.val) + (-39332357113026345283 / 3355443200000000000000000 : ℝ) * (eL 1 k.val * eR 6 k.val) + (7096330756107321181 / 838860800000000000000000 : ℝ) * (eL 1 k.val * eR 7 k.val) + (-51953087914880552373 / 8388608000000000000000000 : ℝ) * (eL 1 k.val * eR 8 k.val) + (19414453601642975161 / 4194304000000000000000000 : ℝ) * (eL 1 k.val * eR 9 k.val) + (-36937117546999604139 / 16777216000000000000000000 : ℝ) * (eL 1 k.val * eR 10 k.val) + (-2528194683557361820663 / 16777216000000000000000000 : ℝ) * (eL 2 k.val * eR 1 k.val) + (154359595576849624807 / 8388608000000000000000000 : ℝ) * (eL 2 k.val * eR 2 k.val) + (-95485672422745540233 / 16777216000000000000000000 : ℝ) * (eL 2 k.val * eR 3 k.val) + (2523813602987504641 / 1048576000000000000000000 : ℝ) * (eL 2 k.val * eR 4 k.val) + (-841518707133672299 / 524288000000000000000000 : ℝ) * (eL 2 k.val * eR 5 k.val) + (1822120721926087757 / 1677721600000000000000000 : ℝ) * (eL 2 k.val * eR 6 k.val) + (-328746413117006099 / 419430400000000000000000 : ℝ) * (eL 2 k.val * eR 7 k.val) + (2406791888564439867 / 4194304000000000000000000 : ℝ) * (eL 2 k.val * eR 8 k.val) + (-899398887047894519 / 2097152000000000000000000 : ℝ) * (eL 2 k.val * eR 9 k.val) + (1711158248085710181 / 8388608000000000000000000 : ℝ) * (eL 2 k.val * eR 10 k.val) + (59216573504793543939 / 1048576000000000000000000 : ℝ) * (eL 3 k.val * eR 1 k.val) + (-48405075001373680581 / 8388608000000000000000000 : ℝ) * (eL 3 k.val * eR 2 k.val) + (2842800201431083433 / 2097152000000000000000000 : ℝ) * (eL 3 k.val * eR 3 k.val) + (-796052659985048961 / 2097152000000000000000000 : ℝ) * (eL 3 k.val * eR 4 k.val) + (265428954201676779 / 1048576000000000000000000 : ℝ) * (eL 3 k.val * eR 5 k.val) + (-574727089903208397 / 3355443200000000000000000 : ℝ) * (eL 3 k.val * eR 6 k.val) + (103692069934386579 / 838860800000000000000000 : ℝ) * (eL 3 k.val * eR 7 k.val) + (-759142070814667707 / 8388608000000000000000000 : ℝ) * (eL 3 k.val * eR 8 k.val) + (283685322709473399 / 4194304000000000000000000 : ℝ) * (eL 3 k.val * eR 9 k.val) + (-539727685686275301 / 16777216000000000000000000 : ℝ) * (eL 3 k.val * eR 10 k.val) + (-23831618006244265767 / 838860800000000000000000 : ℝ) * (eL 4 k.val * eR 1 k.val) + (26123990013166849221 / 10485760000000000000000000 : ℝ) * (eL 4 k.val * eR 2 k.val) + (-8342204813904376129 / 20971520000000000000000000 : ℝ) * (eL 4 k.val * eR 3 k.val) + (7946209795279208013 / 419430400000000000000000 : ℝ) * (eL 5 k.val * eR 1 k.val) + (-8710558606638104919 / 5242880000000000000000000 : ℝ) * (eL 5 k.val * eR 2 k.val) + (2781553043905938731 / 10485760000000000000000000 : ℝ) * (eL 5 k.val * eR 3 k.val) + (-17205741721497308859 / 1342177280000000000000000 : ℝ) * (eL 6 k.val * eR 1 k.val) + (18860768277829572417 / 16777216000000000000000000 : ℝ) * (eL 6 k.val * eR 2 k.val) + (-6022831575189819533 / 33554432000000000000000000 : ℝ) * (eL 6 k.val * eR 3 k.val) + (3104254184640848613 / 335544320000000000000000 : ℝ) * (eL 7 k.val * eR 1 k.val) + (-3402853524114082719 / 4194304000000000000000000 : ℝ) * (eL 7 k.val * eR 2 k.val) + (1086637264658590931 / 8388608000000000000000000 : ℝ) * (eL 7 k.val * eR 3 k.val) + (-22726616910574962429 / 3355443200000000000000000 : ℝ) * (eL 8 k.val * eR 1 k.val) + (24912698460061236327 / 41943040000000000000000000 : ℝ) * (eL 8 k.val * eR 2 k.val) + (-7955401641025104123 / 83886080000000000000000000 : ℝ) * (eL 8 k.val * eR 3 k.val) + (8492755045774581153 / 1677721600000000000000000 : ℝ) * (eL 9 k.val * eR 1 k.val) + (-9309676243633790739 / 20971520000000000000000000 : ℝ) * (eL 9 k.val * eR 2 k.val) + (2972869991773449911 / 41943040000000000000000000 : ℝ) * (eL 9 k.val * eR 3 k.val) + (-16157956224794427747 / 6710886400000000000000000 : ℝ) * (eL 10 k.val * eR 1 k.val) + (17712195912972299961 / 83886080000000000000000000 : ℝ) * (eL 10 k.val * eR 2 k.val) + (-5656056595318804389 / 167772160000000000000000000 : ℝ) * (eL 10 k.val * eR 3 k.val) := by
      intro k
      obtain ⟨l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hcheb AL k.val
      obtain ⟨q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hcheb AR k.val
      have l2' : eL 2 k.val = 2 * eL 1 k.val ^ 2 - 1 := l2
      have q2' : eR 2 k.val = 2 * eR 1 k.val ^ 2 - 1 := q2
      have l3' : eL 3 k.val = 4 * eL 1 k.val ^ 3 - 3 * eL 1 k.val := l3
      have q3' : eR 3 k.val = 4 * eR 1 k.val ^ 3 - 3 * eR 1 k.val := q3
      have l4' : eL 4 k.val = 8 * eL 1 k.val ^ 4 - 8 * eL 1 k.val ^ 2 + 1 := l4
      have q4' : eR 4 k.val = 8 * eR 1 k.val ^ 4 - 8 * eR 1 k.val ^ 2 + 1 := q4
      have l5' : eL 5 k.val = 16 * eL 1 k.val ^ 5 - 20 * eL 1 k.val ^ 3 + 5 * eL 1 k.val := l5
      have q5' : eR 5 k.val = 16 * eR 1 k.val ^ 5 - 20 * eR 1 k.val ^ 3 + 5 * eR 1 k.val := q5
      have l6' : eL 6 k.val = 32 * eL 1 k.val ^ 6 - 48 * eL 1 k.val ^ 4 + 18 * eL 1 k.val ^ 2 - 1 := l6
      have q6' : eR 6 k.val = 32 * eR 1 k.val ^ 6 - 48 * eR 1 k.val ^ 4 + 18 * eR 1 k.val ^ 2 - 1 := q6
      have l7' : eL 7 k.val = 64 * eL 1 k.val ^ 7 - 112 * eL 1 k.val ^ 5 + 56 * eL 1 k.val ^ 3 - 7 * eL 1 k.val := l7
      have q7' : eR 7 k.val = 64 * eR 1 k.val ^ 7 - 112 * eR 1 k.val ^ 5 + 56 * eR 1 k.val ^ 3 - 7 * eR 1 k.val := q7
      have l8' : eL 8 k.val = 128 * eL 1 k.val ^ 8 - 256 * eL 1 k.val ^ 6 + 160 * eL 1 k.val ^ 4 - 32 * eL 1 k.val ^ 2 + 1 := l8
      have q8' : eR 8 k.val = 128 * eR 1 k.val ^ 8 - 256 * eR 1 k.val ^ 6 + 160 * eR 1 k.val ^ 4 - 32 * eR 1 k.val ^ 2 + 1 := q8
      have l9' : eL 9 k.val = 256 * eL 1 k.val ^ 9 - 576 * eL 1 k.val ^ 7 + 432 * eL 1 k.val ^ 5 - 120 * eL 1 k.val ^ 3 + 9 * eL 1 k.val := l9
      have q9' : eR 9 k.val = 256 * eR 1 k.val ^ 9 - 576 * eR 1 k.val ^ 7 + 432 * eR 1 k.val ^ 5 - 120 * eR 1 k.val ^ 3 + 9 * eR 1 k.val := q9
      have l10' : eL 10 k.val = 512 * eL 1 k.val ^ 10 - 1280 * eL 1 k.val ^ 8 + 1120 * eL 1 k.val ^ 6 - 400 * eL 1 k.val ^ 4 + 50 * eL 1 k.val ^ 2 - 1 := l10
      have q10' : eR 10 k.val = 512 * eR 1 k.val ^ 10 - 1280 * eR 1 k.val ^ 8 + 1120 * eR 1 k.val ^ 6 - 400 * eR 1 k.val ^ 4 + 50 * eR 1 k.val ^ 2 - 1 := q10
      dsimp only [Old, U3, U5, L1, P2]
      rw [hcL1 k, hcR1 k, l2', l3', l4', l5', l6', l7', l8', l9', l10', q2', q3', q4', q5', q6', q7', q8', q9', q10']
      unfold L6R
      ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have z1_0 : ∑ k : Fin r, eL 1 k.val = 0 := h0L 1 (by norm_num) (by norm_num)
    have z2_0 : ∑ k : Fin r, eL 2 k.val = 0 := h0L 2 (by norm_num) (by norm_num)
    have z3_0 : ∑ k : Fin r, eL 3 k.val = 0 := h0L 3 (by norm_num) (by norm_num)
    have z4_0 : ∑ k : Fin r, eL 4 k.val = 0 := h0L 4 (by norm_num) (by norm_num)
    have z5_0 : ∑ k : Fin r, eL 5 k.val = 0 := h0L 5 (by norm_num) (by norm_num)
    have z6_0 : ∑ k : Fin r, eL 6 k.val = 0 := h0L 6 (by norm_num) (by norm_num)
    have z7_0 : ∑ k : Fin r, eL 7 k.val = 0 := h0L 7 (by norm_num) (by norm_num)
    have z8_0 : ∑ k : Fin r, eL 8 k.val = 0 := h0L 8 (by norm_num) (by norm_num)
    have z9_0 : ∑ k : Fin r, eL 9 k.val = 0 := h0L 9 (by norm_num) (by norm_num)
    have z10_0 : ∑ k : Fin r, eL 10 k.val = 0 := h0L 10 (by norm_num) (by norm_num)
    have z0_1 : ∑ k : Fin r, eR 1 k.val = 0 := h0R 1 (by norm_num) (by norm_num)
    have z0_2 : ∑ k : Fin r, eR 2 k.val = 0 := h0R 2 (by norm_num) (by norm_num)
    have z0_3 : ∑ k : Fin r, eR 3 k.val = 0 := h0R 3 (by norm_num) (by norm_num)
    have z0_4 : ∑ k : Fin r, eR 4 k.val = 0 := h0R 4 (by norm_num) (by norm_num)
    have z0_5 : ∑ k : Fin r, eR 5 k.val = 0 := h0R 5 (by norm_num) (by norm_num)
    have z0_6 : ∑ k : Fin r, eR 6 k.val = 0 := h0R 6 (by norm_num) (by norm_num)
    have z0_7 : ∑ k : Fin r, eR 7 k.val = 0 := h0R 7 (by norm_num) (by norm_num)
    have z0_8 : ∑ k : Fin r, eR 8 k.val = 0 := h0R 8 (by norm_num) (by norm_num)
    have z0_9 : ∑ k : Fin r, eR 9 k.val = 0 := h0R 9 (by norm_num) (by norm_num)
    have z0_10 : ∑ k : Fin r, eR 10 k.val = 0 := h0R 10 (by norm_num) (by norm_num)
    have s1_1 := hSr 1 1
    have s1_2 := hSr 1 2
    have s1_3 := hSr 1 3
    have s1_4 := hSr 1 4
    have s1_5 := hSr 1 5
    have s1_6 := hSr 1 6
    have s1_7 := hSr 1 7
    have s1_8 := hSr 1 8
    have s1_9 := hSr 1 9
    have s1_10 := hSr 1 10
    have s2_1 := hSr 2 1
    have s2_2 := hSr 2 2
    have s2_3 := hSr 2 3
    have s2_4 := hSr 2 4
    have s2_5 := hSr 2 5
    have s2_6 := hSr 2 6
    have s2_7 := hSr 2 7
    have s2_8 := hSr 2 8
    have s2_9 := hSr 2 9
    have s2_10 := hSr 2 10
    have s3_1 := hSr 3 1
    have s3_2 := hSr 3 2
    have s3_3 := hSr 3 3
    have s3_4 := hSr 3 4
    have s3_5 := hSr 3 5
    have s3_6 := hSr 3 6
    have s3_7 := hSr 3 7
    have s3_8 := hSr 3 8
    have s3_9 := hSr 3 9
    have s3_10 := hSr 3 10
    have s4_1 := hSr 4 1
    have s4_2 := hSr 4 2
    have s4_3 := hSr 4 3
    have s5_1 := hSr 5 1
    have s5_2 := hSr 5 2
    have s5_3 := hSr 5 3
    have s6_1 := hSr 6 1
    have s6_2 := hSr 6 2
    have s6_3 := hSr 6 3
    have s7_1 := hSr 7 1
    have s7_2 := hSr 7 2
    have s7_3 := hSr 7 3
    have s8_1 := hSr 8 1
    have s8_2 := hSr 8 2
    have s8_3 := hSr 8 3
    have s9_1 := hSr 9 1
    have s9_2 := hSr 9 2
    have s9_3 := hSr 9 3
    have s10_1 := hSr 10 1
    have s10_2 := hSr 10 2
    have s10_3 := hSr 10 3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, z1_0, z2_0, z3_0, z4_0, z5_0, z6_0, z7_0, z8_0, z9_0, z10_0, z0_1, z0_2, z0_3, z0_4, z0_5, z0_6, z0_7, z0_8, z0_9, z0_10, s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9, s1_10, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8, s2_9, s2_10, s3_1, s3_2, s3_3, s3_4, s3_5, s3_6, s3_7, s3_8, s3_9, s3_10, s4_1, s4_2, s4_3, s5_1, s5_2, s5_3, s6_1, s6_2, s6_3, s7_1, s7_2, s7_3, s8_1, s8_2, s8_3, s9_1, s9_2, s9_3, s10_1, s10_2, s10_3]
    ring
  have hr2R : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
  have hcore : (r : ℝ) / 2 * (-5062412198689913460859 / 33554432000000000000000000 : ℝ) ≤ (4167080265760971198289 / 4194304000000000000000000 : ℝ) * S 1 1 + (-6002043107258488779107 / 41943040000000000000000000 : ℝ) * S 1 2 + (1102373461711102223717 / 20971520000000000000000000 : ℝ) * S 1 3 + (-54479122445019260879 / 2097152000000000000000000 : ℝ) * S 1 4 + (18165050157207118981 / 1048576000000000000000000 : ℝ) * S 1 5 + (-39332357113026345283 / 3355443200000000000000000 : ℝ) * S 1 6 + (7096330756107321181 / 838860800000000000000000 : ℝ) * S 1 7 + (-51953087914880552373 / 8388608000000000000000000 : ℝ) * S 1 8 + (19414453601642975161 / 4194304000000000000000000 : ℝ) * S 1 9 + (-36937117546999604139 / 16777216000000000000000000 : ℝ) * S 1 10 + (-2528194683557361820663 / 16777216000000000000000000 : ℝ) * S 2 1 + (154359595576849624807 / 8388608000000000000000000 : ℝ) * S 2 2 + (-95485672422745540233 / 16777216000000000000000000 : ℝ) * S 2 3 + (2523813602987504641 / 1048576000000000000000000 : ℝ) * S 2 4 + (-841518707133672299 / 524288000000000000000000 : ℝ) * S 2 5 + (1822120721926087757 / 1677721600000000000000000 : ℝ) * S 2 6 + (-328746413117006099 / 419430400000000000000000 : ℝ) * S 2 7 + (2406791888564439867 / 4194304000000000000000000 : ℝ) * S 2 8 + (-899398887047894519 / 2097152000000000000000000 : ℝ) * S 2 9 + (1711158248085710181 / 8388608000000000000000000 : ℝ) * S 2 10 + (59216573504793543939 / 1048576000000000000000000 : ℝ) * S 3 1 + (-48405075001373680581 / 8388608000000000000000000 : ℝ) * S 3 2 + (2842800201431083433 / 2097152000000000000000000 : ℝ) * S 3 3 + (-796052659985048961 / 2097152000000000000000000 : ℝ) * S 3 4 + (265428954201676779 / 1048576000000000000000000 : ℝ) * S 3 5 + (-574727089903208397 / 3355443200000000000000000 : ℝ) * S 3 6 + (103692069934386579 / 838860800000000000000000 : ℝ) * S 3 7 + (-759142070814667707 / 8388608000000000000000000 : ℝ) * S 3 8 + (283685322709473399 / 4194304000000000000000000 : ℝ) * S 3 9 + (-539727685686275301 / 16777216000000000000000000 : ℝ) * S 3 10 + (-23831618006244265767 / 838860800000000000000000 : ℝ) * S 4 1 + (26123990013166849221 / 10485760000000000000000000 : ℝ) * S 4 2 + (-8342204813904376129 / 20971520000000000000000000 : ℝ) * S 4 3 + (7946209795279208013 / 419430400000000000000000 : ℝ) * S 5 1 + (-8710558606638104919 / 5242880000000000000000000 : ℝ) * S 5 2 + (2781553043905938731 / 10485760000000000000000000 : ℝ) * S 5 3 + (-17205741721497308859 / 1342177280000000000000000 : ℝ) * S 6 1 + (18860768277829572417 / 16777216000000000000000000 : ℝ) * S 6 2 + (-6022831575189819533 / 33554432000000000000000000 : ℝ) * S 6 3 + (3104254184640848613 / 335544320000000000000000 : ℝ) * S 7 1 + (-3402853524114082719 / 4194304000000000000000000 : ℝ) * S 7 2 + (1086637264658590931 / 8388608000000000000000000 : ℝ) * S 7 3 + (-22726616910574962429 / 3355443200000000000000000 : ℝ) * S 8 1 + (24912698460061236327 / 41943040000000000000000000 : ℝ) * S 8 2 + (-7955401641025104123 / 83886080000000000000000000 : ℝ) * S 8 3 + (8492755045774581153 / 1677721600000000000000000 : ℝ) * S 9 1 + (-9309676243633790739 / 20971520000000000000000000 : ℝ) * S 9 2 + (2972869991773449911 / 41943040000000000000000000 : ℝ) * S 9 3 + (-16157956224794427747 / 6710886400000000000000000 : ℝ) * S 10 1 + (17712195912972299961 / 83886080000000000000000000 : ℝ) * S 10 2 + (-5656056595318804389 / 167772160000000000000000000 : ℝ) * S 10 3 :=
    aux5_core r S hSb hpair
  rw [hlhs_eval] at hsum2
  have hlower := mul_le_mul_of_nonneg_left hsum2 hrinv
  rw [step2] at hlower
  have hrbigR : (1000000000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrbig
  have hinv : (r : ℝ)⁻¹ ≤ (1 : ℝ) / 1000000000000 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hrbigR
  have hcore2 : (r : ℝ) * (334046876145335516261663457 / 335544320000000000000000000 : ℝ) - 2 ≤ (r : ℝ) * (41759023525791120728620969 / 41943040000000000000000000 : ℝ) + (4167080265760971198289 / 4194304000000000000000000 : ℝ) * S 1 1 + (-6002043107258488779107 / 41943040000000000000000000 : ℝ) * S 1 2 + (1102373461711102223717 / 20971520000000000000000000 : ℝ) * S 1 3 + (-54479122445019260879 / 2097152000000000000000000 : ℝ) * S 1 4 + (18165050157207118981 / 1048576000000000000000000 : ℝ) * S 1 5 + (-39332357113026345283 / 3355443200000000000000000 : ℝ) * S 1 6 + (7096330756107321181 / 838860800000000000000000 : ℝ) * S 1 7 + (-51953087914880552373 / 8388608000000000000000000 : ℝ) * S 1 8 + (19414453601642975161 / 4194304000000000000000000 : ℝ) * S 1 9 + (-36937117546999604139 / 16777216000000000000000000 : ℝ) * S 1 10 + (-2528194683557361820663 / 16777216000000000000000000 : ℝ) * S 2 1 + (154359595576849624807 / 8388608000000000000000000 : ℝ) * S 2 2 + (-95485672422745540233 / 16777216000000000000000000 : ℝ) * S 2 3 + (2523813602987504641 / 1048576000000000000000000 : ℝ) * S 2 4 + (-841518707133672299 / 524288000000000000000000 : ℝ) * S 2 5 + (1822120721926087757 / 1677721600000000000000000 : ℝ) * S 2 6 + (-328746413117006099 / 419430400000000000000000 : ℝ) * S 2 7 + (2406791888564439867 / 4194304000000000000000000 : ℝ) * S 2 8 + (-899398887047894519 / 2097152000000000000000000 : ℝ) * S 2 9 + (1711158248085710181 / 8388608000000000000000000 : ℝ) * S 2 10 + (59216573504793543939 / 1048576000000000000000000 : ℝ) * S 3 1 + (-48405075001373680581 / 8388608000000000000000000 : ℝ) * S 3 2 + (2842800201431083433 / 2097152000000000000000000 : ℝ) * S 3 3 + (-796052659985048961 / 2097152000000000000000000 : ℝ) * S 3 4 + (265428954201676779 / 1048576000000000000000000 : ℝ) * S 3 5 + (-574727089903208397 / 3355443200000000000000000 : ℝ) * S 3 6 + (103692069934386579 / 838860800000000000000000 : ℝ) * S 3 7 + (-759142070814667707 / 8388608000000000000000000 : ℝ) * S 3 8 + (283685322709473399 / 4194304000000000000000000 : ℝ) * S 3 9 + (-539727685686275301 / 16777216000000000000000000 : ℝ) * S 3 10 + (-23831618006244265767 / 838860800000000000000000 : ℝ) * S 4 1 + (26123990013166849221 / 10485760000000000000000000 : ℝ) * S 4 2 + (-8342204813904376129 / 20971520000000000000000000 : ℝ) * S 4 3 + (7946209795279208013 / 419430400000000000000000 : ℝ) * S 5 1 + (-8710558606638104919 / 5242880000000000000000000 : ℝ) * S 5 2 + (2781553043905938731 / 10485760000000000000000000 : ℝ) * S 5 3 + (-17205741721497308859 / 1342177280000000000000000 : ℝ) * S 6 1 + (18860768277829572417 / 16777216000000000000000000 : ℝ) * S 6 2 + (-6022831575189819533 / 33554432000000000000000000 : ℝ) * S 6 3 + (3104254184640848613 / 335544320000000000000000 : ℝ) * S 7 1 + (-3402853524114082719 / 4194304000000000000000000 : ℝ) * S 7 2 + (1086637264658590931 / 8388608000000000000000000 : ℝ) * S 7 3 + (-22726616910574962429 / 3355443200000000000000000 : ℝ) * S 8 1 + (24912698460061236327 / 41943040000000000000000000 : ℝ) * S 8 2 + (-7955401641025104123 / 83886080000000000000000000 : ℝ) * S 8 3 + (8492755045774581153 / 1677721600000000000000000 : ℝ) * S 9 1 + (-9309676243633790739 / 20971520000000000000000000 : ℝ) * S 9 2 + (2972869991773449911 / 41943040000000000000000000 : ℝ) * S 9 3 + (-16157956224794427747 / 6710886400000000000000000 : ℝ) * S 10 1 + (17712195912972299961 / 83886080000000000000000000 : ℝ) * S 10 2 + (-5656056595318804389 / 167772160000000000000000000 : ℝ) * S 10 3 - 2 := by
    linarith [hcore]
  have hnum : (995537 / 1000000 : ℝ) ≤ (r : ℝ)⁻¹ * ((r : ℝ) * (334046876145335516261663457 / 335544320000000000000000000 : ℝ) - 2) := by
    have hsimp : (r : ℝ)⁻¹ * ((r : ℝ) * (334046876145335516261663457 / 335544320000000000000000000 : ℝ) - 2) = (334046876145335516261663457 / 335544320000000000000000000 : ℝ) - 2 * (r : ℝ)⁻¹ := by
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

/-- 14-trial ideal recovery lower bound (`≥ 995537 / 1000000`): the 13 trials of `offsets13`
    plus the far right-neighbour trial `(0, 3)`. -/
theorem sine_pair_success_256_206_tight14 (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    (995537 / 1000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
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
