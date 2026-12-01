import ShorECDLP.Submission.Entrant.First20Signed

set_option Elab.async false

/-! ### Consolidated from `Schedule26.lean` -/
section
/-! Certified 25-body-window `(256, 206)` sine-windowed Shor ECDLP schedule (`Schedule25`, Wave 8B):
- First window: signed 20-bit 5-pass SelectSwap loader (`First20Signed`, `193,625` Toffolis,
  `524,288` `G`-only rows — all frozen during specialization), locally compiled onto scratch wire `0`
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

def specializeEntry (e : StraightEntry) (coeffs : List PointCoeff)
    (classify : ConstantBit e.coefficients.length → Bool ⊕ ConstantBit coeffs.length)
    (zero : ConstantBit coeffs.length) : StraightEntry where
  coefficients := coeffs
  finalCursor := e.finalCursor
  program := specialize classify zero e.program

theorem specializeEntry_instantiate (e : StraightEntry) (coeffs : List PointCoeff)
    (classify : ConstantBit e.coefficients.length → Bool ⊕ ConstantBit coeffs.length)
    (zero : ConstantBit coeffs.length) (Q : Point)
    (hz : readConstant coeffs.get Q zero = false)
    (agree : ∀ r, readConstant e.coefficients.get Q r =
      (classify r).elim id (readConstant coeffs.get Q)) :
    (specializeEntry e coeffs classify zero).instantiate Q = e.instantiate Q :=
  specialize_instantiate classify zero _ _ hz agree e.program Fin.elim0

theorem specialize_certificate (limits : Limits) (layout : DecodeLayout)
    (e : StraightEntry) (bounds : Bounds) (coeffs : List PointCoeff)
    (classify : ConstantBit e.coefficients.length → Bool ⊕ ConstantBit coeffs.length)
    (zero : ConstantBit coeffs.length)
    (hz : ∀ Q, readConstant coeffs.get Q zero = false)
    (agree : ∀ Q r, readConstant e.coefficients.get Q r =
      (classify r).elim id (readConstant coeffs.get Q))
    (h : Certificate { limits with coefficientRows := e.coefficients.length } layout e bounds)
    (ht : coeffs.length ≤ limits.coefficientRows) :
    Certificate limits layout (specializeEntry e coeffs classify zero) bounds := by
  have he (Q : Point) := specializeEntry_instantiate e coeffs classify zero Q (hz Q) (agree Q)
  refine ⟨?_, h.recordBudget, ht, h.candidateBudget, ?_, ?_, ?_⟩
  · simpa only [specializeEntry, specialize_slots] using h.gateBudget
  · exact (specialize_wellFormed classify zero e.program).mpr h.wellFormed
  · intro Q
    rw [he Q]
    exact h.resources Q
  · intro Q d hn hd
    rw [he Q]
    exact h.success Q d hn hd

-- Entry-level statements keep the very large program abstract during elaboration.
theorem specializeEntry_properties (e : StraightEntry) (coeffs : List PointCoeff)
    (classify : ConstantBit e.coefficients.length → Bool ⊕ ConstantBit coeffs.length)
    (zero : ConstantBit coeffs.length) :
    (specializeEntry e coeffs classify zero).program.gateSlots = e.program.gateSlots ∧
    (specializeEntry e coeffs classify zero).program.WellFormed = e.program.WellFormed ∧
    (specializeEntry e coeffs classify zero).finalCursor = e.finalCursor ∧
    (specializeEntry e coeffs classify zero).coefficients.length = coeffs.length :=
  ⟨specialize_slots classify zero e.program, specialize_wellFormed classify zero e.program, rfl, rfl⟩

theorem specialize_certificate_same_limits (limits : Limits) (layout : DecodeLayout)
    (e : StraightEntry) (bounds : Bounds) (coeffs : List PointCoeff)
    (classify : ConstantBit e.coefficients.length → Bool ⊕ ConstantBit coeffs.length)
    (zero : ConstantBit coeffs.length)
    (hz : ∀ Q, readConstant coeffs.get Q zero = false)
    (agree : ∀ Q r, readConstant e.coefficients.get Q r =
      (classify r).elim id (readConstant coeffs.get Q))
    (h : Certificate limits layout e bounds)
    (ht : coeffs.length ≤ limits.coefficientRows) :
    Certificate limits layout (specializeEntry e coeffs classify zero) bounds := by
  apply specialize_certificate limits layout e bounds coeffs classify zero hz agree
  · exact ⟨h.gateBudget, h.recordBudget, le_rfl, h.candidateBudget,
      h.wellFormed, h.resources, h.success⟩
  · exact ht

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


def reindexWindow {n m : Nat} (rows : Fin n → Fin m) (w : Window n) : Window m :=
  ⟨w.wires,w.count,fun start => reindexStraight rows (w.program start)⟩

/-- Lift an already proved physical model, preserving its full bank, cursor,
    ideal map and validity predicate. No point evaluation is used in construction. -/
def reindexModel {n m : Nat} (old : Fin n → PointCoeff) (fresh : Fin m → PointCoeff)
    (rows : Fin n → Fin m) (hcoeff : ∀ a, old a = fresh (rows a)) (Q : Point)
    (model : WindowModel (readConstant old Q)) : WindowModel (readConstant fresh Q) where
  physical := reindexWindow rows model.physical
  point := model.point
  bias := model.bias
  ideal := model.ideal
  valid := model.valid
  nodup := model.nodup
  coherent := by
    intro start history
    change CoherentlyImplementsOn
      ((reindexStraight rows (model.physical.program start)).instantiate (readConstant fresh Q) history)
      model.ideal model.valid
    rw [reindexStraight_instantiate]
    rw [readConstant_reindex rows old fresh Q (fun a => (hcoeff a).symm)]
    exact model.coherent start history

theorem reindexModel_step {n m : Nat} (old : Fin n → PointCoeff) (fresh : Fin m → PointCoeff)
    (rows : Fin n → Fin m) (hcoeff : ∀ a, old a = fresh (rows a)) (Q : Point)
    (model : WindowModel (readConstant old Q)) (prior bits : List Bool) :
    (reindexModel old fresh rows hcoeff Q model).step prior bits = model.step prior bits := rfl

theorem reindexModel_pointRule {n m : Nat} (old : Fin n → PointCoeff) (fresh : Fin m → PointCoeff)
    (rows : Fin n → Fin m) (hcoeff : ∀ a, old a = fresh (rows a)) (Q : Point)
    (model : WindowModel (readConstant old Q)) (root : BasisState)
    (h : PointRule root model) : PointRule root (reindexModel old fresh rows hcoeff Q model) := h


theorem four_coefficients (q y : Wire) (e : StraightEntry) :
    (ConditionalCatalyst.fourEntry q y e).coefficients = e.coefficients := rfl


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

theorem clear_relabel (e : Wire ≃ Wire) (ws : List Wire) (s : BasisState) :
    fourierClear (ws.map e) (relabelBasis e s) = relabelBasis e (fourierClear ws s) := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, fourierClear, ← relabelBasis_upd, ih]

theorem coefficient_relabel (e : Wire ≃ Wire) (dir : PhaseDir) (ws : List Wire)
    (prior bits : List Bool) (s : BasisState) :
    fourierBranchCoeff dir (ws.map e) prior bits (relabelBasis e s) =
      fourierBranchCoeff dir ws prior bits s := by
  induction ws generalizing prior bits s with
  | nil => cases bits <;> rfl
  | cons w ws ih =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, fourierBranchCoeff, relabelBasis_at, ← relabelBasis_upd, ih]

theorem fourier_relabel (e : Wire ≃ Wire) (dir : PhaseDir) (ws : List Wire)
    (prior bits : List Bool) (ψ : State) :
    fourierBranch dir (ws.map e) prior bits (relabelState e ψ) =
      relabelState e (fourierBranch dir ws prior bits ψ) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c =>
    have hs : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hs]
    simp only [map_smul, relabelState_ket, fourierBranch_ket, coefficient_relabel,
      clear_relabel]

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

theorem hadamards_relabel (e : Wire ≃ Wire) (ws : List Wire) (ψ : State) :
    Quantum.run ((ws.map e).map Gate.H) (relabelState e ψ) =
      relabelState e (Quantum.run (ws.map Gate.H) ψ) := by
  have he : (ws.map e).map Gate.H = (ws.map Gate.H).map (Gate.relabel e) := by
    simp only [List.map_map, Function.comp_def, Gate.relabel]
  rw [he]
  exact Quantum.run_relabel e _ ψ

theorem relabelModel_step {n : Nat} {read : ConstantBit n → Bool}
    (e : Wire ≃ Wire) (m : WindowModel read) (prior bits : List Bool) (ψ : State) :
    (relabelModel e m).step prior bits (relabelState e ψ) =
      relabelState e (m.step prior bits ψ) := by
  simp only [WindowModel.step, relabelModel, LinearMap.comp_apply, ← List.map_reverse,
    hadamards_relabel, relabelState_symm, fourier_relabel]

theorem root_relabel (e : Wire ≃ Wire) (he : e 836 = 836) :
    relabelBasis e initialRoot = initialRoot := by
  have hz : relabelBasis e zeroBasisState = zeroBasisState := rfl
  simp only [initialRoot, relabelBasis_upd, hz, he]

theorem relabelModel_pointRule {n : Nat} {read : ConstantBit n → Bool}
    (e : Wire ≃ Wire) (m : WindowModel read)
    (pointFrame : ∀ P s, relabelBasis e (pointWrite P s) = pointWrite P (relabelBasis e s))
    (he : e 836 = 836) (h : PointRule initialRoot m) :
    PointRule initialRoot (relabelModel e m) := by
  intro prior bits P
  have hk : ket (pointWrite P initialRoot) = relabelState e (ket (pointWrite P initialRoot)) := by
    rw [relabelState_ket, pointFrame, root_relabel e he]
  rw [hk, relabelModel_step, h]
  simp only [map_smul, map_list_sum, relabelState_ket, pointFrame, root_relabel e he,
    List.map_map, Function.comp_def, relabelModel, List.length_map]

theorem supported_relabel (e : Wire ≃ Wire) (V : BasisState → Prop) (ψ : State)
    (hψ : SupportedOn V ψ) :
    SupportedOn (fun s => V (relabelBasis e.symm s)) (relabelState e ψ) := by
  refine Support.linear V (fun s => V (relabelBasis e.symm s)) (relabelState e) ?_ ψ hψ
  intro s hs
  rw [relabelState_ket]
  exact supportedOn_ket _ _ (by simpa only [relabelBasis_symm] using hs)

theorem relabelModel_prepared {n : Nat} {read : ConstantBit n → Bool}
    (e : Wire ≃ Wire) (m : WindowModel read)
    (pointFrame : ∀ P s, relabelBasis e.symm (pointWrite P s) = pointWrite P (relabelBasis e.symm s))
    (he : e 836 = 836)
    (hp : ∀ ψ, SupportedOn (pointFamily initialRoot) ψ →
      SupportedOn m.valid (Quantum.run (m.physical.wires.reverse.map Gate.H) ψ))
    (ψ : State) (hψ : SupportedOn (pointFamily initialRoot) ψ) :
    SupportedOn (relabelModel e m).valid
      (Quantum.run ((relabelModel e m).physical.wires.reverse.map Gate.H) ψ) := by
  have hes : e.symm 836 = 836 := (Equiv.symm_apply_eq e).mpr he.symm
  have hs : SupportedOn (pointFamily initialRoot) (relabelState e.symm ψ) := by
    refine Support.linear (pointFamily initialRoot) (pointFamily initialRoot) (relabelState e.symm) ?_ ψ hψ
    intro s hs
    obtain ⟨P,rfl⟩ := hs
    rw [relabelState_ket, pointFrame, root_relabel e.symm hes]
    exact supportedOn_ket _ _ ⟨P,rfl⟩
  have hc := supported_relabel e m.valid _ (hp _ hs)
  have hh := hadamards_relabel e m.physical.wires.reverse (relabelState e.symm ψ)
  rw [relabelState_symm_right] at hh
  simpa only [relabelModel, ← List.map_reverse, hh] using hc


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

def interpretModel {n} {read : ConstantBit n→Bool} (m : WindowModel read)
    (point : Nat→Point) (bias : Point) : WindowModel read := {m with point:=point,bias:=bias}

theorem interpret_pointRule {n} {read : ConstantBit n→Bool} (m : WindowModel read)
    (point : Nat→Point) (bias : Point) (root : BasisState)
    (hm : PointRule root m) (hp : ∀ v, v<2^m.physical.wires.length → m.point v=point v) :
    PointRule root (interpretModel m point bias) := by
  intro prior output P
  change m.step prior output (ket (pointWrite P root)) = _
  rw [hm prior output P]
  apply congrArg (fun ψ : State => (((((Real.sqrt 2)⁻¹:ℝ):ℂ))^m.physical.wires.length) • ψ)
  apply congrArg List.sum
  apply List.map_congr_left
  intro input hi
  rw [hp _ (by simpa only [(fourierOutcomes_mem _ _).mp hi] using boolWordToNat_lt_pow_two input)]
  rfl

theorem inverse_pointFrame (P : Point) (s : BasisState) :
    relabelBasis TightSupport.compact17_7.symm (pointWrite P s) =
      pointWrite P (relabelBasis TightSupport.compact17_7.symm s) := by
  have h := congrArg (relabelBasis TightSupport.compact17_7.symm)
    (TightSupport.compact17_7_pointWrite P (relabelBasis TightSupport.compact17_7.symm s))
  have hr : relabelBasis TightSupport.compact17_7 (relabelBasis TightSupport.compact17_7.symm s)=s := by
    simpa only [Equiv.symm_symm] using relabelBasis_symm TightSupport.compact17_7.symm s
  simpa only [relabelBasis_symm,hr] using h.symm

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

theorem added_le_weight {n s e} (p : Straight n s e) : 4*added p ≤ weight4 p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => cases g <;> simp only [added,weight4,weightedLiteral] <;> omega
    | whenBit r b g => simp only [added,weight4]; omega
  | recordGate i b g p ih => simp only [added,weight4]; omega
  | measure w p ih => exact ih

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

theorem tmodel_of {lim : Limits} {lay : DecodeLayout} {e : StraightEntry} {q t m : Nat}
    (h : Certificate lim lay e ⟨q,t,m⟩) (Q : Point) : (resources (e.instantiate Q)).tModel ≤ t :=
  (h.resources Q).2.1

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

theorem dropped_affine18 {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (g : Gate) (hg : largePhase 26 g = true) :
    expectation read p history psi accept ≤
      (1 + 10 * charge18 g) * expectation read p history (applyGate g psi) accept +
        (charge18 g / 10 + (charge18 g) ^ 2) * normSq psi := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hd : 0 < (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) := by positivity
    have ha : (phaseAngle dir k / 2) ^ 2 ≤ ((6283186 / 1000000 : ℝ) / 2 ^ (k + 1)) ^ 2 := by
      have hpi := Real.pi_lt_d6
      have hb : 2 * Real.pi / (2 : ℝ) ^ k / 2 ≤ (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ, div_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have hz : 0 ≤ 2 * Real.pi / (2 : ℝ) ^ k / 2 := by positivity
      cases dir <;> simp only [phaseAngle, neg_div, neg_sq] <;> nlinarith
    simpa only [charge18, hg, if_true] using phase_affine read p history psi accept hp dir k t _ hd ha

theorem compose_bound18 (c d E F G M : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsmall : c + d ≤ 51 / 10000) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hF : F ≤ (1 + 10 * d) * E + (d / 10 + d ^ 2) * M)
    (hG : G ≤ (1 + (106 / 10) * c) * F + (112 / 1000) * c * M) :
    G ≤ (1 + (106 / 10) * (c + d)) * E + (112 / 1000) * (c + d) * M := by
  have hcoef : (1 + (106 / 10) * c) * (1 + 10 * d) ≤ 1 + (106 / 10) * (c + d) := by
    have hcd : c * d ≤ (51 / 10000) * d := mul_le_mul_of_nonneg_right (by linarith) hd
    nlinarith
  have herr : (1 + (106 / 10) * c) * (d / 10 + d ^ 2) + (112 / 1000) * c ≤ (112 / 1000) * (c + d) := by
    have hcd : c * d ≤ (51 / 10000) * d := mul_le_mul_of_nonneg_right (by linarith) hd
    have hdd : d * d ≤ (51 / 10000) * d := mul_le_mul_of_nonneg_right (by linarith) hd
    have hcdd : c * (d * d) ≤ (51 / 10000) * (d * d) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hd hd)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hF (show 0 ≤ 1 + (106 / 10) * c by positivity)
  have h1 := mul_le_mul_of_nonneg_right hcoef hE
  have h2 := mul_le_mul_of_nonneg_right herr hM
  nlinarith

theorem trim18_expectation {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (hb : cost18 p ≤ 51 / 10000) :
    expectation read (trim 26 p) history psi accept ≤
      (1 + (106 / 10) * cost18 p) * expectation read p history psi accept +
        (112 / 1000) * cost18 p * normSq psi := by
  induction p generalizing psi with
  | done => simp [trim, cost18, expectation]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp hb
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp hb
    have hm := normSq_xResetKraus_false_add_true w psi
    simp only [trim, cost18, expectation]
    apply (add_le_add h0 h1).trans_eq
    rw [← hm]; ring
  | recordGate i v g p ih =>
    by_cases hg : largePhase 26 g = true
    · have hc := charge18_nonneg g
      have ht := cost18_nonneg p
      have hb' : cost18 p ≤ 51 / 10000 := by
        simpa only [cost18] using (show charge18 g + cost18 p ≤ 51 / 10000 from hb) |> fun h => by linarith
      have hi := ih history psi accept hp.2 hb'
      have hs := dropped_affine18 read p history psi accept hp.2 g hg
      have hE := expectation_nonneg read p history (applyGate g psi) accept
      have hM := mass_nonneg psi
      have hidle := idle_affine (charge18 g) (expectation read p history psi accept) (normSq psi)
        hc (expectation_nonneg read p history psi accept) hM
      simp only [trim, hg, if_true, cost18, expectation]
      by_cases hr : history i = v
      · simp only [hr, if_true, run_singleton]
        simpa only [add_comm] using compose_bound18 (cost18 p) (charge18 g) _ _ _ _ ht hc
          (show cost18 p + charge18 g ≤ 51 / 10000 by simpa only [cost18, add_comm] using hb) hE hM hs hi
      · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
        simpa only [add_comm] using compose_bound18 (cost18 p) (charge18 g) _ _ _ _ ht hc
          (show cost18 p + charge18 g ≤ 51 / 10000 by simpa only [cost18, add_comm] using hb)
          (expectation_nonneg read p history psi accept) hM hidle hi
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
      have hz := charge18_false g hgf
      have hb' : cost18 p ≤ 51 / 10000 := by simpa only [cost18, hz, zero_add] using hb
      have hi := ih history (Quantum.run (if history i = v then [g] else []) psi) accept hp.2 hb'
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
      · have hc := charge18_nonneg g
        have ht := cost18_nonneg p
        have hb' : cost18 p ≤ 51 / 10000 := by
          simpa only [cost18] using (show charge18 g + cost18 p ≤ 51 / 10000 from hb) |> fun h => by linarith
        have hi := ih history psi accept hp.2 hb'
        have hs := dropped_affine18 read p history psi accept hp.2 g hg
        have hE := expectation_nonneg read p history (applyGate g psi) accept
        have hM := mass_nonneg psi
        simp only [trim, hg, if_true, cost18, expectation, TemplateGate.instantiate, run_singleton]
        simpa only [add_comm] using compose_bound18 (cost18 p) (charge18 g) _ _ _ _ ht hc
          (show cost18 p + charge18 g ≤ 51 / 10000 by simpa only [cost18, add_comm] using hb) hE hM hs hi
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge18_false g hgf
        have hb' : cost18 p ≤ 51 / 10000 := by simpa only [cost18, hz, zero_add] using hb
        have hi := ih history (Quantum.run [g] psi) accept hp.2 hb'
        have hn : normSq (Quantum.run [g] psi) = normSq psi := by
          apply normSq_run; simpa [CircuitWellFormed] using hp.1
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · have hc := charge18_nonneg g
        have ht := cost18_nonneg p
        have hb' : cost18 p ≤ 51 / 10000 := by
          simpa only [cost18] using (show charge18 g + cost18 p ≤ 51 / 10000 from hb) |> fun h => by linarith
        have hi := ih history psi accept hp.2 hb'
        have hs := dropped_affine18 read p history psi accept hp.2 g hg
        have hE := expectation_nonneg read p history (applyGate g psi) accept
        have hM := mass_nonneg psi
        have hidle := idle_affine (charge18 g) (expectation read p history psi accept) (normSq psi)
          hc (expectation_nonneg read p history psi accept) hM
        simp only [trim, hg, if_true, cost18, expectation, TemplateGate.instantiate]
        by_cases hr : read r = v
        · simp only [hr, if_true, run_singleton]
          simpa only [add_comm] using compose_bound18 (cost18 p) (charge18 g) _ _ _ _ ht hc
            (show cost18 p + charge18 g ≤ 51 / 10000 by simpa only [cost18, add_comm] using hb) hE hM hs hi
        · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
          simpa only [add_comm] using compose_bound18 (cost18 p) (charge18 g) _ _ _ _ ht hc
            (show cost18 p + charge18 g ≤ 51 / 10000 by simpa only [cost18, add_comm] using hb)
            (expectation_nonneg read p history psi accept) hM hidle hi
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        have hz := charge18_false g hgf
        have hb' : cost18 p ≤ 51 / 10000 := by simpa only [cost18, hz, zero_add] using hb
        have hi := ih history (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) accept hp.2 hb'
        have hn : normSq (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) = normSq psi :=
          normSq_template read (.whenBit r v g) hp.1 psi
        rw [hn] at hi
        simpa only [trim, hgf, Bool.false_eq_true, if_false, cost18, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi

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

theorem cost18_axis_exact [body : Single.WindowBody] [ledger : Single.ProducerResources body]
    {n} (ws : List (Window n))
    (hz : ∀ w ∈ ws, ∀ start, cost18 (w.program start) = 0)
    (start : Nat) (prior : List (Fin start)) :
    cost18 (axis ws start prior) =
      account18 ((ws.map (fun w => w.wires.length)).sum) prior.length := by
  induction ws generalizing start with
  | nil => simp [axis, cost18, account18]
  | cons w ws ih =>
    simp only [axis, cost18_cast, cost18_append, cost18_prepare]
    rw [hz w (by simp) start, zero_add]
    have hf := cost18_fourier_exact n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hi := ih (fun v hv s => hz v (List.mem_cons_of_mem w hv) s)
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    rw [hf, hi]
    simp only [bankPrior, nextPrior, List.length_append, List.length_reverse, List.length_ofFn,
      List.length_map, List.map_cons, List.sum_cons, account18_append]
    rw [Nat.add_comm w.wires.length prior.length]

def droppedSlots18 : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, prior => (prior - 25) + droppedSlots18 width (prior + 1)

def metadataDropped18 : List Nat → Nat → Nat
  | [], _ => 0
  | width :: ws, prior => droppedSlots18 width prior + metadataDropped18 ws (prior + width)

theorem removed18_append {n s m e} (p : Straight n s m) (q : Straight n m e) :
    removed 26 (p.append q) = removed 26 p + removed 26 q := by
  induction p with
  | done => simp [Straight.append, removed]
  | gate g p ih => cases g <;> simp [Straight.append, removed, ih, Nat.add_assoc]
  | recordGate i v g p ih => simp_all [Straight.append, removed, Nat.add_assoc]
  | measure w p ih => simp_all [Straight.append, removed]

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

theorem removed18_prepare {n s e} (ws : List Wire) (p : Straight n s e) :
    removed 26 (prepareOuterBank ws p) = removed 26 p := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [prepareOuterBank, removed, largePhase] using ih

theorem removed_fourier18 (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    removed 26 (fourierProgram n dir ws start prior) = droppedSlots18 ws.length prior.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp [fourierProgram, removed18_cast, removed18_feedback, removed, ih, droppedSlots18]; omega

theorem removed18_framed {n s m k e f} (p : Straight n s m) (q : Straight n m k)
    (r : Straight n k e) (h : e = f) :
    removed 26 (Single.framed p q r h) = removed 26 p + removed 26 q + removed 26 r := by
  simp [Single.framed, removed, removed18_cast, removed18_append, largePhase, Nat.add_assoc]

theorem removed_axis18 [body : Single.WindowBody] [ledger : Single.ProducerResources body] {n}
    (ws : List (Single.Window n)) (widths : List Nat)
    (hw : List.Forall₂ (fun w c => w.wires.length = c) ws widths)
    (start : Nat) (prior : List (Fin start)) :
    metadataDropped18 widths prior.length ≤ removed 26 (Single.axis ws start prior) := by
  induction ws generalizing widths start with
  | nil => cases hw; simp [metadataDropped18, Single.axis, removed]
  | cons w ws ih =>
    cases hw with
    | cons head tail =>
      rename_i c widths
      simp only [Single.axis, removed18_cast, removed18_append, removed18_prepare, removed_fourier18,
        bankPrior_length]
      have ht := ih widths tail (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
      rw [Single.nextPrior_length] at ht
      simp only [metadataDropped18]
      rw [head] at *
      omega

theorem dropped_weight18 (g : Gate) (hg : largePhase 26 g = true) :
    ConditionalCatalyst.weightedGate g = 1 ∧ ConditionalCatalyst.weightedLiteral g = 1 := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hk : k ≠ 2 := by omega
    simp [ConditionalCatalyst.weightedGate, ConditionalCatalyst.weightedLiteral,
      ConditionalCatalyst.phaseTwoGate_P, hk, tCost]

theorem weight4_trim18 {n s e} (p : Straight n s e) :
    ConditionalCatalyst.weight4 (trim 26 p) + removed 26 p = ConditionalCatalyst.weight4 p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : largePhase 26 g = true
      · have hw := (dropped_weight18 g hg).2
        simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight4, hw]; omega
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
          ConditionalCatalyst.weight4]; omega
    | whenBit r v g =>
      by_cases hg : largePhase 26 g = true
      · have hw := (dropped_weight18 g hg).1
        simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight4, hw]; omega
      · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
        simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
          ConditionalCatalyst.weight4]; omega
  | recordGate i v g p ih =>
    by_cases hg : largePhase 26 g = true
    · have hw := (dropped_weight18 g hg).1
      simp only [trim, hg, if_true, removed, Bool.toNat_true, ConditionalCatalyst.weight4, hw]; omega
    · have hgf : largePhase 26 g = false := Bool.eq_false_iff.mpr hg
      simp only [trim, hgf, Bool.false_eq_true, if_false, removed, Bool.toNat_false, zero_add,
        ConditionalCatalyst.weight4]; omega
  | measure w p ih => exact ih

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

theorem trim18_added {n s e} (p : Straight n s e) : added (trim 26 p) = added p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => cases g <;> simp [trim, largePhase, added, ih] <;> split_ifs <;> simp_all [added]
    | whenBit r v g => simp only [trim]; split_ifs <;> simpa only [added] using ih
  | recordGate i v g p ih => simp only [trim]; split_ifs <;> simpa only [added] using ih
  | measure w p ih => exact ih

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

private theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h1 := Real.abs_sin_sub_sin_le x 0
  rw [Real.sin_zero, sub_zero, sub_zero, abs_of_nonneg hx] at h1
  exact (abs_le.mp h1).2

private theorem cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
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

private theorem sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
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

private theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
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

private theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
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

private theorem cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) :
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

private theorem sin_ge_septic {x : ℝ} (hx : 0 ≤ x) :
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

private theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [← Real.sin_pi_div_two_sub a, ← Real.sin_pi_div_two_sub b]
  have h := Real.abs_sin_sub_sin_le (Real.pi / 2 - a) (Real.pi / 2 - b)
  have heq : (Real.pi / 2 - a) - (Real.pi / 2 - b) = -(a - b) := by ring
  rwa [heq, abs_neg] at h

private theorem sum_sin_arith_telescope (M : ℕ) (α β : ℝ) :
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

private theorem sum_sin_1024_le : ∑ u ∈ range 1024, Real.sin (Real.pi * (u : ℝ) / 1024) ≤ 652 := by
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

private theorem sum_sin_cos_1024_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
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

private theorem cosLoQ_le_cos (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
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

private theorem cos_le_cosHiQ (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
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

private theorem cos_add_int_mul_pi_sq (x : ℝ) (k : ℤ) :
    Real.cos (x + (k : ℝ) * Real.pi) ^ 2 = Real.cos x ^ 2 := by
  rw [Real.cos_add_int_mul_pi, mul_pow]
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [h1, one_mul]

/-! ### Part 3: Exact `d`-disjoint cosine Fourier average and `497519 / 500000` theorem -/

private theorem sum_cos_int_eval (r : ℕ) (hr : 0 < r) (M : ℤ) :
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

private theorem sum_cos_mul_cos_eq (r : ℕ) (hr : 0 < r) (A B : ℤ) :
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

private theorem cross13_tight_pointwise (p1 p3 p5 q1 q3 q5 u3L u5L l1L u3R u5R l1R : ℝ)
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

def U3c0Q : ℚ := 3147 / 25000000
def U3c1Q : ℚ := 162283 / 12500000
def U3c2Q : ℚ := 277063 / 50000000
def U3c3Q : ℚ := 89789 / 50000000

def U5c0Q : ℚ := 623 / 100000000
def U5c1Q : ℚ := 12139 / 5000000
def U5c2Q : ℚ := 47279 / 100000000
def U5c3Q : ℚ := 3059 / 20000000

def L1c0Q : ℚ := 496091 / 1000000
def L1c1Q : ℚ := 19278121 / 25000000
def L1c2Q : ℚ := 17172697 / 20000000
def L1c3Q : ℚ := 5024041 / 12500000

def subOK512 (j : Fin 512) : Bool :=
  let t0 : ℚ := (j.val : ℚ) / 1024
  let t1 : ℚ := ((j.val + 1 : ℕ) : ℚ) / 1024
  let clo : ℚ := (cosLoQ t1) ^ 2
  let chi : ℚ := (cosHiQ t0) ^ 2
  let k3 : ℚ := (508 / 10000) * (smallSumQ 15 (2 - t1) + smallSumQ 14 (2 + t0)) + 14 / 1000000
  let k5 : ℚ := (508 / 10000) * (smallSumQ 14 (3 - t1) + smallSumQ 13 (3 + t0)) + 14 / 1000000
  let rlo : ℚ := reLoQ t1
  decide (0 ≤ cosLoQ t1 ∧ cosHiQ t0 ≤ 1 ∧ 0 ≤ rlo ∧
    k3 * clo ≤ U3c0Q + U3c1Q * clo - U3c2Q * clo ^ 2 + U3c3Q * clo ^ 3 ∧
    k3 * chi ≤ U3c0Q + U3c1Q * chi - U3c2Q * chi ^ 2 + U3c3Q * chi ^ 3 ∧
    k5 * clo ≤ U5c0Q + U5c1Q * clo - U5c2Q * clo ^ 2 + U5c3Q * clo ^ 3 ∧
    k5 * chi ≤ U5c0Q + U5c1Q * chi - U5c2Q * chi ^ 2 + U5c3Q * chi ^ 3 ∧
    L1c0Q + L1c1Q * chi - L1c2Q * chi ^ 2 + L1c3Q * chi ^ 3 ≤ rlo ^ 2)

theorem all_subOK512 : ∀ j : Fin 512, subOK512 j = true := by
  decide +kernel

private theorem concave_cubic_ge_lin {a0 a1 a2 a3 K clo chi c : ℝ} (ha2 : 0 ≤ a2) (ha23 : 3 * a3 ≤ a2)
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

private theorem cubic_mono {b0 b1 b2 b3 x y : ℝ} (hb3 : 0 < b3) (hdisc : b2 ^ 2 ≤ 3 * b1 * b3) (hxy : x ≤ y) :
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

private theorem exists_sub512 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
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

private theorem cos_sq_bounds_sub512 (j : Fin 512) {t : ℝ}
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

private theorem chi_le_one512 (j : Fin 512) :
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

private theorem box3_tight_c3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((508 / 10000 : ℝ) *
      ((∑ k ∈ range 15, 1 / ((2 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 14, 1 / ((2 + t + k) ^ 2 - 1 / 4) ^ 2)) + 14 / 1000000) *
      Real.cos (Real.pi * t) ^ 2 ≤
    (3147 / 25000000 : ℝ) + (162283 / 12500000 : ℝ) * Real.cos (Real.pi * t) ^ 2 - (277063 / 50000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2 + (89789 / 50000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 := by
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
  set K3q : ℚ := (508 / 10000) * (smallSumQ 15 (2 - t1q) + smallSumQ 14 (2 + t0q)) + 14 / 1000000
  have hKle : (508 / 10000 : ℝ) *
      ((∑ k ∈ range 15, 1 / ((2 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 14, 1 / ((2 + t + k) ^ 2 - 1 / 4) ^ 2)) + 14 / 1000000 ≤ (K3q : ℝ) := by
    dsimp only [K3q]; push_cast; linarith
  have h1 : (K3q : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ≤
      (3147 / 25000000 : ℝ) + (162283 / 12500000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) - (277063 / 50000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 2 + (89789 / 50000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.1
    dsimp only [U3c0Q, U3c1Q, U3c2Q, U3c3Q] at h; push_cast at h ⊢; exact h
  have h2 : (K3q : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ≤
      (3147 / 25000000 : ℝ) + (162283 / 12500000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) - (277063 / 50000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (89789 / 50000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.1
    dsimp only [U3c0Q, U3c1Q, U3c2Q, U3c3Q] at h; push_cast at h ⊢; exact h
  have hq := concave_cubic_ge_lin (by norm_num : (0 : ℝ) ≤ 277063 / 50000000) (by norm_num : 3 * (89789 / 50000000 : ℝ) ≤ 277063 / 50000000)
    (by rw [Rat.cast_pow]; positivity) (chi_le_one512 j) hcs.1 hcs.2 h1 h2
  exact (mul_le_mul_of_nonneg_right hKle (sq_nonneg _)).trans hq

private theorem box5_tight_c3 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((508 / 10000 : ℝ) *
      ((∑ k ∈ range 14, 1 / ((3 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 13, 1 / ((3 + t + k) ^ 2 - 1 / 4) ^ 2)) + 14 / 1000000) *
      Real.cos (Real.pi * t) ^ 2 ≤
    (623 / 100000000 : ℝ) + (12139 / 5000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 - (47279 / 100000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2 + (3059 / 20000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 := by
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
  set K5q : ℚ := (508 / 10000) * (smallSumQ 14 (3 - t1q) + smallSumQ 13 (3 + t0q)) + 14 / 1000000
  have hKle : (508 / 10000 : ℝ) *
      ((∑ k ∈ range 14, 1 / ((3 - t + k) ^ 2 - 1 / 4) ^ 2) +
       (∑ k ∈ range 13, 1 / ((3 + t + k) ^ 2 - 1 / 4) ^ 2)) + 14 / 1000000 ≤ (K5q : ℝ) := by
    dsimp only [K5q]; push_cast; linarith
  have h1 : (K5q : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ≤
      (623 / 100000000 : ℝ) + (12139 / 5000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) - (47279 / 100000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 2 + (3059 / 20000000 : ℝ) * (((cosLoQ t1q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.2.1
    dsimp only [U5c0Q, U5c1Q, U5c2Q, U5c3Q] at h; push_cast at h ⊢; exact h
  have h2 : (K5q : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ≤
      (623 / 100000000 : ℝ) + (12139 / 5000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) - (47279 / 100000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (3059 / 20000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.2.2.1
    dsimp only [U5c0Q, U5c1Q, U5c2Q, U5c3Q] at h; push_cast at h ⊢; exact h
  have hq := concave_cubic_ge_lin (by norm_num : (0 : ℝ) ≤ 47279 / 100000000) (by norm_num : 3 * (3059 / 20000000 : ℝ) ≤ 47279 / 100000000)
    (by rw [Rat.cast_pow]; positivity) (chi_le_one512 j) hcs.1 hcs.2 h1 h2
  exact (mul_le_mul_of_nonneg_right hKle (sq_nonneg _)).trans hq

theorem sine_neighbor_mass3_c3 (m : ℕ) (hm : 204 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    let c := Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
    1 - ((3447 / 25000000 : ℝ) + (162283 / 12500000 : ℝ) * c - (277063 / 50000000 : ℝ) * c ^ 2 + (89789 / 50000000 : ℝ) * c ^ 3) ≤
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
      1 - ((3447 / 25000000 : ℝ) + (162283 / 12500000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 - (277063 / 50000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 2 + (89789 / 50000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 3) ≤
      ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 := by
    by_cases hs : 0 ≤ σ
    · have hcirc := sine_circular_mass_two_tight m hm β (2 - σ) (2 + σ) 15 14
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      have hbox := box3_tight_c3 σ hs hσ.2
      rw [hcos_eq, abs_of_nonneg hs] at hcirc ⊢
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 2 - σ ∨ phiL (2 ^ m) x b < 2 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      linarith
    · have hcirc := sine_circular_mass_two_tight m hm β (2 - σ) (2 + σ) 14 15
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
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
    1 - ((1823 / 100000000 : ℝ) + (12139 / 5000000 : ℝ) * c - (47279 / 100000000 : ℝ) * c ^ 2 + (3059 / 20000000 : ℝ) * c ^ 3) ≤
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
      1 - ((1823 / 100000000 : ℝ) + (12139 / 5000000 : ℝ) * Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2 - (47279 / 100000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 2 + (3059 / 20000000 : ℝ) * (Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2) ^ 3) ≤
      ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 := by
    by_cases hs : 0 ≤ σ
    · have hcirc := sine_circular_mass_two_tight m hm β (3 - σ) (3 + σ) 14 13
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      have hbox := box5_tight_c3 σ hs hσ.2
      rw [hcos_eq, abs_of_nonneg hs] at hcirc ⊢
      change _ ≤ ∑ b ∈ range (2 ^ m),
        if phiR (2 ^ m) x b < 3 - σ ∨ phiL (2 ^ m) x b < 3 + σ
        then Complex.normSq (sinePhaseAmplitude m β b) else 0 at hcirc
      linarith
    · have hcirc := sine_circular_mass_two_tight m hm β (3 - σ) (3 + σ) 13 14
        (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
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

private theorem sinePhaseAmplitude_peak_lower_c3 (m : ℕ) (hm : 10 ≤ m) (β : ℝ) (a : ℕ) (z : ℤ)
    (hdist : |((2 ^ m : ℕ) : ℝ) * β - ((a : ℝ) + (z : ℝ) * ((2 ^ m : ℕ) : ℝ))| ≤ 1 / 2) :
    let c := Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * β) ^ 2
    (496091 / 1000000 : ℝ) + (19278121 / 25000000 : ℝ) * c - (17172697 / 20000000 : ℝ) * c ^ 2 + (5024041 / 12500000 : ℝ) * c ^ 3 ≤
      Complex.normSq (sinePhaseAmplitude m β a) := by
  dsimp only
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
  have hL1_chi : (496091 / 1000000 : ℝ) + (19278121 / 25000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) - (17172697 / 20000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (5024041 / 12500000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 ≤ ((reLoQ t1q : ℚ) : ℝ) ^ 2 := by
    have h := Rat.cast_le (K := ℝ).mpr hj.2.2.2.2.2.2.2
    dsimp only [L1c0Q, L1c1Q, L1c2Q, L1c3Q] at h; push_cast at h ⊢; exact h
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
  have hL1_mono : (496091 / 1000000 : ℝ) + (19278121 / 25000000 : ℝ) * Real.cos (Real.pi * t) ^ 2 - (17172697 / 20000000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 2 + (5024041 / 12500000 : ℝ) * (Real.cos (Real.pi * t) ^ 2) ^ 3 ≤
      (496091 / 1000000 : ℝ) + (19278121 / 25000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) - (17172697 / 20000000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 2 + (5024041 / 12500000 : ℝ) * (((cosHiQ t0q ^ 2 : ℚ) : ℝ)) ^ 3 :=
    cubic_mono (by norm_num) (by norm_num) hcs.2
  rw [hcos_eq]
  linarith

theorem sine_neighbor_mass1_c3 (m : ℕ) (hm : 10 ≤ m) (r : ℕ) (hr : 0 < r) (k : Fin r) :
    let c := Real.cos (Real.pi * ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
    (496091 / 1000000 : ℝ) + (19278121 / 25000000 : ℝ) * c - (17172697 / 20000000 : ℝ) * c ^ 2 + (5024041 / 12500000 : ℝ) * c ^ 3 ≤
      sineNeighborMass m r 0 k := by
  classical
  dsimp only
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
  exact (sinePhaseAmplitude_peak_lower_c3 m hm ((k.val : ℝ) / r) a.val z hdist).trans hsingle

private theorem sine_pair_success_256_206_aux3 (r d : ℕ) (hr : r.Prime) (hrbig : 1000000 ≤ r)
    (hndvdd : ¬ r ∣ d)
    (hrec_pair : ∀ (k : Fin r), k.val ≠ 0 → ∀ (a : Fin (2 ^ 256)) (b : Fin (2 ^ 206)) (i j : ℤ),
      (i, j) ∈ offsets13 →
      neighborWord 256 a.val i = (reducedPeak r 256 k).val →
      neighborWord 206 b.val j = (reducedPeak r 206 ⟨d * k.val % r, Nat.mod_lt _ hr.pos⟩).val →
      pairRecovered256 d a.val b.val = true) :
    (995187 / 1000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
      if pairRecovered256 d a.val b.val then sinePairMass r 256 206 d (a, b) else 0 := by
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
  let good : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → Prop := fun k a b =>
    k.val ≠ 0 ∧ (G1 k a b ∨ G2 k a b ∨ G3 k a b)
  let F : Fin r → Fin (2 ^ 256) → Fin (2 ^ 206) → ℝ := fun k a b =>
    if good k a b then A k a * B k b else 0
  let cL : Fin r → ℝ := fun k => Real.cos (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) ^ 2
  let cR : Fin r → ℝ := fun k => Real.cos (Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r)) ^ 2
  let U3 : ℝ → ℝ := fun c => (3447 / 25000000 : ℝ) + (162283 / 12500000 : ℝ) * c - (277063 / 50000000 : ℝ) * c ^ 2 + (89789 / 50000000 : ℝ) * c ^ 3
  let U5 : ℝ → ℝ := fun c => (1823 / 100000000 : ℝ) + (12139 / 5000000 : ℝ) * c - (47279 / 100000000 : ℝ) * c ^ 2 + (3059 / 20000000 : ℝ) * c ^ 3
  let L1 : ℝ → ℝ := fun c => (496091 / 1000000 : ℝ) + (19278121 / 25000000 : ℝ) * c - (17172697 / 20000000 : ℝ) * c ^ 2 + (5024041 / 12500000 : ℝ) * c ^ 3
  have hrec : ∀ k a b, good k a b → pairRecovered256 d a.val b.val = true := by
    intro k a b ⟨hk, h⟩
    rcases h with ⟨⟨i, hi1, hi2, hi⟩, ⟨j, hj1, hj2, hj⟩⟩ |
      ⟨⟨⟨i, hi1, hi2, hi⟩, _⟩, ⟨j, hj1, hj2, hj⟩⟩ |
      ⟨⟨i, hi1, hi2, hi⟩, ⟨⟨j, hj1, hj2, hj⟩, _⟩⟩
    · have hp : (i, j) ∈ offsets13 := by
        have hi' : i = -1 ∨ i = 0 ∨ i = 1 := by omega
        have hj' : j = -1 ∨ j = 0 ∨ j = 1 := by omega
        rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> decide
      exact hrec_pair k hk a b i j hp hi hj
    · have hp : (i, j) ∈ offsets13 := by
        have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
        have hj' : j = 0 := by omega
        subst hj'
        rcases hi' with rfl | rfl | rfl | rfl | rfl <;> decide
      exact hrec_pair k hk a b i j hp hi hj
    · have hp : (i, j) ∈ offsets13 := by
        have hi' : i = 0 := by omega
        have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
        subst hi'
        rcases hj' with rfl | rfl | rfl | rfl | rfl <;> decide
      exact hrec_pair k hk a b i j hp hi hj
  have step1 :
      ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), (r : ℝ)⁻¹ * ∑ k : Fin r, F k a b ≤
        ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
          if pairRecovered256 d a.val b.val then sinePairMass r 256 206 d (a, b) else 0 := by
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    by_cases hp : pairRecovered256 d a.val b.val = true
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
  have hL1_range : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ L1 c ∧ L1 c ≤ 1 := fun c hc0 hc1 => by
    have hm0 := cubic_mono (b0 := (496091 / 1000000 : ℝ)) (b1 := (19278121 / 25000000 : ℝ)) (b2 := (17172697 / 20000000 : ℝ)) (b3 := (5024041 / 12500000 : ℝ)) (by norm_num) (by norm_num) hc0
    have hm1 := cubic_mono (b0 := (496091 / 1000000 : ℝ)) (b1 := (19278121 / 25000000 : ℝ)) (b2 := (17172697 / 20000000 : ℝ)) (b3 := (5024041 / 12500000 : ℝ)) (by norm_num) (by norm_num) hc1
    dsimp only [L1]; constructor <;> nlinarith [hm0, hm1]
  have hpoint_k (k : Fin r) :
      (1 - (U3 (cL k) - (U3 (cL k) - U5 (cL k)) * L1 (cR k)) -
           (U3 (cR k) - (U3 (cR k) - U5 (cR k)) * L1 (cL k))) -
        (if k.val = 0 then (1 : ℝ) else 0) ≤
      ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b := by
    have hcL0 : 0 ≤ cL k := sq_nonneg _
    have hcL1 : cL k ≤ 1 := by dsimp [cL]; nlinarith [Real.cos_sq_le_one (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r))]
    have hcR0 : 0 ≤ cR k := sq_nonneg _
    have hcR1 : cR k ≤ 1 := by dsimp [cR]; nlinarith [Real.cos_sq_le_one (Real.pi * ((2 ^ 206 : ℕ) : ℝ) * (((kR k).val : ℝ) / r))]
    by_cases hk : k.val = 0
    · rw [if_pos hk]
      have h0 : 0 ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b :=
        Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by
          dsimp only [F, A, B]; split_ifs
          · exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
          · exact le_rfl))
      have hU3L : 0 ≤ U3 (cL k) := by
        have hm := cubic_mono (b0 := (3447 / 25000000 : ℝ)) (b1 := (162283 / 12500000 : ℝ)) (b2 := (277063 / 50000000 : ℝ)) (b3 := (89789 / 50000000 : ℝ)) (by norm_num) (by norm_num) hcL0
        dsimp only [U3]; nlinarith [hm]
      have hU5L : 0 ≤ U5 (cL k) := by
        have hm := cubic_mono (b0 := (1823 / 100000000 : ℝ)) (b1 := (12139 / 5000000 : ℝ)) (b2 := (47279 / 100000000 : ℝ)) (b3 := (3059 / 20000000 : ℝ)) (by norm_num) (by norm_num) hcL0
        dsimp only [U5]; nlinarith [hm]
      have hU3R : 0 ≤ U3 (cR k) := by
        have hm := cubic_mono (b0 := (3447 / 25000000 : ℝ)) (b1 := (162283 / 12500000 : ℝ)) (b2 := (277063 / 50000000 : ℝ)) (b3 := (89789 / 50000000 : ℝ)) (by norm_num) (by norm_num) hcR0
        dsimp only [U3]; nlinarith [hm]
      have hU5R : 0 ≤ U5 (cR k) := by
        have hm := cubic_mono (b0 := (1823 / 100000000 : ℝ)) (b1 := (12139 / 5000000 : ℝ)) (b2 := (47279 / 100000000 : ℝ)) (b3 := (3059 / 20000000 : ℝ)) (by norm_num) (by norm_num) hcR0
        dsimp only [U5]; nlinarith [hm]
      have hL1L := hL1_range (cL k) hcL0 hcL1
      have hL1R := hL1_range (cR k) hcR0 hcR1
      nlinarith
    · rw [if_neg hk, sub_zero]
      have hsplit : ∀ a b, F k a b =
          (if G1 k a b then A k a * B k b else 0) +
          (if G2 k a b then A k a * B k b else 0) +
          (if G3 k a b then A k a * B k b else 0) := by
        intro a b; dsimp only [F, good]
        by_cases h1 : G1 k a b
        · simp [hk, h1, show ¬ G2 k a b from fun h => h.1.2 h1.1, show ¬ G3 k a b from fun h => h.2.2 h1.2]
        · by_cases h2 : G2 k a b
          · simp [hk, h1, h2, show ¬ G3 k a b from fun h => h2.1.2 (goodNeighbor_mono (by decide) h.1)]
          · by_cases h3 : G3 k a b <;> simp [hk, h1, h2, h3]
      have hsum_eq : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206), F k a b) =
          sineNeighborMass 256 r 1 k * sineNeighborMass 206 r 1 (kR k) +
          (sineNeighborMass 256 r 2 k - sineNeighborMass 256 r 1 k) * sineNeighborMass 206 r 0 (kR k) +
          sineNeighborMass 256 r 0 k * (sineNeighborMass 206 r 2 (kR k) - sineNeighborMass 206 r 1 (kR k)) := by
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
        rw [hS1, hS2, hS3]
      rw [hsum_eq]
      exact cross13_tight_pointwise
        (sineNeighborMass 256 r 0 k) (sineNeighborMass 256 r 1 k) (sineNeighborMass 256 r 2 k)
        (sineNeighborMass 206 r 0 (kR k)) (sineNeighborMass 206 r 1 (kR k)) (sineNeighborMass 206 r 2 (kR k))
        (U3 (cL k)) (U5 (cL k)) (L1 (cL k)) (U3 (cR k)) (U5 (cR k)) (L1 (cR k))
        (sineNeighborMass_mono 256 r 1 2 (by decide) k) (sineNeighborMass_le_one 256 (by decide) r 2 k)
        (sineNeighborMass_mono 206 r 1 2 (by decide) (kR k)) (sineNeighborMass_le_one 206 (by decide) r 2 (kR k))
        (sine_neighbor_mass3_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass5_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass1_c3 256 (by decide) r hr.pos k)
        (sine_neighbor_mass3_c3 206 (by decide) r hr.pos (kR k))
        (sine_neighbor_mass5_c3 206 (by decide) r hr.pos (kR k))
        (sine_neighbor_mass1_c3 206 (by decide) r hr.pos (kR k))
        (hL1_range (cL k) hcL0 hcL1) (hL1_range (cR k) hcR0 hcR1)
  -- Express `cL`, `cR` in the exact Fourier basis (third harmonics included)
  let AL : ℤ := ((2 ^ 256 : ℕ) : ℤ)
  let AR : ℤ := ((2 ^ 206 : ℕ) : ℤ) * (d : ℤ)
  let eL1 : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * (AL : ℝ) * (k : ℝ) / r)
  let eL2 : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * ((2 * AL : ℤ) : ℝ) * (k : ℝ) / r)
  let eL3 : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * ((3 * AL : ℤ) : ℝ) * (k : ℝ) / r)
  let eR1 : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * (AR : ℝ) * (k : ℝ) / r)
  let eR2 : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * ((2 * AR : ℤ) : ℝ) * (k : ℝ) / r)
  let eR3 : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * ((3 * AR : ℤ) : ℝ) * (k : ℝ) / r)
  have hcos_prod : ∀ X : ℝ, Real.cos X * Real.cos (2 * X) = (Real.cos X + Real.cos (3 * X)) / 2 := by
    intro X
    have h := Real.cos_add_cos (3 * X) X
    rw [show (3 * X + X) / 2 = 2 * X by ring, show (3 * X - X) / 2 = X by ring] at h
    linarith
  have hcube : ∀ (c e1 e2 e3 : ℝ), c = (1 + e1) / 2 → e1 ^ 2 = (1 + e2) / 2 → e1 * e2 = (e1 + e3) / 2 →
      c ^ 3 = 10 / 32 + 15 / 32 * e1 + 6 / 32 * e2 + e3 / 32 := by
    intro c e1 e2 e3 hc h2 h3
    rw [hc]; linear_combination (3 / 8 + e1 / 8) * h2 + (1 / 16) * h3
  have hcL_eq : ∀ k : Fin r, cL k = (1 + eL1 k.val) / 2 ∧ cL k ^ 2 = 3 / 8 + eL1 k.val / 2 + eL2 k.val / 8 ∧
      cL k ^ 3 = 10 / 32 + 15 / 32 * eL1 k.val + 6 / 32 * eL2 k.val + eL3 k.val / 32 := by
    intro k
    have h1 : cL k = (1 + eL1 k.val) / 2 := by
      dsimp only [cL, eL1]
      have hAL : (AL : ℝ) = ((2 ^ 256 : ℕ) : ℝ) := by dsimp only [AL]; exact Int.cast_natCast _
      rw [hAL, Real.cos_sq, show 2 * (Real.pi * ((2 ^ 256 : ℕ) : ℝ) * ((k.val : ℝ) / r)) =
        2 * Real.pi * ((2 ^ 256 : ℕ) : ℝ) * (k.val : ℝ) / r by ring]; ring
    have h2 : eL1 k.val ^ 2 = (1 + eL2 k.val) / 2 := by
      dsimp only [eL1, eL2]
      have h2AL : ((2 * AL : ℤ) : ℝ) = 2 * (AL : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      rw [Real.cos_sq, h2AL, show 2 * (2 * Real.pi * (AL : ℝ) * (k.val : ℝ) / r) =
        2 * Real.pi * (2 * (AL : ℝ)) * (k.val : ℝ) / r by ring]; ring
    have h3 : eL1 k.val * eL2 k.val = (eL1 k.val + eL3 k.val) / 2 := by
      dsimp only [eL1, eL2, eL3]
      have h2AL : ((2 * AL : ℤ) : ℝ) = 2 * (AL : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      have h3AL : ((3 * AL : ℤ) : ℝ) = 3 * (AL : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      rw [h2AL, h3AL, show 2 * Real.pi * (2 * (AL : ℝ)) * (k.val : ℝ) / r = 2 * (2 * Real.pi * (AL : ℝ) * (k.val : ℝ) / r) by ring,
        show 2 * Real.pi * (3 * (AL : ℝ)) * (k.val : ℝ) / r = 3 * (2 * Real.pi * (AL : ℝ) * (k.val : ℝ) / r) by ring]
      exact hcos_prod _
    refine ⟨h1, ?_, hcube _ _ _ _ h1 h2 h3⟩
    rw [h1]; nlinarith
  have hcR_eq : ∀ k : Fin r, cR k = (1 + eR1 k.val) / 2 ∧ cR k ^ 2 = 3 / 8 + eR1 k.val / 2 + eR2 k.val / 8 ∧
      cR k ^ 3 = 10 / 32 + 15 / 32 * eR1 k.val + 6 / 32 * eR2 k.val + eR3 k.val / 32 := by
    intro k
    have hmod : cR k = Real.cos (Real.pi * ((2 ^ 206 * d : ℕ) : ℝ) * (k.val : ℝ) / r) ^ 2 := by
      dsimp only [cR, kR]
      rw [← mul_div_assoc, cos_sq_mod r (2 ^ 206) (d * k.val) hr.pos]
      congr 2; rw [Nat.cast_mul, Nat.cast_mul]; ring
    have h1 : cR k = (1 + eR1 k.val) / 2 := by
      rw [hmod]; dsimp only [eR1]
      have hAR : (AR : ℝ) = ((2 ^ 206 * d : ℕ) : ℝ) := by
        dsimp only [AR]; rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      rw [hAR, Real.cos_sq, show 2 * (Real.pi * ((2 ^ 206 * d : ℕ) : ℝ) * (k.val : ℝ) / r) =
        2 * Real.pi * ((2 ^ 206 * d : ℕ) : ℝ) * (k.val : ℝ) / r by ring]; ring
    have h2 : eR1 k.val ^ 2 = (1 + eR2 k.val) / 2 := by
      dsimp only [eR1, eR2]
      have h2AR : ((2 * AR : ℤ) : ℝ) = 2 * (AR : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      rw [Real.cos_sq, h2AR, show 2 * (2 * Real.pi * (AR : ℝ) * (k.val : ℝ) / r) =
        2 * Real.pi * (2 * (AR : ℝ)) * (k.val : ℝ) / r by ring]; ring
    have h3 : eR1 k.val * eR2 k.val = (eR1 k.val + eR3 k.val) / 2 := by
      dsimp only [eR1, eR2, eR3]
      have h2AR : ((2 * AR : ℤ) : ℝ) = 2 * (AR : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      have h3AR : ((3 * AR : ℤ) : ℝ) = 3 * (AR : ℝ) := by rw [Int.cast_mul, Int.cast_ofNat]
      rw [h2AR, h3AR, show 2 * Real.pi * (2 * (AR : ℝ)) * (k.val : ℝ) / r = 2 * (2 * Real.pi * (AR : ℝ) * (k.val : ℝ) / r) by ring,
        show 2 * Real.pi * (3 * (AR : ℝ)) * (k.val : ℝ) / r = 3 * (2 * Real.pi * (AR : ℝ) * (k.val : ℝ) / r) by ring]
      exact hcos_prod _
    refine ⟨h1, ?_, hcube _ _ _ _ h1 h2 h3⟩
    rw [h1]; nlinarith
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
  have hndvd_L1 : ¬ (r : ℤ) ∣ AL := by simpa using hndvd_cL 1 (by decide) (by decide)
  have hndvd_L2 : ¬ (r : ℤ) ∣ (2 * AL) := by simpa using hndvd_cL 2 (by decide) (by decide)
  have hndvd_L3 : ¬ (r : ℤ) ∣ (3 * AL) := by simpa using hndvd_cL 3 (by decide) (by decide)
  have hndvd_R1 : ¬ (r : ℤ) ∣ AR := by simpa using hndvd_cR 1 (by decide) (by decide)
  have hndvd_R2 : ¬ (r : ℤ) ∣ (2 * AR) := by simpa using hndvd_cR 2 (by decide) (by decide)
  have hndvd_R3 : ¬ (r : ℤ) ∣ (3 * AR) := by simpa using hndvd_cR 3 (by decide) (by decide)
  have hsum_L1 : ∑ k ∈ range r, eL1 k = 0 := by rw [sum_cos_int_eval r hr.pos AL, if_neg hndvd_L1]
  have hsum_L2 : ∑ k ∈ range r, eL2 k = 0 := by rw [sum_cos_int_eval r hr.pos (2 * AL), if_neg hndvd_L2]
  have hsum_L3 : ∑ k ∈ range r, eL3 k = 0 := by rw [sum_cos_int_eval r hr.pos (3 * AL), if_neg hndvd_L3]
  have hsum_R1 : ∑ k ∈ range r, eR1 k = 0 := by rw [sum_cos_int_eval r hr.pos AR, if_neg hndvd_R1]
  have hsum_R2 : ∑ k ∈ range r, eR2 k = 0 := by rw [sum_cos_int_eval r hr.pos (2 * AR), if_neg hndvd_R2]
  have hsum_R3 : ∑ k ∈ range r, eR3 k = 0 := by rw [sum_cos_int_eval r hr.pos (3 * AR), if_neg hndvd_R3]
  set S11 : ℝ := ∑ k ∈ range r, eL1 k * eR1 k
  set S22 : ℝ := ∑ k ∈ range r, eL2 k * eR2 k
  set S33 : ℝ := ∑ k ∈ range r, eL3 k * eR3 k
  set S12 : ℝ := ∑ k ∈ range r, eL1 k * eR2 k
  set S21 : ℝ := ∑ k ∈ range r, eL2 k * eR1 k
  set S13 : ℝ := ∑ k ∈ range r, eL1 k * eR3 k
  set S31 : ℝ := ∑ k ∈ range r, eL3 k * eR1 k
  set S23 : ℝ := ∑ k ∈ range r, eL2 k * eR3 k
  set S32 : ℝ := ∑ k ∈ range r, eL3 k * eR2 k
  have hS11_nn : 0 ≤ S11 := by
    dsimp only [S11, eL1, eR1]; rw [sum_cos_mul_cos_eq r hr.pos AL AR]; split_ifs <;> linarith
  have hS22_nn : 0 ≤ S22 := by
    dsimp only [S22, eL2, eR2]; rw [sum_cos_mul_cos_eq r hr.pos (2 * AL) (2 * AR)]; split_ifs <;> linarith
  have hS33_nn : 0 ≤ S33 := by
    dsimp only [S33, eL3, eR3]; rw [sum_cos_mul_cos_eq r hr.pos (3 * AL) (3 * AR)]; split_ifs <;> linarith
  have hS13_nn : 0 ≤ S13 := by
    dsimp only [S13, eL1, eR3]; rw [sum_cos_mul_cos_eq r hr.pos AL (3 * AR)]; split_ifs <;> linarith
  have hS31_nn : 0 ≤ S31 := by
    dsimp only [S31, eL3, eR1]; rw [sum_cos_mul_cos_eq r hr.pos (3 * AL) AR]; split_ifs <;> linarith
  have hbounds : ∀ (X Y : ℤ), ¬ ((r : ℤ) ∣ (X + Y) ∧ (r : ℤ) ∣ (X - Y)) →
      0 ≤ ∑ k ∈ range r, Real.cos (2 * Real.pi * (X : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * (Y : ℝ) * (k : ℝ) / r) ∧
      ∑ k ∈ range r, Real.cos (2 * Real.pi * (X : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * (Y : ℝ) * (k : ℝ) / r) ≤ (r : ℝ) / 2 := by
    intro X Y hnb
    rw [sum_cos_mul_cos_eq r hr.pos X Y]
    by_cases h1 : (r : ℤ) ∣ (X + Y)
    · have h2 : ¬ (r : ℤ) ∣ (X - Y) := fun h2 => hnb ⟨h1, h2⟩
      rw [if_pos h1, if_neg h2]; constructor <;> linarith
    · rw [if_neg h1]; split_ifs <;> constructor <;> linarith
  have hS12_bounds : 0 ≤ S12 ∧ S12 ≤ (r : ℝ) / 2 := by
    refine hbounds AL (2 * AR) ?_
    rintro ⟨h1, h2⟩; apply hndvd_L2
    have := dvd_add h1 h2; rwa [show AL + 2 * AR + (AL - 2 * AR) = 2 * AL by ring] at this
  have hS21_bounds : 0 ≤ S21 ∧ S21 ≤ (r : ℝ) / 2 := by
    refine hbounds (2 * AL) AR ?_
    rintro ⟨h1, h2⟩; apply hndvd_R2
    have := dvd_sub h1 h2; rwa [show 2 * AL + AR - (2 * AL - AR) = 2 * AR by ring] at this
  have hS23_bounds : 0 ≤ S23 ∧ S23 ≤ (r : ℝ) / 2 := by
    refine hbounds (2 * AL) (3 * AR) ?_
    rintro ⟨h1, h2⟩; apply hndvd_cL 4 (by decide) (by decide)
    have := dvd_add h1 h2; rwa [show 2 * AL + 3 * AR + (2 * AL - 3 * AR) = ((4 : ℕ) : ℤ) * AL by push_cast; ring] at this
  have hS32_bounds : 0 ≤ S32 ∧ S32 ≤ (r : ℝ) / 2 := by
    refine hbounds (3 * AL) (2 * AR) ?_
    rintro ⟨h1, h2⟩; apply hndvd_cL 6 (by decide) (by decide)
    have := dvd_add h1 h2; rwa [show 3 * AL + 2 * AR + (3 * AL - 2 * AR) = ((6 : ℕ) : ℤ) * AL by push_cast; ring] at this
  have hnz : ∀ (X Y : ℤ), ∑ k ∈ range r, Real.cos (2 * Real.pi * (X : ℝ) * (k : ℝ) / r) * Real.cos (2 * Real.pi * (Y : ℝ) * (k : ℝ) / r) ≠ 0 →
      (r : ℤ) ∣ (X + Y) ∨ (r : ℤ) ∣ (X - Y) := by
    intro X Y h
    by_contra hn; push_neg at hn
    apply h; rw [sum_cos_mul_cos_eq r hr.pos X Y, if_neg hn.1, if_neg hn.2]; norm_num
  have hdisj : S12 = 0 ∨ S21 = 0 := by
    by_contra h
    push_neg at h
    have h12 := hnz AL (2 * AR) h.1
    have h21 := hnz (2 * AL) AR h.2
    rcases h12 with h1 | h1 <;> rcases h21 with h2 | h2
    · have h3 : (r : ℤ) ∣ (2 * (2 * AL + AR) - (AL + 2 * AR)) := dvd_sub (dvd_mul_of_dvd_right h2 2) h1
      exact hndvd_cL 3 (by decide) (by decide) (by rwa [show 2 * (2 * AL + AR) - (AL + 2 * AR) = ((3 : ℕ) : ℤ) * AL by push_cast; ring] at h3)
    · have h5 : (r : ℤ) ∣ (2 * (2 * AL - AR) + (AL + 2 * AR)) := dvd_add (dvd_mul_of_dvd_right h2 2) h1
      exact hndvd_cL 5 (by decide) (by decide) (by rwa [show 2 * (2 * AL - AR) + (AL + 2 * AR) = ((5 : ℕ) : ℤ) * AL by push_cast; ring] at h5)
    · have h5 : (r : ℤ) ∣ (2 * (2 * AL + AR) + (AL - 2 * AR)) := dvd_add (dvd_mul_of_dvd_right h2 2) h1
      exact hndvd_cL 5 (by decide) (by decide) (by rwa [show 2 * (2 * AL + AR) + (AL - 2 * AR) = ((5 : ℕ) : ℤ) * AL by push_cast; ring] at h5)
    · have h3 : (r : ℤ) ∣ (2 * (2 * AL - AR) - (AL - 2 * AR)) := dvd_sub (dvd_mul_of_dvd_right h2 2) h1
      exact hndvd_cL 3 (by decide) (by decide) (by rwa [show 2 * (2 * AL - AR) - (AL - 2 * AR) = ((3 : ℕ) : ℤ) * AL by push_cast; ring] at h3)
  have hdisj23 : S23 = 0 ∨ S32 = 0 := by
    by_contra h
    push_neg at h
    have h23 := hnz (2 * AL) (3 * AR) h.1
    have h32 := hnz (3 * AL) (2 * AR) h.2
    rcases h23 with h1 | h1 <;> rcases h32 with h2 | h2
    · have hx : (r : ℤ) ∣ (3 * (2 * AL + 3 * AR) - 2 * (3 * AL + 2 * AR)) := dvd_sub (dvd_mul_of_dvd_right h1 3) (dvd_mul_of_dvd_right h2 2)
      exact hndvd_cR 5 (by decide) (by decide) (by rwa [show 3 * (2 * AL + 3 * AR) - 2 * (3 * AL + 2 * AR) = ((5 : ℕ) : ℤ) * AR by push_cast; ring] at hx)
    · have hx : (r : ℤ) ∣ (3 * (2 * AL + 3 * AR) - 2 * (3 * AL - 2 * AR)) := dvd_sub (dvd_mul_of_dvd_right h1 3) (dvd_mul_of_dvd_right h2 2)
      exact hndvd_cR 13 (by decide) (by decide) (by rwa [show 3 * (2 * AL + 3 * AR) - 2 * (3 * AL - 2 * AR) = ((13 : ℕ) : ℤ) * AR by push_cast; ring] at hx)
    · have hx : (r : ℤ) ∣ (2 * (3 * AL + 2 * AR) - 3 * (2 * AL - 3 * AR)) := dvd_sub (dvd_mul_of_dvd_right h2 2) (dvd_mul_of_dvd_right h1 3)
      exact hndvd_cR 13 (by decide) (by decide) (by rwa [show 2 * (3 * AL + 2 * AR) - 3 * (2 * AL - 3 * AR) = ((13 : ℕ) : ℤ) * AR by push_cast; ring] at hx)
    · have hx : (r : ℤ) ∣ (2 * (3 * AL - 2 * AR) - 3 * (2 * AL - 3 * AR)) := dvd_sub (dvd_mul_of_dvd_right h2 2) (dvd_mul_of_dvd_right h1 3)
      exact hndvd_cR 5 (by decide) (by decide) (by rwa [show 2 * (3 * AL - 2 * AR) - 3 * (2 * AL - 3 * AR) = ((5 : ℕ) : ℤ) * AR by push_cast; ring] at hx)
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hpoint_k k)
  have hlhs_eval : ∑ k : Fin r,
      ((1 - (U3 (cL k) - (U3 (cL k) - U5 (cL k)) * L1 (cR k)) -
            (U3 (cR k) - (U3 (cR k) - U5 (cR k)) * L1 (cL k))) -
        (if k.val = 0 then (1 : ℝ) else 0)) =
      (r : ℝ) * (127394651488073029 / 128000000000000000 : ℝ) + (650471811559881 / 640000000000000000 : ℝ) * S11 + (2664121445817 / 128000000000000000 : ℝ) * S22 + (825364527603 / 640000000000000000 : ℝ) * S33 + (-408066724729881 / 2560000000000000000 : ℝ) * (S12 + S21) +
        (16496912736849 / 320000000000000000 : ℝ) * (S13 + S31) + (-14668523113599 / 2560000000000000000 : ℝ) * (S23 + S32) - 1 := by
    have hz : (∑ k : Fin r, if k.val = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 then (1 : ℝ) else 0)]; simp [hr.pos]
    rw [Finset.sum_sub_distrib, hz]
    apply congrArg (· - 1)
    have hrew : ∀ k : Fin r,
        1 - (U3 (cL k) - (U3 (cL k) - U5 (cL k)) * L1 (cR k)) -
            (U3 (cR k) - (U3 (cR k) - U5 (cR k)) * L1 (cL k)) =
        (127394651488073029 / 128000000000000000 : ℝ) + (-4031849864631323 / 2560000000000000000 : ℝ) * (eL1 k.val + eR1 k.val) + (600027144417 / 128000000000000000 : ℝ) * (eL2 k.val + eR2 k.val) + (75329546957363 / 2560000000000000000 : ℝ) * (eL3 k.val + eR3 k.val) +
        (650471811559881 / 640000000000000000 : ℝ) * (eL1 k.val * eR1 k.val) + (2664121445817 / 128000000000000000 : ℝ) * (eL2 k.val * eR2 k.val) + (825364527603 / 640000000000000000 : ℝ) * (eL3 k.val * eR3 k.val) +
        (-408066724729881 / 2560000000000000000 : ℝ) * (eL1 k.val * eR2 k.val + eL2 k.val * eR1 k.val) + (16496912736849 / 320000000000000000 : ℝ) * (eL1 k.val * eR3 k.val + eL3 k.val * eR1 k.val) +
        (-14668523113599 / 2560000000000000000 : ℝ) * (eL2 k.val * eR3 k.val + eL3 k.val * eR2 k.val) := by
      intro k
      obtain ⟨hL1, hL2, hL3⟩ := hcL_eq k
      obtain ⟨hR1, hR2, hR3⟩ := hcR_eq k
      dsimp only [U3, U5, L1]
      rw [hL3, hR3, hL2, hR2, hL1, hR1]
      ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0L1 : ∑ k : Fin r, eL1 k.val = 0 := by rw [Fin.sum_univ_eq_sum_range]; exact hsum_L1
    have h0L2 : ∑ k : Fin r, eL2 k.val = 0 := by rw [Fin.sum_univ_eq_sum_range]; exact hsum_L2
    have h0L3 : ∑ k : Fin r, eL3 k.val = 0 := by rw [Fin.sum_univ_eq_sum_range]; exact hsum_L3
    have h0R1 : ∑ k : Fin r, eR1 k.val = 0 := by rw [Fin.sum_univ_eq_sum_range]; exact hsum_R1
    have h0R2 : ∑ k : Fin r, eR2 k.val = 0 := by rw [Fin.sum_univ_eq_sum_range]; exact hsum_R2
    have h0R3 : ∑ k : Fin r, eR3 k.val = 0 := by rw [Fin.sum_univ_eq_sum_range]; exact hsum_R3
    have h11 : ∑ k : Fin r, eL1 k.val * eR1 k.val = S11 :=
      Fin.sum_univ_eq_sum_range (fun k => eL1 k * eR1 k) r
    have h22 : ∑ k : Fin r, eL2 k.val * eR2 k.val = S22 :=
      Fin.sum_univ_eq_sum_range (fun k => eL2 k * eR2 k) r
    have h33 : ∑ k : Fin r, eL3 k.val * eR3 k.val = S33 :=
      Fin.sum_univ_eq_sum_range (fun k => eL3 k * eR3 k) r
    have h12 : ∑ k : Fin r, eL1 k.val * eR2 k.val = S12 :=
      Fin.sum_univ_eq_sum_range (fun k => eL1 k * eR2 k) r
    have h21 : ∑ k : Fin r, eL2 k.val * eR1 k.val = S21 :=
      Fin.sum_univ_eq_sum_range (fun k => eL2 k * eR1 k) r
    have h13 : ∑ k : Fin r, eL1 k.val * eR3 k.val = S13 :=
      Fin.sum_univ_eq_sum_range (fun k => eL1 k * eR3 k) r
    have h31 : ∑ k : Fin r, eL3 k.val * eR1 k.val = S31 :=
      Fin.sum_univ_eq_sum_range (fun k => eL3 k * eR1 k) r
    have h23 : ∑ k : Fin r, eL2 k.val * eR3 k.val = S23 :=
      Fin.sum_univ_eq_sum_range (fun k => eL2 k * eR3 k) r
    have h32 : ∑ k : Fin r, eL3 k.val * eR2 k.val = S32 :=
      Fin.sum_univ_eq_sum_range (fun k => eL3 k * eR2 k) r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, h0L1, h0L2, h0L3, h0R1, h0R2, h0R3, h11, h22, h33, h12, h21, h13, h31, h23, h32]
    ring
  rw [hlhs_eval] at hsum
  have hS12_21 : S12 + S21 ≤ (r : ℝ) / 2 := by
    rcases hdisj with h0 | h0
    · rw [h0, zero_add]; exact hS21_bounds.2
    · rw [h0, add_zero]; exact hS12_bounds.2
  have hS23_32 : S23 + S32 ≤ (r : ℝ) / 2 := by
    rcases hdisj23 with h0 | h0
    · rw [h0, zero_add]; exact hS32_bounds.2
    · rw [h0, add_zero]; exact hS23_bounds.2
  have hlower := mul_le_mul_of_nonneg_left hsum hrinv
  rw [step2] at hlower
  have hrbigR : (1000000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrbig
  have hinv : (r : ℝ)⁻¹ ≤ (1 : ℝ) / 1000000 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hrbigR
  have hcore : (r : ℝ) * ((127394651488073029 / 128000000000000000 : ℝ) + ((-408066724729881 / 2560000000000000000 : ℝ) + (-14668523113599 / 2560000000000000000 : ℝ)) / 2) - 1 ≤
      (r : ℝ) * (127394651488073029 / 128000000000000000 : ℝ) + (650471811559881 / 640000000000000000 : ℝ) * S11 + (2664121445817 / 128000000000000000 : ℝ) * S22 + (825364527603 / 640000000000000000 : ℝ) * S33 + (-408066724729881 / 2560000000000000000 : ℝ) * (S12 + S21) +
        (16496912736849 / 320000000000000000 : ℝ) * (S13 + S31) + (-14668523113599 / 2560000000000000000 : ℝ) * (S23 + S32) - 1 := by
    have t11 : 0 ≤ (650471811559881 / 640000000000000000 : ℝ) * S11 := mul_nonneg (by norm_num) hS11_nn
    have t22 : 0 ≤ (2664121445817 / 128000000000000000 : ℝ) * S22 := mul_nonneg (by norm_num) hS22_nn
    have t33 : 0 ≤ (825364527603 / 640000000000000000 : ℝ) * S33 := mul_nonneg (by norm_num) hS33_nn
    have t13 : 0 ≤ (16496912736849 / 320000000000000000 : ℝ) * (S13 + S31) := mul_nonneg (by norm_num) (add_nonneg hS13_nn hS31_nn)
    have t12 : (-408066724729881 / 2560000000000000000 : ℝ) * ((r : ℝ) / 2) ≤ (-408066724729881 / 2560000000000000000 : ℝ) * (S12 + S21) :=
      mul_le_mul_of_nonpos_left hS12_21 (by norm_num)
    have t23 : (-14668523113599 / 2560000000000000000 : ℝ) * ((r : ℝ) / 2) ≤ (-14668523113599 / 2560000000000000000 : ℝ) * (S23 + S32) :=
      mul_le_mul_of_nonpos_left hS23_32 (by norm_num)
    nlinarith
  have hnum : (995187 / 1000000 : ℝ) ≤ (r : ℝ)⁻¹ * ((r : ℝ) * ((127394651488073029 / 128000000000000000 : ℝ) + ((-408066724729881 / 2560000000000000000 : ℝ) + (-14668523113599 / 2560000000000000000 : ℝ)) / 2) - 1) := by
    have hsimp : (r : ℝ)⁻¹ * ((r : ℝ) * ((127394651488073029 / 128000000000000000 : ℝ) + ((-408066724729881 / 2560000000000000000 : ℝ) + (-14668523113599 / 2560000000000000000 : ℝ)) / 2) - 1) =
        ((127394651488073029 / 128000000000000000 : ℝ) + ((-408066724729881 / 2560000000000000000 : ℝ) + (-14668523113599 / 2560000000000000000 : ℝ)) / 2) - (r : ℝ)⁻¹ := by
      field_simp [hrR.ne']
    rw [hsimp]; norm_num at hinv ⊢; linarith
  exact hnum.trans ((mul_le_mul_of_nonneg_left hcore hrinv).trans (hlower.trans step1))

/-- Wave 11 tight ideal recovery lower bound (`≥ 497519 / 500000`) for `(L = 256, R = 206, 13 trials)`. -/
theorem sine_pair_success_256_206_tight (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    (995187 / 1000000 : ℝ) ≤ ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 206),
      if pairRecovered256 d a.val b.val then sinePairMass order 256 206 d (a, b) else 0 :=
  sine_pair_success_256_206_aux3 order d order_prime (by norm_num [order])
    (order_not_dvd_of_ne_zero Q d hn hd)
    (fun k hk a b i j hp hi hj => pairRecovered256_of_pair d k hk a b i j hp hi hj)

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

private theorem windowed_axis_expand26 {n : Nat} {read : ConstantBit n → Bool}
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

theorem windowed_physicalTwoAxes_event_mass_anyBias {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule root ψ fL)
    (hfR : WindowedPointRule root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (hready : Ready ((fL :: restL) ++ (fR :: restR)) ψ)
    (start : Nat) (history : Fin start → Bool)
    (J : Instrument) (hJ : ∀ φ, J.bornMass φ = normSq φ) (accept : Nat → Nat → Bool) :
    (selectedTwoAxes (fL :: restL) (fR :: restR) start history (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass ψ =
      windowedEventMass Q root (precision (fL :: restL)) (precision (fR :: restR)) accept := by
  rw [selectedTwoAxes_mass (fL :: restL) (fR :: restR) start history _ ψ hready]
  exact windowed_idealTwoAxes_event_mass_anyBias Q root ψ fL restL fR restR hfL hfR hrest hwL hwR J hJ accept

/-! ### `prependCircuit` and predicate-preservation lemmas -/

def prependCircuit {n s e : Nat} (c : Circuit) (p : Straight n s e) : Straight n s e :=
  (literalProgram c).append p

theorem prependCircuit_wellFormed {n s e : Nat} (c : Circuit) (p : Straight n s e)
    (hc : CircuitWellFormed c) (hp : p.WellFormed) : (prependCircuit c p).WellFormed :=
  straight_append_wellFormed _ _ (literalProgram_wellFormed c hc) hp

theorem literalProgram_slots {n s : Nat} (c : Circuit) :
    (literalProgram (n := n) (s := s) c).gateSlots = c.length := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change 1 + (literalProgram (n := n) (s := s) gs).gateSlots = gs.length + 1
    rw [ih]; omega

theorem prependCircuit_slots {n s e : Nat} (c : Circuit) (p : Straight n s e) :
    (prependCircuit c p).gateSlots = c.length + p.gateSlots := by
  unfold prependCircuit
  rw [Straight.gateSlots_append, literalProgram_slots]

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

theorem prependCircuit_support {n s e : Nat} (c : Circuit) (p : Straight n s e) (ws : List Wire)
    (hc : circuitWires c ⊆ ws) (hp : ∀ read history, (p.instantiate read history).wires ⊆ ws)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((prependCircuit c p).instantiate read history).wires ⊆ ws := by
  unfold prependCircuit
  apply outer_append_support _ _ read history ws
  · exact (straight_instantiate_support _ read history).trans ((literalProgram_straightWires c).trans hc)
  · intro h; exact hp read h

theorem prependCircuit_weight4 {n s e : Nat} (c : Circuit) (p : Straight n s e) :
    ConditionalCatalyst.weight4 (prependCircuit c p) =
      ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) c) +
        ConditionalCatalyst.weight4 p :=
  ConditionalCatalyst.weight4_append _ _

theorem prependCircuit_added {n s e : Nat} (c : Circuit) (p : Straight n s e) :
    AndGadget.added (prependCircuit c p) =
      AndGadget.added (literalProgram (n := n) (s := s) c) + AndGadget.added p :=
  AndGadget.added_append _ _

theorem prependCircuit_cost18 {n s e : Nat} (c : Circuit) (p : Straight n s e) :
    Trim18.cost18 (prependCircuit c p) =
      Trim18.cost18 (literalProgram (n := n) (s := s) c) + Trim18.cost18 p :=
  Trim18.cost18_append _ _

theorem branchCoherent_on_supported {U : State →ₗ[ℂ] State} {V : BasisState → Prop}
    {b : InstrumentBranch} {α : ℂ} (hb : BranchCoherentOn U V b α)
    (ψ : State) (hψ : SupportedOn V ψ) : b.kraus ψ = α • U ψ := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c f hsf hc ih =>
    have hs : V s := hψ s (by
      simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hsf, hc])
    have hf : SupportedOn V f := fun t ht => hψ t (by
      have hts : t ≠ s := fun h => hsf (h ▸ Finsupp.mem_support_iff.mpr ht)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hts, zero_add]
      exact ht)
    have hket : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, map_add, smul_add, ih hf, hket, map_smul, map_smul, hb s hs, smul_comm]

theorem prependCircuit_coherent {n s e : Nat} (c : Circuit) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool)
    (U : State →ₗ[ℂ] State) (V W : BasisState → Prop)
    (hp : CoherentlyImplementsOn (p.instantiate read history) U V)
    (hVW : ∀ x, W x → SupportedOn V (Quantum.run c (ket x))) :
    CoherentlyImplementsOn ((prependCircuit c p).instantiate read history) (U.comp (Quantum.run c)) W := by
  unfold prependCircuit CoherentlyImplementsOn
  have hlit : ((literalProgram (n := n) (s := s) c).instantiate read history).run =
      [{ history := List.nil, kraus := Quantum.run c }] := by
    rw [ChallengeMigration.literalProgram_run]
    change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run c) }] : Instrument) = _
    simp
  rw [Single.append_run_history, hlit]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def]
  have hhist : Single.historyAfter s history List.nil = history := by
    funext i; simp [Single.historyAfter, List.ofFn_getElem]
  rw [hhist]
  obtain ⟨coeffs, hfa, hsum⟩ := hp
  refine ⟨coeffs, ?_, hsum⟩
  rw [List.forall₂_map_left_iff]
  refine hfa.imp (fun b α hb => ?_)
  intro x hx
  change b.kraus (Quantum.run c (ket x)) = α • U (Quantum.run c (ket x))
  exact branchCoherent_on_supported hb (Quantum.run c (ket x)) (hVW x hx)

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

theorem relabelBasis_phaseWordState (e : Wire ≃ Wire) (ws : List Wire) (bs : List Bool) (s : BasisState) :
    relabelBasis e (phaseWordState ws bs s) = phaseWordState (ws.map e) bs (relabelBasis e s) := by
  induction ws generalizing bs s with
  | nil => cases bs <;> rfl
  | cons w ws ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [phaseWordState, List.map_cons, ih, relabelBasis_upd]

end
end ShorECDLP.Entrant.Schedule26Bridge

end
