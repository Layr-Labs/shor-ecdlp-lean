import ShorECDLP.Submission.Entrant.StackBase
-- Assembly bundle: generic compiler stages
section
/-! Body-parametric 29-addition Streaming producer and retained public compiler interfaces.
Bundled for bounded kernel-replay memory. Original Apache-2.0 provenance is retained. -/

-- ==== bundle: Compiler ====

section

/-! Measurement-assisted Toffoli synthesis using a reusable clean ancillary wire.
The temporary AND follows Gidney, Quantum 2, 74 (2018). Its four T rotations and
one S rotation cost five in the challenge's P-count model. -/
namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Paper2607_13816
noncomputable section
set_option maxHeartbeats 200000

set_option linter.unusedSimpArgs false


private theorem upd_twice (s : BasisState) (q : Wire) (a b : Bool) :
    s[q ↦ a][q ↦ b] = s[q ↦ b] := by
  funext w
  by_cases h : w = q <;> simp [upd, h]
private theorem upd_self (s : BasisState) (q : Wire) : s[q ↦ s q] = s := by
  funext w
  by_cases h : w = q <;> simp [upd, h]

private theorem phase_square (dir : PhaseDir) (k : Nat) :
    phaseCoeff dir (k+1)^2 = phaseCoeff dir k := by
  rw [phaseCoeff, ← Complex.exp_nat_mul, phaseCoeff]
  congr 1
  cases dir <;> simp only [phaseAngle, pow_succ] <;> push_cast <;> field_simp

private theorem phase_two : phaseCoeff .forward 2 = Complex.I := by
  simp only [phaseCoeff, phaseAngle]
  convert Complex.exp_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

private theorem phase_two_inverse : phaseCoeff .inverse 2 = -Complex.I := by
  simp only [phaseCoeff, phaseAngle]
  convert Complex.exp_neg_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring

/-- Diagonal phase on the XOR of a control and target. -/
def xorPhase (dir : PhaseDir) (a q : Wire) : Circuit :=
  [.CX a q, .P dir 3 q, .CX a q]

private theorem xorPhase_ket (dir : PhaseDir) (a q : Wire) (ha : a ≠ q)
    (s : BasisState) :
    Quantum.run (xorPhase dir a q) (ket s) =
      (if s q ^^ s a then phaseCoeff dir 3 else 1) • ket s := by
  simp only [xorPhase, Quantum.run_cons, Quantum.run_nil, applyGate_CX_ket,
    applyGate_P_ket, map_smul, upd_same, upd_other _ _ _ ha,
    upd_twice, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, upd_self]

/-- Four diagonal parity phases; additional Clifford CNOTs keep the proof modular. -/
def parityPhase (a b q : Wire) : Circuit :=
  [.P .forward 3 q] ++ xorPhase .inverse a q ++
    [.CX a q] ++ xorPhase .forward b q ++ [.CX a q] ++ xorPhase .inverse b q

private theorem parityPhase_ket (a b q : Wire) (ha : a ≠ q) (hb : b ≠ q)
    (s : BasisState) :
    Quantum.run (parityPhase a b q) (ket s) =
      (if s a && s b then (if s q then Complex.I else -Complex.I) else 1) • ket s := by
  have hmul := phaseCoeff_mul_adjoint .forward 3
  have himul := phaseCoeff_adjoint_mul .forward 3
  have hsq := phase_square .forward 2
  have hisq := phase_square .inverse 2
  rw [phase_two] at hsq
  rw [phase_two_inverse] at hisq
  change phaseCoeff .forward 3 * phaseCoeff .inverse 3 = 1 at hmul
  change phaseCoeff .inverse 3 * phaseCoeff .forward 3 = 1 at himul
  simp only [parityPhase, Quantum.run_append, Quantum.run_singleton,
    applyGate_P_ket, applyGate_CX_ket, map_smul, xorPhase_ket _ a q ha,
    xorPhase_ket _ b q hb, upd_same, upd_other _ _ _ ha, upd_other _ _ _ hb,
    upd_twice, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, upd_self, smul_smul]
  cases ha' : s a <;> cases hb' : s b <;> cases hq : s q <;>
    simp only [ha', hb', hq, Bool.false_and, Bool.true_and,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, mul_one, one_mul,
      ← pow_two, hsq, hisq, mul_assoc, hmul, himul, one_pow]

/-- Exact temporary AND on a clean target; S is counted as one P rotation. -/
def andCompute (a b q : Wire) : Circuit :=
  [.H q] ++ parityPhase a b q ++ [.H q, .P .forward 2 q]

private theorem invSqrtTwo_square :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1/2 : ℂ) := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    field_simp
    nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
  simpa using hc

/-- No data-dependent phase remains on the clean-target subspace. -/
theorem andCompute_ket (a b q : Wire) (ha : a ≠ q) (hb : b ≠ q)
    (s : BasisState) (hq : s q = false) :
    Quantum.run (andCompute a b q) (ket s) = ket (s[q ↦ s a && s b]) := by
  have hs : s[q ↦ false] = s := by simpa only [hq] using upd_self s q
  have hsq : ((↑(Real.sqrt 2) : ℂ)⁻¹)^2 = (1/2 : ℂ) := by
    simpa [pow_two] using invSqrtTwo_square
  simp only [andCompute, Quantum.run_append, Quantum.run_cons, Quantum.run_nil,
    LinearMap.id_coe, id_eq, applyGate_H_ket, map_add, map_smul,
    parityPhase_ket a b q ha hb, upd_other _ _ _ ha, upd_other _ _ _ hb,
    upd_same, hq, Bool.false_eq_true, if_false, if_true, mul_one,
    applyGate_P_ket, phase_two, upd_twice]
  cases ha' : s a <;> cases hb' : s b <;>
    simp [ha', hb', hs, hq, smul_add, smul_smul, mul_add, add_mul,
      invSqrtTwo_square, Complex.I_mul_I]
  all_goals match_scalars <;> ring_nf
  all_goals norm_num [hsq, Complex.I_sq]

/-- One branch of AND-compute, target update, and corrected X erasure. -/
def toffoliBranch (a b t q : Wire) (outcome : Bool) : State →ₗ[ℂ] State :=
  (Quantum.run (if outcome then controlledZ a b else [])).comp
    ((xResetKraus q outcome).comp (Quantum.run (andCompute a b q ++ [.CX q t])))

private theorem reset_after_update (s : BasisState) (q t : Wire) (hqt : q ≠ t)
    (hq : s q = false) (v z : Bool) :
    s[q ↦ v][t ↦ z][q ↦ false] = s[t ↦ z] := by
  funext w
  by_cases hwq : w = q <;> by_cases hwt : w = t <;> simp_all [upd]

/-- Both outcomes have the same data-independent amplitude, with no residual phase. -/
theorem toffoliBranch_ket (a b t q : Wire) (outcome : Bool)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (hat : a ≠ t) (hbt : b ≠ t) (hqt : q ≠ t)
    (s : BasisState) (hq : s q = false) :
    toffoliBranch a b t q outcome (ket s) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • applyGate (.CCX a b t) (ket s) := by
  simp only [toffoliBranch, LinearMap.comp_apply, Quantum.run_append,
    andCompute_ket a b q haq hbq s hq, Quantum.run_singleton, applyGate_CX_ket,
    upd_same, upd_other _ _ _ (Ne.symm hqt), xResetKraus_ket,
    upd_other _ _ _ hqt, reset_after_update s q t hqt hq, map_smul,
    applyGate_CCX_ket, xResetCoeff]
  cases outcome <;> simp only [Bool.false_eq_true, if_false, if_true,
    Quantum.run_nil, run_controlledZ_ket a b _ hab,
    upd_other _ _ _ hat, upd_other _ _ _ hbt]
  all_goals cases ha : s a <;> cases hb : s b <;>
    simp [ha, hb, smul_smul]

/-- The primitive also holds on arbitrary supported superpositions. -/
theorem toffoliBranch_supported (a b t q : Wire) (outcome : Bool)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (hat : a ≠ t) (hbt : b ≠ t) (hqt : q ≠ t)
    (psi : State) (hpsi : SupportedOn (fun s => s q = false) psi) :
    toffoliBranch a b t q outcome psi =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • applyGate (.CCX a b t) psi := by
  have h : BranchCoherentOn (applyGate (.CCX a b t)) (fun s => s q = false)
      ⟨[], toffoliBranch a b t q outcome⟩ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    fun s hs => toffoliBranch_ket a b t q outcome hab haq hbq hat hbt hqt s hs
  exact h.on_supported hpsi


theorem andCompute_wellFormed (a b q : Wire) (ha : a ≠ q) (hb : b ≠ q) :
    CircuitWellFormed (andCompute a b q) := by
  simp [andCompute, parityPhase, xorPhase, CircuitWellFormed, Gate.WellFormed, ha, hb]

end
end ShorECDLP.Entrant.AndGadget
end

section

/-! A static record-preserving compiler for measurement-assisted Toffoli gates. -/
namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge

/-- The compiler records the location of every original measurement. -/
structure Lowered (n oldFinish start : Nat) where
  finish : Nat
  program : Straight n start finish
  records : Fin oldFinish → Fin finish

/-- Execute a fixed literal prefix. -/
def literals {n s e : Nat} (gs : Circuit) (next : Straight n s e) : Straight n s e :=
  gs.foldr (fun g tail => .gate (.literal g) tail) next

/-- The selected phase correction uses Clifford gates only. -/
def toffoliPrefix {n s e : Nat} (a b target scratch : Wire)
    (next : Straight n (s+1) e) : Straight n s e :=
  literals (andCompute a b scratch ++ [.CX scratch target])
    (.measure scratch
      (.recordGate (Fin.last s) true (.H b)
        (.recordGate (Fin.last s) true (.CX a b)
          (.recordGate (Fin.last s) true (.H b) next))))

/-- Only unconditional literal Toffolis are replaced. Original conditional gates
and their record references remain exactly represented. -/
def lower {n oldStart oldFinish : Nat} (scratch : Wire)
    (p : Straight n oldStart oldFinish) (start : Nat)
    (records : Fin oldStart → Fin start) : Lowered n oldFinish start :=
  match p with
  | .done => ⟨start, .done, records⟩
  | .gate (.literal (.CCX a b t)) next =>
      let r := lower scratch next (start+1) (fun i => (records i).castSucc)
      ⟨r.finish, toffoliPrefix a b t scratch r.program, r.records⟩
  | .gate g next =>
      let r := lower scratch next start records
      ⟨r.finish, .gate g r.program, r.records⟩
  | .recordGate i v g next =>
      let r := lower scratch next start records
      ⟨r.finish, .recordGate (records i) v g r.program, r.records⟩
  | .measure w next =>
      let r := lower scratch next (start+1)
        (Fin.lastCases (Fin.last start) (fun i => (records i).castSucc))
      ⟨r.finish, .measure w r.program, r.records⟩

/-- Number of new records, independent of all constant values and outcomes. -/
def added {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal (.CCX _ _ _)) next => 1 + added next
  | .gate _ next => added next
  | .recordGate _ _ _ next => added next
  | .measure _ next => added next

end ShorECDLP.Entrant.AndGadget

namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge
noncomputable section

/-- Backward evaluation against a predicate on the complete record. -/
def expectation {n s e : Nat} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) : ℝ :=
  match p with
  | .done => if accept history then normSq psi else 0
  | .gate g next => expectation read next history (Quantum.run (g.instantiate read) psi) accept
  | .recordGate i v g next => expectation read next history
      (Quantum.run (if history i = v then [g] else []) psi) accept
  | .measure w next =>
      expectation read next (Fin.lastCases false history) (xResetKraus w false psi) accept +
      expectation read next (Fin.lastCases true history) (xResetKraus w true psi) accept

end
end ShorECDLP.Entrant.AndGadget

namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge

/-- The new cursor is the old remaining record count plus one per lowered gate. -/
theorem lower_finish {n s e : Nat} (scratch : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) :
    (lower scratch p start records).finish + s = start + e + added p := by
  induction p generalizing start with
  | done => simp [lower, added, Nat.add_comm]
  | gate g p ih =>
      cases g with
      | literal g =>
          cases g <;> simp only [lower, added]
          all_goals have h := ih (start := start) records
          all_goals try omega
          exact (by have h := ih (start := start+1) (fun i => (records i).castSucc); omega)
      | whenBit r v g => exact ih start records
  | recordGate i v g p ih => exact ih start records
  | measure w p ih =>
      simp only [lower, added]
      have h := ih (start := start+1)
        (Fin.lastCases (Fin.last start) (fun i => (records i).castSucc))
      omega


end ShorECDLP.Entrant.AndGadget

namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge ShorECDLP.Paper2607_13816
noncomputable section

private theorem state_normSq_smul (c : ℂ) (psi : State) :
    normSq (c • psi) = Complex.normSq c * normSq psi := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

theorem expectation_smul {n s e : Nat} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (c : ℂ) :
    expectation read p history (c • psi) accept =
      Complex.normSq c * expectation read p history psi accept := by
  induction p generalizing psi with
  | done => simp only [expectation]; split <;> simp [state_normSq_smul]
  | gate g p ih => simp only [expectation, map_smul, ih]
  | recordGate i v g p ih => simp only [expectation, map_smul, ih]
  | measure w p ih => simp only [expectation, map_smul, ih, mul_add]

/-- The source never accesses the new ancillary wire. -/
def Fresh {n s e : Nat} (q : Wire) : Straight n s e → Prop
  | .done => True
  | .gate (.literal g) p => q ∉ gateWires g ∧ Fresh q p
  | .gate (.whenBit _ _ g) p => q ∉ gateWires g ∧ Fresh q p
  | .recordGate _ _ g p => q ∉ gateWires g ∧ Fresh q p
  | .measure w p => q ≠ w ∧ Fresh q p


end
end ShorECDLP.Entrant.AndGadget


namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge
set_option linter.unusedSimpArgs false

theorem literals_slots {n s e : Nat} (gs : Circuit) (p : Straight n s e) :
    (literals gs p).gateSlots = gs.length + p.gateSlots := by
  induction gs with
  | nil => simp [literals]
  | cons g gs ih =>
      change 1 + (literals gs p).gateSlots = (gs.length+1) + p.gateSlots
      rw [ih]
      omega

theorem toffoliPrefix_slots {n s e : Nat} (a b t q : Wire) (p : Straight n (s+1) e) :
    (toffoliPrefix a b t q p).gateSlots = 19 + p.gateSlots := by
  simp [toffoliPrefix, literals_slots, andCompute, parityPhase, xorPhase, Straight.gateSlots]
  omega

theorem lower_slots {n s e : Nat} (q : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) :
    (lower q p start records).program.gateSlots = p.gateSlots + 18 * added p := by
  induction p generalizing start with
  | done => simp [lower, added, Straight.gateSlots]
  | gate g p ih =>
      cases g with
      | literal g => cases g <;>
          simp [lower, added, Straight.gateSlots, toffoliPrefix_slots, ih] <;> omega
      | whenBit r v g => simp [lower, added, Straight.gateSlots, ih, Nat.add_assoc]
  | recordGate i v g p ih => simp [lower, added, Straight.gateSlots, ih, Nat.add_assoc]
  | measure w p ih => exact ih _ _

theorem literals_wellFormed {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (hg : CircuitWellFormed gs) (hp : p.WellFormed) : (literals gs p).WellFormed := by
  induction gs with
  | nil => exact hp
  | cons g gs ih => exact ⟨hg g (by simp), ih (fun k hk => hg k (by simp [hk]))⟩

theorem lower_wellFormed {n s e : Nat} (q : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) (hf : Fresh q p) (hp : p.WellFormed) :
    (lower q p start records).program.WellFormed := by
  induction p generalizing start with
  | done => trivial
  | gate g p ih =>
      cases g with
      | literal g =>
          cases g with
          | CCX a b t =>
              have hq : q ≠ a ∧ q ≠ b ∧ q ≠ t := by simpa [gateWires] using hf.1
              have hw : a ≠ b ∧ a ≠ t ∧ b ≠ t := hp.1
              apply literals_wellFormed
              · exact (circuitWellFormed_append _ _).mpr
                  ⟨andCompute_wellFormed a b q hq.1.symm hq.2.1.symm,
                    by simpa [CircuitWellFormed, Gate.WellFormed] using hq.2.2⟩
              · exact ⟨trivial, hw.1, trivial, ih _ _ hf.2 hp.2⟩
          | X t | H t | CX a t | P dir k t => exact ⟨hp.1, ih _ _ hf.2 hp.2⟩
      | whenBit r v g => exact ⟨hp.1, ih _ _ hf.2 hp.2⟩
  | recordGate i v g p ih => exact ⟨hp.1, ih _ _ hf.2 hp.2⟩
  | measure w p ih => exact ih _ _ hf.2 hp

theorem literals_t {n s e : Nat} (read : ConstantBit n → Bool)
    (gs : Circuit) (p : Straight n s e) (history : Fin s → Bool) :
    ((literals gs p).instantiate read history).tCount =
      ShorECDLP.tCount gs + (p.instantiate read history).tCount := by
  induction gs with
  | nil => simp [literals, ShorECDLP.tCount]
  | cons g gs ih =>
      change ShorECDLP.tCount [g] + ((literals gs p).instantiate read history).tCount = _
      rw [ih]
      simp [ShorECDLP.tCount, Nat.add_assoc]



end ShorECDLP.Entrant.AndGadget

namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge
noncomputable section

private def prependBranch (outcome : Option Bool) (before : State →ₗ[ℂ] State)
    (branch : InstrumentBranch) : InstrumentBranch :=
  ⟨outcome.toList ++ branch.history, branch.kraus.comp before⟩
private theorem run_unitary (gs : Circuit) (tail : AdaptiveCircuit) :
    (AdaptiveCircuit.unitary gs tail).run = tail.run.map (prependBranch none (Quantum.run gs)) := rfl
private theorem run_measure (q : Wire) (a b : AdaptiveCircuit) :
    (AdaptiveCircuit.xMeasureReset q a b).run =
      a.run.map (prependBranch (some false) (xResetKraus q false)) ++
      b.run.map (prependBranch (some true) (xResetKraus q true)) := rfl

/-- Sum probability mass selected by an arbitrary transcript predicate. -/
def selectedMass (I : Instrument) (psi : State) (accept : List Bool → Bool) : ℝ :=
  (I.map (fun b => if accept b.history then normSq (b.kraus psi) else 0)).sum

theorem selectedMass_filter (I : Instrument) (psi : State) (accept : List Bool → Bool) :
    selectedMass I psi accept = Instrument.bornMass (I.filter (fun b => accept b.history)) psi := by
  induction I with
  | nil => rfl
  | cons b I ih =>
      cases hb : accept b.history <;> simp [selectedMass, Instrument.bornMass, hb] at * <;> exact ih

private theorem selectedMass_prefix (I : Instrument) (outcome : Option Bool)
    (before : State →ₗ[ℂ] State) (psi : State) (accept : List Bool → Bool) :
    selectedMass (I.map (prependBranch outcome before)) psi accept =
      selectedMass I (before psi) (fun xs => accept (outcome.toList ++ xs)) := by
  simp [selectedMass, prependBranch, List.map_map, Function.comp_def, LinearMap.comp_apply]

/-- Read the initial prefix followed by the newly emitted record. -/
def fullHistory {s : Nat} (e : Nat) (history : Fin s → Bool) (tail : List Bool) : Fin e → Bool :=
  fun i => (List.ofFn history ++ tail).getD i.val false

private theorem fullHistory_nil {s : Nat} (history : Fin s → Bool) :
    fullHistory s history List.nil = history := by
  funext i
  simp [fullHistory, i.isLt]

private theorem fullHistory_cons {s e : Nat} (history : Fin s → Bool) (b : Bool) (tail : List Bool) :
    fullHistory e history (b :: tail) = fullHistory e (Fin.lastCases b history) tail := by
  unfold fullHistory
  rw [List.ofFn_succ']
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, List.concat_eq_append,
    List.append_assoc, List.singleton_append]

/-- The recursive expectation is precisely the protected instrument Born mass. -/
theorem expectation_selectedMass {n s e : Nat} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) :
    expectation read p history psi accept =
      selectedMass (p.instantiate read history).run psi (fun xs => accept (fullHistory e history xs)) := by
  induction p generalizing psi with
  | done => simp [expectation, Straight.instantiate, AdaptiveCircuit.run,
      selectedMass, fullHistory_nil]
  | gate g p ih =>
      simp only [expectation, Straight.instantiate, run_unitary, selectedMass_prefix,
        Option.toList_none, List.nil_append]
      exact ih history _ accept
  | recordGate i v g p ih =>
      simp only [expectation, Straight.instantiate, run_unitary, selectedMass_prefix,
        Option.toList_none, List.nil_append]
      exact ih history _ accept
  | measure w p ih =>
      simp only [expectation, Straight.instantiate, run_measure]
      rw [show ∀ a b : Instrument, selectedMass (a ++ b) psi
          (fun xs => accept (fullHistory _ history xs)) =
          selectedMass a psi (fun xs => accept (fullHistory _ history xs)) +
          selectedMass b psi (fun xs => accept (fullHistory _ history xs)) by
        intros; simp [selectedMass]]
      simp only [selectedMass_prefix, Option.toList_some, List.singleton_append, fullHistory_cons]
      rw [ih, ih]

end
end ShorECDLP.Entrant.AndGadget

namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section

private theorem ofFn_fullHistory {e : Nat} (xs : List Bool) (hlen : xs.length = e) :
    List.ofFn (fullHistory e Fin.elim0 xs) = xs := by
  subst e
  change List.ofFn (fun i : Fin xs.length => xs.getD i.val false) = xs
  simpa only [List.getD_eq_getElem xs false (Fin.isLt _)] using List.ofFn_getElem xs

/-- Bridge the finite-record predicate to the protected decoder and Born sum. -/
theorem expectation_verified {n e : Nat} (read : ConstantBit n → Bool)
    (p : Straight n 0 e) (layout : DecodeLayout) (Q : Secp256k1.Point) (psi : State) :
    expectation read p Fin.elim0 psi
      (fun h => (verifiedCandidate layout Q (List.ofFn h)).isSome) =
      Instrument.bornMass ((p.instantiate read Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) psi := by
  rw [expectation_selectedMass, ← selectedMass_filter (p.instantiate read Fin.elim0).run psi
    (fun xs => (verifiedCandidate layout Q xs).isSome)]
  unfold selectedMass
  congr 1
  apply List.map_congr_left
  intro b hb
  have hl : b.history.length = e := by
    simpa using straight_history_length p read Fin.elim0 b hb
  change (if (verifiedCandidate layout Q (List.ofFn (fullHistory e Fin.elim0 b.history))).isSome then _ else _) = _
  rw [ofFn_fullHistory b.history hl]


end
end ShorECDLP.Entrant.AndGadget

namespace ShorECDLP.Entrant.AndGadget
open Quantum ShorECDLP.Challenge

/-- Static support, including every optional gate slot. -/
def Within {n s e : Nat} (ws : List Wire) : Straight n s e → Prop
  | .done => True
  | .gate (.literal g) p => gateWires g ⊆ ws ∧ Within ws p
  | .gate (.whenBit _ _ g) p => gateWires g ⊆ ws ∧ Within ws p
  | .recordGate _ _ g p => gateWires g ⊆ ws ∧ Within ws p
  | .measure w p => w ∈ ws ∧ Within ws p

theorem Within.instantiate {n s e : Nat} {ws : List Wire} {p : Straight n s e}
    (h : Within ws p) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).wires ⊆ ws := by
  induction p with
  | done => simp [Straight.instantiate, AdaptiveCircuit.wires]
  | gate g p ih =>
      cases g with
      | literal g => simpa [Straight.instantiate, TemplateGate.instantiate,
          AdaptiveCircuit.wires, circuitWires] using List.append_subset.mpr ⟨h.1, ih h.2 history⟩
      | whenBit r v g =>
          simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.wires]
          split
          · simpa [circuitWires] using List.append_subset.mpr ⟨h.1, ih h.2 history⟩
          · simpa [circuitWires] using ih h.2 history
  | recordGate i v g p ih =>
      simp only [Straight.instantiate, AdaptiveCircuit.wires]
      split
      · simpa [circuitWires] using List.append_subset.mpr ⟨h.1, ih h.2 history⟩
      · simpa [circuitWires] using ih h.2 history
  | measure w p ih =>
      exact List.cons_subset.mpr ⟨h.1, List.append_subset.mpr ⟨ih h.2 _, ih h.2 _⟩⟩

theorem within_of_instantiate {n s e : Nat} (p : Straight n s e) (ws : List Wire)
    (h : ∀ read history, (p.instantiate read history).wires ⊆ ws) : Within ws p := by
  induction p with
  | done => trivial
  | gate g p ih =>
      cases g with
      | literal g =>
          constructor
          · intro w hw
            exact h (fun _ => false) (fun _ => false)
              (by simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.wires, circuitWires, hw])
          · apply ih
            intro read history w hw
            exact h read history (List.mem_append_right _ hw)
      | whenBit r v g =>
          constructor
          · intro w hw
            exact h (fun _ => v) (fun _ => false)
              (by simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.wires, circuitWires, hw])
          · apply ih
            intro read history w hw
            exact h read history (List.mem_append_right _ hw)
  | recordGate i v g p ih =>
      constructor
      · intro w hw
        exact h (fun _ => false) (fun _ => v)
          (by simp [Straight.instantiate, AdaptiveCircuit.wires, circuitWires, hw])
      · apply ih
        intro read history w hw
        exact h read history (List.mem_append_right _ hw)
  | @measure s e w p ih =>
      constructor
      · exact h (fun _ => false) (fun _ => false) (List.mem_cons_self)
      · apply ih
        intro read history v hv
        let before : Fin s → Bool := fun i => history i.castSucc
        have he : Fin.lastCases (history (Fin.last s)) before = history := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [before]
        rw [← he] at hv
        apply h read before
        cases hb : history (Fin.last s) <;>
          simp only [hb] at hv <;>
          simp only [Straight.instantiate, AdaptiveCircuit.wires, List.mem_cons, List.mem_append]
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr hv)

theorem within_literals {n s e : Nat} (ws : List Wire) (gs : Circuit) (p : Straight n s e)
    (hg : circuitWires gs ⊆ ws) (hp : Within ws p) : Within ws (literals gs p) := by
  induction gs with
  | nil => exact hp
  | cons g gs ih =>
      have hh : gateWires g ⊆ ws ∧ circuitWires gs ⊆ ws := by
        simpa only [circuitWires, List.flatMap_cons, List.append_subset] using hg
      exact ⟨hh.1, ih hh.2⟩

theorem lower_within {n s e : Nat} (q : Wire) (p : Straight n s e) (ws : List Wire)
    (hp : Within ws p) (start : Nat) (records : Fin s → Fin start) :
    Within (q :: ws) (lower q p start records).program := by
  induction p generalizing start with
  | done => trivial
  | gate g p ih =>
      cases g with
      | literal g =>
          cases g with
          | CCX a b t =>
              have hs : a ∈ ws ∧ b ∈ ws ∧ t ∈ ws := by simpa [gateWires] using hp.1
              apply within_literals
              · simp [andCompute, parityPhase, xorPhase, circuitWires, gateWires,
                  List.cons_subset, hs.1, hs.2.1, hs.2.2]
              · exact ⟨by simp, by simp [gateWires, hs.2.1],
                  by simp [gateWires, hs.1, hs.2.1], by simp [gateWires, hs.2.1], ih hp.2 _ _⟩
          | X t | H t | CX a t | P dir k t =>
              exact ⟨hp.1.trans (by simp), ih hp.2 _ _⟩
      | whenBit r v g => exact ⟨hp.1.trans (by simp), ih hp.2 _ _⟩
  | recordGate i v g p ih => exact ⟨hp.1.trans (by simp), ih hp.2 _ _⟩
  | measure w p ih => exact ⟨List.mem_cons_of_mem _ hp.1, ih hp.2 _ _⟩

end ShorECDLP.Entrant.AndGadget

end


section
namespace ShorECDLP.Entrant.AndGadget
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def residue {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => primitivePhaseCost g + residue p
  | .gate (.whenBit _ _ g) p => tCost g + residue p
  | .recordGate _ _ g p => tCost g + residue p
  | .measure _ p => residue p

theorem residue_append {n s m e} (p : Straight n s m) (q : Straight n m e) :
    residue (p.append q) = residue p + residue q := by
  induction p with
  | done => simp [Straight.append, residue]
  | gate g p ih => cases g <;> simp [Straight.append, residue, ih, Nat.add_assoc]
  | recordGate => simp_all [Straight.append, residue, Nat.add_assoc]
  | measure => simp_all [Straight.append, residue]

theorem residue_cast {n s e f} (p : Straight n s e) (h : e=f) :
    residue (castFinish h p) = residue p := by subst f; rfl

theorem residue_literal {n s} (gs : Circuit) :
    residue (literalProgram gs : Straight n s s) = (gs.map primitivePhaseCost).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp_all [literalProgram, gateProgram, residue]

theorem residue_literal_HPFree {n s} (gs : Circuit) (h : Classical.HPFree gs) :
    residue (literalProgram gs : Straight n s s) = 0 := by
  rw [residue_literal, primitivePhaseCost_of_HPFree gs h]

theorem residue_recordGates {n s e} (i : Fin s) (gs : Circuit) (p : Straight n s e) :
    residue (recordGates i gs p) = tCount gs + residue p := by
  induction gs with
  | nil => simp [recordGates, tCount]
  | cons g gs ih => simp [recordGates, residue, tCount, ih, Nat.add_assoc]

@[simp] theorem residue_andErase (n s a b t : Nat) :
    residue (andEraseProgram n s a b t) = 0 := by
  simp [andEraseProgram, residue, residue_recordGates, controlledZ, tCount, tCost]

attribute [local simp] primitivePhaseCost_of_HPFree

end
end ShorECDLP.Entrant.AndGadget
end


-- ==== bundle: Catalyst ====

section
set_option Elab.async false
namespace ShorECDLP.Entrant.Catalyst
open Quantum Paper2607_13816
noncomputable section
set_option linter.unusedSimpArgs false

def prepare (q : Wire) : Circuit := [.H q, .P .forward 2 q]
def kick (t q : Wire) : Circuit := [.CX t q] ++ controlledZ t q
private theorem phase_two_bundleCatalyst : phaseCoeff .forward 2 = Complex.I := by
  simp only [phaseCoeff, phaseAngle]
  convert Complex.exp_pi_div_two_mul_I using 1
  congr 1
  push_cast
  ring
private theorem upd_twice_bundleCatalyst (s : BasisState) (q : Wire) (a b : Bool) :
    s[q ↦ a][q ↦ b] = s[q ↦ b] := by
  funext w
  by_cases h : w = q <;> simp [upd, h]

theorem kick_ket (t q : Wire) (ht : t ≠ q) (s : BasisState) (hq : s q = false) :
    Quantum.run (kick t q) (Quantum.run (prepare q) (ket s)) =
      Quantum.run (prepare q) (applyGate (.P .forward 2 t) (ket s)) := by
  simp only [kick, prepare, Quantum.run_append, Quantum.run_cons, Quantum.run_nil,
    LinearMap.id_coe, id_eq, applyGate_H_ket, applyGate_P_ket, map_add, map_smul,
    applyGate_CX_ket, run_controlledZ_ket t q _ ht, upd_same, upd_other _ _ _ ht,
    upd_twice_bundleCatalyst, phase_two_bundleCatalyst, hq, Bool.false_eq_true, if_false, if_true, mul_one]
  cases hs : s t <;> simp [hs, smul_add, smul_smul, Complex.I_mul_I]
  all_goals match_scalars <;> ring_nf
  all_goals norm_num [Complex.I_sq]

theorem linear_on_supported (A B : State →ₗ[ℂ] State) (V : BasisState → Prop)
    (h : ∀ s, V s → A (ket s) = B (ket s)) (psi : State) (hp : SupportedOn V psi) :
    A psi = B psi := by
  have hb : BranchCoherentOn B V ⟨[],A⟩ 1 := by
    intro s hs
    simpa only [one_smul] using h s hs
  simpa only [one_smul] using hb.on_supported hp

theorem linear_comp_supported (A B C D : State →ₗ[ℂ] State) (V : BasisState → Prop)
    (h : ∀ s, V s → A (B (ket s)) = C (D (ket s))) (psi : State) (hp : SupportedOn V psi) :
    A (B psi) = C (D psi) := linear_on_supported (A.comp B) (C.comp D) V h psi hp

theorem kick_supported (t q : Wire) (ht : t ≠ q) (psi : State)
    (hp : SupportedOn (fun s => s q = false) psi) :
    Quantum.run (kick t q) (Quantum.run (prepare q) psi) =
      Quantum.run (prepare q) (applyGate (.P .forward 2 t) psi) :=
  linear_comp_supported (Quantum.run (kick t q)) (Quantum.run (prepare q))
    (Quantum.run (prepare q)) (applyGate (.P .forward 2 t)) _
    (kick_ket t q ht) psi hp

theorem prepare_gate (q : Wire) (g : Gate) (hq : q ∉ gateWires g) (psi : State) :
    applyGate g (Quantum.run (prepare q) psi) = Quantum.run (prepare q) (applyGate g psi) := by
  simp only [prepare, Quantum.run_cons, Quantum.run_nil, LinearMap.id_coe, id_eq]
  rw [applyGate_P_commute g q .forward 2 hq, applyGate_H_commute g q hq]

theorem prepare_reset (q w : Wire) (hq : q ≠ w) (b : Bool) (psi : State) :
    xResetKraus w b (Quantum.run (prepare q) psi) = Quantum.run (prepare q) (xResetKraus w b psi) := by
  simp only [prepare, Quantum.run_cons, Quantum.run_nil, LinearMap.id_coe, id_eq]
  rw [xReset_P_commute w q b .forward 2 hq,
    ← applyGate_reset_commute (.H q) w b (by simpa [gateWires, ne_comm] using hq)]
open Challenge AndGadget

def replacement (q : Wire) : Gate → Circuit
  | .P .forward 2 t => kick t q
  | g => [g]

theorem literals_t {n s e} (gs : Circuit) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((literals gs p).instantiate read history).tCount =
      ShorECDLP.tCount gs + (p.instantiate read history).tCount := AndGadget.literals_t read gs p history


theorem replacement_wellFormed (q : Wire) (g : Gate) (hq : q ∉ gateWires g)
    (hg : Gate.WellFormed g) : CircuitWellFormed (replacement q g) := by
  unfold replacement
  split
  · rename_i t
    have ht : t ≠ q := by simpa [gateWires, ne_comm] using hq
    simp [kick, controlledZ, CircuitWellFormed, Gate.WellFormed, ht]
  · simpa [CircuitWellFormed] using hg

theorem literals_wellFormed {n s e} (gs : Circuit) (p : Straight n s e)
    (hg : CircuitWellFormed gs) (hp : p.WellFormed) : (literals gs p).WellFormed := by
  induction gs with
  | nil => exact hp
  | cons g gs ih =>
    exact ⟨hg g (by simp), ih (by intro a ha; exact hg a (by simp [ha]))⟩


theorem literals_within {n s e} (ws : List Wire) (gs : Circuit) (p : Straight n s e)
    (hg : circuitWires gs ⊆ ws) (hp : Within ws p) : Within ws (literals gs p) := by
  induction gs with
  | nil => exact hp
  | cons g gs ih =>
    have h : gateWires g ⊆ ws ∧ circuitWires gs ⊆ ws := by simpa [circuitWires] using hg
    exact ⟨h.1, ih h.2⟩


end
end ShorECDLP.Entrant.Catalyst
end

-- ==== bundle: Single/CompilerInterface ====

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

/-! The generic neighbor producer supplies the static support premise of both public compilers. -/

end

-- Assembly bundle: unchanged EEA regression root


section
-- WEX compiler credit: core
/-! WEX compiler credit. Residue decomposition follows the public Credit and
CreditWindow development of i34-9 and its later frontier integrations.
Apache-2.0; the imported arithmetic and compiler notices are retained. -/
namespace ShorECDLP.Entrant.WEXCredit
open Quantum Challenge AndGadget Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false



/-- The residue-free identity holds for every reader and every history. -/
theorem exact_t {n s e : Nat} (p : Straight n s e) (hz : residue p = 0)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).tCount = 7 * added p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      have hp : residue p = 0 := by simp only [residue] at hz; omega
      have hg : primitivePhaseCost g = 0 := by simp only [residue] at hz; omega
      have ht := ih hp history
      cases g <;> simp_all [Straight.instantiate, TemplateGate.instantiate,
        AdaptiveCircuit.tCount, ShorECDLP.tCount, tCost, added, primitivePhaseCost]
      omega
    | whenBit r v g =>
      have hp : residue p = 0 := by simp only [residue] at hz; omega
      have hg : tCost g = 0 := by simp only [residue] at hz; omega
      have ht := ih hp history
      simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount, added]
      split <;> simp [ShorECDLP.tCount, hg, ht]
  | recordGate i v g p ih =>
    have hp : residue p = 0 := by simp only [residue] at hz; omega
    have hg : tCost g = 0 := by simp only [residue] at hz; omega
    have ht := ih hp history
    simp only [Straight.instantiate, AdaptiveCircuit.tCount, added]
    split <;> simp [ShorECDLP.tCount, hg, ht]
  | measure w p ih =>
    have hp : residue p = 0 := hz
    have h0 := ih hp (Fin.lastCases false history)
    have h1 := ih hp (Fin.lastCases true history)
    simp only [Straight.instantiate, AdaptiveCircuit.tCount, added, h0, h1, Nat.max_self]

theorem residue_naive_cast {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    residue (NaiveChallenge.castFinish h p) = residue p := by subst f; rfl

theorem residue_bridge_records {n s e : Nat} (r : Fin s) (v : Bool)
    (gs : Circuit) (p : Straight n s e) :
    residue (Bridge.recordGates r v gs p) = ShorECDLP.tCount gs + residue p := by
  induction gs with
  | nil => simp [Bridge.recordGates, ShorECDLP.tCount]
  | cons g gs ih => simp [Bridge.recordGates, residue, ShorECDLP.tCount, ih, Nat.add_assoc]

/-- Every vendored instruction is classical or a measured Clifford correction. -/
theorem literal_residue {n : Nat} (p : ECDSAAdd.Program) (start : Nat) :
    residue (Bridge.translate (WEX.literalT (n := n) p) start) = 0 := by
  induction p generalizing start with
  | nil => simp [WEX.literalT, Bridge.translate, residue_naive_cast, residue]
  | cons i p ih =>
    simp only [WEX.literalT] at ih
    cases i <;> simp only [WEX.literalT, List.map_cons, Bridge.translate,
      Bridge.TInstr.step, Bridge.TInstr.meas, Nat.add_zero, residue_naive_cast,
      residue_bridge_records, Bridge.tCount_corrs, residue, primitivePhaseCost,
      Nat.zero_add, ih]

theorem literal_added {n : Nat} (p : ECDSAAdd.Program) (start : Nat) :
    added (Bridge.translate (WEX.literalT (n := n) p) start) = ECDSAAdd.toffoliCount p := by
  have h := exact_t _ (literal_residue (n := n) p start) (fun _ => false) (fun _ => false)
  rw [WEX.literal_program_tCount] at h
  omega

def templateResidue {n : Nat} : TemplateGate n → Nat
  | .literal g => primitivePhaseCost g
  | .whenBit _ _ g => tCost g

theorem residue_gate_program {n s : Nat} (gs : List (TemplateGate n)) :
    residue (gateProgram gs : Straight n s s) = (gs.map templateResidue).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> simp [gateProgram, residue, templateResidue, ih]

def lookupResidue {n : Nat} : LookupOp n → Nat
  | .gates gs => (gs.map templateResidue).sum
  | .erase _ _ _ => 0

theorem residue_lookup {n : Nat} (ops : List (LookupOp n)) (start : Nat) :
    residue (lookupProgram n ops start) = (ops.map lookupResidue).sum := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp [lookupProgram, residue_append, residue_gate_program, ih, lookupResidue]
    | erase a b t => simp [lookupProgram, residue_cast, residue_append, ih, lookupResidue]

theorem residue_unary {n : Nat} (leaf : Nat → Wire → List (TemplateGate n))
    (hl : ∀ label root, ((leaf label root).map templateResidue).sum = 0)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire) :
    ((unaryLookupOps leaf tree root paths).map lookupResidue).sum = 0 := by
  induction tree generalizing root paths with
  | leaf label => simp [unaryLookupOps, lookupResidue, hl]
  | node bit zero one ihz iho =>
    cases paths with
    | nil => simp [unaryLookupOps]
    | cons p ps => simp [unaryLookupOps, ihz, iho, computeZeroAnd,
        ordinaryOp, lookupResidue, templateResidue, primitivePhaseCost]

theorem residue_port_leaf {n : Nat} (ports : List (WEX.LookupPort n))
    (address : Nat) (root : Wire) :
    ((WEX.portLeaf ports address root).map templateResidue).sum = 0 := by
  induction ports with
  | nil => rfl
  | cons p ps ih => simpa [WEX.portLeaf, templateResidue, tCost] using ih




end
end ShorECDLP.Entrant.WEXCredit

end

































































section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 3000000

/-- Combine one table bit and one existing record bit using four CNOTs. -/
def mixedCX {n start : Nat} (ref : ConstantBit n) (value : Bool)
    (record : Fin start) (control scratch target : Wire) : Straight n start start :=
  .gate (.whenBit ref value (.CX control scratch))
    (.recordGate record true (.CX scratch target)
      (.gate (.whenBit ref value (.CX control scratch))
        (.recordGate record true (.CX scratch target) .done)))

def mixedCircuit (table record : Bool) (control scratch target : Wire) : Circuit :=
  (if table then [.CX control scratch] else []) ++
  (if record then [.CX scratch target] else []) ++
  (if table then [.CX control scratch] else []) ++
  (if record then [.CX scratch target] else [])

private theorem unitaryPrefix (a b : Circuit) (p : AdaptiveCircuit)
    (hp : p.run = (AdaptiveCircuit.unitary b .done).run) :
    (AdaptiveCircuit.unitary a p).run = (AdaptiveCircuit.unitary (a ++ b) .done).run := by
  change p.run.map _ = _
  rw [hp, AdaptiveCircuit.run_unitary_done]
  change ([{ history := [], kraus := (Quantum.run b).comp (Quantum.run a) }] : Instrument) =
    ([{ history := [], kraus := Quantum.run (a ++ b) }] : Instrument)
  rw [Quantum.run_append_map]

theorem mixedCX_run {n start : Nat} (ref : ConstantBit n) (value : Bool)
    (record : Fin start) (control scratch target : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((mixedCX ref value record control scratch target).instantiate read history).run =
      (AdaptiveCircuit.unitary
        (mixedCircuit (decide (read ref = value)) (history record) control scratch target) .done).run := by
  have h (a b : Circuit) :
      (AdaptiveCircuit.unitary a (.unitary b (.unitary a (.unitary b .done)))).run =
        (AdaptiveCircuit.unitary (a ++ b ++ a ++ b) .done).run := by
    simpa only [List.append_assoc] using unitaryPrefix a _ _
      (unitaryPrefix b _ _ (unitaryPrefix a b _ rfl))
  by_cases ht : read ref = value <;> cases hr : history record <;>
    simpa [mixedCX, mixedCircuit, Straight.instantiate, TemplateGate.instantiate,
      ht, hr] using h (if read ref = value then [.CX control scratch] else [])
        (if history record then [.CX scratch target] else [])

theorem mixedCircuit_classical (table record : Bool) (control scratch target : Wire)
    (hcs : control ≠ scratch) (hct : control ≠ target) (hst : scratch ≠ target)
    (s : BasisState) :
    Classical.run (mixedCircuit table record control scratch target) s =
      Classical.run (if table && record then [.CX control target] else []) s := by
  funext w
  cases table <;> cases record <;>
    by_cases hw : w = target <;> by_cases hs : w = scratch <;>
    simp_all [mixedCircuit, Classical.run, Classical.applyGate, upd]
  all_goals cases s target <;> cases s scratch <;> cases s control <;> rfl



theorem mixedCX_tCount {n start : Nat} (ref : ConstantBit n) (value : Bool)
    (record : Fin start) (control scratch target : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((mixedCX ref value record control scratch target).instantiate read history).tCount = 0 := by
  by_cases ht : read ref = value <;> cases hr : history record <;>
    simp [mixedCX, Straight.instantiate, TemplateGate.instantiate,
      ht, hr, AdaptiveCircuit.tCount, ShorECDLP.tCount, ShorECDLP.tCost]

theorem mixedCX_slots {n start : Nat} (ref : ConstantBit n) (value : Bool)
    (record : Fin start) (control scratch target : Wire) :
    (mixedCX ref value record control scratch target).gateSlots = 4 := rfl



theorem mixedCX_support {n start : Nat} (ref : ConstantBit n) (value : Bool)
    (record : Fin start) (control scratch target : Wire) :
    NaiveChallenge.straightWires (mixedCX ref value record control scratch target) =
      [control, scratch, scratch, target, control, scratch, scratch, target] := rfl

/-- One binary-to-unary split, with a clean new child. -/
def splitCircuit (bit parent child : Wire) : Circuit :=
  [.CCX bit parent child, .CX child parent]

def splitState (bit parent child : Wire) (s : BasisState) : BasisState :=
  Classical.run (splitCircuit bit parent child) s

theorem splitState_parent (bit parent child : Wire) (s : BasisState)
    (hpc : parent ≠ child) (hc : s child = false) :
    splitState bit parent child s parent = (s parent && !s bit) := by
  cases hb : s bit <;> cases hp : s parent <;>
    simp [splitState, splitCircuit, Classical.run, Classical.applyGate, upd,
      hpc, hb, hp, hc]

theorem splitState_child (bit parent child : Wire) (s : BasisState)
    (hc : s child = false) :
    splitState bit parent child s child = (s bit && s parent) := by
  by_cases hpc : parent = child
  · subst parent
    simp [splitState, splitCircuit, Classical.run, Classical.applyGate, upd, hc]
  · simp [splitState, splitCircuit, Classical.run, Classical.applyGate, upd, hpc, Ne.symm hpc, hc]

theorem splitState_frame (bit parent child : Wire) (s : BasisState) (w : Wire)
    (hp : w ≠ parent) (hc : w ≠ child) : splitState bit parent child s w = s w := by
  simp [splitState, splitCircuit, Classical.run, Classical.applyGate, upd, hp, hc]

/-- The exact relation required before reversing a routed unary split. -/
def SplitReady (bit parent child : Wire) (s : BasisState) : Prop :=
  s child = (s bit && Bool.xor (s parent) (s child))

/-- Reverse the CNOT, then erase the computed AND with protected feedback. -/
def eraseSplit (n start : Nat) (bit parent child : Wire) : Straight n start (start+1) :=
  .gate (.literal (.CX child parent)) (andEraseProgram n start bit parent child)

theorem eraseSplit_run (n start : Nat) (bit parent child : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((eraseSplit n start bit parent child).instantiate read history).run =
      ((AdaptiveCircuit.unitary [.CX child parent] .done).seq
        (measuredAndErase bit parent child)).run := by
  simp [eraseSplit, Straight.instantiate, TemplateGate.instantiate,
    AdaptiveCircuit.seq, AdaptiveCircuit.run, andEraseProgram_run]

theorem eraseSplit_coherent (n start : Nat) (bit parent child : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (hbp : bit ≠ parent) (hbc : bit ≠ child) (hpc : parent ≠ child) :
    CoherentlyImplementsOn
      ((eraseSplit n start bit parent child).instantiate read history)
      ((clearRegisterMap [child]).comp (Quantum.run [.CX child parent]))
      (SplitReady bit parent child) := by
  unfold CoherentlyImplementsOn
  rw [eraseSplit_run]
  apply CoherentlyImplementsOn.seq
    (CoherentlyImplementsOn.unitary [.CX child parent] (SplitReady bit parent child))
    (measuredAndErase_coherent bit parent child hbp hbc hpc)
  intro s hs
  rw [run_ket_agrees_classical _ _ (by simp)]
  apply supportedOn_ket
  simpa [PathAndComputed, SplitReady, Classical.run, Classical.applyGate, upd,
    hbp, Ne.symm hpc] using hs

theorem eraseSplit_tCount (n start : Nat) (bit parent child : Wire)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((eraseSplit n start bit parent child).instantiate read history).tCount = 0 := by
  simp [eraseSplit, Straight.instantiate, TemplateGate.instantiate,
    AdaptiveCircuit.tCount, ShorECDLP.tCount, ShorECDLP.tCost, andEraseProgram_tCount]

theorem eraseSplit_slots (n start : Nat) (bit parent child : Wire) :
    (eraseSplit n start bit parent child).gateSlots = 4 := rfl



theorem splitState_ready (bit parent child : Wire) (s : BasisState)
    (hbp : bit ≠ parent) (hbc : bit ≠ child) (hpc : parent ≠ child)
    (hc : s child = false) : SplitReady bit parent child (splitState bit parent child s) := by
  cases hb : s bit <;> cases hp : s parent <;>
    simp [SplitReady, splitState, splitCircuit, Classical.run, Classical.applyGate,
      upd, hbp, hbc, hpc, Ne.symm hpc, hc, hb, hp]



theorem eraseSplit_wellFormed (n start : Nat) (bit parent child : Wire)
    (hbp : bit ≠ parent) (hpc : parent ≠ child) :
    (eraseSplit n start bit parent child).WellFormed := by
  exact ⟨Ne.symm hpc, andEraseProgram_wellFormed n start bit parent child hbp⟩

theorem eraseSplit_support (n start : Nat) (bit parent child : Wire) :
    NaiveChallenge.straightWires (eraseSplit n start bit parent child) =
      [child, parent, child, parent, bit, parent, parent] := rfl

theorem splitCircuit_tCount (bit parent child : Wire) :
    ShorECDLP.tCount (splitCircuit bit parent child) = 7 := rfl

theorem splitCircuit_slots (bit parent child : Wire) :
    (splitCircuit bit parent child).length = 2 := rfl











/-- A clean-child routing cell. -/
structure SplitCell where
  bit : Wire
  parent : Wire
  child : Wire

def SplitCell.circuit (c : SplitCell) : Circuit := splitCircuit c.bit c.parent c.child

def SplitCell.Physical (c : SplitCell) : Prop :=
  c.bit ≠ c.parent ∧ c.bit ≠ c.child ∧ c.parent ≠ c.child

def splitNetwork : List SplitCell → Circuit
  | [] => []
  | c :: cs => c.circuit ++ splitNetwork cs

def NetworkReady : List SplitCell → BasisState → Prop
  | [], _ => True
  | c :: cs, s => s c.child = false ∧ NetworkReady cs (Classical.run c.circuit s)

def NetworkComputed (cs : List SplitCell) (s : BasisState) : Prop :=
  ∃ initial, NetworkReady cs initial ∧ Classical.run (splitNetwork cs) initial = s

def inverseSplit (c : SplitCell) : Circuit := [.CX c.child c.parent, .CCX c.bit c.parent c.child]

def inverseNetwork : List SplitCell → Circuit
  | [] => []
  | c :: cs => inverseNetwork cs ++ inverseSplit c

theorem split_inverse (c : SplitCell) (s : BasisState) (hp : c.Physical)
    (hc : s c.child = false) :
    Classical.run (inverseSplit c) (Classical.run c.circuit s) = s := by
  funext w
  by_cases hwp : w = c.parent <;> by_cases hwc : w = c.child <;>
    simp_all [inverseSplit, SplitCell.circuit, splitCircuit, Classical.run,
      Classical.applyGate, upd, hp.1, hp.2.1, hp.2.2, Ne.symm hp.2.2]

theorem inverseNetwork_correct (cs : List SplitCell)
    (hp : ∀ c ∈ cs, c.Physical) (s : BasisState) (hs : NetworkReady cs s) :
    Classical.run (inverseNetwork cs) (Classical.run (splitNetwork cs) s) = s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [NetworkReady] at hs
    rw [splitNetwork, Classical.run_append, inverseNetwork, Classical.run_append,
      ih (fun d hd => hp d (by simp [hd])) _ hs.2]
    exact split_inverse c s (hp c (by simp)) hs.1

theorem inverseNetwork_hp (cs : List SplitCell) : Classical.HPFree (inverseNetwork cs) := by
  induction cs with
  | nil => simp [inverseNetwork]
  | cons c cs ih => simpa [inverseNetwork, inverseSplit] using ih

def eraseNetwork (n : Nat) : (cs : List SplitCell) → (start : Nat) →
    Straight n start (start + cs.length)
  | [], _ => .done
  | c :: cs, start => castFinish (by simp; omega)
      ((eraseNetwork n cs start).append (eraseSplit n (start + cs.length) c.bit c.parent c.child))

def eraseNetworkSource : List SplitCell → AdaptiveCircuit
  | [] => .done
  | c :: cs => (eraseNetworkSource cs).seq
      ((AdaptiveCircuit.unitary [.CX c.child c.parent] .done).seq
        (measuredAndErase c.bit c.parent c.child))

theorem eraseNetwork_source (n : Nat) (cs : List SplitCell) (start : Nat)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((eraseNetwork n cs start).instantiate read history).run = (eraseNetworkSource cs).run := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [eraseNetwork, castFinish_instantiate, eraseNetworkSource]
    rw [append_run_fixed _ _ _ _ _ (fun h => eraseSplit_run n _ c.bit c.parent c.child read h),
      AdaptiveCircuit.run_seq, ih, ← AdaptiveCircuit.run_seq]

theorem eraseNetwork_coherent (cs : List SplitCell) (hp : ∀ c ∈ cs, c.Physical) :
    CoherentlyImplementsOn (eraseNetworkSource cs)
      (Quantum.run (inverseNetwork cs)) (NetworkComputed cs) := by
  induction cs with
  | nil => exact CoherentlyImplementsOn.unitary [] _
  | cons c cs ih =>
    have hc := hp c (by simp)
    have ht := ih (fun d hd => hp d (by simp [hd]))
    have htail : CoherentlyImplementsOn (eraseNetworkSource cs)
        (Quantum.run (inverseNetwork cs)) (NetworkComputed (c :: cs)) := by
      obtain ⟨coeff, hcoeff, hmass⟩ := ht
      refine ⟨coeff, hcoeff.imp ?_, hmass⟩
      intro b z hb s hs
      apply hb s
      obtain ⟨initial, hi, rfl⟩ := hs
      exact ⟨Classical.run c.circuit initial, hi.2, by simp [splitNetwork, Classical.run_append]⟩
    have hhead : CoherentlyImplementsOn
        ((AdaptiveCircuit.unitary [.CX c.child c.parent] .done).seq
          (measuredAndErase c.bit c.parent c.child))
        (Quantum.run (inverseSplit c)) (SplitReady c.bit c.parent c.child) := by
      obtain ⟨coeff, hcoeff, hmass⟩ := eraseSplit_coherent 1 0 c.bit c.parent c.child
        (fun _ => false) Fin.elim0 hc.1 hc.2.1 hc.2.2
      refine ⟨coeff, ?_, hmass⟩
      rw [eraseSplit_run] at hcoeff
      apply hcoeff.imp
      intro b z hb s hs
      rw [hb s hs]
      congr 1
      rw [LinearMap.comp_apply]
      rw [show inverseSplit c = [.CX c.child c.parent] ++ [.CCX c.bit c.parent c.child] from rfl,
        Quantum.run_append, run_ket_agrees_classical _ _ (by simp), clearRegisterMap_ket]
      have he : PathAndComputed c.bit c.parent c.child
          (Classical.run [.CX c.child c.parent] s) := by
        simpa [PathAndComputed, SplitReady, Classical.run, Classical.applyGate, upd,
          hc.1, Ne.symm hc.2.2] using hs
      rw [run_ket_agrees_classical _ _ (by simp)]
      congr 1
      funext w
      by_cases hw : w = c.child <;>
        simp_all [PathAndComputed, clearRegister, Classical.run, Classical.applyGate, upd]
    have hh := htail.seq hhead (by
      intro s hs
      obtain ⟨initial, hi, rfl⟩ := hs
      rw [run_ket_agrees_classical _ _ (inverseNetwork_hp cs), splitNetwork,
        Classical.run_append, inverseNetwork_correct cs (fun d hd => hp d (by simp [hd])) _ hi.2]
      apply supportedOn_ket
      exact splitState_ready c.bit c.parent c.child initial hc.1 hc.2.1 hc.2.2 hi.1)
    simpa only [eraseNetworkSource, inverseNetwork, Quantum.run_append_map] using hh


/-! ### Generic unary split network

Level `j` splits every live marker `hot i` (`i < 2^j`) on address bit `j` into `hot i` and
`hot (i + 2^j)`.  After `b` levels exactly the marker at the binary value of the `b` low bits is
set.  This generalizes the hand-written three-bit network. -/

def hotLevelN (bitsN hotN : Nat → Wire) (j : Nat) : List SplitCell :=
  (List.range (2^j)).map fun i => ⟨bitsN j, hotN i, hotN (i + 2^j)⟩

def hotNetN (bitsN hotN : Nat → Wire) : Nat → List SplitCell
  | 0 => []
  | j+1 => hotNetN bitsN hotN j ++ hotLevelN bitsN hotN j

def addrN (bitsN : Nat → Wire) (s : BasisState) : Nat → Nat
  | 0 => 0
  | j+1 => addrN bitsN s j + 2^j * (s (bitsN j)).toNat

theorem addrN_lt (bitsN : Nat → Wire) (s : BasisState) : ∀ j, addrN bitsN s j < 2^j
  | 0 => by simp [addrN]
  | j+1 => by
    have h := addrN_lt bitsN s j
    have hp : 2^(j+1) = 2^j + 2^j := by rw [pow_succ]; omega
    cases hb : s (bitsN j) <;> simp only [addrN, hb, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem splitNetwork_append (xs ys : List SplitCell) :
    splitNetwork (xs ++ ys) = splitNetwork xs ++ splitNetwork ys := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp [splitNetwork, ih]

theorem networkReady_append (xs ys : List SplitCell) (s : BasisState) :
    NetworkReady (xs ++ ys) s ↔
      NetworkReady xs s ∧ NetworkReady ys (Classical.run (splitNetwork xs) s) := by
  induction xs generalizing s with
  | nil => simp [NetworkReady, splitNetwork, Classical.run]
  | cons c cs ih =>
    simp only [List.cons_append, NetworkReady, splitNetwork, Classical.run_append, ih, and_assoc]

theorem hotNetN_length (bitsN hotN : Nat → Wire) : ∀ j, (hotNetN bitsN hotN j).length = 2^j - 1
  | 0 => rfl
  | j+1 => by
    have h := hotNetN_length bitsN hotN j
    have hp : 1 ≤ 2^j := Nat.one_le_two_pow
    simp only [hotNetN, hotLevelN, List.length_append, List.length_map, List.length_range, h, pow_succ]
    omega

theorem mem_hotNetN (bitsN hotN : Nat → Wire) (J : Nat) (c : SplitCell) (hc : c ∈ hotNetN bitsN hotN J) :
    ∃ j i, j < J ∧ i < 2^j ∧ c = ⟨bitsN j, hotN i, hotN (i + 2^j)⟩ := by
  induction J with
  | zero => simp [hotNetN] at hc
  | succ J ih =>
    simp only [hotNetN, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨j, i, hj, hi, rfl⟩ := ih hc
      exact ⟨j, i, by omega, hi, rfl⟩
    · simp only [hotLevelN, List.mem_map, List.mem_range] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      exact ⟨J, i, by omega, hi, rfl⟩

/-- Wire hypotheses for a `b`-bit network. -/
structure HotLayout (b : Nat) (bitsN hotN : Nat → Wire) : Prop where
  inj : ∀ x y, x < 2^b → y < 2^b → hotN x = hotN y → x = y
  disj : ∀ j x, j < b → x < 2^b → bitsN j ≠ hotN x

theorem pow_level_lt {j b : Nat} (hj : j < b) (i : Nat) (hi : i < 2^j) : i + 2^j < 2^b := by
  have h1 : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) hj
  have h2 : 2^(j+1) = 2^j + 2^j := by rw [pow_succ]; omega
  omega

theorem level_partial (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (j : Nat) (hj : j < b) (a : Nat) (ha : a < 2^j) (t : BasisState)
    (ht : ∀ x, x < 2^b → t (hotN x) = decide (x = a)) :
    ∀ m, m ≤ 2^j →
      (∀ x, x < 2^b →
        Classical.run (splitNetwork ((List.range m).map fun i => (⟨bitsN j, hotN i, hotN (i + 2^j)⟩ : SplitCell))) t (hotN x) =
          if x < m then (decide (x = a) && !t (bitsN j))
          else if 2^j ≤ x ∧ x < 2^j + m then (decide (x - 2^j = a) && t (bitsN j))
          else decide (x = a)) ∧
      (∀ w, (∀ x, x < 2^b → w ≠ hotN x) →
        Classical.run (splitNetwork ((List.range m).map fun i => (⟨bitsN j, hotN i, hotN (i + 2^j)⟩ : SplitCell))) t w = t w) ∧
      NetworkReady ((List.range m).map fun i => (⟨bitsN j, hotN i, hotN (i + 2^j)⟩ : SplitCell)) t := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [if_neg (by omega), if_neg (by omega)]
      exact ht x hx
    · intro w _
      rfl
    · simp [NetworkReady]
  | succ m ih =>
    intro hm
    obtain ⟨hv, hf, hr⟩ := ih (by omega)
    have hm2 : m + 2^j < 2^b := pow_level_lt hj m (by omega)
    have hm1 : m < 2^b := by omega
    set u := Classical.run (splitNetwork ((List.range m).map fun i => (⟨bitsN j, hotN i, hotN (i + 2^j)⟩ : SplitCell))) t with hu
    have hbit : u (bitsN j) = t (bitsN j) := hf _ (fun x hx => hL.disj j x hj hx)
    have hchild : u (hotN (m + 2^j)) = false := by
      have h := hv (m + 2^j) hm2
      rw [if_neg (by omega), if_neg (by omega)] at h
      rw [h]
      exact decide_eq_false (by omega)
    have hparent : u (hotN m) = decide (m = a) := by
      have h := hv m hm1
      rw [if_neg (by omega), if_neg (by omega)] at h
      exact h
    have hpc : hotN m ≠ hotN (m + 2^j) := by
      intro he; have := hL.inj _ _ hm1 hm2 he; omega
    have hstep : Classical.run (splitNetwork ((List.range (m+1)).map fun i => (⟨bitsN j, hotN i, hotN (i + 2^j)⟩ : SplitCell))) t =
        splitState (bitsN j) (hotN m) (hotN (m + 2^j)) u := by
      rw [List.range_succ, List.map_append, splitNetwork_append, Classical.run_append, ← hu]
      simp [splitNetwork, SplitCell.circuit, splitState]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hstep]
      by_cases hxm : x = m
      · subst hxm
        rw [splitState_parent _ _ _ u hpc hchild, hparent, hbit, if_pos (by omega)]
      · by_cases hxc : x = m + 2^j
        · subst hxc
          rw [splitState_child _ _ _ u hchild, hparent, hbit, if_neg (by omega), if_pos (by omega),
            show m + 2^j - 2^j = m by omega, Bool.and_comm]
        · have hnp : hotN x ≠ hotN m := fun he => hxm (hL.inj _ _ hx hm1 he)
          have hnc : hotN x ≠ hotN (m + 2^j) := fun he => hxc (hL.inj _ _ hx hm2 he)
          rw [splitState_frame _ _ _ u _ hnp hnc, hv x hx]
          by_cases h1 : x < m
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1, if_neg (show ¬ x < m + 1 by omega)]
            by_cases h2 : 2^j ≤ x ∧ x < 2^j + m
            · rw [if_pos h2, if_pos (show 2^j ≤ x ∧ x < 2^j + (m + 1) by omega)]
            · rw [if_neg h2, if_neg (show ¬ (2^j ≤ x ∧ x < 2^j + (m + 1)) by omega)]
    · intro w hw
      rw [hstep, splitState_frame _ _ _ u _ (hw m hm1) (hw _ hm2)]
      exact hf w hw
    · rw [List.range_succ, List.map_append, networkReady_append]
      refine ⟨hr, ?_⟩
      simp only [List.map_cons, List.map_nil, NetworkReady, and_true]
      rw [← hu]
      exact hchild

theorem level_run (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (j : Nat) (hj : j < b) (a : Nat) (ha : a < 2^j) (t : BasisState)
    (ht : ∀ x, x < 2^b → t (hotN x) = decide (x = a)) :
    (∀ x, x < 2^b → Classical.run (splitNetwork (hotLevelN bitsN hotN j)) t (hotN x) =
        decide (x = a + 2^j * (t (bitsN j)).toNat)) ∧
      (∀ w, (∀ x, x < 2^b → w ≠ hotN x) → Classical.run (splitNetwork (hotLevelN bitsN hotN j)) t w = t w) ∧
      NetworkReady (hotLevelN bitsN hotN j) t := by
  obtain ⟨hv, hf, hr⟩ := level_partial b bitsN hotN hL j hj a ha t ht (2^j) le_rfl
  refine ⟨?_, hf, hr⟩
  intro x hx
  have hv := hv x hx
  unfold hotLevelN
  rw [hv]
  have hp : 2^(j+1) = 2^j + 2^j := by rw [pow_succ]; omega
  have hjb : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) hj
  cases hb : t (bitsN j)
  · simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    by_cases h1 : x < 2^j
    · rw [if_pos h1]
    · rw [if_neg h1]
      have : x ≠ a := by omega
      by_cases h2 : 2^j ≤ x ∧ x < 2^j + 2^j
      · rw [if_pos h2, decide_eq_false this]
      · rw [if_neg h2]
  · simp only [Bool.not_true, Bool.and_true, Bool.and_false, Bool.toNat_true, Nat.mul_one]
    by_cases h1 : x < 2^j
    · rw [if_pos h1, decide_eq_false (show x ≠ a + 2^j by omega)]
    · rw [if_neg h1]
      by_cases h2 : 2^j ≤ x ∧ x < 2^j + 2^j
      · rw [if_pos h2]
        exact decide_eq_decide.mpr (by omega)
      · rw [if_neg h2, decide_eq_false (show x ≠ a by omega), decide_eq_false (show x ≠ a + 2^j by omega)]

theorem net_run (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN) (t0 : BasisState)
    (h0 : ∀ x, x < 2^b → t0 (hotN x) = decide (x = 0)) :
    ∀ J, J ≤ b →
      (∀ x, x < 2^b → Classical.run (splitNetwork (hotNetN bitsN hotN J)) t0 (hotN x) =
        decide (x = addrN bitsN t0 J)) ∧
      (∀ w, (∀ x, x < 2^b → w ≠ hotN x) → Classical.run (splitNetwork (hotNetN bitsN hotN J)) t0 w = t0 w) ∧
      NetworkReady (hotNetN bitsN hotN J) t0 := by
  intro J
  induction J with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; simpa [hotNetN, splitNetwork, Classical.run, addrN] using h0 x hx
    · intro w _; simp [hotNetN, splitNetwork, Classical.run]
    · simp [hotNetN, NetworkReady]
  | succ J ih =>
    intro hJ
    obtain ⟨hv, hf, hr⟩ := ih (by omega)
    let u := Classical.run (splitNetwork (hotNetN bitsN hotN J)) t0
    have hbit : u (bitsN J) = t0 (bitsN J) := hf _ (fun x hx => hL.disj J x (by omega) hx)
    obtain ⟨lv, lf, lr⟩ := level_run b bitsN hotN hL J (by omega) (addrN bitsN t0 J)
      (addrN_lt bitsN t0 J) u hv
    have he : Classical.run (splitNetwork (hotNetN bitsN hotN (J+1))) t0 =
        Classical.run (splitNetwork (hotLevelN bitsN hotN J)) u := by
      simp only [hotNetN, splitNetwork_append, Classical.run_append, u]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [he, lv x hx, hbit]
      rfl
    · intro w hw
      rw [he, lf w hw]
      exact hf w hw
    · simp only [hotNetN, networkReady_append]
      exact ⟨hr, lr⟩


theorem splitNetwork_frame (cs : List SplitCell) (s : BasisState) (w : Wire)
    (hw : ∀ c ∈ cs, w ≠ c.parent ∧ w ≠ c.child) :
    Classical.run (splitNetwork cs) s w = s w := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [splitNetwork, Classical.run_append, ih _ (fun d hd => hw d (by simp [hd]))]
    exact splitState_frame c.bit c.parent c.child s w (hw c (by simp)).1 (hw c (by simp)).2


theorem splitNetwork_hp (cs : List SplitCell) : Classical.HPFree (splitNetwork cs) := by
  induction cs with
  | nil => simp [splitNetwork]
  | cons c cs ih => simp [splitNetwork, SplitCell.circuit, splitCircuit, ih]


theorem splitNetwork_wellFormed (cs : List SplitCell) (hp : ∀ c ∈ cs, c.Physical) :
    CircuitWellFormed (splitNetwork cs) := by
  induction cs with
  | nil => simp [splitNetwork, CircuitWellFormed]
  | cons c cs ih =>
    have hc := hp c (by simp)
    simp only [splitNetwork, circuitWellFormed_append]
    exact ⟨by simp [SplitCell.circuit, splitCircuit, CircuitWellFormed, Gate.WellFormed, hc.1, hc.2.1, hc.2.2,
      Ne.symm hc.2.2], ih (fun d hd => hp d (by simp [hd]))⟩


theorem splitNetwork_tCount (cs : List SplitCell) : ShorECDLP.tCount (splitNetwork cs) = 7 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [splitNetwork, ShorECDLP.tCount_append, ih, SplitCell.circuit, splitCircuit_tCount, List.length_cons]
    ring


theorem splitNetwork_length (cs : List SplitCell) : (splitNetwork cs).length = 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [splitNetwork, List.length_append, ih, SplitCell.circuit, splitCircuit_slots, List.length_cons]
    ring


theorem circuitWires_append (xs ys : Circuit) :
    circuitWires (xs ++ ys) = circuitWires xs ++ circuitWires ys := by simp [circuitWires]







theorem splitNetwork_within (cs : List SplitCell) (S : List Wire)
    (hp : ∀ c ∈ cs, c.bit ∈ S ∧ c.parent ∈ S ∧ c.child ∈ S) : circuitWires (splitNetwork cs) ⊆ S := by
  induction cs with
  | nil => simp [splitNetwork, circuitWires]
  | cons c cs ih =>
    have hc := hp c (by simp)
    rw [splitNetwork, circuitWires_append]
    apply List.append_subset.mpr
    refine ⟨?_, ih (fun d hd => hp d (by simp [hd]))⟩
    intro w hw
    simp [SplitCell.circuit, splitCircuit, circuitWires, gateWires] at hw
    aesop

/-! Parity-derived one-hot preparation, following the construction described in public Yukon submission 614eec20-ddf3-45e9-9fc1-e733b9dc098e. The proof below derives each level from the inherited level_partial invariant. -/

theorem addrN_congr (bitsN : Nat → Wire) (s t : BasisState) :
    ∀ J, (∀ j, j < J → s (bitsN j) = t (bitsN j)) → addrN bitsN s J = addrN bitsN t J
  | 0, _ => rfl
  | J+1, h => by
    simp only [addrN, addrN_congr bitsN s t J (fun j hj => h j (by omega)), h J (by omega)]



private theorem hadamard_twice (w : Wire) (ψ : State) :
    applyGate (.H w) (applyGate (.H w) ψ) = ψ :=
  applyGate_adjoint_applyGate (.H w) trivial ψ

theorem cx_hadamard_eigen (control target : Wire) (hct : control ≠ target) (s : BasisState) :
    applyGate (.CX control target) (applyGate (.H target) (ket s)) =
      (if s control && s target then (-1 : ℂ) else 1) • applyGate (.H target) (ket s) := by
  have h := congrArg (fun ψ => applyGate (.H target) ψ)
    (run_controlledZ_ket control target s hct)
  cases hc : s control <;> cases ht : s target <;>
    simpa [controlledZ, hadamard_twice, hc, ht] using h

theorem gate_hadamards_commute (g : Gate) (ws : List Wire)
    (hw : ∀ w ∈ ws, w ∉ gateWires g) (ψ : State) :
    applyGate g (Quantum.run (ws.map Gate.H) ψ) =
      Quantum.run (ws.map Gate.H) (applyGate g ψ) := by
  induction ws generalizing ψ with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, Quantum.run_cons]
    rw [ih (fun v hv => hw v (by simp [hv])), applyGate_H_commute g w (hw w (by simp))]

theorem cx_hadamards_eigen (control target : Wire) (ws : List Wire)
    (hn : ws.Nodup) (hc : control ∉ ws) (ht : target ∈ ws) (s : BasisState) :
    applyGate (.CX control target) (Quantum.run (ws.map Gate.H) (ket s)) =
      (if s control && s target then (-1 : ℂ) else 1) •
        Quantum.run (ws.map Gate.H) (ket s) := by
  induction ws generalizing s with
  | nil => simp at ht
  | cons w ws ih =>
    have hcw : control ≠ w := by intro h; exact hc (by simp [h])
    have hcs : control ∉ ws := fun h => hc (by simp [h])
    have hns := (List.nodup_cons.mp hn).2
    by_cases htw : target = w
    · subst target
      simp only [List.map_cons, Quantum.run_cons]
      rw [gate_hadamards_commute _ ws (by
        intro v hv
        simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hcs (h ▸ hv), fun h => (List.nodup_cons.mp hn).1 (h ▸ hv)⟩),
        cx_hadamard_eigen control w hcw, map_smul]
    · have hts : target ∈ ws := (List.mem_cons.mp ht).resolve_left htw
      simp only [List.map_cons, Quantum.run_cons, applyGate_H_ket, map_add, map_smul]
      rw [ih hns hcs hts (s[w ↦ false]), ih hns hcs hts (s[w ↦ true])]
      simp only [upd_other _ _ _ hcw, upd_other _ _ _ htw]
      module

def xorPhase (control : Wire) (targets : List Wire) (s : BasisState) : ℂ :=
  (targets.map fun w => if s control && s w then (-1 : ℂ) else 1).prod

theorem xor_hadamards_eigen (control : Wire) (targets ws : List Wire)
    (hn : ws.Nodup) (hc : control ∉ ws) (ht : targets ⊆ ws) (s : BasisState) :
    Quantum.run (tableXorGates control targets) (Quantum.run (ws.map Gate.H) (ket s)) =
      xorPhase control targets s • Quantum.run (ws.map Gate.H) (ket s) := by
  induction targets with
  | nil => simp [tableXorGates, xorPhase]
  | cons t ts ih =>
    simp only [tableXorGates, List.map_cons, Quantum.run_cons]
    rw [cx_hadamards_eigen control t ws hn hc (ht (by simp)) s, map_smul,
      show List.map (Gate.CX control) ts = tableXorGates control ts from rfl,
      ih (fun w hw => ht (by simp [hw]))]
    simp [xorPhase, smul_smul]



def historyPrefix {base start : Nat} (hb : base ≤ start) (history : Fin start → Bool) : Fin base → Bool :=
  fun i => history ⟨i.val, lt_of_lt_of_le i.isLt hb⟩

theorem historyPrefix_last {base start : Nat} (hb : base ≤ start)
    (history : Fin start → Bool) (bit : Bool) :
    historyPrefix (Nat.le_trans hb (Nat.le_succ start)) (Fin.lastCases bit history) =
      historyPrefix hb history := by
  funext i
  change Fin.lastCases bit history
    ((⟨i.val, lt_of_lt_of_le i.isLt hb⟩ : Fin start).castSucc) =
      history ⟨i.val, lt_of_lt_of_le i.isLt hb⟩
  exact Fin.lastCases_castSucc _

theorem append_run_prefix {n base a b c : Nat} (p : Straight n a b) (q : Straight n b c)
    (read : ConstantBit n → Bool) (hb : base ≤ a) (history : Fin a → Bool)
    (saved : Fin base → Bool) (hs : historyPrefix hb history = saved)
    (target : AdaptiveCircuit)
    (hq : ∀ h, historyPrefix (hb.trans p.cursor_mono) h = saved →
      (q.instantiate read h).run = target.run) :
    ((p.append q).instantiate read history).run = ((p.instantiate read history).seq target).run := by
  induction p with
  | done => exact hq history hs
  | gate g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.seq, AdaptiveCircuit.run]
    rw [ih q hb history hs hq]
  | recordGate i v g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.seq, AdaptiveCircuit.run]
    rw [ih q hb history hs hq]
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.seq, AdaptiveCircuit.run]
    rw [ih q (hb.trans (Nat.le_succ _)) _ ((historyPrefix_last hb history false).trans hs) hq,
      ih q (hb.trans (Nat.le_succ _)) _ ((historyPrefix_last hb history true).trans hs) hq]

structure RecordPort (n base : Nat) where
  ref : Nat → ConstantBit n
  value : Bool
  record : Fin base
  target : Wire

def recordLeaf {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (row control : Nat) : (start : Nat) → base ≤ start → Straight n start start
  | start, hb =>
    match ports with
    | [] => .done
    | p :: ps => (mixedCX (p.ref row) p.value ⟨p.record.val, lt_of_lt_of_le p.record.isLt hb⟩
        control scratch p.target).append (recordLeaf ps scratch row control start hb)

def recordLeafCircuit {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) : Circuit :=
  ports.flatMap fun p => mixedCircuit (decide (read (p.ref row) = p.value))
    (saved p.record) control scratch p.target

theorem recordLeaf_run {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control start : Nat) (hb : base ≤ start)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((recordLeaf ports scratch row control start hb).instantiate read history).run =
      (AdaptiveCircuit.unitary (recordLeafCircuit ports scratch row control read (historyPrefix hb history)) .done).run := by
  induction ports generalizing history with
  | nil =>
    change AdaptiveCircuit.done.run = (AdaptiveCircuit.unitary [] .done).run
    rw [AdaptiveCircuit.run_unitary_done]
    rfl
  | cons p ps ih =>
    simp only [recordLeaf, recordLeafCircuit, List.flatMap_cons]
    rw [append_run_prefix _ _ read hb history _ rfl _ (by
      intro h hh; rw [ih h, hh])]
    rw [AdaptiveCircuit.run_seq, mixedCX_run, ← AdaptiveCircuit.run_seq]
    exact unitaryPrefix _ _ _ rfl

/-- A fixed traversal schedule whose leaves may read an earlier record bank. -/
inductive RecordLookupOp where
  | gates (gs : Circuit)
  | leaf (row control : Nat)
  | erase (a b t : Wire)

def recordMeasurements : List RecordLookupOp → Nat
  | [] => 0
  | .gates _ :: ops => recordMeasurements ops
  | .leaf _ _ :: ops => recordMeasurements ops
  | .erase _ _ _ :: ops => 1 + recordMeasurements ops

def recordUnaryOps : UnaryActionTree → Wire → List Wire → List RecordLookupOp
  | .leaf row, root, _ => [.leaf row root]
  | .node bit zero one, root, path :: rest =>
      [.gates (computeZeroAnd root bit path)] ++ recordUnaryOps zero path rest ++
      [.gates [.CX root path]] ++ recordUnaryOps one path rest ++
      [.gates [.CX root path], .gates [.X bit], .erase root bit path, .gates [.X bit]]
  | .node _ _ _, _, [] => []

def recordLookupProgram {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire) :
    (ops : List RecordLookupOp) → (start : Nat) → base ≤ start →
      Straight n start (start + recordMeasurements ops)
  | [], _, _ => .done
  | .gates gs :: ops, start, hb =>
      (literalProgram gs).append (recordLookupProgram ports scratch ops start hb)
  | .leaf row control :: ops, start, hb =>
      (recordLeaf ports scratch row control start hb).append (recordLookupProgram ports scratch ops start hb)
  | .erase a b t :: ops, start, hb => castFinish (by simp [recordMeasurements]; omega)
      ((andEraseProgram n start a b t).append
        (recordLookupProgram ports scratch ops (start + 1) (hb.trans (Nat.le_succ start))))

def recordLookupSource {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool) : List RecordLookupOp → AdaptiveCircuit
  | [] => .done
  | .gates gs :: ops => .unitary gs (recordLookupSource ports scratch read saved ops)
  | .leaf row control :: ops => .unitary (recordLeafCircuit ports scratch row control read saved)
      (recordLookupSource ports scratch read saved ops)
  | .erase a b t :: ops => (measuredAndErase a b t).seq (recordLookupSource ports scratch read saved ops)

theorem recordLookup_run {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (start : Nat) (hb : base ≤ start)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((recordLookupProgram ports scratch ops start hb).instantiate read history).run =
      (recordLookupSource ports scratch read (historyPrefix hb history) ops).run := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs =>
      simp only [recordLookupProgram, recordLookupSource]
      rw [append_run_prefix _ _ read hb history _ rfl _ (by
        intro h hh; rw [ih, hh]), AdaptiveCircuit.run_seq, literalProgram_run,
        ← AdaptiveCircuit.run_seq]
      rfl
    | leaf row control =>
      simp only [recordLookupProgram, recordLookupSource]
      rw [append_run_prefix _ _ read hb history _ rfl _ (by
        intro h hh; rw [ih, hh]), AdaptiveCircuit.run_seq, recordLeaf_run,
        ← AdaptiveCircuit.run_seq]
      rfl
    | erase a b t =>
      simp only [recordLookupProgram, castFinish_instantiate, recordLookupSource]
      rw [append_run_prefix _ _ read hb history _ rfl _ (by
        intro h hh; rw [ih, hh]), AdaptiveCircuit.run_seq, andEraseProgram_run,
        ← AdaptiveCircuit.run_seq]


theorem recordLookupSource_append {n base : Nat} (ports : List (RecordPort n base))
    (scratch : Wire) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (xs ys : List RecordLookupOp) :
    recordLookupSource ports scratch read saved (xs ++ ys) =
      (recordLookupSource ports scratch read saved xs).seq (recordLookupSource ports scratch read saved ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [recordLookupSource, ih, AdaptiveCircuit.seq, adaptive_seq_assoc]

theorem recordUnary_source {n base : Nat} (ports : List (RecordPort n base))
    (scratch : Wire) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire) :
    recordLookupSource ports scratch read saved (recordUnaryOps tree root paths) =
      unaryAction .inc (fun row control => recordLeafCircuit ports scratch row control read saved) tree root paths := by
  induction tree generalizing root paths with
  | leaf row => rfl
  | node bit zero one ihz iho =>
    cases paths with
    | nil => rfl
    | cons path rest =>
      simp [recordUnaryOps, recordLookupSource_append, recordLookupSource, ihz, iho,
        unaryAction, eraseZeroAnd, AdaptiveCircuit.seq]

theorem recordLeafCircuit_hp {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    Classical.HPFree (recordLeafCircuit ports scratch row control read saved) := by
  induction ports with
  | nil => simp [recordLeafCircuit]
  | cons p ps ih =>
    simp only [recordLeafCircuit, List.flatMap_cons, Classical.hpFree_append] at ih ⊢
    refine ⟨?_, ih⟩
    cases decide (read (p.ref row) = p.value) <;> cases saved p.record <;>
      simp [mixedCircuit]


def recordTargets {n base : Nat} (ports : List (RecordPort n base)) (row : Nat)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool) : List Wire :=
  (ports.filter fun p => decide (read (p.ref row) = p.value) && saved p.record).map RecordPort.target

theorem recordLeafCircuit_classical {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (hcs : control ≠ scratch)
    (hp : ∀ p ∈ ports, control ≠ p.target ∧ scratch ≠ p.target) (s : BasisState) :
    Classical.run (recordLeafCircuit ports scratch row control read saved) s =
      Classical.run (tableXorGates control (recordTargets ports row read saved)) s := by
  induction ports generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [recordLeafCircuit, List.flatMap_cons, Classical.run_append]
    rw [mixedCircuit_classical _ _ _ _ _ hcs (hp p (by simp)).1 (hp p (by simp)).2]
    change Classical.run (recordLeafCircuit ps scratch row control read saved) _ = _
    rw [ih (fun d hd => hp d (by simp [hd]))]
    by_cases ht : read (p.ref row) = p.value <;> cases hr : saved p.record <;>
      simp [recordTargets, tableXorGates, ht, hr, Classical.run_cons]

def xorMany : List Wire → Bool → BasisState → BasisState
  | [], _, s => s
  | w :: ws, active, s => xorMany ws active (s[w ↦ s w ^^ active])

theorem xorMany_false (ws : List Wire) (s : BasisState) : xorMany ws false s = s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [xorMany, ih]
    funext v
    by_cases h : v = w <;> simp_all [upd]

theorem xorMany_frame (ws : List Wire) (active : Bool) (s : BasisState)
    (w : Wire) (hw : w ∉ ws) : xorMany ws active s w = s w := by
  induction ws generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mem_cons, not_or] at hw
    rw [xorMany, ih _ hw.2, upd_other _ _ _ hw.1]

theorem tableXorGates_many (control : Wire) (ws : List Wire)
    (hc : control ∉ ws) (s : BasisState) :
    Classical.run (tableXorGates control ws) s = xorMany ws (s control) s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    have hcw : control ≠ w := fun h => hc (by simp [h])
    have hct : control ∉ ws := fun h => hc (by simp [h])
    simp only [tableXorGates, List.map_cons, Classical.run_cons, Classical.applyGate]
    rw [show List.map (Gate.CX control) ws = tableXorGates control ws from rfl, ih hct,
      upd_other _ _ _ hcw]
    rfl

theorem xorMany_outside (ws : List Wire) (active : Bool) (protectedWires : List Wire)
    (left right : BasisState) (h : AgreesOutside protectedWires left right) :
    AgreesOutside protectedWires (xorMany ws active left) (xorMany ws active right) := by
  induction ws generalizing left right with
  | nil => exact h
  | cons w ws ih =>
    apply ih
    intro v hv
    by_cases he : v = w
    · subst v
      simp [upd, h w hv]
    · simpa [upd, he] using h v hv

theorem logicalTree_selected (leaf : Nat → Bool → BasisState → BasisState)
    (hf : ∀ row s, leaf row false s = s) (tree : UnaryActionTree)
    (active : Bool) (route s : BasisState) :
    tree.runLogicalTree .inc leaf active route s = leaf (tree.routeLabel route) active s := by
  induction tree generalizing active s with
  | leaf row => rfl
  | node bit zero one ihz iho =>
    cases active <;> cases hr : route bit <;>
      simp [UnaryActionTree.runLogicalTree, UnaryActionTree.routeLabel, ihz, iho, hf, hr]


theorem recordTargets_mem {n base : Nat} (ports : List (RecordPort n base)) (row : Nat)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool) (w : Wire)
    (hw : w ∈ recordTargets ports row read saved) : ∃ p ∈ ports, p.target = w := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  exact ⟨p, (List.mem_filter.mp hp).1, rfl⟩

theorem recordLeaf_preserves {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool) (protectedWires : List Wire)
    (hs : scratch ∉ protectedWires) (ht : ∀ p ∈ ports, p.target ∉ protectedWires)
    (hst : ∀ p ∈ ports, scratch ≠ p.target) :
    UnaryLeafPreserves (fun row control => recordLeafCircuit ports scratch row control read saved) protectedWires := by
  intro row control hc s w hw
  have hn : ∀ v ∈ protectedWires, v ∉ recordTargets ports row read saved := by
    intro v hv hm
    obtain ⟨p, hp, he⟩ := recordTargets_mem ports row read saved v hm
    exact ht p hp (he.symm ▸ hv)
  rw [recordLeafCircuit_classical ports scratch row control read saved
    (fun h => hs (h ▸ hc)) (fun p hp => ⟨fun h => ht p hp (h ▸ hc), hst p hp⟩),
    tableXorGates_many control _ (hn control hc), xorMany_frame _ _ _ _ (hn w hw)]

theorem recordUnary_classical {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths)
    (ht : ∀ p ∈ ports, p.target ∉ root :: tree.indexWires.dedup ++ paths)
    (hst : ∀ p ∈ ports, scratch ≠ p.target) (s : BasisState) (hc : Clean paths s) :
    Classical.run (unaryActionUnitary .inc
      (fun row control => recordLeafCircuit ports scratch row control read saved) tree root paths) s =
      xorMany (recordTargets ports (tree.routeLabel s) read saved) (s root) s := by
  let protectedWires := root :: tree.indexWires.dedup ++ paths
  have hn : ∀ row v, v ∈ protectedWires → v ∉ recordTargets ports row read saved := by
    intro row v hv hm
    obtain ⟨p, hp, he⟩ := recordTargets_mem ports row read saved v hm
    exact ht p hp (he.symm ▸ hv)
  rw [run_unaryActionUnitary_as_runLogicalTree .inc _
    (fun row control => Classical.run (recordLeafCircuit ports scratch row control read saved))
    (fun row active => xorMany (recordTargets ports row read saved) active)
    tree root paths protectedWires s hl (by intro row control s; rfl) (by
      intro row control hcontrol state
      dsimp only
      rw [recordLeafCircuit_classical ports scratch row control read saved
        (fun h => hs (h ▸ hcontrol))
        (fun p hp => ⟨fun h => ht p hp (h ▸ hcontrol), hst p hp⟩),
        tableXorGates_many control _ (hn row control hcontrol)])
    (recordLeaf_preserves ports scratch read saved _ hs ht hst) (by
      intro row active state wire hwire
      exact xorMany_frame _ _ _ _ (hn row wire hwire)) (by
      intro row active left right h _
      exact xorMany_outside _ _ _ _ _ h) (fun _ h => h) hc,
    logicalTree_selected _ (fun row state => xorMany_false _ state)]

def basisIdeal (f : BasisState → BasisState) (phase : BasisState → ℂ) : State →ₗ[ℂ] State :=
  Finsupp.linearCombination ℂ (fun s => phase s • ket (f s))

@[simp] theorem basisIdeal_ket (f : BasisState → BasisState) (phase : BasisState → ℂ) (s : BasisState) :
    basisIdeal f phase (ket s) = phase s • ket (f s) := by simp [basisIdeal, ket]


theorem supported_smul_state {P : BasisState → Prop} {ψ : State}
    (h : SupportedOn P ψ) (z : ℂ) : SupportedOn P (z • ψ) := by
  intro s hs
  apply h s
  intro he
  apply hs
  simp [Finsupp.smul_apply, he]

theorem supported_add_state {P : BasisState → Prop} {ψ φ : State}
    (hψ : SupportedOn P ψ) (hφ : SupportedOn P φ) : SupportedOn P (ψ + φ) := by
  intro s hs
  by_cases hz : ψ s = 0
  · apply hφ s
    simpa [Finsupp.add_apply, hz] using hs
  · exact hψ s hz

theorem hadamards_supported (P : BasisState → Prop) (ws : List Wire)
    (hu : ∀ s, P s → ∀ w ∈ ws, ∀ b, P (s[w ↦ b])) (s : BasisState) (hs : P s) :
    SupportedOn P (Quantum.run (ws.map Gate.H) (ket s)) := by
  induction ws generalizing s with
  | nil => exact supportedOn_ket P s hs
  | cons w ws ih =>
    simp only [List.map_cons, Quantum.run_cons, applyGate_H_ket, map_add, map_smul]
    apply supported_add_state <;> apply supported_smul_state <;> apply ih
    all_goals first | exact fun t ht v hv b => hu t ht v (by simp [hv]) b | exact hu s hs w (by simp) _

theorem equal_on_hadamards (A B : State →ₗ[ℂ] State) (ws : List Wire) (s : BasisState)
    (h : ∀ t, (∀ w, w ∉ ws → t w = s w) → A (ket t) = B (ket t)) :
    A (Quantum.run (ws.map Gate.H) (ket s)) = B (Quantum.run (ws.map Gate.H) (ket s)) := by
  induction ws generalizing s with
  | nil => exact h s (by intro w hw; rfl)
  | cons w ws ih =>
    simp only [List.map_cons, Quantum.run_cons, applyGate_H_ket, map_add, map_smul]
    have ht (b : Bool) : A (Quantum.run (ws.map Gate.H) (ket (s[w ↦ b]))) =
        B (Quantum.run (ws.map Gate.H) (ket (s[w ↦ b]))) := by
      apply ih
      intro t he
      apply h t
      intro v hv
      simp only [List.mem_cons, not_or] at hv
      rw [he v hv.2, upd_other _ _ _ hv.1]
    rw [ht false, ht true]


def phaseLookupSource {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (tree : UnaryActionTree) (root : Wire) (paths bank : List Wire) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (bank.map Gate.H) .done).seq
    ((recordLookupSource ports scratch read saved (recordUnaryOps tree root paths)).seq
      (.unitary (Circuit.adjoint (bank.map Gate.H)) .done))

def phaseLookupFactor {n base : Nat} (ports : List (RecordPort n base))
    (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) : ℂ :=
  xorPhase root (recordTargets ports (tree.routeLabel s) read saved) s

theorem phaseLookup_coherent {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (tree : UnaryActionTree) (root : Wire) (paths bank : List Wire)
    (hl : tree.Layout root paths) (hn : bank.Nodup)
    (hd : bank.Disjoint (root :: tree.indexWires.dedup ++ paths))
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths)
    (hp : ∀ p ∈ ports, p.target ∈ bank) (hst : ∀ p ∈ ports, scratch ≠ p.target) :
    CoherentlyImplementsOn (phaseLookupSource ports scratch read saved tree root paths bank)
      (basisIdeal id (phaseLookupFactor ports read saved tree root)) (Clean paths) := by
  let protectedWires := root :: tree.indexWires.dedup ++ paths
  have hdb : ∀ w ∈ protectedWires, w ∉ bank := by
    intro w hw hb
    exact List.disjoint_left.mp hd hb hw
  have hpt : ∀ p ∈ ports, p.target ∉ protectedWires := by
    intro p hpp h
    exact hdb p.target h (hp p hpp)
  have htargets : ∀ row, recordTargets ports row read saved ⊆ bank := by
    intro row w hw
    obtain ⟨p, hpp, he⟩ := recordTargets_mem ports row read saved w hw
    exact he ▸ hp p hpp
  have hroot : root ∉ bank := hdb root (by simp [protectedWires])
  have hq := unaryAction_coherent .inc
    (fun row control => recordLeafCircuit ports scratch row control read saved)
    tree root paths hl (recordLeaf_preserves ports scratch read saved _ hs hpt hst)
    (fun row control => recordLeafCircuit_hp ports scratch row control read saved)
  have hafter := hq.seq (CoherentlyImplementsOn.unitary
    (Circuit.adjoint (bank.map Gate.H)) (fun _ => True)) (by
      intro s hclean v hv
      trivial)
  have hbefore := (CoherentlyImplementsOn.unitary (bank.map Gate.H) (Clean paths)).seq hafter (by
    intro s hclean
    apply hadamards_supported (Clean paths) bank _ s hclean
    intro t ht w hw bit v hv
    rw [upd_other _ _ _ (by
      intro he
      subst v
      exact hdb w (by simp [protectedWires, hv]) hw)]
    exact ht v hv)
  have hsource : phaseLookupSource ports scratch read saved tree root paths bank =
      (AdaptiveCircuit.unitary (bank.map Gate.H) .done).seq
        ((unaryAction .inc (fun row control => recordLeafCircuit ports scratch row control read saved)
          tree root paths).seq (.unitary (Circuit.adjoint (bank.map Gate.H)) .done)) := by
    rw [phaseLookupSource, recordUnary_source]
  rw [hsource]
  apply hbefore.congrIdeal
  intro s hclean
  simp only [LinearMap.comp_apply, basisIdeal_ket, id_eq]
  have he : Quantum.run (unaryActionUnitary .inc
      (fun row control => recordLeafCircuit ports scratch row control read saved) tree root paths)
        (Quantum.run (bank.map Gate.H) (ket s)) =
      Quantum.run (tableXorGates root (recordTargets ports (tree.routeLabel s) read saved))
        (Quantum.run (bank.map Gate.H) (ket s)) := by
    apply equal_on_hadamards
    intro t ht
    have htclean : Clean paths t := by
      intro w hw
      rw [ht w (hdb w (by simp [protectedWires, hw]))]
      exact hclean w hw
    have hr : tree.routeLabel t = tree.routeLabel s := by
      apply tree.routeLabel_congr t s
      intro w hw
      apply ht
      exact hdb w (by simp [protectedWires, hw])
    rw [run_ket_agrees_classical _ _ (unaryActionUnitary_HPFree .inc _ tree root paths
      (fun row control => recordLeafCircuit_hp ports scratch row control read saved)),
      recordUnary_classical ports scratch read saved tree root paths hl hs hpt hst t htclean,
      hr, run_ket_agrees_classical _ _ (tableXorGates_HPFree _ _),
      tableXorGates_many root _ (fun hm => hroot (htargets _ hm))]
  rw [he, xor_hadamards_eigen root _ bank hn hroot (htargets _) s, map_smul,
    run_adjoint_run _ (by intro g hg; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; trivial)]
  rfl


theorem recordLeaf_tCount {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control start : Nat) (hb : base ≤ start)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((recordLeaf ports scratch row control start hb).instantiate read history).tCount = 0 := by
  induction ports generalizing history with
  | nil => rfl
  | cons p ps ih =>
    rw [recordLeaf, append_tCount_fixed _ _ _ _ _ (fun h => ih h), mixedCX_tCount]

theorem recordLeaf_slots {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control start : Nat) (hb : base ≤ start) :
    (recordLeaf ports scratch row control start hb).gateSlots = 4 * ports.length := by
  induction ports with
  | nil => rfl
  | cons p ps ih => simp [recordLeaf, Straight.gateSlots_append, mixedCX_slots, ih]; omega

def recordT : List RecordLookupOp → Nat
  | [] => 0
  | .gates gs :: ops => ShorECDLP.tCount gs + recordT ops
  | .leaf _ _ :: ops => recordT ops
  | .erase _ _ _ :: ops => recordT ops

def recordSlots (portCount : Nat) : List RecordLookupOp → Nat
  | [] => 0
  | .gates gs :: ops => gs.length + recordSlots portCount ops
  | .leaf _ _ :: ops => 4 * portCount + recordSlots portCount ops
  | .erase _ _ _ :: ops => 3 + recordSlots portCount ops

theorem recordLookup_tCount {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (start : Nat) (hb : base ≤ start)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((recordLookupProgram ports scratch ops start hb).instantiate read history).tCount = recordT ops := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs =>
      rw [recordLookupProgram, append_tCount_fixed _ _ _ _ _ (fun h => ih _ _ h),
        literalProgram_tCount]
      rfl
    | leaf row control =>
      rw [recordLookupProgram, append_tCount_fixed _ _ _ _ _ (fun h => ih _ _ h), recordLeaf_tCount]
      simp [recordT]
    | erase a b t =>
      rw [recordLookupProgram, castFinish_instantiate,
        append_tCount_fixed _ _ _ _ _ (fun h => ih _ _ h), andEraseProgram_tCount]
      simp [recordT]

theorem recordLookup_slots {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (start : Nat) (hb : base ≤ start) :
    (recordLookupProgram ports scratch ops start hb).gateSlots = recordSlots ports.length ops := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp [recordLookupProgram, recordSlots, Straight.gateSlots_append,
        literalProgram, gateProgram_slots, ih]
    | leaf row control => simp [recordLookupProgram, recordSlots, Straight.gateSlots_append,
        recordLeaf_slots, ih]
    | erase a b t =>
      simp [recordLookupProgram, recordSlots, castFinish_gateSlots, Straight.gateSlots_append,
        ih, andEraseProgram, recordGates, controlledZ, Straight.gateSlots]

theorem recordMeasurements_append (xs ys : List RecordLookupOp) :
    recordMeasurements (xs ++ ys) = recordMeasurements xs + recordMeasurements ys := by
  induction xs with
  | nil => simp [recordMeasurements]
  | cons x xs ih => cases x <;> simp [recordMeasurements, ih, Nat.add_assoc]

theorem recordT_append (xs ys : List RecordLookupOp) : recordT (xs ++ ys) = recordT xs + recordT ys := by
  induction xs with
  | nil => simp [recordT]
  | cons x xs ih => cases x <;> simp [recordT, ih, Nat.add_assoc]

theorem recordSlots_append (k : Nat) (xs ys : List RecordLookupOp) :
    recordSlots k (xs ++ ys) = recordSlots k xs + recordSlots k ys := by
  induction xs with
  | nil => simp [recordSlots]
  | cons x xs ih => cases x <;> simp [recordSlots, ih, Nat.add_assoc]

theorem recordUnary_counts (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (k : Nat) :
    recordMeasurements (recordUnaryOps tree root paths) = tree.internalNodes ∧
      recordT (recordUnaryOps tree root paths) = 7 * tree.internalNodes ∧
      recordSlots k (recordUnaryOps tree root paths) =
        4 * k * tree.leaves + 10 * tree.internalNodes := by
  induction hl with
  | leaf row root paths hn => simp [recordUnaryOps, recordMeasurements, recordT, recordSlots,
      UnaryActionTree.internalNodes, UnaryActionTree.leaves]
  | node bit root path zero one rest hn hz ho ihz iho =>
    simp only [recordUnaryOps, recordMeasurements_append, recordT_append, recordSlots_append,
      recordMeasurements, recordT, recordSlots, ihz.1, iho.1, ihz.2.1, iho.2.1,
      ihz.2.2, iho.2.2, UnaryActionTree.internalNodes, UnaryActionTree.leaves,
      computeZeroAnd, ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ShorECDLP.tCost, List.length_cons, List.length_nil, Nat.mul_add]
    omega


structure ClearPort (n : Nat) where
  ref : Nat → ConstantBit n
  value : Bool
  target : Wire

def boolRecord (bit : Bool) : Fin 2 := if bit then 1 else 0

def boolHistory (i : Fin 2) : Bool := decide (i = 1)

theorem classical_x_twice (w : Wire) (s : BasisState) :
    Classical.run [.X w] (Classical.run [.X w] s) = s := by
  funext v
  by_cases hv : v = w <;> simp_all [Classical.run, Classical.applyGate, upd]

@[simp] theorem boolHistory_record (b : Bool) : boolHistory (boolRecord b) = b := by cases b <;> rfl

theorem recordTargets_append {n base : Nat} (xs ys : List (RecordPort n base))
    (row : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    recordTargets (xs ++ ys) row read saved = recordTargets xs row read saved ++ recordTargets ys row read saved := by
  simp [recordTargets]

theorem xorPhase_append (root : Wire) (xs ys : List Wire) (s : BasisState) :
    xorPhase root (xs ++ ys) s = xorPhase root xs s * xorPhase root ys s := by simp [xorPhase]

theorem xorPhase_recordTargets {n base : Nat} (ports : List (RecordPort n base))
    (row root : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) (s : BasisState) :
    xorPhase root (recordTargets ports row read saved) s =
      (ports.map fun p => if decide (read (p.ref row) = p.value) && saved p.record then
        (if s root && s p.target then (-1 : ℂ) else 1) else 1).prod := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    by_cases ht : read (p.ref row) = p.value <;> cases hr : saved p.record <;>
      simp_all [recordTargets, xorPhase]

theorem flatMap_ofFn_congr {α β γ : Type} : ∀ {k : Nat} (F : α → List γ) (G : β → List γ)
    (A : Fin k → α) (B : Fin k → β), (∀ i, F (A i) = G (B i)) →
    (List.ofFn A).flatMap F = (List.ofFn B).flatMap G
  | 0, _, _, _, _, _ => by simp
  | k+1, F, G, A, B, h => by
    simp only [List.ofFn_succ, List.flatMap_cons]
    rw [h 0, flatMap_ofFn_congr F G (fun i => A i.succ) (fun i => B i.succ) (fun i => h i.succ)]

theorem recordLeafCircuit_append {n base : Nat} (xs ys : List (RecordPort n base))
    (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    recordLeafCircuit (xs ++ ys) scratch row control read saved =
      recordLeafCircuit xs scratch row control read saved ++ recordLeafCircuit ys scratch row control read saved := by
  simp [recordLeafCircuit]

theorem unitary_run_congr (gs : Circuit) {p q : AdaptiveCircuit} (h : p.run = q.run) :
    (AdaptiveCircuit.unitary gs p).run = (AdaptiveCircuit.unitary gs q).run := by
  simp only [AdaptiveCircuit.run, h]

theorem clearRegister_frame (ws : List Wire) (s : BasisState) (w : Wire) (hw : w ∉ ws) :
    clearRegister ws s w = s w := by
  induction ws generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mem_cons, not_or] at hw
    rw [clearRegister, ih _ hw.2, upd_other _ _ _ hw.1]




theorem eraseNetwork_tCount (n : Nat) (cs : List SplitCell) (start : Nat)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((eraseNetwork n cs start).instantiate read history).tCount = 0 := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    rw [eraseNetwork, castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => eraseSplit_tCount n _ c.bit c.parent c.child read h), ih]

theorem eraseNetwork_slots (n : Nat) (cs : List SplitCell) (start : Nat) :
    (eraseNetwork n cs start).gateSlots = 4 * cs.length := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp only [eraseNetwork, castFinish_gateSlots, Straight.gateSlots_append, ih, eraseSplit_slots, List.length_cons]
    omega

theorem hadamards_tCount (ws : List Wire) : ShorECDLP.tCount (ws.map Gate.H) = 0 := by
  simp [ShorECDLP.tCount, List.map_map, Function.comp_def, ShorECDLP.tCost]





theorem static_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) :
    NaiveChallenge.straightWires (p.append q) =
      NaiveChallenge.straightWires p ++ NaiveChallenge.straightWires q := by
  induction p with
  | done => rfl
  | gate g next ih => simp [Straight.append, NaiveChallenge.straightWires, ih, List.append_assoc]
  | recordGate _ _ _ next ih => simp [Straight.append, NaiveChallenge.straightWires, ih, List.append_assoc]
  | measure _ next ih => simp [Straight.append, NaiveChallenge.straightWires, ih]

theorem static_cast {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    NaiveChallenge.straightWires (castFinish h p) = NaiveChallenge.straightWires p := by subst f; rfl

theorem literal_static {n s : Nat} (gs : Circuit) :
    NaiveChallenge.straightWires (literalProgram (n := n) (s := s) gs) = circuitWires gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simpa [literalProgram, gateProgram, NaiveChallenge.straightWires,
      NaiveChallenge.slotGate, circuitWires] using congrArg (List.append (gateWires g)) ih


def recordWireList {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire) :
    List RecordLookupOp → List Wire
  | [] => []
  | .gates gs :: ops => circuitWires gs ++ recordWireList ports scratch ops
  | .leaf _ control :: ops =>
      (ports.flatMap fun p => [control, scratch, scratch, p.target, control, scratch, scratch, p.target]) ++
        recordWireList ports scratch ops
  | .erase a b t :: ops => [t, b, a, b, b] ++ recordWireList ports scratch ops

theorem recordLeaf_static {n base : Nat} (ports : List (RecordPort n base))
    (scratch row control start : Nat) (hb : base ≤ start) :
    NaiveChallenge.straightWires (recordLeaf ports scratch row control start hb) =
      ports.flatMap (fun p => [control, scratch, scratch, p.target, control, scratch, scratch, p.target]) := by
  induction ports with
  | nil => rfl
  | cons p ps ih => simp [recordLeaf, static_append, mixedCX_support, ih]

theorem recordLookup_static {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (start : Nat) (hb : base ≤ start) :
    NaiveChallenge.straightWires (recordLookupProgram ports scratch ops start hb) = recordWireList ports scratch ops := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp [recordLookupProgram, static_append, literal_static, ih, recordWireList]
    | leaf row control => simp [recordLookupProgram, static_append, recordLeaf_static, ih, recordWireList]
    | erase a b t => simp [recordLookupProgram, static_cast, static_append, ih, recordWireList,
        andEraseProgram, recordGates, controlledZ, NaiveChallenge.straightWires, gateWires]

def RecordOpWithin {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (support : List Wire) : RecordLookupOp → Prop
  | .gates gs => circuitWires gs ⊆ support
  | .leaf _ control => control ∈ support ∧ scratch ∈ support ∧ ∀ p ∈ ports, p.target ∈ support
  | .erase a b t => a ∈ support ∧ b ∈ support ∧ t ∈ support

theorem recordWireList_within {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (support : List Wire)
    (hp : ∀ op ∈ ops, RecordOpWithin ports scratch support op) : recordWireList ports scratch ops ⊆ support := by
  induction ops with
  | nil => simp [recordWireList]
  | cons op ops ih =>
    have ht := ih (fun o ho => hp o (by simp [ho]))
    have hh := hp op (by simp)
    cases op with
    | gates gs => exact List.append_subset.mpr ⟨hh, ht⟩
    | leaf row control =>
      apply List.append_subset.mpr
      refine ⟨?_, ht⟩
      intro w hw
      obtain ⟨p, hpp, hw⟩ := List.mem_flatMap.mp hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hh.1 | exact hh.2.1 | exact hh.2.2 p hpp
    | erase a b t =>
      apply List.append_subset.mpr
      refine ⟨?_, ht⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hh.1 | exact hh.2.1 | exact hh.2.2

theorem recordUnary_within {n base : Nat} (ports : List (RecordPort n base)) (scratch : Wire)
    (tree : UnaryActionTree) (root : Wire) (paths support : List Wire)
    (hr : root ∈ support) (hs : scratch ∈ support)
    (hi : tree.indexWires ⊆ support) (ha : paths ⊆ support)
    (hp : ∀ p ∈ ports, p.target ∈ support) :
    ∀ op ∈ recordUnaryOps tree root paths, RecordOpWithin ports scratch support op := by
  induction tree generalizing root paths with
  | leaf row => simpa [recordUnaryOps, RecordOpWithin] using
      (⟨hr, hs, hp⟩ : root ∈ support ∧ scratch ∈ support ∧ ∀ p ∈ ports, p.target ∈ support)
  | node bit zero one ihz iho =>
    cases paths with
    | nil => simp [recordUnaryOps]
    | cons path rest =>
      have hbit : bit ∈ support := hi (by simp [UnaryActionTree.indexWires])
      have hpath : path ∈ support := ha (by simp)
      have hrest : rest ⊆ support := fun w hw => ha (by simp [hw])
      have hz := ihz path rest hpath (fun w hw => hi (by simp [UnaryActionTree.indexWires, hw])) hrest
      have ho := iho path rest hpath (fun w hw => hi (by simp [UnaryActionTree.indexWires, hw])) hrest
      have hc : RecordOpWithin ports scratch support (.gates (computeZeroAnd root bit path)) := by
        intro w hw
        simp [computeZeroAnd, circuitWires, gateWires] at hw
        aesop
      have hcx : RecordOpWithin ports scratch support (.gates [.CX root path]) := by
        intro w hw
        simp [circuitWires, gateWires] at hw
        aesop
      have hx : RecordOpWithin ports scratch support (.gates [.X bit]) := by
        intro w hw
        have he : w = bit := by simpa [circuitWires, gateWires] using hw
        exact he.symm ▸ hbit
      have he : RecordOpWithin ports scratch support (.erase root bit path) := ⟨hr, hbit, hpath⟩
      simp only [recordUnaryOps, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies]
      exact ⟨⟨⟨⟨⟨hc, fun _ => trivial⟩, hz⟩, ⟨hcx, fun _ => trivial⟩⟩, ho⟩, hcx, hx, he, hx, fun _ => trivial⟩

theorem static_within_append {n a b c : Nat} {p : Straight n a b} {q : Straight n b c} {S : List Wire}
    (hp : NaiveChallenge.straightWires p ⊆ S) (hq : NaiveChallenge.straightWires q ⊆ S) :
    NaiveChallenge.straightWires (p.append q) ⊆ S := by rw [static_append]; exact List.append_subset.mpr ⟨hp, hq⟩

theorem hadamards_wires (ws : List Wire) : circuitWires (ws.map Gate.H) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [circuitWires, gateWires] using congrArg (List.cons w) ih

theorem hadamards_adjoint_wires (ws : List Wire) :
    circuitWires (Circuit.adjoint (ws.map Gate.H)) = ws.reverse := by
  simp only [Circuit.adjoint, List.map_reverse, List.map_map, Function.comp_def, Gate.adjoint]
  rw [← List.map_reverse]
  exact hadamards_wires ws.reverse

theorem eraseNetwork_within (n : Nat) (cs : List SplitCell) (start : Nat) (S : List Wire)
    (hp : ∀ c ∈ cs, c.bit ∈ S ∧ c.parent ∈ S ∧ c.child ∈ S) :
    NaiveChallenge.straightWires (eraseNetwork n cs start) ⊆ S := by
  induction cs generalizing start with
  | nil => simp [eraseNetwork, NaiveChallenge.straightWires]
  | cons c cs ih =>
    have hc := hp c (by simp)
    rw [eraseNetwork, static_cast]
    apply static_within_append (ih _ (fun d hd => hp d (by simp [hd])))
    rw [eraseSplit_support]
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    aesop

theorem addressTree_leaves (bits : List Wire) (base stride : Nat) :
    (tableAddressTree bits base stride).leaves = 2 ^ bits.length := by
  induction bits generalizing base stride with
  | nil => rfl
  | cons bit bits ih =>
    simp only [tableAddressTree, UnaryActionTree.leaves, ih, List.length_cons, pow_succ]
    omega



end
end ShorECDLP.Entrant.MeasuredClear


















/-! ### Scratch-hosted entry comparisons

The entry (prefix) exception tests load the paired parity word and the negated short word of the
doubled point into the same clean scratch words used by the output tests, copy them onto the
point by Clifford CNOTs, and clear the scratch with one more traversal.  This replaces the three
in-place traversals of `wPairShortFused` by two traversals. -/





/-! ### Doubled-point corner from the output scratch

The output scratch load also carries the 255 high `y` bits of the doubled point.  Together with the
short-comparison word already in scratch this is the whole doubled-point encoding, so the first corner
write becomes 513 scratch-controlled Toffolis instead of a controlled table traversal. -/






/-! ### Measured clears of the entry/output scratch words

The scratch words hold loaded table bits at their unload, exactly like the constant source register at
the end of a masked constant addition, so the unload can be replaced by the same measured clear.  The
clear is rooted at the window root (true throughout a row) and recycles 128 scratch wires (pool positions
259..386) as its one-hot bank. -/

/-! ### Entry comparisons as a measured-clear site

The scratch-hosted entry comparisons are re-expressed as a masked site: load the scratch words under
the window root, run the comparison literals as one program, and unload under the window root.  The
row-level block compiler then replaces the unload by a measured clear. -/





end

namespace ShorECDLP.Entrant.ConditionalCatalyst
open Quantum Challenge AndGadget Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def inverseKick (t q : Wire) : Circuit := Circuit.adjoint (Catalyst.kick t q)

theorem kick_wellFormed (t q : Wire) (ht : t ≠ q) : CircuitWellFormed (Catalyst.kick t q) :=
  Catalyst.replacement_wellFormed q (.P .forward 2 t)
    (by simpa [gateWires, ne_comm] using ht) (by trivial)

theorem gate_frame (q : Wire) (g : Gate) (hq : q ∉ gateWires g)
    (psi : State) (hp : SupportedOn (fun s => s q = false) psi) :
    SupportedOn (fun s => s q = false) (applyGate g psi) := by
  have h := AdaptiveCircuit.branch_frame (.unitary [g] .done) q false
    (by simpa [AdaptiveCircuit.wires, circuitWires] using hq)
    ⟨[], Quantum.run [g]⟩ (by simp only [AdaptiveCircuit.run, List.map_singleton, List.mem_singleton]; rfl) psi hp
  simpa only [Quantum.run_singleton] using h

theorem inverseKick_supported (t q : Wire) (ht : t ≠ q) (psi : State)
    (hp : SupportedOn (fun s => s q = false) psi) :
    Quantum.run (inverseKick t q) (Quantum.run (Catalyst.prepare q) psi) =
      Quantum.run (Catalyst.prepare q) (applyGate (.P .inverse 2 t) psi) := by
  have hq : q ∉ gateWires (.P .inverse 2 t) := by simpa [gateWires, ne_comm] using ht
  have h := Catalyst.kick_supported t q ht (applyGate (.P .inverse 2 t) psi)
    (gate_frame q _ hq psi hp)
  have hc : applyGate (.P .forward 2 t) (applyGate (.P .inverse 2 t) psi) = psi :=
    applyGate_applyGate_adjoint (.P .forward 2 t) (by trivial) psi
  rw [hc] at h
  have hi := congrArg (Quantum.run (inverseKick t q)) h
  have cancel (phi : State) : Quantum.run (inverseKick t q) (Quantum.run (Catalyst.kick t q) phi) = phi :=
    run_adjoint_run _ (kick_wellFormed t q ht) phi
  rw [cancel] at hi
  exact hi.symm

def replacement (q : Wire) : Gate → Circuit
  | .P .forward 2 t => Catalyst.kick t q
  | .P .inverse 2 t => inverseKick t q
  | g => [g]

theorem replacement_correct (q : Wire) (g : Gate) (hq : q ∉ gateWires g)
    (psi : State) (hp : SupportedOn (fun s => s q = false) psi) :
    Quantum.run (replacement q g) (Quantum.run (Catalyst.prepare q) psi) =
      Quantum.run (Catalyst.prepare q) (applyGate g psi) := by
  unfold replacement
  split
  · rename_i t
    exact Catalyst.kick_supported t q (by simpa [gateWires, ne_comm] using hq) psi hp
  · rename_i t
    exact inverseKick_supported t q (by simpa [gateWires, ne_comm] using hq) psi hp
  · simpa only [Quantum.run_singleton] using Catalyst.prepare_gate q g hq psi

def phaseTwoGate : Gate → Nat
  | .P _ 2 _ => 1
  | _ => 0

theorem phaseTwoGate_le (g : Gate) : phaseTwoGate g ≤ tCost g := by
  unfold phaseTwoGate
  split <;> simp_all [tCost]

def weightedGate (g : Gate) : Nat := tCost g - phaseTwoGate g

theorem weightedGate_identity (g : Gate) : weightedGate g + phaseTwoGate g = tCost g :=
  Nat.sub_add_cancel (phaseTwoGate_le g)

def weightedLiteral : Gate → Nat
  | .CCX _ _ _ => 4
  | g => weightedGate g

def weight4 {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => weightedLiteral g + weight4 p
  | .gate (.whenBit _ _ g) p => weightedGate g + weight4 p
  | .recordGate _ _ g p => weightedGate g + weight4 p
  | .measure _ p => weight4 p

def phaseTwos {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => phaseTwoGate g + phaseTwos p
  | .gate (.whenBit _ _ g) p => phaseTwoGate g + phaseTwos p
  | .recordGate _ _ g p => phaseTwoGate g + phaseTwos p
  | .measure _ p => phaseTwos p

def literalCCX : Gate → Nat
  | .CCX _ _ _ => 1
  | _ => 0

theorem literal_account (g : Gate) : weightedLiteral g + phaseTwoGate g =
    4 * literalCCX g + primitivePhaseCost g := by
  cases g with
  | X t => rfl
  | H t => rfl
  | CX a b => rfl
  | CCX a b t => rfl
  | P d k t => simpa [weightedLiteral, literalCCX, primitivePhaseCost, tCost] using weightedGate_identity (.P d k t)

theorem weight4_identity {n s e : Nat} (p : Straight n s e) :
    weight4 p + phaseTwos p = 4 * added p + residue p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      have hg := literal_account g
      cases g <;> simp only [weight4, phaseTwos, added, residue, literalCCX] at * <;> omega
    | whenBit r v g =>
      have hg := weightedGate_identity g
      simp only [weight4, phaseTwos, added, residue]
      omega
  | recordGate i v g p ih =>
    have hg := weightedGate_identity g
    simp only [weight4, phaseTwos, added, residue]
    omega
  | measure w p ih => exact ih
theorem phaseTwoGate_P (d : PhaseDir) (k : Nat) (t : Wire) :
    phaseTwoGate (.P d k t) = if k = 2 then 1 else 0 := by
  unfold phaseTwoGate
  split <;> split_ifs <;> simp_all

theorem phaseTwoGate_le_primitive (g : Gate) : phaseTwoGate g ≤ primitivePhaseCost g := by
  unfold phaseTwoGate
  split <;> simp_all [primitivePhaseCost]

theorem phaseTwos_le_residue {n s e : Nat} (p : Straight n s e) : phaseTwos p ≤ residue p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      have hg := phaseTwoGate_le_primitive g
      simp only [phaseTwos, residue]
      omega
    | whenBit r v g =>
      have hg := phaseTwoGate_le g
      simp only [phaseTwos, residue]
      omega
  | recordGate i v g p ih =>
    have hg := phaseTwoGate_le g
    simp only [phaseTwos, residue]
    omega
  | measure w p ih => exact ih

theorem weight4_zero {n s e : Nat} (p : Straight n s e) (hz : residue p = 0) :
    weight4 p = 4 * added p := by
  have h := weight4_identity p
  have hp := phaseTwos_le_residue p
  omega

theorem replacement_t (q : Wire) (g : Gate) : ShorECDLP.tCount (replacement q g) = weightedGate g := by
  cases g with
  | X t => rfl
  | H t => rfl
  | CX a b => rfl
  | CCX a b t => rfl
  | P d k t =>
    by_cases hk : k = 2
    · subst k
      cases d <;> simp [replacement, inverseKick, Catalyst.kick, controlledZ,
        Circuit.adjoint, ShorECDLP.tCount, tCost, weightedGate, phaseTwoGate]
    · unfold replacement
      split <;> simp_all [weightedGate, phaseTwoGate_P, ShorECDLP.tCount, tCost]

def whenLiterals {n s e : Nat} (r : ConstantBit n) (v : Bool) : Circuit → Straight n s e → Straight n s e
  | [], p => p
  | g :: gs, p => .gate (.whenBit r v g) (whenLiterals r v gs p)

def recordLiterals {n s e : Nat} (i : Fin s) (v : Bool) : Circuit → Straight n s e → Straight n s e
  | [], p => p
  | g :: gs, p => .recordGate i v g (recordLiterals i v gs p)



def compile {n s e : Nat} (q : Wire) : Straight n s e → Straight n s e
  | .done => .done
  | .gate (.literal g) next => literals (replacement q g) (compile q next)
  | .gate (.whenBit r v g) next => whenLiterals r v (replacement q g) (compile q next)
  | .recordGate i v g next => recordLiterals i v (replacement q g) (compile q next)
  | .measure w next => .measure w (compile q next)

theorem reset_frame (q w : Wire) (hq : q ≠ w) (outcome : Bool)
    (psi : State) (hp : SupportedOn (fun s => s q = false) psi) :
    SupportedOn (fun s => s q = false) (xResetKraus w outcome psi) := by
  apply AdaptiveCircuit.branch_frame (.xMeasureReset w .done .done) q false
    (by simpa [AdaptiveCircuit.wires] using hq)
    ⟨[outcome], xResetKraus w outcome⟩ ?_ psi hp
  cases outcome <;>
    simp only [AdaptiveCircuit.run, List.map_singleton, List.mem_append, List.mem_singleton]
  · exact Or.inl rfl
  · exact Or.inr rfl


def weight7 {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => weightedGate g + weight7 p
  | .gate (.whenBit _ _ g) p => weightedGate g + weight7 p
  | .recordGate _ _ g p => weightedGate g + weight7 p
  | .measure _ p => weight7 p

theorem weight7_literals {n s e} (gs : Circuit) (p : Straight n s e) :
    weight7 (literals gs p) = (gs.map weightedGate).sum + weight7 p := by
  induction gs with
  | nil => simp [literals]
  | cons g gs ih => simpa [literals, weight7, Nat.add_assoc] using congrArg (weightedGate g + ·) ih

theorem weight7_toffoliPrefix {n s e} (a b t q : Wire) (p : Straight n (s+1) e) :
    weight7 (toffoliPrefix a b t q p) = 4 + weight7 p := by
  simp [toffoliPrefix, weight7_literals, andCompute, parityPhase, xorPhase,
    weight7, weightedGate, phaseTwoGate, tCost]

theorem weight7_lower {n s e} (q : Wire) (p : Straight n s e) (start : Nat)
    (records : Fin s → Fin start) : weight7 (lower q p start records).program = weight4 p := by
  induction p generalizing start with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => cases g <;> simp [lower, weight4, weight7, weightedLiteral, weight7_toffoliPrefix, ih]
    | whenBit => simp [lower, weight4, weight7, ih]
  | recordGate => simp_all [lower, weight4, weight7]
  | measure => simp_all [lower, weight4, weight7]

theorem whenLiterals_t {n s e} (read : ConstantBit n → Bool) (r : ConstantBit n)
    (v : Bool) (gs : Circuit) (p : Straight n s e) (history : Fin s → Bool) :
    ((whenLiterals r v gs p).instantiate read history).tCount ≤
      ShorECDLP.tCount gs + (p.instantiate read history).tCount := by
  induction gs with
  | nil => simp [whenLiterals, ShorECDLP.tCount]
  | cons g gs ih =>
    simp only [whenLiterals, Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount]
    split_ifs <;> simp_all [ShorECDLP.tCount, Nat.add_assoc] <;> omega

theorem recordLiterals_t {n s e} (read : ConstantBit n → Bool) (i : Fin s)
    (v : Bool) (gs : Circuit) (p : Straight n s e) (history : Fin s → Bool) :
    ((recordLiterals i v gs p).instantiate read history).tCount ≤
      ShorECDLP.tCount gs + (p.instantiate read history).tCount := by
  induction gs with
  | nil => simp [recordLiterals, ShorECDLP.tCount]
  | cons g gs ih =>
    simp only [recordLiterals, Straight.instantiate, AdaptiveCircuit.tCount]
    split_ifs <;> simp_all [ShorECDLP.tCount, Nat.add_assoc] <;> omega

theorem compile_t {n s e} (q : Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((compile q p).instantiate read history).tCount ≤ weight7 p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [compile, Catalyst.literals_t, replacement_t, weight7]
      exact Nat.add_le_add_left (ih history) _
    | whenBit r v g =>
      exact (whenLiterals_t read r v (replacement q g) (compile q p) history).trans
        (by rw [replacement_t]; exact Nat.add_le_add_left (ih history) _)
  | recordGate i v g p ih =>
    exact (recordLiterals_t read i v (replacement q g) (compile q p) history).trans
      (by rw [replacement_t]; exact Nat.add_le_add_left (ih history) _)
  | measure w p ih =>
    simp only [compile, Straight.instantiate, AdaptiveCircuit.tCount, weight7]
    exact max_le (ih _) (ih _)

theorem replacement_wellFormed (q : Wire) (g : Gate) (hq : q ∉ gateWires g)
    (hg : Gate.WellFormed g) : CircuitWellFormed (replacement q g) := by
  unfold replacement
  split
  · exact kick_wellFormed _ _ (by simpa [gateWires, ne_comm] using hq)
  · rename_i t
    have ht : t ≠ q := by simpa [gateWires, ne_comm] using hq
    simp [inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint,
      CircuitWellFormed, Gate.WellFormed, ht, ne_comm]
  · simpa [CircuitWellFormed] using hg

theorem whenLiterals_wellFormed {n s e} (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (hg : CircuitWellFormed gs)
    (hp : p.WellFormed) : (whenLiterals r v gs p).WellFormed := by
  induction gs with
  | nil => exact hp
  | cons g gs ih => exact ⟨hg g (by simp), ih (by intro a ha; exact hg a (by simp [ha]))⟩

theorem recordLiterals_wellFormed {n s e} (i : Fin s) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (hg : CircuitWellFormed gs)
    (hp : p.WellFormed) : (recordLiterals i v gs p).WellFormed := by
  induction gs with
  | nil => exact hp
  | cons g gs ih => exact ⟨hg g (by simp), ih (by intro a ha; exact hg a (by simp [ha]))⟩

theorem compile_wellFormed {n s e} (q : Wire) (p : Straight n s e)
    (hf : Fresh q p) (hp : p.WellFormed) : (compile q p).WellFormed := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => exact Catalyst.literals_wellFormed _ _ (replacement_wellFormed q g hf.1 hp.1) (ih hf.2 hp.2)
    | whenBit r v g => exact whenLiterals_wellFormed r v _ _ (replacement_wellFormed q g hf.1 hp.1) (ih hf.2 hp.2)
  | recordGate i v g p ih => exact recordLiterals_wellFormed i v _ _ (replacement_wellFormed q g hf.1 hp.1) (ih hf.2 hp.2)
  | measure w p ih => exact ih hf.2 hp

theorem replacement_wires (q : Wire) (g : Gate) :
    circuitWires (replacement q g) ⊆ q :: gateWires g := by
  unfold replacement
  split
  · simp [Catalyst.kick, controlledZ, circuitWires, gateWires, List.subset_def]
  · simp [inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint,
      circuitWires, gateWires, List.subset_def]
  · simp [circuitWires]

theorem whenLiterals_within {n s e} (ws : List Wire) (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (hg : circuitWires gs ⊆ ws)
    (hp : Within ws p) : Within ws (whenLiterals r v gs p) := by
  induction gs with
  | nil => exact hp
  | cons g gs ih =>
    have h : gateWires g ⊆ ws ∧ circuitWires gs ⊆ ws := by simpa [circuitWires] using hg
    exact ⟨h.1, ih h.2⟩

theorem recordLiterals_within {n s e} (ws : List Wire) (i : Fin s) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (hg : circuitWires gs ⊆ ws)
    (hp : Within ws p) : Within ws (recordLiterals i v gs p) := by
  induction gs with
  | nil => exact hp
  | cons g gs ih =>
    have h : gateWires g ⊆ ws ∧ circuitWires gs ⊆ ws := by simpa [circuitWires] using hg
    exact ⟨h.1, ih h.2⟩

theorem compile_within {n s e} (q : Wire) (p : Straight n s e) (ws : List Wire)
    (hp : Within ws p) : Within (q::ws) (compile q p) := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => exact Catalyst.literals_within _ _ _ ((replacement_wires q g).trans (List.cons_subset_cons q hp.1)) (ih hp.2)
    | whenBit r v g => exact whenLiterals_within _ r v _ _ ((replacement_wires q g).trans (List.cons_subset_cons q hp.1)) (ih hp.2)
  | recordGate i v g p ih => exact recordLiterals_within _ i v _ _ ((replacement_wires q g).trans (List.cons_subset_cons q hp.1)) (ih hp.2)
  | measure w p ih => exact ⟨List.mem_cons_of_mem q hp.1, ih hp.2⟩

theorem replacement_length (q : Wire) (g : Gate) :
    (replacement q g).length = 1 + 3 * phaseTwoGate g := by
  cases g with
  | X t => rfl
  | H t => rfl
  | CX a b => rfl
  | CCX a b t => rfl
  | P d k t =>
    by_cases hk : k = 2
    · subst k; cases d <;> rfl
    · unfold replacement
      split <;> simp_all [phaseTwoGate_P]

theorem whenLiterals_slots {n s e} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) : (whenLiterals r v gs p).gateSlots = gs.length + p.gateSlots := by
  induction gs <;> simp_all [whenLiterals, Straight.gateSlots] <;> omega

theorem recordLiterals_slots {n s e} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) : (recordLiterals i v gs p).gateSlots = gs.length + p.gateSlots := by
  induction gs <;> simp_all [recordLiterals, Straight.gateSlots] <;> omega

theorem compile_slots {n s e} (q : Wire) (p : Straight n s e) :
    (compile q p).gateSlots = p.gateSlots + 3 * phaseTwos p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp [compile, phaseTwos, literals_slots,
      whenLiterals_slots, replacement_length, Straight.gateSlots, ih] <;> omega
  | recordGate => simp_all [compile, phaseTwos, recordLiterals_slots,
      replacement_length, Straight.gateSlots]; omega
  | measure => exact (by apply_assumption)

theorem phaseTwos_le_slots {n s e} (p : Straight n s e) : phaseTwos p ≤ p.gateSlots := by
  have gate_le (g : Gate) : phaseTwoGate g ≤ 1 := by
    unfold phaseTwoGate; split <;> omega
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => have h := gate_le g; simp only [phaseTwos, Straight.gateSlots]; omega
    | whenBit r v g => have h := gate_le g; simp only [phaseTwos, Straight.gateSlots]; omega
  | recordGate i v g p ih => have h := gate_le g; simp only [phaseTwos, Straight.gateSlots]; omega
  | measure => exact (by apply_assumption)

end
end ShorECDLP.Entrant.ConditionalCatalyst

namespace ShorECDLP.Entrant.ConditionalCatalyst
open Quantum Challenge AndGadget Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem weight4_cast {n s e f} (p : Straight n s e) (h : e=f) :
    weight4 (castFinish h p) = weight4 p := by subst f; rfl

def feedbackWeight (len k : Nat) : Nat := len - if k ≤ 2 then min len (3-k) else 0

theorem weight4_feedback {n s e} (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (hk : 2 ≤ k) (p : Straight n s e) :
    weight4 (feedbackProgram dir w indices k p) = feedbackWeight indices.length k + weight4 p := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram, feedbackWeight]
  | cons i is ih =>
    simp only [feedbackProgram, weight4, weightedGate, tCost, phaseTwoGate_P]
    rw [ih (k+1) (by omega)]
    simp only [List.length_cons, feedbackWeight]
    by_cases hk2 : k=2
    · subst k; simp
    · have hgt : ¬ k ≤ 2 := by omega
      have hgt' : ¬ k+1 ≤ 2 := by omega
      simp [hk2, hgt, hgt']
      omega

def fourierWeight : Nat → Nat → Nat
  | 0, _ => 0
  | width+1, prior => (prior-1) + fourierWeight width (prior+1)

theorem weight4_fourier (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    weight4 (fourierProgram n dir ws start prior) = fourierWeight ws.length prior.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [fourierProgram, weight4_cast, weight4_feedback dir w prior 2 (by omega),
      weight4, ih, List.length_cons, List.length_map, fourierWeight]
    simp [feedbackWeight]
    omega


end
end ShorECDLP.Entrant.ConditionalCatalyst

namespace ShorECDLP.Entrant.ApproximatePhase34
open Quantum Challenge AndGadget Paper2607_13816 Paper2607_13816.ChallengeMigration
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem mass_sum (psi : State) : normSq psi = ∑ s ∈ psi.support, Complex.normSq (psi s) := by
  classical
  have he : Quantum.inner psi psi = ((∑ s ∈ psi.support, Complex.normSq (psi s) : ℝ) : ℂ) := by
    unfold Quantum.inner
    change (∑ s ∈ psi.support, (starRingEnd ℂ) (psi s) * psi s) = _
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    exact Complex.normSq_eq_conj_mul_self.symm
  rw [normSq, he]
  simp

theorem mass_on (psi : State) (S : Finset BasisState) (h : psi.support ⊆ S) :
    normSq psi = ∑ s ∈ S, Complex.normSq (psi s) := by
  classical
  rw [mass_sum]
  apply Finset.sum_subset h
  intro s _ hs
  have hz : psi s = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hs
  simp [hz]

theorem mass_nonneg (psi : State) : 0 ≤ normSq psi := by
  rw [mass_sum]
  exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem expectation_le_mass {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    expectation read p history psi accept ≤ normSq psi := by
  rw [expectation_selectedMass, selectedMass_filter]
  exact (Instrument.bornMass_filter_le _ _ _).trans
    (AdaptiveCircuit.run_preservesBornMass _ (p.instantiate_wellFormed read history hp) psi).le

theorem phase_difference (dir : PhaseDir) (k : Nat) (t : Wire) (psi : State) :
    applyGate (.P dir k t) psi - psi =
      (phaseCoeff dir k - 1) • psi.filter (fun s => s t = true) := by
  classical
  induction psi using Finsupp.induction_linear with
  | zero => ext s; simp [Finsupp.filter_apply]
  | add psi phi ihpsi ihphi =>
    rw [map_add, Finsupp.filter_add, smul_add, ← ihpsi, ← ihphi]
    abel
  | single s a =>
    have hs : Finsupp.single s a = a • ket s := by ext x; simp [ket]
    rw [hs, map_smul, applyGate_P_ket]
    ext x
    by_cases hx : s = x
    · subst x
      cases ht : s t <;> simp [ht, ket, Finsupp.filter_apply] <;> ring
    · cases ht : s t <;> simp [ket, hx, Finsupp.filter_apply, ht]






def largePhase (cutoff : Nat) : Gate → Bool
  | .P _ k _ => decide (cutoff < k)
  | _ => false

def removed {n s e} (cutoff : Nat) : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => (largePhase cutoff g).toNat + removed cutoff p
  | .gate (.whenBit _ _ g) p => (largePhase cutoff g).toNat + removed cutoff p
  | .recordGate _ _ g p => (largePhase cutoff g).toNat + removed cutoff p
  | .measure _ p => removed cutoff p

def trim {n s e} (cutoff : Nat) : Straight n s e → Straight n s e
  | .done => .done
  | .gate (.literal g) p => if largePhase cutoff g then trim cutoff p else .gate (.literal g) (trim cutoff p)
  | .gate (.whenBit r v g) p => if largePhase cutoff g then trim cutoff p else .gate (.whenBit r v g) (trim cutoff p)
  | .recordGate i v g p => if largePhase cutoff g then trim cutoff p else .recordGate i v g (trim cutoff p)
  | .measure w p => .measure w (trim cutoff p)


theorem normSq_gate (g : Gate) (hg : g.WellFormed) (psi : State) :
    normSq (applyGate g psi) = normSq psi := applyGate_preservesNormSq g hg psi

theorem normSq_template {n} (read : ConstantBit n → Bool) (g : TemplateGate n)
    (hg : g.WellFormed) (psi : State) :
    normSq (Quantum.run (g.instantiate read) psi) = normSq psi :=
  normSq_run _ (g.instantiate_wellFormed read hg) psi



end
end ShorECDLP.Entrant.ApproximatePhase34
