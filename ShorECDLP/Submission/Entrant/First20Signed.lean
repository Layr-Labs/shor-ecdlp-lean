import ShorECDLP.Submission.Entrant.WideBank8

set_option Elab.async false

/-! ### Consolidated from `Readout3.lean` -/

/-! ### Consolidated from `ComplementLoss.lean` -/
section
namespace ShorECDLP.Entrant.ComplementLoss
open Quantum Challenge AndGadget ApproximatePhase34 WeightedPhase28
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem mass_upper (psi phi : State) (eps : ℝ) :
    eps*normSq (psi+phi) ≤ (eps+eps^2)*normSq psi + (1+eps)*normSq phi := by
  classical
  let S := psi.support ∪ phi.support
  have ha : (psi+phi).support ⊆ S := Finsupp.support_add
  rw [mass_on psi S Finset.subset_union_left,mass_on phi S Finset.subset_union_right,
    mass_on (psi+phi) S ha]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  simp only [Finsupp.add_apply,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith [sq_nonneg (eps*(psi s).re-(phi s).re),sq_nonneg (eps*(psi s).im-(phi s).im)]

theorem expectation_upper {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi phi : State)
    (accept : (Fin e → Bool) → Bool) (eps : ℝ) :
    eps*expectation read p history (psi+phi) accept ≤
    (eps+eps^2)*expectation read p history psi accept +
      (1+eps)*expectation read p history phi accept := by
  induction p generalizing psi phi with
  | done =>
    simp only [expectation]
    split_ifs
    · exact mass_upper psi phi eps
    · simp
  | gate g p ih =>
    simpa only [expectation,map_add] using ih history
      (Quantum.run (g.instantiate read) psi) (Quantum.run (g.instantiate read) phi) accept
  | recordGate i v g p ih =>
    simpa only [expectation,map_add] using ih history
      (Quantum.run (if history i=v then [g] else []) psi)
      (Quantum.run (if history i=v then [g] else []) phi) accept
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) (xResetKraus w false phi) accept
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) (xResetKraus w true phi) accept
    simp only [expectation,map_add]
    linarith

theorem expectation_compl {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    expectation read p history psi accept +
      expectation read p history psi (fun h => !accept h) = normSq psi := by
  induction p generalizing psi with
  | done => cases ha : accept history <;> simp [expectation,ha]
  | gate g p ih =>
    simp only [expectation]
    rw [ih _ _ accept hp.2]
    exact normSq_run _ (g.instantiate_wellFormed read hp.1) psi
  | recordGate i v g p ih =>
    simp only [expectation]
    rw [ih _ _ accept hp.2]
    apply normSq_run
    split_ifs
    · simpa [CircuitWellFormed] using hp.1
    · simp [CircuitWellFormed]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    simp only [expectation]
    linarith

theorem expectation_nonneg {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) : 0 ≤ expectation read p history psi accept := by
  induction p generalizing psi with
  | done => simp only [expectation]; split_ifs; exact mass_nonneg psi; rfl
  | gate g p ih => exact ih history _ accept
  | recordGate i v g p ih => exact ih history _ accept
  | measure w p ih => exact add_nonneg (ih _ _ accept) (ih _ _ accept)


end
end ShorECDLP.Entrant.ComplementLoss
end

/-! ### Consolidated from `SineCircuit.lean` -/
section
/-! Centered 10-bit sine window state preparation circuit (`sineFromPlus`) and exact
semiclassical QPE + character-expansion bridge (`windowedEventMass_distribution`).

Given `ws` (10 wires, LSB-first) already in `|+⟩^{⊗10}` via `prepareOuterBank`,
`sineFromPlus ws` transforms `|+⟩^{⊗10}` into:
  `2^{-5} ∑_{u < 1024} sineWeight 10 u |u⟩`
where `sineWeight h u = (√2)⁻¹ (e^{iπ u / 2^h} - e^{-iπ u / 2^h}) = i √2 sin(π u / 2^h)`.

Cost per axis: 52 gate slots, 0 CCXs (`added = 0`), 28 non-Clifford T-model phase gates
(`weight4 = 28`, with 2 catalyzed `k = 2` S-gates), all phase depths `k ≤ 11` (untouched by
phase trimming `cutoff ≥ 11`), zero extra qubits (`circuitWires ⊆ ws`). -/


namespace ShorECDLP.Entrant.SineCircuit
open Classical Quantum Secp256k1 Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open Quantum.PhaseEstimation Quantum.OrderFinding Single Single.Distribution
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-! ### Part 1: 2-mode `sineWeight` (`α = π / 32`) and `sineFromPlus` circuit -/

/-- Controlled phase kickback block on `(c, t)` applying `± 2π / 2^k` when `c = true`. -/
def cPhaseBlock (c t : Wire) (k : Nat) : Circuit :=
  [.P .inverse k t, .CX c t, .P .forward k t, .CX c t]

def cPhaseLoop (c : Wire) : List Wire → Nat → Circuit
  | [], _ => []
  | t :: ts, k => cPhaseBlock c t k ++ cPhaseLoop c ts (k - 1)

def centerLoop : List Wire → Nat → Circuit
  | [], _ => []
  | t :: ts, k => .P .forward k t :: centerLoop ts (k - 1)

theorem cPhaseBlock_ket (c t : Wire) (hne : c ≠ t) (k : Nat) (s : BasisState) :
    Quantum.run (cPhaseBlock c t k) (ket s) =
      (if s c then (if s t then phaseCoeff .inverse k else phaseCoeff .forward k) else 1) • ket s := by
  have h1 : Quantum.run (cPhaseBlock c t k) (ket s) =
      applyGate (.CX c t) (applyGate (.P .forward k t) (applyGate (.CX c t) (applyGate (.P .inverse k t) (ket s)))) := by
    simp only [cPhaseBlock, Quantum.run_cons, Quantum.run_nil]
  rw [h1]
  have hupd_same_state (b : Bool) (hb : s t = b) : s[t ↦ b] = s := by
    funext w; by_cases hw : w = t <;> simp [upd, hw, hb]
  have hupd_twice (b1 b2 : Bool) (hb : s t = b2) : (s[t ↦ b1])[t ↦ b2] = s := by
    funext w; by_cases hw : w = t <;> simp [upd, hw, hb]
  cases hsc : s c <;> cases hst : s t
  · rw [applyGate_P_ket, hst]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state false hst]
    rw [applyGate_P_ket, hst]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state false hst]
  · rw [applyGate_P_ket, hst]; simp only [if_true, map_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state true hst]
    rw [applyGate_P_ket, hst]; simp only [if_true, map_smul, smul_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state true hst]
    have hmul : phaseCoeff .inverse k * phaseCoeff .forward k = 1 := by
      simpa [PhaseDir.adjoint] using phaseCoeff_adjoint_mul .forward k
    rw [hmul]; simp only [Bool.false_eq_true, if_false]
  · have hc1 : (s[t ↦ true]) c = true := by rw [upd_other s t true hne, hsc]
    rw [applyGate_P_ket, hst]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_true, Bool.not_false]
    rw [applyGate_P_ket, upd_same]; simp only [if_true, map_smul]
    rw [applyGate_CX_ket, upd_same, hc1]; simp only [Bool.xor_true, Bool.not_true, hupd_twice true false hst]
  · have hc1 : (s[t ↦ false]) c = true := by rw [upd_other s t false hne, hsc]
    rw [applyGate_P_ket, hst]; simp only [if_true, map_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_true, Bool.not_true]
    rw [applyGate_P_ket, upd_same]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, upd_same, hc1]; simp only [Bool.xor_true, Bool.not_false, hupd_twice false true hst]

theorem cPhaseLoop_ket (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    c ∉ ts → ts.length < k → ∀ s : BasisState,
    Quantum.run (cPhaseLoop c ts k) (ket s) =
      (if s c then
        Complex.exp (Complex.I *
          (((2 * Real.pi / (2 : ℝ) ^ k) *
            (((2 ^ ts.length - 1 : Nat) : ℝ) - 2 * (tableAddressValue ts s : ℝ)) : ℝ) : ℂ))
       else 1) • ket s
  | [], k, _, _, s => by
    simp [cPhaseLoop, Quantum.run, tableAddressValue]
  | t :: ts, k, hc, hk, s => by
    have hct : c ≠ t := fun h => hc (h ▸ List.mem_cons_self)
    have hcts : c ∉ ts := fun h => hc (List.mem_cons_of_mem _ h)
    have hk' : ts.length < k - 1 := by simp only [List.length_cons] at hk; omega
    have hk1 : 1 ≤ k := by simp only [List.length_cons] at hk; omega
    rw [cPhaseLoop, Quantum.run_append, cPhaseBlock_ket c t hct k s, map_smul,
      cPhaseLoop_ket c ts (k - 1) hcts hk' s, smul_smul]
    cases hsc : s c
    · simp
    · simp only [if_true]
      congr 1
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have hsub1 : (1 : Nat) ≤ 2 ^ ts.length := Nat.one_le_pow _ _ (by decide)
      have hsub2 : (1 : Nat) ≤ 2 ^ (ts.length + 1) := Nat.one_le_pow _ _ (by decide)
      have hcast1 : ((2 ^ ts.length - 1 : Nat) : ℝ) = (2 : ℝ) ^ ts.length - 1 := by
        rw [Nat.cast_sub hsub1]; push_cast; rfl
      have hcast2 : ((2 ^ (t :: ts).length - 1 : Nat) : ℝ) = 2 * (2 : ℝ) ^ ts.length - 1 := by
        rw [List.length_cons, Nat.cast_sub hsub2, pow_succ]; push_cast; ring
      have haddr : (tableAddressValue (t :: ts) s : ℝ) =
          ((s t).toNat : ℝ) + 2 * (tableAddressValue ts s : ℝ) := by
        change (((s t).toNat + 2 * tableAddressValue ts s : Nat) : ℝ) = _
        push_cast; rfl
      cases hst : s t
      · simp only [Bool.false_eq_true, if_false, phaseCoeff, phaseAngle]
        rw [← Complex.exp_add]
        congr 1
        rw [hcast1, hcast2, haddr, hst]
        simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
        have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have hreal : 2 * Real.pi / (2 : ℝ) ^ k +
            2 * Real.pi / (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ ts.length - 1 - 2 * ↑(tableAddressValue ts s)) =
            2 * Real.pi / (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ ts.length - 1 - 2 * (2 * ↑(tableAddressValue ts s))) := by
          rw [hpow]; field_simp [h2ne]; ring
        have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
        simpa [Complex.ofReal_add, mul_add] using hC
      · simp only [if_true, phaseCoeff, phaseAngle]
        rw [← Complex.exp_add]
        congr 1
        rw [hcast1, hcast2, haddr, hst]
        simp only [Bool.toNat_true, Nat.cast_one]
        have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have hreal : -(2 * Real.pi / (2 : ℝ) ^ k) +
            2 * Real.pi / (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ ts.length - 1 - 2 * ↑(tableAddressValue ts s)) =
            2 * Real.pi / (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ ts.length - 1 - 2 * (1 + 2 * ↑(tableAddressValue ts s))) := by
          rw [hpow]; field_simp [h2ne]; ring
        have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
        simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using hC

theorem centerLoop_ket : ∀ (ts : List Wire) (k : Nat),
    ts.length ≤ k → ∀ s : BasisState,
    Quantum.run (centerLoop ts k) (ket s) =
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ k) * (tableAddressValue ts s : ℝ) : ℝ) : ℂ)) • ket s
  | [], k, _, s => by simp [centerLoop, Quantum.run, tableAddressValue]
  | t :: ts, k, hk, s => by
    have hk' : ts.length ≤ k - 1 := by simp only [List.length_cons] at hk; omega
    have hk1 : 1 ≤ k := by simp only [List.length_cons] at hk; omega
    rw [centerLoop, Quantum.run_cons, applyGate_P_ket, map_smul, centerLoop_ket ts (k - 1) hk' s, smul_smul]
    congr 1
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have haddr : (tableAddressValue (t :: ts) s : ℝ) =
        ((s t).toNat : ℝ) + 2 * (tableAddressValue ts s : ℝ) := by
      change (((s t).toNat + 2 * tableAddressValue ts s : Nat) : ℝ) = _
      push_cast; rfl
    cases hst : s t
    · simp only [Bool.false_eq_true, if_false, one_mul]
      congr 1
      rw [haddr, hst]
      simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
      have hreal : 2 * Real.pi / (2 : ℝ) ^ (k - 1) * ↑(tableAddressValue ts s) =
          2 * Real.pi / (2 : ℝ) ^ k * (2 * ↑(tableAddressValue ts s)) := by
        rw [hpow]; field_simp [h2ne]
      exact congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
    · simp only [if_true, phaseCoeff, phaseAngle]
      rw [← Complex.exp_add]
      congr 1
      rw [haddr, hst]
      simp only [Bool.toNat_true, Nat.cast_one]
      have hreal : 2 * Real.pi / (2 : ℝ) ^ k + 2 * Real.pi / (2 : ℝ) ^ (k - 1) * ↑(tableAddressValue ts s) =
          2 * Real.pi / (2 : ℝ) ^ k * (1 + 2 * ↑(tableAddressValue ts s)) := by
        rw [hpow]; field_simp [h2ne]
      have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
      simpa [Complex.ofReal_add, mul_add] using hC

theorem tableAddressValue_phaseWordState (ws : List Wire) (hnd : ws.Nodup)
    (bs : List Bool) (hl : bs.length = ws.length) (s : BasisState) :
    tableAddressValue ws (phaseWordState ws bs s) = boolWordToNat bs := by
  have he : ∀ (vs : List Wire) (t : BasisState), tableAddressValue vs t = boolWordToNat (wireValues vs t) := by
    intro vs; induction vs with
    | nil => intro _; rfl
    | cons w vs ih =>
      intro t
      change (t w).toNat + 2 * tableAddressValue vs t = (t w).toNat + 2 * boolWordToNat (wireValues vs t)
      rw [ih]
  rw [he, phaseWordState_word ws hnd bs hl s]

theorem boolWordToNat_append (a b : List Bool) :
    boolWordToNat (a ++ b) = boolWordToNat a + 2 ^ a.length * boolWordToNat b := by
  induction a with
  | nil => simp [boolWordToNat]
  | cons x xs ih =>
    simp only [List.cons_append, boolWordToNat, ih, List.length_cons, pow_succ]
    ring

theorem boolWordToNat_lt (a : List Bool) : boolWordToNat a < 2 ^ a.length := by
  induction a with
  | nil => simp [boolWordToNat]
  | cons x xs ih =>
    simp only [boolWordToNat, List.length_cons, pow_succ]
    cases x <;> simp <;> omega

theorem fourierOutcomes_add (n m : Nat) :
    fourierOutcomes (n + m) = (fourierOutcomes n).flatMap (fun a => (fourierOutcomes m).map (fun b => a ++ b)) := by
  induction n with
  | zero => simp [fourierOutcomes]
  | succ n ih =>
    simp only [Nat.succ_add, fourierOutcomes, ih, List.flatMap_append, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def, List.cons_append]

theorem fourierOutcomes_two :
    fourierOutcomes 2 = [[false, false], [false, true], [true, false], [true, true]] := rfl

attribute [local irreducible] fourierOutcomes

/-! ### Static properties of `sineFromPlus` -/

theorem cPhaseLoop_wf (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    c ∉ ts → CircuitWellFormed (cPhaseLoop c ts k)
  | [], _, _ => by simp [cPhaseLoop, CircuitWellFormed]
  | t :: ts, k, hc => by
    rw [cPhaseLoop, circuitWellFormed_append]
    have hne : c ≠ t := fun h => hc (h ▸ List.mem_cons_self)
    exact ⟨by simp [cPhaseBlock, CircuitWellFormed, Gate.WellFormed, hne],
      cPhaseLoop_wf c ts (k - 1) (fun h => hc (List.mem_cons_of_mem _ h))⟩

theorem centerLoop_wf : ∀ (ts : List Wire) (k : Nat), CircuitWellFormed (centerLoop ts k)
  | [], _ => by simp [centerLoop, CircuitWellFormed]
  | t :: ts, k => by
    rw [centerLoop, CircuitWellFormed, List.forall_mem_cons]
    exact ⟨trivial, centerLoop_wf ts (k - 1)⟩

theorem literalProgram_weight4_eq {n s : Nat} (c : Circuit) :
    ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) c) =
      (c.map ConditionalCatalyst.weightedLiteral).sum := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change ConditionalCatalyst.weight4 (.gate (.literal g) (literalProgram gs)) = _
    simp [ConditionalCatalyst.weight4, ih]

theorem cPhaseLoop_weight4 (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    ts.length + 2 ≤ k →
    ((cPhaseLoop c ts k).map ConditionalCatalyst.weightedLiteral).sum = 2 * ts.length
  | [], _, _ => rfl
  | t :: ts, k, hk => by
    have hk2 : k ≠ 2 := by simp at hk; omega
    have hk' : ts.length + 2 ≤ k - 1 := by simp at hk; omega
    rw [cPhaseLoop, List.map_append, List.sum_append, cPhaseLoop_weight4 c ts (k - 1) hk']
    simp [cPhaseBlock, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost, hk2]
    omega

theorem centerLoop_weight4 : ∀ (ts : List Wire) (k : Nat),
    k = ts.length + 1 → 1 ≤ ts.length →
    ((centerLoop ts k).map ConditionalCatalyst.weightedLiteral).sum = ts.length - 1
  | [], _, _, h1 => by simp at h1
  | [t], k, hk, _ => by
    have hk2 : k = 2 := by simp at hk; omega
    subst hk2
    simp [centerLoop, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost]
  | t :: t2 :: ts, k, hk, _ => by
    have hk2 : k ≠ 2 := by simp at hk; omega
    have hk' : k - 1 = (t2 :: ts).length + 1 := by simp at hk ⊢; omega
    rw [centerLoop, List.map_cons, List.sum_cons, centerLoop_weight4 (t2 :: ts) (k - 1) hk' (by simp)]
    simp [ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost, hk2]
    omega

theorem centerLoop_weight4_eq : ∀ (ts : List Wire) (k : Nat),
    k = ts.length → 2 ≤ ts.length →
    ((centerLoop ts k).map ConditionalCatalyst.weightedLiteral).sum = ts.length - 1
  | [], _, _, h2 => by simp at h2
  | [_], _, _, h2 => by simp at h2
  | [t1, t2], k, hk, _ => by
    have hk2 : k = 2 := by simp at hk; omega
    subst hk2
    simp [centerLoop, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost]
  | t :: t1 :: t2 :: ts, k, hk, _ => by
    have hk2 : k ≠ 2 := by simp at hk; omega
    have hk' : k - 1 = (t1 :: t2 :: ts).length := by simp at hk ⊢; omega
    rw [centerLoop, List.map_cons, List.sum_cons, centerLoop_weight4_eq (t1 :: t2 :: ts) (k - 1) hk' (by simp)]
    simp [ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost, hk2]
    omega

/-! ### Extending `sineFromPlus` to a full window bank `bank = pref ++ top10` -/

/-! ### Part 2: `sinePhaseAmplitude`, `windowedPointState`, and character expansion -/

/-! ### Part 3: Windowed semiclassical QPE bridge (`selectedTwoAxes` → `windowedEventMass`) -/



end
end ShorECDLP.Entrant.SineCircuit
end

/-! ### Consolidated from `SineBounds.lean` -/
section
/-! Analytical success probability lower bound (`≥ 9911 / 10000`) for the 10-bit centered sine
window at precisions `(L, R) = (258, 204)` with `K = 3` neighbouring right shifts `{-1, 0, +1}`.

Structure:
1. Discrete Parseval (`dft_parseval`) → exact unit mass `sinePhaseAmplitude_parseval`.
2. Factorization `sinePhaseAmplitude M β a = N⁻¹ * W(ω^B) * G(B, ω)` →
   - Far tail (`512 < phiR ∧ 512 < phiL`): `≤ 12 / 1000000` via 1024-point Parseval on first differences.
   - Closed form & small/medium pointwise bounds on `3/2 ≤ φ ≤ 512`:
     `small (≤ 17): ≤ (50761/1000000) * cos²(πNβ) / (φ² - 1/4)²`
     `medium (16..512): ≤ (31/100) * cos²(πNβ) / (φ - 1/2)⁴`, summing over both sides to `≤ (68/1000000) * cos²(πNβ)`.
3. Elementary box bounds in `|σ| ∈ [0, 1/2]` using rational `smallSumQ` and `cos x ≤ min(1 - x²/2 + x⁴/24, π/2 - x)`:
   - Left axis (`258` bits, `4 * order < 2^258`): `miss_L ≤ (586/100000) * cos²(πNβ) + 12/1000000`.
   - Right axis (`204` bits, `3` shifts `-1, 0, +1`): `miss_R ≤ 136/100000 + (900/100000) * cos²(πNβ) + 12/1000000`.
4. Exact character average `∑_{k : Fin r} cos²(π M k / r) = r / 2` for `r` prime, `r ∤ M` →
   `sine_pair_success` (`≥ 9911 / 10000`) and `decoder_budget258`. -/


namespace ShorECDLP.Entrant.SineBounds
open Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open ShorECDLP.Entrant.SineCircuit ShorECDLP.Entrant.WindowMassSharpProof
open ShorECDLP.Entrant.NeighborReadout ShorECDLP.Entrant.SinAverage261
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding ShorECDLP.Quantum.PhaseEstimation
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 300
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-! ### Part 1: Elementary trig & DFT Parseval -/

theorem eigenvalue_normSq (θ : ℝ) : Complex.normSq (eigenvalue θ) = 1 := by
  unfold eigenvalue
  rw [Complex.normSq_eq_norm_sq, show Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem eigenvalue_int (m : ℤ) : eigenvalue (m : ℝ) = 1 := by
  unfold eigenvalue
  rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

theorem eigenvalue_add_int (θ : ℝ) (m : ℤ) : eigenvalue (θ + m) = eigenvalue θ := by
  rw [eigenvalue_add, eigenvalue_int, mul_one]

theorem eigenvalue_sub_int (θ : ℝ) (m : ℤ) : eigenvalue (θ - m) = eigenvalue θ := by
  simpa [sub_eq_add_neg] using eigenvalue_add_int θ (-m)

theorem normSq_eigenvalue_sub_one (θ : ℝ) :
    Complex.normSq (eigenvalue θ - 1) = 4 * Real.sin (Real.pi * θ) ^ 2 := by
  unfold eigenvalue
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num,
    show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, mul_pow, sq_abs]
  norm_num

theorem normSq_eigenvalue_add_one (θ : ℝ) :
    Complex.normSq (eigenvalue θ + 1) = 4 * Real.cos (Real.pi * θ) ^ 2 := by
  have h1 : eigenvalue θ + 1 = -(eigenvalue (θ - 1/2) - 1) := by
    have hhalf : eigenvalue (-(1/2 : ℝ)) = -1 := by
      unfold eigenvalue
      have : Complex.I * ((2 * Real.pi * (-(1/2 : ℝ)) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hsub : eigenvalue (θ - 1/2) = -eigenvalue θ := by
      rw [sub_eq_add_neg, eigenvalue_add, hhalf]; ring
    rw [hsub]; ring
  rw [h1, Complex.normSq_neg, normSq_eigenvalue_sub_one]
  have hs : Real.sin (Real.pi * (θ - 1/2)) = -Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (θ - 1/2) = Real.pi * θ - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  rw [hs, neg_sq]

theorem sin_jordan (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have hx0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
  have hx : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have h := Real.mul_le_sin hx0 hx
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have he : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi.ne']
  linarith



/-- General discrete Parseval identity on `Finset.range N`. -/
theorem dft_parseval (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    ∑ a ∈ range N, Complex.normSq (∑ x ∈ range N, f x * eigenvalue (-((a * x : ℕ) : ℝ) / N)) =
      (N : ℝ) * ∑ x ∈ range N, Complex.normSq (f x) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have horth (x y : ℕ) (hx : x < N) (hy : y < N) :
      (∑ a ∈ range N, eigenvalue (-((a * x : ℕ) : ℝ) / N) *
        starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N))) = if x = y then (N : ℂ) else 0 := by
    have hterm (a : ℕ) :
        eigenvalue (-((a * x : ℕ) : ℝ) / N) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N)) =
        eigenvalue (((y : ℝ) - (x : ℝ)) / N) ^ a := by
      unfold eigenvalue
      rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    simp_rw [hterm]
    by_cases hxy : x = y
    · subst hxy
      simp [eigenvalue]
    · rw [if_neg hxy]
      set ω : ℂ := eigenvalue (((y : ℝ) - (x : ℝ)) / N)
      have hne : ω ≠ 1 := by
        intro h1
        unfold ω eigenvalue at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hratio : ((((y : ℝ) - (x : ℝ)) / N : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ h2pi
          calc
            ((((y : ℝ) - (x : ℝ)) / N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = Complex.I * ((2 * Real.pi * (((y : ℝ) - (x : ℝ)) / N) : ℝ) : ℂ) := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        have hR : ((y : ℝ) - (x : ℝ)) / N = k := by exact_mod_cast hratio
        have hmul : (y : ℝ) - (x : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hNR.ne').mp hR
        have hZ : (y : ℤ) - (x : ℤ) = k * (N : ℤ) := by exact_mod_cast hmul
        have hlt1 : -(N : ℤ) < (y : ℤ) - (x : ℤ) := by omega
        have hlt2 : (y : ℤ) - (x : ℤ) < (N : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      rw [geom_sum_eq hne]
      have hpow : ω ^ N = 1 := by
        unfold ω
        rw [eigenvalue_pow_eq_eigenvalue_mul]
        have harg : (N : ℝ) * (((y : ℝ) - (x : ℝ)) / N) = ((y : ℤ) - (x : ℤ) : ℤ) := by
          push_cast; field_simp [hNR.ne']
        rw [harg, eigenvalue_int]
      rw [hpow, sub_self, zero_div]
  have hC : (∑ a ∈ range N, ((∑ x ∈ range N, f x * eigenvalue (-((a * x : ℕ) : ℝ) / N)) *
      starRingEnd ℂ (∑ y ∈ range N, f y * eigenvalue (-((a * y : ℕ) : ℝ) / N)))) =
      (N : ℂ) * ∑ x ∈ range N, f x * starRingEnd ℂ (f x) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (x : ℕ) (hx : x ∈ range N) :
        (∑ a ∈ range N, ∑ y ∈ range N,
          f x * eigenvalue (-((a * x : ℕ) : ℝ) / N) *
            (starRingEnd ℂ (f y) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N)))) =
        (N : ℂ) * (f x * starRingEnd ℂ (f x)) := by
      rw [Finset.sum_comm]
      have hy (y : ℕ) (hy : y ∈ range N) :
          (∑ a ∈ range N,
            f x * eigenvalue (-((a * x : ℕ) : ℝ) / N) *
              (starRingEnd ℂ (f y) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N)))) =
          if x = y then (N : ℂ) * (f x * starRingEnd ℂ (f x)) else 0 := by
        have hrw : ∀ a ∈ range N,
            f x * eigenvalue (-((a * x : ℕ) : ℝ) / N) *
              (starRingEnd ℂ (f y) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N))) =
            (f x * starRingEnd ℂ (f y)) *
              (eigenvalue (-((a * x : ℕ) : ℝ) / N) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N))) := by
          intro a _; ring
        rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, horth x y (mem_range.mp hx) (mem_range.mp hy)]
        split_ifs with hxy
        · subst hxy; ring
        · ring
      rw [Finset.sum_congr rfl hy]
      simp [mem_range.mp hx]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hre := congrArg Complex.re hC
  have hns : ∀ z : ℂ, (z * starRingEnd ℂ z).re = Complex.normSq z := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.re_sum] at hre
  simpa only [hns] using hre

/-- Exact sum of `cos (2π M k / r)` is `0` when `0 < r` and `¬ r ∣ M`. -/
theorem sum_cos_eq_zero (r M : ℕ) (hr : 0 < r) (hndvd : ¬ r ∣ M) :
    ∑ k ∈ range r, Real.cos (2 * Real.pi * M * (k : ℝ) / r) = 0 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set ω : ℂ := eigenvalue ((M : ℝ) / r)
  have hterm (k : ℕ) : Real.cos (2 * Real.pi * M * (k : ℝ) / r) = (ω ^ k).re := by
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    unfold eigenvalue
    rw [show Complex.I * ((2 * Real.pi * ((k : ℝ) * ((M : ℝ) / r)) : ℝ) : ℂ) =
      ((2 * Real.pi * M * (k : ℝ) / r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hsum : ∑ k ∈ range r, Real.cos (2 * Real.pi * M * (k : ℝ) / r) = (∑ k ∈ range r, ω ^ k).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hsum]
  have hne : ω ≠ 1 := by
    intro h1
    unfold ω eigenvalue at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hratio : (((M : ℝ) / r : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ h2pi
      calc
        (((M : ℝ) / r : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = Complex.I * ((2 * Real.pi * ((M : ℝ) / r) : ℝ) : ℂ) := by push_cast; ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hR : (M : ℝ) / r = n := by exact_mod_cast hratio
    have hmul : (M : ℝ) = (n : ℝ) * (r : ℝ) := (div_eq_iff hrR.ne').mp hR
    have hZ : (M : ℤ) = n * (r : ℤ) := by exact_mod_cast hmul
    have hn0 : 0 ≤ n := by nlinarith
    lift n to ℕ using hn0
    have hN : M = r * n := by rw [mul_comm] at hZ; exact_mod_cast hZ
    exact hndvd ⟨n, hN⟩
  have hpow : ω ^ r = 1 := by
    unfold ω
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    have harg : (r : ℝ) * ((M : ℝ) / r) = ((M : ℤ) : ℝ) := by push_cast; field_simp [hrR.ne']
    rw [harg, eigenvalue_int]
  rw [geom_sum_eq hne, hpow, sub_self, zero_div, Complex.zero_re]


/-! ### Part 2: Factorization, Parseval, and Far Tail (`≤ 12 / 1000000`) -/

def geomB (B : ℕ) (ω : ℂ) : ℂ := ∑ j ∈ range B, ω ^ j

theorem range_mul_sum {A : Type*} [AddCommMonoid A] (P Q : ℕ) (f : ℕ → A) :
    ∑ x ∈ range (P * Q), f x = ∑ u ∈ range P, ∑ j ∈ range Q, f (u * Q + j) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_inv_sq_half_ge (S : Finset ℕ) (φ : ℕ → ℝ)
    (hφ : ∀ q ∈ S, (1 / 2 : ℝ) ≤ φ q)
    (hsep : ∀ q1 ∈ S, ∀ q2 ∈ S, |φ q1 - φ q2| < 1 → q1 = q2) :
    ∑ q ∈ S, 1 / (φ q) ^ 2 ≤ 5 := by
  let S0 := S.filter (fun q => φ q < 3 / 2)
  let S1 := S.filter (fun q => 3 / 2 ≤ φ q)
  have hS1 : S.filter (fun q => ¬ φ q < 3 / 2) = S1 := by
    ext q; simp [S1, not_lt]
  have hpart : ∑ q ∈ S, 1 / (φ q) ^ 2 = (∑ q ∈ S0, 1 / (φ q) ^ 2) + ∑ q ∈ S1, 1 / (φ q) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun q => φ q < 3 / 2), hS1]
  have h0 : ∑ q ∈ S0, 1 / (φ q) ^ 2 ≤ 4 := by
    by_cases he : S0 = ∅
    · simp [he]
    · obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hsub : S0 ⊆ {q0} := by
        intro q hq
        rw [Finset.mem_singleton]
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_filter.mp hq0
        have hp1 := hφ q h1.1
        have hp2 := hφ q0 h2.1
        exact hsep q h1.1 q0 h2.1 (abs_lt.mpr ⟨by linarith [h1.2, h2.2], by linarith [h1.2, h2.2]⟩)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => 1 / (φ q) ^ 2) hsub (fun _ _ _ => by positivity)
      rw [Finset.sum_singleton] at hle
      have hp0 := hφ q0 (Finset.mem_filter.mp hq0).1
      have h4 : 1 / (φ q0) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  have h1 : ∑ q ∈ S1, 1 / (φ q) ^ 2 ≤ 1 := by
    have hi := sum_inv_sq_le_first S1 φ (3 / 2) (by norm_num)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q1 hq1 q2 hq2 => hsep q1 (Finset.mem_filter.mp hq1).1 q2 (Finset.mem_filter.mp hq2).1)
    unfold tailBound at hi
    linarith
  linarith

theorem phiR_add_phiL (N : ℕ) (c : ℝ) (a : ℕ) (hne : (a : ℝ) ≠ c) :
    phiR N c a + phiL N c a = N := by
  unfold phiR phiL
  by_cases h : c ≤ (a : ℝ)
  · have hlt : ¬ (a : ℝ) ≤ c := fun h2 => hne (le_antisymm h2 h)
    rw [if_pos h, if_neg hlt]; ring
  · have hle : (a : ℝ) ≤ c := le_of_not_ge h
    rw [if_neg h, if_pos hle]; ring

theorem abs_sin_phiR_half (N : ℕ) (hN : 0 < N) (β : ℝ) (a : ℕ)
    (hd : 0 < phiR N ((N : ℝ) * β) a) (hle : phiR N ((N : ℝ) * β) a ≤ (N : ℝ) / 2) :
    |Real.sin (Real.pi * (β - (a : ℝ) / N))| = Real.sin (Real.pi * (phiR N ((N : ℝ) * β) a / N)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 ≤ Real.sin (Real.pi * (phiR N ((N : ℝ) * β) a / N)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : phiR N ((N : ℝ) * β) a / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
    nlinarith [Real.pi_pos]
  by_cases hca : (N : ℝ) * β ≤ a
  · have he : Real.pi * (β - (a : ℝ) / N) = -(Real.pi * (phiR N ((N : ℝ) * β) a / N)) := by
      simp only [phiR, if_pos hca]; field_simp [hNR.ne']; ring
    rw [he, Real.sin_neg, abs_neg, abs_of_nonneg hpos]
  · have he : Real.pi * (β - (a : ℝ) / N) = Real.pi - Real.pi * (phiR N ((N : ℝ) * β) a / N) := by
      simp only [phiR, if_neg hca]; field_simp [hNR.ne']; ring
    rw [he, Real.sin_pi_sub, abs_of_nonneg hpos]

theorem abs_sin_phiL_half (N : ℕ) (hN : 0 < N) (β : ℝ) (a : ℕ)
    (hd : 0 < phiL N ((N : ℝ) * β) a) (hle : phiL N ((N : ℝ) * β) a ≤ (N : ℝ) / 2) :
    |Real.sin (Real.pi * (β - (a : ℝ) / N))| = Real.sin (Real.pi * (phiL N ((N : ℝ) * β) a / N)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 ≤ Real.sin (Real.pi * (phiL N ((N : ℝ) * β) a / N)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : phiL N ((N : ℝ) * β) a / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
    nlinarith [Real.pi_pos]
  by_cases hca : (a : ℝ) ≤ (N : ℝ) * β
  · have he : Real.pi * (β - (a : ℝ) / N) = Real.pi * (phiL N ((N : ℝ) * β) a / N) := by
      simp only [phiL, if_pos hca]; field_simp [hNR.ne']
    rw [he, abs_of_nonneg hpos]
  · have he : Real.pi * (β - (a : ℝ) / N) = Real.pi * (phiL N ((N : ℝ) * β) a / N) - Real.pi := by
      simp only [phiL, if_neg hca]; field_simp [hNR.ne']; ring
    rw [he, Real.sin_sub_pi, abs_neg, abs_of_nonneg hpos]

/-- `1 / sin² y ≤ 1 / y² + 1` in squared form, for `0 ≤ y ≤ 17/10`. -/
theorem sin_sq_inv_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 17 / 10) :
    y ^ 2 ≤ Real.sin y ^ 2 * (1 + y ^ 2) := by
  have hc := sin_ge_cubic y hy0
  have hy3 : y ^ 2 ≤ 3 := by nlinarith
  have hp : 0 ≤ y - y ^ 3 / 6 := by nlinarith [mul_le_mul_of_nonneg_left hy3 hy0]
  have hsq : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hp hc 2
  have hpoly : y ^ 2 ≤ (y - y ^ 3 / 6) ^ 2 * (1 + y ^ 2) := by
    have hs0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hs1 : y ^ 2 ≤ 3 := by nlinarith
    have hq : 0 ≤ 2 / 3 - 11 / 36 * y ^ 2 + y ^ 4 / 36 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show (0 : ℝ) ≤ 8 - y ^ 2 by linarith)]
    have : 0 ≤ y ^ 2 * (y ^ 2 * (2 / 3 - 11 / 36 * y ^ 2 + y ^ 4 / 36)) :=
      mul_nonneg hs0 (mul_nonneg hs0 hq)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ 1 + y ^ 2 by positivity)]

theorem tailBound_anti {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) : tailBound x ≤ tailBound a := by
  unfold tailBound
  have h1 : 1 / x ^ 2 ≤ 1 / a ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hax 2)
  have h2 : 1 / (x + 1 / 2) ≤ 1 / (a + 1 / 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem tailBound_pair6 (m n : ℝ) (hm : 1 / 2 < m) (hn : 1 / 2 < n) (hmn : 2 ≤ m + n) :
    tailBound m + tailBound n ≤ 6 := by
  have key : ∀ a b : ℝ, 1 / 2 < a → 1 / 2 < b → 2 ≤ a + b → a ≤ b →
      tailBound a + tailBound b ≤ 6 := by
    intro a b ha hb hab hle
    have hb1 : 1 ≤ b := by linarith
    by_cases h1 : a ≤ 13 / 25
    · have := tailBound_anti (by norm_num : (0:ℝ) < 1 / 2) ha.le
      have := tailBound_anti (by norm_num : (0:ℝ) < 37 / 25) (show (37 / 25 : ℝ) ≤ b by linarith)
      unfold tailBound at *; norm_num at *; linarith
    by_cases h2 : a ≤ 3 / 5
    · have := tailBound_anti (by norm_num : (0:ℝ) < 13 / 25) (by linarith : (13 / 25 : ℝ) ≤ a)
      have := tailBound_anti (by norm_num : (0:ℝ) < 7 / 5) (show (7 / 5 : ℝ) ≤ b by linarith)
      unfold tailBound at *; norm_num at *; linarith
    · have := tailBound_anti (by norm_num : (0:ℝ) < 3 / 5) (by linarith : (3 / 5 : ℝ) ≤ a)
      have := tailBound_anti (by norm_num : (0:ℝ) < 1) hb1
      unfold tailBound at *; norm_num at *; linarith
  rcases le_total m n with h | h
  · exact key m n hm hn hmn h
  · have := key n m hn hm (by linarith) h; linarith

/-- Joint bound for two separated families whose pairwise sums are integers. -/
theorem sum_inv_sq_pair6 (S T : Finset ℕ) (φ ψ : ℕ → ℝ)
    (hφ : ∀ q ∈ S, (1 / 2 : ℝ) < φ q) (hψ : ∀ q ∈ T, (1 / 2 : ℝ) < ψ q)
    (hsepS : ∀ q1 ∈ S, ∀ q2 ∈ S, |φ q1 - φ q2| < 1 → q1 = q2)
    (hsepT : ∀ q1 ∈ T, ∀ q2 ∈ T, |ψ q1 - ψ q2| < 1 → q1 = q2)
    (hint : ∀ q1 ∈ S, ∀ q2 ∈ T, ∃ z : ℤ, φ q1 + ψ q2 = z) :
    (∑ q ∈ S, 1 / (φ q) ^ 2) + ∑ q ∈ T, 1 / (ψ q) ^ 2 ≤ 6 := by
  have h5S := sum_inv_sq_half_ge S φ (fun q hq => (hφ q hq).le) hsepS
  have h5T := sum_inv_sq_half_ge T ψ (fun q hq => (hψ q hq).le) hsepT
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, Finset.sum_empty]; linarith
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp only [hT, Finset.sum_empty]; linarith
  obtain ⟨q0, hq0, hmin0⟩ := S.exists_min_image φ hS
  obtain ⟨q1, hq1, hmin1⟩ := T.exists_min_image ψ hT
  have hA := sum_inv_sq_le_first S φ (φ q0) (hφ q0 hq0) hmin0 hsepS
  have hB := sum_inv_sq_le_first T ψ (ψ q1) (hψ q1 hq1) hmin1 hsepT
  obtain ⟨z, hz⟩ := hint q0 hq0 q1 hq1
  have h1 : (1 : ℝ) < z := by rw [← hz]; linarith [hφ q0 hq0, hψ q1 hq1]
  have h2 : (2 : ℝ) ≤ z := by
    have : (1 : ℤ) < z := by exact_mod_cast h1
    have : (2 : ℤ) ≤ z := by omega
    exact_mod_cast this
  have := tailBound_pair6 (φ q0) (ψ q1) (hφ q0 hq0) (hψ q1 hq1) (by rw [hz]; exact h2)
  linarith

/-! ### Part 3: 2-mode closed form & pointwise bounds -/

/-! ### Part 4: Summing small & medium tails -/

theorem sum_range_inv_fourth (R : ℝ) (hR : 1 < R) (M : ℕ) :
    ∑ k ∈ range M, 1 / (R + k) ^ 4 ≤ 1 / (3 * (R - 1) ^ 3) - 1 / (3 * (R - 1 + M) ^ 3) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hx : 1 < R + M := by linarith
    have hstep : 1 / (R + M) ^ 4 ≤
        1 / (3 * (R - 1 + M) ^ 3) - 1 / (3 * (R - 1 + ((M + 1 : ℕ) : ℝ)) ^ 3) := by
      set x := R + M
      have hx1 : 0 < x - 1 := by linarith
      have hx0 : 0 < x := by linarith
      have hre : R - 1 + ((M + 1 : ℕ) : ℝ) = x := by push_cast; dsimp [x]; ring
      have hre2 : R - 1 + M = x - 1 := by dsimp [x]; ring
      rw [hre, hre2, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : (1 * (3 * x ^ 3) - 3 * (x - 1) ^ 3 * 1) * x ^ 4 -
          1 * (3 * (x - 1) ^ 3 * (3 * x ^ 3)) = 3 * x ^ 3 * (6 * x ^ 2 - 8 * x + 3) := by ring
      have hq : 0 < 6 * x ^ 2 - 8 * x + 3 := by nlinarith [sq_nonneg (x - 2 / 3)]
      have hpos : 0 < 3 * x ^ 3 * (6 * x ^ 2 - 8 * x + 3) := mul_pos (by positivity) hq
      linarith
    linarith

theorem sum_inv_fourth_ge (S : Finset ℕ) (φ : ℕ → ℝ) (R : ℝ) (hR : 3 / 2 < R)
    (hφ : ∀ a ∈ S, R ≤ φ a)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b) :
    ∑ a ∈ S, 1 / (φ a - 1 / 2) ^ 4 ≤ 1 / (3 * (R - 3 / 2) ^ 3) := by
  set g : ℕ → ℕ := fun a => ⌊φ a - R⌋₊
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    have h1 := Nat.floor_le (sub_nonneg.mpr (hφ a ha))
    have h2 := Nat.lt_floor_add_one (φ a - R)
    have h3 := Nat.floor_le (sub_nonneg.mpr (hφ b hb))
    have h4 := Nat.lt_floor_add_one (φ b - R)
    dsimp only [g] at hab; rw [hab] at h1 h2
    exact hsep a ha b hb (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h1 : ∑ a ∈ S, 1 / (φ a - 1 / 2) ^ 4 ≤ ∑ a ∈ S, 1 / ((R - 1 / 2) + g a) ^ 4 := by
    apply Finset.sum_le_sum; intro a ha
    have hfl : (g a : ℝ) ≤ φ a - R := Nat.floor_le (sub_nonneg.mpr (hφ a ha))
    have h0 : 0 < (R - 1 / 2) + g a := by linarith [Nat.cast_nonneg (α := ℝ) (g a)]
    exact one_div_le_one_div_of_le (pow_pos h0 4) (pow_le_pow_left₀ h0.le (by linarith) 4)
  have h2 : ∑ a ∈ S, 1 / ((R - 1 / 2) + g a) ^ 4 = ∑ k ∈ S.image g, 1 / ((R - 1 / 2) + k) ^ 4 := by
    rw [Finset.sum_image hinj]
  have h3 : ∑ k ∈ S.image g, 1 / ((R - 1 / 2) + k) ^ 4 ≤
      ∑ k ∈ range (S.sup g + 1), 1 / ((R - 1 / 2) + k) ^ 4 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup ha))
    · intro k _ _; positivity
  have h4 := sum_range_inv_fourth (R - 1 / 2) (by linarith) (S.sup g + 1)
  have h5 : 0 ≤ 1 / (3 * (R - 1 / 2 - 1 + ((S.sup g + 1 : ℕ) : ℝ)) ^ 3) := by
    have : (0 : ℝ) ≤ ((S.sup g + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 0 < R - 1 / 2 - 1 + ((S.sup g + 1 : ℕ) : ℝ) := by linarith
    positivity
  have hre : R - 1 / 2 - 1 = R - 3 / 2 := by ring
  rw [hre] at h4 h5
  linarith

theorem inv_sq_quarter_tele_key (a : ℝ) (ha : 0 < a) :
    1 / (3 * a ^ 3) - (1 / (a * (a + 1)) ^ 2 + 1 / (3 * (a + 1) ^ 3)) =
      1 / (3 * a ^ 3 * (a + 1) ^ 3) := by
  have hb : 0 < a + 1 := by linarith
  have h1 : (a * (a + 1)) ^ 2 ≠ 0 := by positivity
  have h2 : 3 * (a + 1) ^ 3 ≠ 0 := by positivity
  have h3 : 3 * a ^ 3 ≠ 0 := by positivity
  have h4 : 3 * a ^ 3 * (a + 1) ^ 3 ≠ 0 := by positivity
  rw [div_add_div _ _ h1 h2, div_sub_div _ _ h3 (mul_ne_zero h1 h2), div_eq_div_iff (mul_ne_zero h3 (mul_ne_zero h1 h2)) h4]
  ring

theorem inv_sq_quarter_tele (x : ℝ) (hx : 1 / 2 < x) :
    1 / (x ^ 2 - 1 / 4) ^ 2 + 1 / (3 * (x + 1 / 2) ^ 3) ≤ 1 / (3 * (x - 1 / 2) ^ 3) := by
  have ha : 0 < x - 1 / 2 := by linarith
  have e : x ^ 2 - 1 / 4 = (x - 1 / 2) * (x - 1 / 2 + 1) := by ring
  have e2 : x + 1 / 2 = x - 1 / 2 + 1 := by ring
  have hd := inv_sq_quarter_tele_key (x - 1 / 2) ha
  have hp : 0 ≤ 1 / (3 * (x - 1 / 2) ^ 3 * (x - 1 / 2 + 1) ^ 3) := by
    have : 0 < x - 1 / 2 + 1 := by linarith
    positivity
  rw [e, e2]; linarith

theorem sum_range_quarter_tele (R : ℝ) (hR : 1 / 2 < R) (K : ℕ) :
    ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 + 1 / (3 * (R - 1 / 2 + K) ^ 3) ≤
      1 / (3 * (R - 1 / 2) ^ 3) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := inv_sq_quarter_tele (R + n) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have e1 : R + (n : ℝ) + 1 / 2 = R - 1 / 2 + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have e2 : R + (n : ℝ) - 1 / 2 = R - 1 / 2 + (n : ℝ) := by ring
    rw [e1, e2] at h
    linarith

theorem sum_small_tail (S : Finset ℕ) (φ : ℕ → ℝ) (R : ℝ) (K : ℕ)
    (hR : 1 < R)
    (hφ : ∀ a ∈ S, R ≤ φ a ∧ φ a < R + K)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b) :
    ∑ a ∈ S, 1 / (φ a ^ 2 - 1 / 4) ^ 2 ≤ ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by
  set g : ℕ → ℕ := fun a => ⌊φ a - R⌋₊
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    have h1 := Nat.floor_le (sub_nonneg.mpr (hφ a ha).1)
    have h2 := Nat.lt_floor_add_one (φ a - R)
    have h3 := Nat.floor_le (sub_nonneg.mpr (hφ b hb).1)
    have h4 := Nat.lt_floor_add_one (φ b - R)
    dsimp only [g] at hab; rw [hab] at h1 h2
    exact hsep a ha b hb (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h1 : ∑ a ∈ S, 1 / (φ a ^ 2 - 1 / 4) ^ 2 ≤ ∑ a ∈ S, 1 / ((R + g a) ^ 2 - 1 / 4) ^ 2 := by
    apply Finset.sum_le_sum; intro a ha
    have hfl : (g a : ℝ) ≤ φ a - R := Nat.floor_le (sub_nonneg.mpr (hφ a ha).1)
    have h0 : 0 < R + g a := by linarith [Nat.cast_nonneg (α := ℝ) (g a)]
    have hpos : 0 < (R + g a) ^ 2 - 1 / 4 := by nlinarith
    have hle : (R + g a) ^ 2 - 1 / 4 ≤ φ a ^ 2 - 1 / 4 := by nlinarith
    exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)
  have h2 : ∑ a ∈ S, 1 / ((R + g a) ^ 2 - 1 / 4) ^ 2 =
      ∑ k ∈ S.image g, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by rw [Finset.sum_image hinj]
  have h3 : ∑ k ∈ S.image g, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 ≤
      ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      rw [mem_range]
      exact Nat.floor_lt (sub_nonneg.mpr (hφ a ha).1) |>.mpr (by linarith [(hφ a ha).2])
    · intro k _ _; positivity
  linarith

/-! ### Part 4b: Exact grid sum & 2-mode circular mass bound -/

theorem sum_small_exact (S : Finset ℕ) (φ g : ℕ → ℝ) (R : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (hφ : ∀ a ∈ S, R ≤ φ a ∧ φ a < R + K)
    (hgrid : ∀ a ∈ S, ∃ z : ℤ, φ a - R = (z : ℝ))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b)
    (hf0 : ∀ k ∈ range K, 0 ≤ f (R + k))
    (hg : ∀ a ∈ S, g a ≤ f (φ a)) :
    ∑ a ∈ S, g a ≤ ∑ k ∈ range K, f (R + k) := by
  set idx : ℕ → ℕ := fun a => ⌊φ a - R⌋₊
  have hEq : ∀ a ∈ S, φ a = R + (idx a : ℝ) := by
    intro a ha
    obtain ⟨z, hz⟩ := hgrid a ha
    have hz0 : (0 : ℤ) ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := by linarith [(hφ a ha).1]
      exact_mod_cast this
    have hfl : idx a = z.toNat := by
      dsimp only [idx]; rw [hz]
      have hz' : (z : ℝ) = ((z.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz0).symm
      rw [hz', Nat.floor_natCast]
    have hcast : ((idx a : ℕ) : ℝ) = (z : ℝ) := by rw [hfl]; exact_mod_cast Int.toNat_of_nonneg hz0
    linarith
  have hinj : Set.InjOn idx S := by
    intro a ha b hb hab
    have h1 := hEq a ha; have h2 := hEq b hb
    rw [hab] at h1
    exact hsep a ha b hb (by rw [h1, h2, sub_self, abs_zero]; norm_num)
  have h1 : ∑ a ∈ S, g a ≤ ∑ a ∈ S, f (R + (idx a : ℝ)) :=
    Finset.sum_le_sum (fun a ha => by rw [← hEq a ha]; exact hg a ha)
  have h2 : ∑ a ∈ S, f (R + (idx a : ℝ)) = ∑ k ∈ S.image idx, f (R + k) :=
    (Finset.sum_image (f := fun k : ℕ => f (R + (k : ℝ))) hinj).symm
  have h3 : ∑ k ∈ S.image idx, f (R + k) ≤ ∑ k ∈ range K, f (R + k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      rw [mem_range]
      exact (Nat.floor_lt (sub_nonneg.mpr (hφ a ha).1)).mpr (by linarith [(hφ a ha).2])
    · intro k hk _; exact hf0 k hk
  linarith

/-! ### Part 5: Rational small-sum evaluators and Left/Right axis box bounds -/

theorem cos_sq_eq_abs_round (c : ℝ) :
    Real.cos (Real.pi * c) ^ 2 = Real.cos (Real.pi * |c - round c|) ^ 2 := by
  have h1 : Real.pi * c = Real.pi * (c - round c) + (round c : ℝ) * Real.pi := by ring
  have hsq : ((-1 : ℝ) ^ round c) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [h1, Real.cos_add_int_mul_pi, mul_pow, hsq, one_mul]
  rcases le_or_gt 0 (c - round c) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, Real.cos_neg]


end
end ShorECDLP.Entrant.SineBounds
end

/-! ### Wave 8B: 5-neighbor zero-T readout (`Readout5`) -/
section
namespace ShorECDLP.Entrant.Readout5
open Quantum ShorECDLP.Challenge ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000


theorem positive_word_mod_gen (w b i : Nat) :
    (i + b) % 2 ^ w = ((((b : Nat) : ℤ) + (i : ℤ)) % (2 ^ w : Nat)).toNat := by
  simp only [← Int.natCast_add, ← Int.natCast_mod, Int.toNat_natCast, Nat.add_comm]

theorem negative_word_mod_gen (w b i : Nat) (hb : b < 2 ^ w) :
    2 ^ w - 1 - (i + (2 ^ w - 1 - b)) % 2 ^ w =
      ((((b : Nat) : ℤ) - (i : ℤ)) % (2 ^ w : Nat)).toNat := by
  set N := 2 ^ w
  have hN : 0 < N := pow_pos (by decide) w
  set r := (i + (N - 1 - b)) % N
  have hr : r < N := Nat.mod_lt _ hN
  have hdiv : N * ((i + (N - 1 - b)) / N) + r = i + (N - 1 - b) := Nat.div_add_mod _ _
  have hdivZ : (N : ℤ) * (((i + (N - 1 - b)) / N : Nat) : ℤ) + (r : ℤ) =
      (i : ℤ) + ((N - 1 - b : Nat) : ℤ) := by exact_mod_cast hdiv
  have hnb : ((N - 1 - b : Nat) : ℤ) = (N : ℤ) - 1 - (b : ℤ) := by omega
  have hnr : ((N - 1 - r : Nat) : ℤ) = (N : ℤ) - 1 - (r : ℤ) := by omega
  have hmod : ((b : ℤ) - (i : ℤ)) % (N : ℤ) = ((N - 1 - r : Nat) : ℤ) := by
    have hsub : (b : ℤ) - (i : ℤ) =
        ((N - 1 - r : Nat) : ℤ) + (N : ℤ) * (-(((i + (N - 1 - b)) / N : Nat) : ℤ)) := by
      linarith
    rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod, Int.toNat_natCast]

end
end ShorECDLP.Entrant.Readout5
end

/-! ### Wave 8B: 13-trial `(L = 256, R = 206)` sine recovery lower bound (`≥ 9926 / 10000`) -/
section
namespace ShorECDLP.Entrant.SineBounds
open Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open ShorECDLP.Entrant.SineCircuit ShorECDLP.Entrant.WindowMassSharpProof
open ShorECDLP.Entrant.NeighborReadout ShorECDLP.Entrant.SinAverage261
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding ShorECDLP.Quantum.PhaseEstimation
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 300
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

def neighborWord (m b : ℕ) (j : ℤ) : ℕ := ((((b : ℤ) + j) % (2 ^ m : ℕ))).toNat

theorem nearestNumerator_reducedPeak_256 (k : Fin order) :
    ShorECDLP.Challenge.nearestNumerator order 256 (reducedPeak order 256 k).val = k.val := by
  have hord_lt : order < 2 ^ 256 := by norm_num [order]
  have hord_pos : 0 < order := order_prime.pos
  have hk_lt : k.val < order := k.isLt
  have hraw_lt : reducedPeakRaw order 256 k < 2 ^ 256 := by
    unfold reducedPeakRaw
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have : k.val + 1 ≤ order := hk_lt
    nlinarith
  have hval : (reducedPeak order 256 k).val = reducedPeakRaw order 256 k := by
    simp only [reducedPeak, Nat.mod_eq_of_lt hraw_lt]
  rw [hval]
  set m := reducedPeakRaw order 256 k
  have h1 : 2 * order * m ≤ 2 * 2 ^ 256 * k.val + order := by
    have h := Nat.div_mul_le_self (2 * 2 ^ 256 * k.val + order) (2 * order)
    dsimp only [m, reducedPeakRaw]
    linarith
  have h2 : 2 * 2 ^ 256 * k.val + order < 2 * order * (m + 1) := by
    have h := Nat.lt_mul_div_succ (2 * 2 ^ 256 * k.val + order) (by omega : 0 < 2 * order)
    dsimp only [m, reducedPeakRaw]
    linarith
  unfold ShorECDLP.Challenge.nearestNumerator
  have hNpos : 0 < 2 * 2 ^ 256 := by positivity
  have hlo : 2 * 2 ^ 256 * k.val ≤ 2 * order * m + 2 ^ 256 := by linarith
  have hhi : 2 * order * m + 2 ^ 256 < 2 * 2 ^ 256 * (k.val + 1) := by linarith
  have hd1 : k.val ≤ (2 * order * m + 2 ^ 256) / (2 * 2 ^ 256) :=
    (Nat.le_div_iff_mul_le hNpos).mpr (by linarith)
  have hd2 : (2 * order * m + 2 ^ 256) / (2 * 2 ^ 256) < k.val + 1 :=
    (Nat.div_lt_iff_lt_mul hNpos).mpr (by linarith)
  omega

end
end ShorECDLP.Entrant.SineBounds
end
