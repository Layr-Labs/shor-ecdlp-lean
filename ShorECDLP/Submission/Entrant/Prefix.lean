import ShorECDLP.Submission.Entrant.MainA
import ShorECDLP.Submission.Entrant.MainB
import ShorECDLP.Submission.Entrant.StackBase

namespace ShorECDLP.Entrant.SinAverage261
open Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open ShorECDLP.Entrant.WindowMassSharpProof ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Entrant.RoundedReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding
open ShorECDLP.Quantum.PhaseEstimation
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 300


theorem sin_pi_mul_ge_sharp (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2^20) :
    (3141591 / 1000000 : ℝ) * u ≤ Real.sin (Real.pi * u) := by
  have hpL : (3141592 : ℝ) / 1000000 < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    linarith
  have hpU : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hpu0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
  have hpu : Real.pi * u ≤ 4 * u := mul_le_mul_of_nonneg_right hpU hu0
  have hu2 : u ^ 2 ≤ (1 / 2^20 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have hu3 : u ^ 3 ≤ u / 2^40 := by
    have h := mul_le_mul_of_nonneg_left hu2 hu0
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ u * (1 / 2^20 : ℝ) ^ 2 := h
      _ = u / 2^40 := by ring
  have hcube : (Real.pi * u) ^ 3 ≤ 64 * (u / 2^40) := by
    calc (Real.pi * u) ^ 3 ≤ (4 * u) ^ 3 := pow_le_pow_left₀ hpu0 hpu 3
      _ = 64 * u ^ 3 := by ring
      _ ≤ 64 * (u / 2^40) := mul_le_mul_of_nonneg_left hu3 (by norm_num)
  have hs := sin_ge_cubic (Real.pi * u) hpu0
  have hp := mul_le_mul_of_nonneg_right hpL.le hu0
  linarith




/-- Telescoping with `1/x² ≤ 1/(x − 1/2) − 1/(x + 1/2)`. -/
def tailBound (R : ℝ) := 1 / R^2 + 1 / (R+1/2)

theorem sum_range_inv_sq_le_half (R : ℝ) (hR : 1/2 < R) (M : ℕ) :
    ∑ k ∈ range M, 1 / (R + k) ^ 2 ≤ 1 / (R - 1/2) - 1 / (R - 1/2 + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h1 : 0 < R - 1/2 + M := by linarith
    have h2 : 0 < R + M := by linarith
    have h3 : 0 < R + 1/2 + M := by linarith
    have hstep : 1 / (R + M) ^ 2 ≤
        1 / (R - 1/2 + M) - 1 / (R - 1/2 + ((M + 1 : ℕ) : ℝ)) := by
      push_cast
      rw [show R - 1/2 + (M + 1) = R + 1/2 + M by ring]
      rw [div_sub_div _ _ h1.ne' h3.ne', div_le_div_iff₀ (pow_pos h2 2) (mul_pos h1 h3)]
      nlinarith
    linarith

theorem sum_range_inv_sq_le_first (R : ℝ) (hR : 1/2 < R) (M : ℕ) :
    ∑ k ∈ range M, 1 / (R + k) ^ 2 ≤ tailBound R := by
  cases M with
  | zero => simp only [range_zero, sum_empty]; unfold tailBound; positivity
  | succ M =>
    rw [sum_range_succ']
    have h := sum_range_inv_sq_le_half (R+1) (by linarith) M
    have hn : 0 ≤ 1 / (R+1-1/2+(M:ℝ)) := by
      apply one_div_nonneg.mpr
      have hm : (0:ℝ) ≤ M := Nat.cast_nonneg _
      linarith
    have he : (∑ k ∈ range M, 1 / (R + (k+1:ℕ))^2) =
        ∑ k ∈ range M, 1 / ((R+1)+k)^2 := by
      apply sum_congr rfl
      intro k hk
      push_cast
      ring_nf
    rw [he]
    unfold tailBound
    have he2 : R+1-1/2 = R+1/2 := by ring
    rw [he2] at h hn
    simp only [Nat.cast_zero, add_zero]
    linarith

theorem sum_inv_sq_le_first (S : Finset ℕ) (φ : ℕ → ℝ) (R : ℝ) (hR : 1/2 < R)
    (hφ : ∀ a ∈ S, R ≤ φ a)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b) :
    ∑ a ∈ S, 1 / (φ a) ^ 2 ≤ tailBound R := by
  set g : ℕ → ℕ := fun a => ⌊φ a - R⌋₊ with hg
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    have h1 := Nat.floor_le (sub_nonneg.mpr (hφ a ha))
    have h2 := Nat.lt_floor_add_one (φ a - R)
    have h3 := Nat.floor_le (sub_nonneg.mpr (hφ b hb))
    have h4 := Nat.lt_floor_add_one (φ b - R)
    simp only [hg] at hab
    rw [hab] at h1 h2
    apply hsep a ha b hb
    rw [abs_lt]; constructor <;> linarith
  have step1 : ∑ a ∈ S, 1 / (φ a) ^ 2 ≤ ∑ a ∈ S, 1 / (R + g a) ^ 2 := by
    apply sum_le_sum
    intro a ha
    have h1 : (g a : ℝ) ≤ φ a - R := Nat.floor_le (sub_nonneg.mpr (hφ a ha))
    have h0 : (0 : ℝ) ≤ g a := Nat.cast_nonneg _
    have h2 : 0 < R + g a := by linarith
    apply one_div_le_one_div_of_le (pow_pos h2 2)
    nlinarith
  have step2 : ∑ a ∈ S, 1 / (R + g a) ^ 2 = ∑ k ∈ S.image g, 1 / (R + k) ^ 2 := by
    rw [sum_image hinj]
  have step3 : ∑ k ∈ S.image g, 1 / (R + k) ^ 2 ≤
      ∑ k ∈ range (S.sup g + 1), 1 / (R + k) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [mem_image] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      rw [mem_range]
      exact Nat.lt_succ_of_le (le_sup ha)
    · intro k _ _
      positivity
  have h4 := sum_range_inv_sq_le_first R hR (S.sup g + 1)
  have h5 : 0 ≤ 1 / (R - 1/2 + ((S.sup g + 1 : ℕ) : ℝ)) := by
    have : (0 : ℝ) ≤ ((S.sup g + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact one_div_nonneg.mpr (by linarith)
  linarith


end
end ShorECDLP.Entrant.SinAverage261

namespace ShorECDLP.Entrant.Readout56
open Quantum ShorECDLP.Challenge ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem append_t_zero {n a b c : Nat} (p : Straight n a b) (q : Straight n b c)
    (read : ConstantBit n→Bool)
    (hp : ∀h, (p.instantiate read h).tCount=0)
    (hq : ∀h, (q.instantiate read h).tCount=0) (history : Fin a→Bool) :
    ((p.append q).instantiate read history).tCount=0 := by
  apply Nat.eq_zero_of_le_zero
  have h:=outer_append_t_le p q read history 0 (fun h=>le_of_eq (hq h))
  simpa only [hp,Nat.add_zero] using h


end
end ShorECDLP.Entrant.Readout56

namespace ShorECDLP.Entrant.ApproximatePhase34
open Quantum Challenge AndGadget RoundedReadout NeighborReadout
open Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
theorem residue_addStep {n start : Nat} (carry bit : Fin start) :
    residue (addStep (n:=n) carry bit) = 0 := rfl

theorem residue_addWord {n : Nat} (start : Nat) (carry : Fin start) (bits : List (Fin start)) :
    residue (addWord (n:=n) start carry bits) = 0 := by
  match bits with
  | [] => simp [addWord, complementWord, residue]
  | bit::bits =>
    simp only [addWord, residue_cast, residue_append, residue_addStep, Nat.zero_add]
    exact residue_addWord _ _ _
termination_by bits.length

theorem residue_complementWord {n : Nat} (start : Nat) (carry : Fin start) (bits : List (Fin start)) :
    residue (complementWord (n:=n) start carry bits) = 0 := by
  match bits with
  | [] => simp [addWord, complementWord, residue]
  | bit::bits =>
    simp only [complementWord, residue_cast, residue_append, residue_addStep, Nat.zero_add]
    exact residue_complementWord _ _ _
termination_by bits.length

theorem residue_increment (n : Nat) {start width : Nat} (c : WordCursor start width) :
    residue (incrementStep n c) = 0 := by
  simp [incrementStep, residue_cast, residue_addWord]

theorem residue_complement (n : Nat) {start width : Nat} (c : WordCursor start width) :
    residue (complementStep n c) = 0 := by
  simp [complementStep, residue_cast, residue_complementWord]

theorem residue_positive (n : Nat) (steps start width : Nat) (c : WordCursor start width) :
    residue (positiveWords n steps start width c) = 0 := by
  induction steps generalizing start with
  | zero => simp [positiveWords, residue_cast, residue]
  | succ steps ih => simp [positiveWords, residue_cast, residue_append, residue_increment, ih]

theorem residue_negative (n : Nat) (steps start width : Nat) (c : WordCursor start width) :
    residue (negativeWords n steps start width c) = 0 := by
  induction steps generalizing start with
  | zero => simp [negativeWords, residue_cast, residue]
  | succ steps ih => simp [negativeWords, negativeStep, residue_cast, residue_append,
      residue_increment, residue_complement, ih]

end
end ShorECDLP.Entrant.ApproximatePhase34

namespace ShorECDLP.Entrant.WeightedPhase28
open Quantum Challenge AndGadget Paper2607_13816 Paper2607_13816.ChallengeMigration
open ApproximatePhase34
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
def charge : Gate → ℝ
  | .P _ k _ => if 27 < k then (6283186/1000000:ℝ)/ (2:ℝ)^(k+1) else 0
  | _ => 0

theorem charge_nonneg (g : Gate) : 0 ≤ charge g := by
  cases g <;> simp only [charge] <;> positivity

theorem charge_false (g : Gate) (h : largePhase 27 g = false) : charge g = 0 := by
  cases g <;> simp_all [largePhase,charge]

def errorCost {n s e} : Straight n s e → ℝ
  | .done => 0
  | .gate (.literal g) p => charge g + errorCost p
  | .gate (.whenBit _ _ g) p => charge g + errorCost p
  | .recordGate _ _ g p => charge g + errorCost p
  | .measure _ p => errorCost p

theorem centered_smul_mass (c : ℂ) (phi : State) :
    normSq (c • phi) = Complex.normSq c * normSq phi := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

theorem centered_coeff_error (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ)) - 1) ≤ x^2 := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)
  rw [Complex.normSq_eq_norm_sq]
  have h1 := norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1)
  have h2 := norm_nonneg x
  have h3 := mul_nonneg (sub_nonneg.mpr h) (add_nonneg h2 h1)
  simpa only [Real.norm_eq_abs, sq_abs] using
    (show ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖^2 ≤ ‖x‖^2 by nlinarith)

theorem phase_centered_mass (dir : PhaseDir) (k : Nat) (t : Wire) (psi : State) :
    normSq (Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ)) • applyGate (.P dir k t) psi - psi) ≤
      (phaseAngle dir k/2)^2 * normSq psi := by
  classical
  have hc : Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ)) * phaseCoeff dir k =
      Complex.exp (Complex.I * ((phaseAngle dir k/2 : ℝ) : ℂ)) := by
    unfold phaseCoeff
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have happ : applyGate (.P dir k t) psi =
      psi + (phaseCoeff dir k - 1) • psi.filter (fun s => s t = true) := by
    rw [← phase_difference dir k t psi]
    abel
  let a : BasisState → ℂ := fun s =>
    if s t = true then Complex.exp (Complex.I * ((phaseAngle dir k/2 : ℝ) : ℂ)) - 1
    else Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ)) - 1
  have hpt : ∀ s, (Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ)) •
      applyGate (.P dir k t) psi - psi) s = a s * psi s := by
    intro s
    rw [happ]
    by_cases hs : s t = true
    · simp only [a, hs, if_true, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.filter_apply]
      rw [← hc]
      ring
    · simp only [a, hs, Bool.false_eq_true, if_false, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.filter_apply]
      ring
  have ha : ∀ s, Complex.normSq (a s) ≤ (phaseAngle dir k/2)^2 := by
    intro s
    by_cases hs : s t = true
    · simpa only [a, hs, if_true] using centered_coeff_error (phaseAngle dir k/2)
    · simpa only [a, hs, Bool.false_eq_true, if_false, neg_sq] using centered_coeff_error (-(phaseAngle dir k/2))
  have hsub : (Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ)) •
      applyGate (.P dir k t) psi - psi).support ⊆ psi.support := by
    intro s hs
    rw [Finsupp.mem_support_iff] at hs ⊢
    intro hz
    apply hs
    rw [hpt s, hz, mul_zero]
  rw [mass_on _ psi.support hsub, mass_sum psi, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [hpt s, Complex.normSq_mul]
  exact mul_le_mul_of_nonneg_right (ha s) (Complex.normSq_nonneg _)

def unit : ℝ := (6283186/1000000:ℝ)/(2:ℝ)^28
end
end ShorECDLP.Entrant.WeightedPhase28

section
open ShorECDLP.Entrant.ApproximatePhase34
open ShorECDLP.Entrant.ConditionalCatalyst
open ShorECDLP.Entrant.AndGadget
open ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Quantum
set_option autoImplicit false
def trimN {n s e} (N : Nat) : Straight n s e → Straight n s e
  | .done => .done
  | .gate (.literal g) p =>
      if largePhase 27 g then trimN N p
      else if decide (N > 0) && largePhase 26 g then trimN (N - 1) p
      else .gate (.literal g) (trimN N p)
  | .gate (.whenBit r v g) p =>
      if largePhase 27 g then trimN N p
      else if decide (N > 0) && largePhase 26 g then trimN (N - 1) p
      else .gate (.whenBit r v g) (trimN N p)
  | .recordGate i v g p =>
      if largePhase 27 g then trimN N p
      else if decide (N > 0) && largePhase 26 g then trimN (N - 1) p
      else .recordGate i v g (trimN N p)
  | .measure w p => .measure w (trimN N p)


end
