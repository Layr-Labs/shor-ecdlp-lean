import ShorECDLP.Submission.Entrant.MainBase
import ShorECDLP.Submission.Entrant.Schedule27Core
import ShorECDLP.Submission.Entrant.SuperCodec

set_option Elab.async false

namespace ShorECDLP.Entrant.Schedule27
open Classical Quantum Challenge Secp256k1 AndGadget WEXCredit ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution Width16Schedule Width16Schedule.Specialization Width16Actual RoundedReadout
open SineCircuit SineBounds Readout7 Window3Pi32 Window3Pi32Bridge Trim18 Schedule26Bridge CatAxis ApproxCat LocalFour
open ShorECDLP.Entrant.YBlinding ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.LowQPeripherals ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.R0Blinding
open ShorECDLP.Entrant.BadStackOdd460 ShorECDLP.Entrant.CoinApproxCat ShorECDLP.Entrant.SignWrappedBody
open scoped Classical
noncomputable section

attribute [local instance 10] Classical.propDecidable

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-! ## Section 1. 27-Window Schedule (`14×17 + 18 = 256` left, `9×17 + 3×18 = 207` right) & Specialization -/

inductive Digit27 where
  | left17 (j : Fin 14)
  | left18
  | right17 (j : Fin 9)
  | right18 (j : Fin 3)
  deriving DecidableEq

def Digit27.k : Digit27 → Nat
  | .left17 _ => 16
  | .left18 => 17
  | .right17 _ => 16
  | .right18 _ => 17

theorem Digit27.hk (d : Digit27) : d.k = 16 ∨ d.k = 17 := by
  cases d <;> simp [Digit27.k]

def Digit27.width (d : Digit27) : Nat := d.k + 1

def Digit27.tBound (d : Digit27) : Nat :=
  if d.k = 16 then 4958552 else 5396520

def Digit27.exponent : Digit27 → Nat
  | .left17 j => 239 - 17 * j.val
  | .left18 => 0
  | .right17 j => 190 - 17 * j.val
  | .right18 j => 36 - 18 * j.val

def Digit27.base (Q : Point) : Digit27 → Point
  | .left17 _ => G
  | .left18 => G
  | .right17 _ => Q
  | .right18 _ => Q

theorem Digit27.width_ge1 (d : Digit27) : 1 ≤ d.width := by
  cases d <;> simp [Digit27.width, Digit27.k]

def leftHeadDigit27 : Digit27 := .left17 ⟨0, by decide⟩
def leftTailDigits27 : List Digit27 :=
  List.ofFn (fun j : Fin 13 => Digit27.left17 ⟨j.val + 1, by omega⟩) ++ [.left18]
def leftDigits27 : List Digit27 := leftHeadDigit27 :: leftTailDigits27

def rightHeadDigit27 : Digit27 := .right17 ⟨0, by decide⟩
def rightTailDigits27 : List Digit27 :=
  List.ofFn (fun j : Fin 8 => Digit27.right17 ⟨j.val + 1, by omega⟩) ++ List.ofFn Digit27.right18
def rightDigits27 : List Digit27 := rightHeadDigit27 :: rightTailDigits27

def signedCoefficients27 (w : Digit27) (a : Nat) : PointCoeff :=
  match w with
  | .left17 _ => coefficients (oddScalar w.exponent a) 0
  | .left18 => coefficients (oddScalar w.exponent a) 0
  | .right17 _ => coefficients 0 (oddScalar w.exponent a)
  | .right18 _ => coefficients 0 (oddScalar w.exponent a)

/-- Total raw coefficient rows: `14*65536 + 131072 = 1,048,576` left + `9*65536 + 3*131072 = 983,040` right = `2,031,616`. -/
def coefficientAt27 (i : Fin 2031616) : PointCoeff :=
  if h0 : i.val < 917504 then
    signedCoefficients27 (.left17 ⟨i.val / 65536, by omega⟩) (i.val % 65536)
  else if h1 : i.val < 1048576 then
    signedCoefficients27 .left18 (i.val - 917504)
  else if h2 : i.val < 1638400 then
    signedCoefficients27 (.right17 ⟨(i.val - 1048576) / 65536, by omega⟩) ((i.val - 1048576) % 65536)
  else
    signedCoefficients27 (.right18 ⟨(i.val - 1638400) / 131072, by omega⟩) ((i.val - 1638400) % 131072)

def row27 : (d : Digit27) → Fin (2 ^ d.k) → Fin 2031616
  | .left17 j, a => ⟨j.val * 65536 + a.val, by have := j.isLt; have := a.isLt; dsimp only [Digit27.k] at *; omega⟩
  | .left18, a => ⟨917504 + a.val, by have := a.isLt; dsimp only [Digit27.k] at *; omega⟩
  | .right17 j, a => ⟨1048576 + j.val * 65536 + a.val, by have := j.isLt; have := a.isLt; dsimp only [Digit27.k] at *; omega⟩
  | .right18 j, a => ⟨1638400 + j.val * 131072 + a.val, by have := j.isLt; have := a.isLt; dsimp only [Digit27.k] at *; omega⟩

theorem coefficientAt27_row (w : Digit27) (a : Fin (2 ^ w.k)) :
    coefficientAt27 (row27 w a) = signedCoefficients27 w a.val := by
  cases w with
  | left17 j =>
    have hjlt := j.isLt; have halt : a.val < 65536 := a.isLt
    have h0 : (row27 (.left17 j) a).val < 917504 := by simp only [row27]; omega
    have hj : (row27 (.left17 j) a).val / 65536 = j.val := by simp only [row27]; omega
    have ha : (row27 (.left17 j) a).val % 65536 = a.val := by simp only [row27]; omega
    simp [coefficientAt27, h0, hj, ha, signedCoefficients27, Digit27.exponent]
  | left18 =>
    have halt : a.val < 131072 := a.isLt
    have h0 : ¬ (row27 .left18 a).val < 917504 := by simp only [row27]; omega
    have h1 : (row27 .left18 a).val < 1048576 := by simp only [row27]; omega
    have ha : (row27 .left18 a).val - 917504 = a.val := by simp only [row27]; omega
    simp [coefficientAt27, h0, h1, ha, signedCoefficients27, Digit27.exponent]
  | right17 j =>
    have hjlt := j.isLt; have halt : a.val < 65536 := a.isLt
    have h0 : ¬ (row27 (.right17 j) a).val < 917504 := by simp only [row27]; omega
    have h1 : ¬ (row27 (.right17 j) a).val < 1048576 := by simp only [row27]; omega
    have h2 : (row27 (.right17 j) a).val < 1638400 := by simp only [row27]; omega
    have hj : ((row27 (.right17 j) a).val - 1048576) / 65536 = j.val := by simp only [row27]; omega
    have ha : ((row27 (.right17 j) a).val - 1048576) % 65536 = a.val := by simp only [row27]; omega
    simp [coefficientAt27, h0, h1, h2, hj, ha, signedCoefficients27, Digit27.exponent]
  | right18 j =>
    have hjlt := j.isLt; have halt : a.val < 131072 := a.isLt
    have h0 : ¬ (row27 (.right18 j) a).val < 917504 := by simp only [row27]; omega
    have h1 : ¬ (row27 (.right18 j) a).val < 1048576 := by simp only [row27]; omega
    have h2 : ¬ (row27 (.right18 j) a).val < 1638400 := by simp only [row27]; omega
    have hj : ((row27 (.right18 j) a).val - 1638400) / 131072 = j.val := by simp only [row27]; omega
    have ha : ((row27 (.right18 j) a).val - 1638400) % 131072 = a.val := by simp only [row27]; omega
    simp [coefficientAt27, h0, h1, h2, hj, ha, signedCoefficients27, Digit27.exponent]

def positivePoint27 (Q : Point) (w : Digit27) (a : Nat) : Point :=
  oddScalar w.exponent a • w.base Q

theorem signedCoefficients27_point (Q : Point) (hQ : order • Q = 0) (w : Digit27) (a : Nat) :
    constantPoint Q (signedCoefficients27 w a) = positivePoint27 Q w a := by
  cases w <;> simp [signedCoefficients27, coefficients_point _ _ Q hQ, positivePoint27, Digit27.base]

theorem positivePoint27_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : Digit27) (a : Nat) (ha : a < 2 ^ w.k) : positivePoint27 Q w a ≠ 0 := by
  have hp : w.base Q ≠ 0 := by cases w <;> [exact G_ne_zero; exact G_ne_zero; exact hn; exact hn]
  have hr : order • w.base Q = 0 := by
    cases w <;> [exact generator_nsmul_eq_zero; exact generator_nsmul_eq_zero; exact hQ; exact hQ]
  have hpow : 2 ^ w.k ≤ 131072 := by cases w <;> dsimp only [Digit27.k] <;> decide
  have hl : 262143 < order := by norm_num [order]
  exact Width16Schedule.odd_scalar_ne_zero (w.base Q) hr hp w.exponent a (by omega)

def wideCoeffs27 (d : Digit27) : Fin (2 ^ d.k) → PointCoeff := fun a => signedCoefficients27 d a.val

theorem wideCoeffs27_eq_row (d : Digit27) (a : Fin (2 ^ d.k)) :
    coefficientAt27 (row27 d a) = wideCoeffs27 d a :=
  coefficientAt27_row d a

theorem wide27_nonzero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27)
    (a : Fin (2 ^ d.k)) : constantPoint Q (wideCoeffs27 d a) ≠ 0 := by
  rw [wideCoeffs27, signedCoefficients27_point Q hQ]
  exact positivePoint27_ne_zero Q hQ hn d a.val a.isLt

/-- Zero-dummy-row specialization table retaining exactly the `983,040 = officialLimits.coefficientRows` `Q`-rows.
    Bit `1` of `.infinity` is unconditionally `false` on any point, serving as a zero-overhead sentinel. -/
@[irreducible] def retainedAt27 (i : Fin 983040) : PointCoeff :=
  coefficientAt27 ⟨1048576 + i.val, by omega⟩

def sentinel27 : ConstantBit 983040 := ⟨⟨0, by decide +kernel⟩, .infinity, ⟨1, by decide +kernel⟩⟩

def classify27 (r : ConstantBit 2031616) : Bool ⊕ ConstantBit 983040 :=
  if h : r.point.val < 1048576 then .inl (readConstant coefficientAt27 (0 : Point) r)
  else .inr ⟨⟨r.point.val - 1048576, by have := r.point.isLt; omega⟩, r.field, r.bit⟩

theorem fixed27_b_zero (i : Fin 2031616) (hhi : i.val < 1048576) :
    (coefficientAt27 i).b.val = 0 := by
  unfold coefficientAt27
  split_ifs <;> simp [signedCoefficients27, coefficients]

theorem sentinel27_false (Q : Point) : readConstant retainedAt27 Q sentinel27 = false := by
  simp only [sentinel27, readConstant, fieldValue]
  split_ifs <;> rfl

theorem retained27_agree (Q : Point) (r : ConstantBit 2031616) :
    readConstant coefficientAt27 Q r = (classify27 r).elim id (readConstant retainedAt27 Q) := by
  unfold classify27
  split
  next h =>
    simp only [Sum.elim_inl, id_eq]
    exact generator_only_readConstant coefficientAt27 r (fixed27_b_zero _ h) Q 0
  next h =>
    simp only [Sum.elim_inr, readConstant]
    have he : 1048576 + (r.point.val - 1048576) = r.point.val := by omega
    simp only [retainedAt27, he]

def rawLimits27 : Limits := { officialLimits with coefficientRows := 2031616 }

def specializeProgram27 {s e : Nat} (p : Straight 2031616 s e) : Straight 983040 s e :=
  specialize classify27 sentinel27 p

def specializeEntry27 (e : StraightEntry)
    (he : e.coefficients = List.ofFn coefficientAt27) : StraightEntry :=
  Single.fixedEntry retainedAt27
    (specializeProgram27 (Width16Schedule.canonicalProgram coefficientAt27 e he))

theorem specializeEntry27_certificate (e : StraightEntry)
    (he : e.coefficients = List.ofFn coefficientAt27)
    (layout : DecodeLayout) (bounds : Bounds) (h : Certificate rawLimits27 layout e bounds) :
    Certificate officialLimits layout (specializeEntry27 e he) bounds := by
  have hc := Width16Schedule.canonical_certificate coefficientAt27 e he rawLimits27 layout bounds h
  exact Width16Schedule.fixed_specialize_certificate coefficientAt27 retainedAt27 classify27 sentinel27
    sentinel27_false retained27_agree (Width16Schedule.canonicalProgram coefficientAt27 e he)
    officialLimits layout bounds hc (by change 983040 ≤ 983040; omega)

/-! ## Section 2. Physical Windows, Program (`Q = 1,342`, `T = 148,806,902`), and Readout -/

attribute [local irreducible] resetProgram Readout7.suffix7
  CatAxis.axisCat ConditionalCatalyst.compile AndGadget.added AndGadget.residue fourierOutcomes
  r0Prepare r0Compute r0TotalLen r0ComputeLen r0OutX r0OutY
  signedBodyCore1355 signedBodyDet1355 bodyCoreLen bodyDetLen

def top14Bank : List Wire := (bankW 16).drop 3

theorem top14Bank_length : top14Bank.length = 14 := by decide
theorem top14Bank_nodup : top14Bank.Nodup := by decide
theorem top14Bank_sub_bank : top14Bank ⊆ bankW 16 := List.drop_subset 3 (bankW 16)
theorem top14Bank_sub_range : top14Bank ⊆ List.range 1322 :=
  top14Bank_sub_bank.trans (bankW_sub_support1342 (.inl rfl))

def resetWires1355 : List Wire := [0, 1]

private theorem resetWires1355_nodup : resetWires1355.Nodup := by decide
private theorem resetWires1355_sub_range : resetWires1355 ⊆ List.range 1322 := by decide

theorem bankW_not_point {k : Nat} (hk : k = 16 ∨ k = 17) : ∀ v ∈ bankW k, v ∉ pointLogicalWires := by
  intro v hv hp
  rw [bankW, List.mem_range'_1] at hv
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
    List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h
  · rcases hk with rfl | rfl <;> omega
  · rcases hk with rfl | rfl <;> omega
  · subst h; rcases hk with rfl | rfl <;> omega

private theorem wire1_not_point : (1 : Wire) ∉ pointLogicalWires := by
  intro hm
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
    List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h
  · omega
  · omega
  · exact absurd h (by decide)

private theorem ybCl0_val : ybCl0 = 1044 := by decide

private theorem ybCl0_not_point : ybCl0 ∉ pointLogicalWires := by
  rw [ybCl0_val]
  intro hm
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
    List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h
  · omega
  · omega
  · exact absurd h (by decide)

private theorem ybCl0_not_bankW {k : Nat} (hk : k = 16 ∨ k = 17) : ybCl0 ∉ bankW k := by
  rw [ybCl0_val, bankW, List.mem_range'_1]
  rcases hk with rfl | rfl <;> omega

private theorem ybCl0_ne_yWire : ybCl0 ≠ (1 : Wire) := by
  rw [ybCl0_val]; decide

def c16 : Nat := Classical.choose (⟨bodyCoreLen 16 (.inl rfl), rfl⟩ : ∃ m, m = bodyCoreLen 16 (.inl rfl))
theorem c16_eq : c16 = bodyCoreLen 16 (.inl rfl) :=
  Classical.choose_spec (⟨bodyCoreLen 16 (.inl rfl), rfl⟩ : ∃ m, m = bodyCoreLen 16 (.inl rfl))

def c17 : Nat := Classical.choose (⟨bodyCoreLen 17 (.inr rfl), rfl⟩ : ∃ m, m = bodyCoreLen 17 (.inr rfl))
theorem c17_eq : c17 = bodyCoreLen 17 (.inr rfl) :=
  Classical.choose_spec (⟨bodyCoreLen 17 (.inr rfl), rfl⟩ : ∃ m, m = bodyCoreLen 17 (.inr rfl))

def bodyCount27 (d : Digit27) : Nat := if d.k = 16 then c16 else c17

theorem bodyCount27_eq (d : Digit27) : bodyCount27 d = bodyCoreLen d.k d.hk := by
  cases d <;> simp [bodyCount27, Digit27.k, c16_eq, c17_eq]

def bodyCatWin27 (d : Digit27) : Window 2031616 :=
  ⟨(bankW d.k).reverse, bodyCount27 d,
    fun start => castFinish (congrArg (start + ·) (bodyCount27_eq d).symm)
      (reindexStraight (row27 d) (signedBodyCore1355 d.k d.hk start))⟩

def leftHeadCatWin27 : Window 2031616 :=
  ⟨(bankW 16).reverse, c16,
    fun start => (ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus3Pi32 top14Bank))).append
      ((bodyCatWin27 leftHeadDigit27).program start)⟩

def rightHeadCatWin27 : Window 2031616 :=
  ⟨(bankW 16).reverse, c16,
    fun start => (ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus3Pi32 top14Bank))).append
      ((bodyCatWin27 rightHeadDigit27).program start)⟩

def leftWins27Cat : List (Window 2031616) := leftHeadCatWin27 :: leftTailDigits27.map bodyCatWin27
def rightWins27Cat : List (Window 2031616) := rightHeadCatWin27 :: rightTailDigits27.map bodyCatWin27

theorem c16_le : c16 ≤ 40000000 := c16_eq ▸ bodyCoreLen_le 16 (.inl rfl)
theorem c17_le : c17 ≤ 40000000 := c17_eq ▸ bodyCoreLen_le 17 (.inr rfl)

def leftMeta27Cat : List (Nat × Nat) :=
  List.replicate 14 (c16, 17) ++ [(c17, 18)]

def rightMeta27Cat : List (Nat × Nat) :=
  List.replicate 9 (c16, 17) ++ List.replicate 3 (c17, 18)

theorem leftWins27Cat_meta : leftWins27Cat.map (fun w => (w.count, w.wires.length)) = leftMeta27Cat := by
  simp only [leftWins27Cat, leftMeta27Cat, leftTailDigits27, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, leftHeadCatWin27, List.length_reverse, bankW_len]
  simp [List.ofFn_succ, List.replicate, bodyCatWin27, bodyCount27, Digit27.k, bankW_len]

theorem rightWins27Cat_meta : rightWins27Cat.map (fun w => (w.count, w.wires.length)) = rightMeta27Cat := by
  simp only [rightWins27Cat, rightMeta27Cat, rightTailDigits27, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, rightHeadCatWin27, List.length_reverse, bankW_len]
  simp [List.ofFn_succ, List.replicate, bodyCatWin27, bodyCount27, Digit27.k, bankW_len]

private theorem leftWins27Cat_count_aux (ws : List (Window 2031616)) (a b : Nat)
    (h : ws.map (fun w => (w.count, w.wires.length)) = List.replicate 14 (a, 17) ++ [(b, 18)]) :
    axisCount ws = 14 * (a + 17) + (b + 18) := by
  rw [← recordCount_eq_axisCount, h]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, recordCount]
  omega

theorem leftWins27Cat_count_eq :
    axisCount leftWins27Cat = 14 * (c16 + 17) + (c17 + 18) :=
  leftWins27Cat_count_aux leftWins27Cat c16 c17 leftWins27Cat_meta

private theorem rightWins27Cat_count_aux (ws : List (Window 2031616)) (a b : Nat)
    (h : ws.map (fun w => (w.count, w.wires.length)) = List.replicate 9 (a, 17) ++ List.replicate 3 (b, 18)) :
    axisCount ws = 9 * (a + 17) + 3 * (b + 18) := by
  rw [← recordCount_eq_axisCount, h]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, recordCount]
  omega

theorem rightWins27Cat_count_eq :
    axisCount rightWins27Cat = 9 * (c16 + 17) + 3 * (c17 + 18) :=
  rightWins27Cat_count_aux rightWins27Cat c16 c17 rightWins27Cat_meta

def leftPositions27Cat : List Nat := positions leftMeta27Cat r0TotalLen
def rightPositions27Cat : List Nat := positions rightMeta27Cat (r0TotalLen + axisCount leftWins27Cat)

private theorem leftPositions27Cat_length_aux (a b s : Nat) :
    (positions (List.replicate 14 (a, 17) ++ [(b, 18)]) s).length = 256 := by
  rw [positions_length]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
    List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
  omega

theorem leftPositions27Cat_length : leftPositions27Cat.length = 256 :=
  leftPositions27Cat_length_aux c16 c17 r0TotalLen

private theorem rightPositions27Cat_length_aux (a b s : Nat) :
    (positions (List.replicate 9 (a, 17) ++ List.replicate 3 (b, 18)) s).length = 207 := by
  rw [positions_length]
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]

theorem rightPositions27Cat_length : rightPositions27Cat.length = 207 :=
  rightPositions27Cat_length_aux c16 c17 (r0TotalLen + axisCount leftWins27Cat)

def trialPositions27Cat : TrialPositions params256_207 where
  left := ⟨leftPositions27Cat.toArray, by
    simpa only [List.size_toArray, params256_207] using leftPositions27Cat_length⟩
  right := ⟨rightPositions27Cat.toArray, by
    simpa only [List.size_toArray, params256_207] using rightPositions27Cat_length⟩

theorem leftPositions27Cat_bound (i : Nat) (hi : i ∈ trialPositions27Cat.left.toList) :
    i < r0TotalLen + axisCount leftWins27Cat := by
  have hi' : i ∈ leftPositions27Cat := by simpa [trialPositions27Cat] using hi
  have hb := positions_bounds leftMeta27Cat r0TotalLen i hi'
  have hr : recordCount leftMeta27Cat = axisCount leftWins27Cat := by
    rw [← leftWins27Cat_meta, recordCount_eq_axisCount]
  omega

theorem rightPositions27Cat_bound (i : Nat) (hi : i ∈ trialPositions27Cat.right.toList) :
    i < r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat := by
  have hi' : i ∈ rightPositions27Cat := by simpa [trialPositions27Cat] using hi
  have hb := positions_bounds rightMeta27Cat (r0TotalLen + axisCount leftWins27Cat) i hi'
  have hr : recordCount rightMeta27Cat = axisCount rightWins27Cat := by
    rw [← rightWins27Cat_meta, recordCount_eq_axisCount]
  omega

def cursor27Cat : Nat := r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat + resetWires1355.length
def cursor27Mid : Nat := cursor27Cat + 5122

private theorem cursor27Cat_eq :
    0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat + resetWires1355.length = cursor27Cat := by
  rw [cursor27Cat, Nat.zero_add]

def leftFinPositions27Cat : List (Fin cursor27Cat) :=
  trialPositions27Cat.left.toList.attach.map fun i =>
    ⟨i.val, (leftPositions27Cat_bound i.val i.property).trans_le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))⟩

theorem leftFinPositions27Cat_length : leftFinPositions27Cat.length = 256 := by
  simp [leftFinPositions27Cat, params256_207]

def leftBits27Cat : Vector (Fin cursor27Cat) 256 :=
  Vector.ofFn fun i => leftFinPositions27Cat[i.val]'(by rw [leftFinPositions27Cat_length]; exact i.isLt)

theorem leftBits27Cat_vals : leftBits27Cat.map Fin.val = trialPositions27Cat.left := by
  apply Vector.ext; intro i hi
  simp [leftBits27Cat, leftFinPositions27Cat]; rfl

def rightFinPositions27Cat : List (Fin cursor27Cat) :=
  trialPositions27Cat.right.toList.attach.map fun i =>
    ⟨i.val, (rightPositions27Cat_bound i.val i.property).trans_le (Nat.le_add_right _ _)⟩

theorem rightFinPositions27Cat_length : rightFinPositions27Cat.length = 207 := by
  simp [rightFinPositions27Cat, params256_207]

def rightBits27Cat : Vector (Fin cursor27Cat) 207 :=
  Vector.ofFn fun i => rightFinPositions27Cat[i.val]'(by rw [rightFinPositions27Cat_length]; exact i.isLt)

theorem rightBits27Cat_vals : rightBits27Cat.map Fin.val = trialPositions27Cat.right := by
  apply Vector.ext; intro i hi
  simp [rightBits27Cat, rightFinPositions27Cat]; rfl

def rightBits27Mid : Vector (Fin cursor27Mid) 207 :=
  rightBits27Cat.map fun i => ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ _)⟩

def readoutL27 : Straight 2031616 cursor27Cat cursor27Mid :=
  castFinish (Nat.add_assoc cursor27Cat 2 (20 * 256)) (Readout7.suffix7 2031616 cursor27Cat 256 leftBits27Cat)

def readoutR27 : Straight 2031616 cursor27Mid (cursor27Mid + 4142) :=
  castFinish (Nat.add_assoc cursor27Mid 2 (20 * 207)) (Readout7.suffix7 2031616 cursor27Mid 207 rightBits27Mid)

def readout27Cat : Straight 2031616 cursor27Cat (cursor27Cat + 9264) :=
  castFinish (Nat.add_assoc cursor27Cat 5122 4142) (readoutL27.append readoutR27)

/-- Full 27-window `Q = 1,342` physical program: `Catalyst.prepare 1` -> `r0Prepare` -> left axis -> right axis -> reset `[0, 1]`. -/
def program27Cat : Straight 2031616 0 cursor27Cat :=
  AndGadget.literals (Catalyst.prepare 1)
    (castFinish cursor27Cat_eq
      ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
          (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)).append
          (CatAxis.axisCat 1 rightWins27Cat (0 + r0TotalLen + axisCount leftWins27Cat) List.nil)).append
          (resetProgram 2031616 (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355)))

def fullProgram27Cat : Straight 2031616 0 (cursor27Cat + 9264) :=
  program27Cat.append readout27Cat

def rawEntry27Cat : StraightEntry := Single.fixedEntry coefficientAt27 fullProgram27Cat

def rawLayout27Cat : DecodeLayout :=
  ⟨.wrappedShift, params256_207,
    offsets28.map (fun p => ⟨Readout7.wordAt7 leftBits27Cat p.1, Readout7.wordAt7 rightBits27Mid p.2⟩), by
    simp only [List.length_map, offsets28_length]; decide⟩

/-! ## Section 3. Ideal Window Models (`signedIdealUpdate`) and `R_0`-Shifted Ideal Bridge -/

def SignedWeights27 (Q P : Point) : List Digit27 → Prop
  | List.nil => True
  | w :: ws => w.base Q = P ∧ w.exponent = (ws.map Digit27.width).sum ∧ SignedWeights27 Q P ws

theorem left_signed_weights27 (Q : Point) : SignedWeights27 Q G leftDigits27 := by
  norm_num [leftDigits27, leftHeadDigit27, leftTailDigits27, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append, SignedWeights27, Digit27.exponent, Digit27.base, Digit27.width, Digit27.k]

theorem right_signed_weights27 (Q : Point) : SignedWeights27 Q Q rightDigits27 := by
  norm_num [rightDigits27, rightHeadDigit27, rightTailDigits27, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append, SignedWeights27, Digit27.exponent, Digit27.base, Digit27.width, Digit27.k]

theorem modelWeights27 {n : Nat} {read : ConstantBit n → Bool}
    (Q P : Point) (hr : order • P = 0) (f : Digit27 → WindowModel read)
    (hwidth : ∀ w, (f w).physical.wires.length = w.width)
    (hpoint : ∀ w v, (f w).point v = Width16Schedule.increment (w.base Q) w.width w.exponent v)
    (hbias : ∀ w, (f w).bias = offsetScalar w.width w.exponent • w.base Q)
    (ws : List Digit27) (hw : SignedWeights27 Q P ws) : ModelWeights P (ws.map f) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    constructor
    · intro v
      have hwidths : ((ws.map f).map (fun x => x.physical.wires.length)).sum =
          (ws.map Digit27.width).sum := by simp only [List.map_map, Function.comp_def, hwidth]
      rw [hwidths, ← hw.2.1, hpoint, hbias, hw.1]
      exact Width16Schedule.increment_offset_ge1 P hr w.width w.exponent v w.width_ge1
    · exact ih hw.2.2

private theorem boolWordToNat_map_not (bs : List Bool) :
    boolWordToNat (bs.map Bool.not) = 2 ^ bs.length - 1 - boolWordToNat bs := by
  induction bs with
  | nil => simp [boolWordToNat]
  | cons b bs ih =>
    have hlt := boolWordToNat_lt bs
    simp only [List.map_cons, boolWordToNat, List.length_cons, pow_succ', ih]
    cases b <;> simp <;> omega

private theorem boolWordToNat_append_singleton (bs : List Bool) (b : Bool) :
    boolWordToNat (bs ++ [b]) = boolWordToNat bs + (if b then 2 ^ bs.length else 0) := by
  induction bs with
  | nil => cases b <;> simp [boolWordToNat]
  | cons a as ih =>
    simp only [List.cons_append, boolWordToNat, List.length_cons, pow_succ', ih]
    cases a <;> cases b <;> simp <;> ring

theorem signFlipState_bits_val (k : Nat) (input : List Bool) (hlen : input.length = k + 1) (s : BasisState) :
    let t := phaseWordState (bankW k) input s
    let s' := signFlipState k t
    let v := boolWordToNat input
    s' (signW k) = decide (v < 2 ^ k) ∧
    tableAddressValue (bitsW k) s' = if v < 2 ^ k then 2 ^ k - 1 - v else v - 2 ^ k := by
  intro t s' v
  have hnd : (bankW k).Nodup := List.nodup_range'
  have hword : wireValues (bankW k) t = input :=
    phaseWordState_word (bankW k) hnd input (by rw [bankW_len]; exact hlen) s
  have hsplit : input = input.take k ++ [input[k]'(by omega)] := by
    have h1 := List.take_append_drop k input
    have hdrop : input.drop k = [input[k]'(by omega)] := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0; simp
    rw [← hdrop, h1]
  have htake_len : (input.take k).length = k := by simp [hlen]
  have htake_lt : boolWordToNat (input.take k) < 2 ^ k := by
    simpa [htake_len] using boolWordToNat_lt (input.take k)
  have hv_eq : v = boolWordToNat (input.take k) + (if input[k]'(by omega) then 2 ^ k else 0) := by
    dsimp only [v]; conv_lhs => rw [hsplit]
    rw [boolWordToNat_append_singleton, htake_len]
  have hbw : wireValues (bankW k) t = wireValues (bitsW k) t ++ [t (signW k)] := by
    simp only [wireValues, bankW_eq_bitsW_append_signW, List.map_append, List.map_cons, List.map_nil]
  have hparts : wireValues (bitsW k) t = input.take k ∧ t (signW k) = input[k]'(by omega) := by
    have heq := hbw.symm.trans hword
    rw [hsplit] at heq
    have hl1 : (wireValues (bitsW k) t).length = (input.take k).length := by simp [wireValues, bitsW_len, htake_len]
    have hcons := List.append_inj heq hl1
    exact ⟨hcons.1, List.cons.inj hcons.2 |>.1⟩
  have hs'_sign : s' (signW k) = !(input[k]'(by omega)) := by
    simp only [s', signFlipState, ↓reduceIte, hparts.2]
  have hs'_bits : wireValues (bitsW k) s' = (input.take k).map (fun b => b ^^ !(input[k]'(by omega))) := by
    rw [← hparts.1]
    simp only [wireValues, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro w hw
    have hne : w ≠ signW k := fun he => signW_not_mem_bitsW k (he ▸ hw)
    simp only [s', signFlipState, if_neg hne, if_pos hw, hparts.2]
  rw [hs'_sign, WEX.tableAddress_word, hs'_bits]
  cases hb : input[k]'(by omega) with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hv_eq
    have hvlt : v < 2 ^ k := by omega
    simp only [Bool.not_false, hvlt, decide_true, ↓reduceIte, true_and]
    have hmap : (input.take k).map (fun b => b ^^ true) = (input.take k).map Bool.not := by
      apply List.map_congr_left; intro b _; cases b <;> rfl
    rw [hmap, boolWordToNat_map_not, htake_len, hv_eq]
  | true =>
    simp only [hb, ↓reduceIte] at hv_eq
    have hvge : ¬ v < 2 ^ k := by omega
    simp only [Bool.not_true, hvge, decide_false, ↓reduceIte, true_and]
    have hmap : (input.take k).map (fun b => b ^^ false) = input.take k := by
      have : (fun b : Bool => b ^^ false) = id := by funext b; cases b <;> rfl
      rw [this, List.map_id]
    rw [hmap]; omega

theorem signedDelta27_eq (Q : Point) (hQ : order • Q = 0) (d : Digit27)
    (input : List Bool) (hlen : input.length = d.width) (s : BasisState) :
    let t := phaseWordState (bankW d.k) input s
    let s' := signFlipState d.k t
    let a := tableAddressValue (bitsW d.k) s'
    let C := constantPoint Q (wideCoeffs27 d (rows1355 d.k a))
    (if s' (signW d.k) then -C else C) =
      Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input) := by
  intro t s' a C
  have hbits := signFlipState_bits_val d.k input (by simpa [Digit27.width] using hlen) s
  set v := boolWordToNat input
  have hvlt : v < 2 * 2 ^ d.k := by
    have := boolWordToNat_lt input
    rw [hlen, Digit27.width, pow_succ'] at this; exact this
  have hpos (m : Nat) :
      constantPoint Q (wideCoeffs27 d (rows1355 d.k m)) =
        (2 * (m % 2 ^ d.k) + 1) • ((halfOrder * 2 ^ d.exponent) • d.base Q) := by
    rw [wideCoeffs27, rows1355, signedCoefficients27_point Q hQ]
    unfold positivePoint27 Single.oddScalar
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ d.exponent) halfOrder, mul_smul]
  have hs := Width16Actual.signed_magnitude ((halfOrder * 2 ^ d.exponent) • d.base Q) (2 ^ d.k) v (by positivity) hvlt
  have hpowZ : (2 : Int) ^ d.width = 2 * ((2 ^ d.k : Nat) : Int) := by
    have hnat : 2 ^ d.width = 2 * 2 ^ d.k := by rw [Digit27.width, pow_succ']
    exact_mod_cast hnat
  have hinc : Width16Schedule.increment (d.base Q) d.width d.exponent v =
      (2 * (v : Int) - 2 * ((2 ^ d.k : Nat) : Int) + 1) • ((halfOrder * 2 ^ d.exponent) • d.base Q) := by
    unfold Width16Schedule.increment; rw [hpowZ]
  rw [hinc, ← hs]
  dsimp only [C, a, s']
  rw [hbits.1, hbits.2]
  by_cases hlt : v < 2 ^ d.k
  · have hmod : (2 ^ d.k - 1 - v) % 2 ^ d.k = 2 ^ d.k - 1 - v := Nat.mod_eq_of_lt (by omega)
    simp only [hlt, decide_true, ↓reduceIte, hpos, hmod]
  · have hmod : (v - 2 ^ d.k) % 2 ^ d.k = v - 2 ^ d.k := Nat.mod_eq_of_lt (by omega)
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hpos, hmod]

theorem signedIdealUpdate_phaseWord (Q : Point) (hQ : order • Q = 0) (d : Digit27)
    (P : Point) (input : List Bool) (hlen : input.length = d.width) :
    signedIdealUpdate d.k (wideCoeffs27 d) Q (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) =
      phaseWordState (bankW d.k) input
        (pointWrite (P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input)) zeroBasisState) := by
  have hnot := bankW_not_point d.hk
  have hnd : (bankW d.k).Nodup := List.nodup_range'
  have hword : wireValues (bankW d.k) (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) = input :=
    phaseWordState_word (bankW d.k) hnd input (by rw [bankW_len]; exact hlen) _
  have hcoords : pointStateCoordinates (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) =
      fig14PointEncoding P := by
    rw [phaseWordState_pointWrite (bankW d.k) hnot, pointWrite_coordinates]
  have hdelta := signedDelta27_eq Q hQ d input hlen (pointWrite P zeroBasisState)
  unfold signedIdealUpdate
  dsimp only
  rw [hcoords, hword]
  have hR : (if signFlipState d.k (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) (signW d.k) = true then
      P - constantPoint Q (wideCoeffs27 d (rows1355 d.k (tableAddressValue (bitsW d.k)
        (signFlipState d.k (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))))))
      else P + constantPoint Q (wideCoeffs27 d (rows1355 d.k (tableAddressValue (bitsW d.k)
        (signFlipState d.k (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))))))) =
      P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input) := by
    rw [← hdelta]; split_ifs <;> abel
  cases P with
  | zero => simp only [fig14PointEncoding] at *; exact congrArg (phaseWordState (bankW d.k) input) (congrArg (fun p => pointWrite p zeroBasisState) hR)
  | @some x y hns => simp only [fig14PointEncoding, hns, ↓reduceDIte] at *; exact congrArg (phaseWordState (bankW d.k) input) (congrArg (fun p => pointWrite p zeroBasisState) hR)

def bodyModel27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27) :
    WindowModel (readConstant coefficientAt27 Q) where
  physical := ⟨(bankW d.k).reverse, 0, fun _ => .done⟩
  point := Width16Schedule.increment (d.base Q) d.width d.exponent
  bias := offsetScalar d.width d.exponent • d.base Q
  ideal := Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q)
  valid := fun _ => False
  nodup := List.nodup_reverse.mpr List.nodup_range'
  coherent := fun _ _ => ⟨[1], .cons (fun _ h => False.elim h) .nil, by simp⟩

def leftHeadModel27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowModel (readConstant coefficientAt27 Q) where
  physical := ⟨(bankW 16).reverse, 0, fun _ => .done⟩
  point := (bodyModel27 Q hQ hn leftHeadDigit27).point
  bias := (bodyModel27 Q hQ hn leftHeadDigit27).bias
  ideal := (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate 16 (wideCoeffs27 leftHeadDigit27) Q)).comp
    (Quantum.run (sineFromPlus3Pi32 top14Bank))
  valid := fun _ => False
  nodup := List.nodup_reverse.mpr List.nodup_range'
  coherent := fun _ _ => ⟨[1], .cons (fun _ h => False.elim h) .nil, by simp⟩

def rightHeadModel27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowModel (readConstant coefficientAt27 Q) where
  physical := ⟨(bankW 16).reverse, 0, fun _ => .done⟩
  point := (bodyModel27 Q hQ hn rightHeadDigit27).point
  bias := (bodyModel27 Q hQ hn rightHeadDigit27).bias
  ideal := (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate 16 (wideCoeffs27 rightHeadDigit27) Q)).comp
    (Quantum.run (sineFromPlus3Pi32 top14Bank))
  valid := fun _ => False
  nodup := List.nodup_reverse.mpr List.nodup_range'
  coherent := fun _ _ => ⟨[1], .cons (fun _ h => False.elim h) .nil, by simp⟩

theorem pointWrite_zero_cleanW {k : Nat} (hk : k = 16 ∨ k = 17) (P : Point) :
    Clean (bankW k) (pointWrite P zeroBasisState) := fun w hw => by
  rw [pointWrite_frame P zeroBasisState w (bankW_not_point hk w hw)]; rfl

private theorem clear_phaseWord_pointWrite (ws : List Wire) (hnd : ws.Nodup)
    (hnot : ∀ w ∈ ws, w ∉ pointLogicalWires) (input : List Bool) (hlen : input.length = ws.length) (P : Point) :
    fourierClear ws.reverse (phaseWordState ws input (pointWrite P zeroBasisState)) = pointWrite P zeroBasisState := by
  have heq : phaseWordState ws input (pointWrite P zeroBasisState) =
      pointWrite P (phaseWordState ws input zeroBasisState) := by
    funext w
    by_cases hwb : w ∈ ws
    · rw [pointWrite_frame P _ w (hnot w hwb)]
      have heqW : ws.map (phaseWordState ws input (pointWrite P zeroBasisState)) =
          ws.map (phaseWordState ws input zeroBasisState) :=
        (phaseWordState_word ws hnd input hlen (pointWrite P zeroBasisState)).trans
          (phaseWordState_word ws hnd input hlen zeroBasisState).symm
      exact List.map_inj_left.mp heqW w hwb
    · rw [phaseWordState_frame ws input _ w hwb]
      by_cases hwp : w ∈ pointLogicalWires
      · have heqP : pointLogicalWires.map (pointWrite P zeroBasisState) =
            pointLogicalWires.map (pointWrite P (phaseWordState ws input zeroBasisState)) :=
          (pointWrite_word P zeroBasisState).trans
            (pointWrite_word P (phaseWordState ws input zeroBasisState)).symm
        exact List.map_inj_left.mp heqP w hwp
      · rw [pointWrite_frame P _ w hwp, pointWrite_frame P _ w hwp, phaseWordState_frame ws input _ w hwb]
  rw [heq]
  exact clear_assigned_point ws input zeroBasisState (fun _ _ => rfl) hnot P

theorem bodyModel27_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27) :
    PointRule zeroBasisState (bodyModel27 Q hQ hn d) := by
  intro prior output P
  have hnot := bankW_not_point d.hk
  have hnd : (bankW d.k).Nodup := List.nodup_range'
  have hblen : (bankW d.k).length = d.width := bankW_len d.k
  change fourierBranch .inverse (bankW d.k).reverse prior output
      (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q)
        (Quantum.run ((bankW d.k).reverse.reverse.map Gate.H) (ket (pointWrite P zeroBasisState)))) = _
  rw [List.reverse_reverse, phaseHadamards_uniform (bankW d.k) hnd _ (pointWrite_zero_cleanW d.hk P)]
  simp only [phaseUniformSum, map_smul, stateLinear_list_sum, List.map_map, Function.comp_def, List.length_reverse]
  rw [show (bodyModel27 Q hQ hn d).physical.wires.length = (bankW d.k).length by simp [bodyModel27]]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlen : input.length = d.width := by simpa [hblen] using (fourierOutcomes_mem _ _).mp hi
  rw [Mixed.lmap_ket', signedIdealUpdate_phaseWord Q hQ d P input hlen, fourierBranch_ket,
    Mixed.branchCoeff_amplitude' .inverse (bankW d.k).reverse (List.nodup_reverse.mpr hnd)]
  have hmap : (bankW d.k).reverse.map
      (phaseWordState (bankW d.k) input
        (pointWrite (P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input)) zeroBasisState)) = input.reverse := by
    rw [List.map_reverse]; congr 1
    exact phaseWordState_word (bankW d.k) hnd input (by simpa [hblen] using hlen) _
  have hclr := clear_phaseWord_pointWrite (bankW d.k) hnd hnot input (by simpa [hblen] using hlen)
    (P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat input))
  rw [hmap, hclr]; rfl

private theorem sineHeadModel27_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit27) (hdk : d.k = 16)
    (m : WindowModel (readConstant coefficientAt27 Q))
    (hm_phys : m.physical = ⟨(bankW 16).reverse, 0, fun _ => .done⟩)
    (hm_pt : m.point = Width16Schedule.increment (d.base Q) d.width d.exponent)
    (hm_ideal : m.ideal = (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q)).comp
      (Quantum.run (sineFromPlus3Pi32 top14Bank))) :
    WindowedPointRule3 zeroBasisState m := by
  have hnot := bankW_not_point (k := 16) (.inl rfl)
  have hnd : (bankW 16).Nodup := List.nodup_range'
  refine ⟨by rw [hm_phys]; simp [bankW_len], ?_⟩
  intro prior output P
  change fourierBranch .inverse m.physical.wires prior output
      (m.ideal (Quantum.run (m.physical.wires.reverse.map Gate.H) (ket (pointWrite P zeroBasisState)))) = _
  rw [hm_phys, hm_ideal]; simp only [LinearMap.comp_apply]
  rw [List.reverse_reverse]
  have hdrop : (bankW 16).drop ((bankW 16).length - 14) = top14Bank := by simp [top14Bank, bankW_len]
  have hsb := sineFromPlus3Pi32_bank (bankW 16) (by simp [bankW_len]) hnd
    (pointWrite P zeroBasisState) (pointWrite_zero_cleanW (.inl rfl) P)
  rw [hdrop] at hsb
  rw [hsb, map_smul, map_smul, stateLinear_list_sum, stateLinear_list_sum, List.map_map, List.map_map]
  simp only [Function.comp_def, map_smul, List.length_reverse]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro input hi
  have hlen17 : input.length = 17 := by simpa [bankW_len] using (fourierOutcomes_mem _ _).mp hi
  have hlenW : input.length = d.width := by rw [Digit27.width, hdk]; exact hlen17
  have hupd : signedIdealUpdate d.k (wideCoeffs27 d) Q (phaseWordState (bankW 16) input (pointWrite P zeroBasisState)) =
      phaseWordState (bankW 16) input (pointWrite (P + m.point (boolWordToNat input)) zeroBasisState) := by
    rw [hm_pt, ← hdk]
    exact signedIdealUpdate_phaseWord Q hQ d P input hlenW
  rw [Mixed.lmap_ket', hupd, fourierBranch_ket,
    Mixed.branchCoeff_amplitude' .inverse (bankW 16).reverse (List.nodup_reverse.mpr hnd)]
  have hmap : (bankW 16).reverse.map
      (phaseWordState (bankW 16) input (pointWrite (P + m.point (boolWordToNat input)) zeroBasisState)) = input.reverse := by
    rw [List.map_reverse]; congr 1
    exact phaseWordState_word (bankW 16) hnd input (by simp [bankW_len, hlen17]) _
  have hclr := clear_phaseWord_pointWrite (bankW 16) hnd hnot input (by simp [bankW_len, hlen17])
    (P + m.point (boolWordToNat input))
  rw [hmap, hclr, smul_smul]

theorem leftHeadModel27_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowedPointRule3 zeroBasisState (leftHeadModel27 Q hQ hn) :=
  sineHeadModel27_rule Q hQ hn leftHeadDigit27 rfl (leftHeadModel27 Q hQ hn) rfl rfl rfl

theorem rightHeadModel27_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    WindowedPointRule3 zeroBasisState (rightHeadModel27 Q hQ hn) :=
  sineHeadModel27_rule Q hQ hn rightHeadDigit27 rfl (rightHeadModel27 Q hQ hn) rfl rfl rfl

/-- `R_0`-shifted left-head model: identical `physical` and `ideal` to `leftHeadModel27`,
    absorbing the starting offset `R_0` into `bias` for `windowed_idealTwoAxes_event_mass3_anyBias`. -/
def leftHeadModel27R0 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (R0 : Point) :
    WindowModel (readConstant coefficientAt27 Q) :=
  { leftHeadModel27 Q hQ hn with
    point := fun v => R0 + (leftHeadModel27 Q hQ hn).point v
    bias := (leftHeadModel27 Q hQ hn).bias - R0 }

theorem leftHeadModel27R0_rule (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (R0 : Point) :
    WindowedFirstRule3 zeroBasisState (ket (pointWrite R0 zeroBasisState)) (leftHeadModel27R0 Q hQ hn R0) :=
  ⟨(leftHeadModel27_rule Q hQ hn).1, fun prior bits => (leftHeadModel27_rule Q hQ hn).2 prior bits R0⟩

def leftModels27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (WindowModel (readConstant coefficientAt27 Q)) :=
  leftHeadModel27 Q hQ hn :: leftTailDigits27.map (bodyModel27 Q hQ hn)

def rightModels27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (WindowModel (readConstant coefficientAt27 Q)) :=
  rightHeadModel27 Q hQ hn :: rightTailDigits27.map (bodyModel27 Q hQ hn)

theorem leftModels27R0_weights (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (R0 : Point) :
    ModelWeights G (leftHeadModel27R0 Q hQ hn R0 :: leftTailDigits27.map (bodyModel27 Q hQ hn)) := by
  constructor
  · intro v
    have hw : ((leftTailDigits27.map (bodyModel27 Q hQ hn)).map (fun x => x.physical.wires.length)).sum = 239 := by
      simp only [List.map_map, Function.comp_def, bodyModel27, List.length_reverse, bankW_len]
      simp [leftTailDigits27, List.ofFn_succ, Digit27.k]
    rw [hw]
    change (R0 + Width16Schedule.increment G 17 239 v) + (offsetScalar 17 239 • G - R0) = _
    rw [show (R0 + Width16Schedule.increment G 17 239 v) + (offsetScalar 17 239 • G - R0) =
      Width16Schedule.increment G 17 239 v + offsetScalar 17 239 • G by abel]
    exact Width16Schedule.increment_offset_ge1 G generator_nsmul_eq_zero 17 239 v (by decide)
  · exact modelWeights27 Q G generator_nsmul_eq_zero (bodyModel27 Q hQ hn)
      (fun w => by simp [bodyModel27, Digit27.width, bankW_len])
      (fun _ _ => rfl) (fun _ => rfl) leftTailDigits27 (left_signed_weights27 Q).2.2

theorem rightModels27_weights (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ModelWeights Q (rightModels27 Q hQ hn) := by
  constructor
  · intro v
    have hw : ((rightTailDigits27.map (bodyModel27 Q hQ hn)).map (fun x => x.physical.wires.length)).sum = 190 := by
      simp only [List.map_map, Function.comp_def, bodyModel27, List.length_reverse, bankW_len]
      simp [rightTailDigits27, List.ofFn_succ, Digit27.k]
    rw [hw]
    exact Width16Schedule.increment_offset_ge1 Q hQ 17 190 v (by decide)
  · exact modelWeights27 Q Q hQ (bodyModel27 Q hQ hn)
      (fun w => by simp [bodyModel27, Digit27.width, bankW_len])
      (fun _ _ => rfl) (fun _ => rfl) rightTailDigits27 (right_signed_weights27 Q).2.2

theorem idealTwoAxes_leftR0_eq (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (R0 : Point)
    (term : List Bool → List Bool → Instrument) :
    idealTwoAxes (leftModels27 Q hQ hn) (rightModels27 Q hQ hn) term =
      idealTwoAxes (leftHeadModel27R0 Q hQ hn R0 :: leftTailDigits27.map (bodyModel27 Q hQ hn))
        (rightModels27 Q hQ hn) term := by
  rfl

/-! ## Section 4. `CoinApproxWindow` Packaging & Uniform `D_unif + D_ov` Error Bound -/

private theorem clVecVal_slotVec_history {s0 : Nat} (h : Fin s0 → Bool) (c : List Bool) (hc : c.length = 513)
    (off : Nat) (hoff : off + 256 ≤ 513) :
    clVecVal (slotVec 256 (s0 + off) 0 1 (s0 + 513) (fun i => by omega))
      (Single.historyAfter (s0 + 513) h c) =
      boolWordToNat ((c.drop off).take 256) := by
  have hbit : ∀ (m off : Nat) (hm : off + m ≤ 513),
      clVecVal (slotVec m (s0 + off) 0 1 (s0 + 513) (fun i => by omega))
        (Single.historyAfter (s0 + 513) h c) =
        boolWordToNat ((c.drop off).take m) := by
    intro m
    induction m with
    | zero => intro off _; simp [clVecVal, boolWordToNat]
    | succ m ih =>
      intro off hm
      have hlen_d : off < c.length := by omega
      have htake : (c.drop off).take (m + 1) = c[off] :: (c.drop (off + 1)).take m := by
        rw [List.drop_eq_getElem_cons hlen_d, List.take_succ_cons]
      rw [htake, boolWordToNat]
      change ((Single.historyAfter (s0 + 513) h c ⟨s0 + off, by omega⟩).toNat +
        2 * clVecVal (fun i : Fin m => slotVec (m + 1) (s0 + off) 0 1 (s0 + 513) (fun j => by omega) i.succ)
          (Single.historyAfter (s0 + 513) h c)) = _
      have h0 : Single.historyAfter (s0 + 513) h c ⟨s0 + off, by omega⟩ = c[off] := by
        have hlt : s0 + off < (List.ofFn h ++ c).length := by simp [hc]; omega
        have hge : ¬ s0 + off < (List.ofFn h).length := by simp
        simp only [Single.historyAfter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          List.getElem_append_right (by simp : (List.ofFn h).length ≤ s0 + off),
          List.length_ofFn, Nat.add_sub_cancel_left, Option.getD_some]
      have htail : (fun i : Fin m => slotVec (m + 1) (s0 + off) 0 1 (s0 + 513) (fun j => by omega) i.succ) =
          slotVec m (s0 + (off + 1)) 0 1 (s0 + 513) (fun j => by omega) := by
        funext i; apply Fin.ext; simp [slotVec]; omega
      rw [h0, htail, ih (off + 1) (by omega)]
  exact hbit 256 off hoff

def mkCoinApprox27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (d : Digit27) (pre : Circuit) (wpre : Nat → ℂ)
    (hpre_noY : (1 : Wire) ∉ circuitWires pre)
    (hpre_wf : CircuitWellFormed pre)
    (hpre_exp : ∀ s : BasisState, Clean (bankW d.k) s →
      Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) (ket s)) =
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
          ((fourierOutcomes d.width).map (fun input =>
            wpre (boolWordToNat input) • ket (phaseWordState (bankW d.k) input s))).sum)
    (m : WindowModel (readConstant coefficientAt27 Q))
    (hm_wires : m.physical.wires = (bankW d.k).reverse)
    (hm_ideal : m.ideal = (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q)).comp (Quantum.run pre))
    (phys : Window 2031616)
    (hphys_wires : phys.wires = (bankW d.k).reverse)
    (hphys_count : phys.count = bodyCoreLen d.k d.hk)
    (hphys_prog : ∀ start, phys.program start =
      (ConditionalCatalyst.compile 1 (literalProgram pre)).append
        (castFinish (congrArg (start + ·) hphys_count.symm)
          (reindexStraight (row27 d) (signedBodyCore1355 d.k d.hk start)))) :
    CoinApproxWindow 1 (readConstant coefficientAt27 Q) where
  model := m
  catPhys := phys
  pre := pre
  wpre := wpre
  pre_expand := fun s hs => by
    rw [hm_wires, List.reverse_reverse, List.length_reverse, bankW_len]
    exact hpre_exp s (by simpa [hm_wires] using hs)
  coinWire := ybCl0
  coinLen := 512
  detLen := bodyDetLen d.k d.hk
  count_eq := by rw [hphys_count]; unfold bodyCoreLen; rfl
  detCore := fun start =>
    reindexStraight (row27 d)
      (signedBodyDet1355 d.k d.hk (start + 513)
        (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
        (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega)))
  prog_eq := fun start => by
    rw [hphys_prog start]
    congr 1
    have hre_cast : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ d.k) s0 e1),
        reindexStraight (row27 d) (castFinish heq p) = castFinish heq (reindexStraight (row27 d) p) := by
      intro s0 e1 e2 heq p; subst heq; rfl
    have hre_app : ∀ {s0 mid fin} (p : Straight (2 ^ d.k) s0 mid) (q : Straight (2 ^ d.k) mid fin),
        reindexStraight (row27 d) (p.append q) = (reindexStraight (row27 d) p).append (reindexStraight (row27 d) q) := by
      intro s0 mid fin p q
      induction p with
      | done => rfl
      | gate g p ih => simp only [Straight.append, reindexStraight]; exact congrArg _ (ih q)
      | measure w p ih => simp only [Straight.append, reindexStraight]; exact congrArg _ (ih q)
      | recordGate i v g p ih => simp only [Straight.append, reindexStraight]; exact congrArg _ (ih q)
    have hre_samp : ∀ (w : Wire) (m s : Nat),
        reindexStraight (row27 d) (sampleUniformBits (n := 2 ^ d.k) w m s) =
          sampleUniformBits (n := 2031616) w m s := by
      intro w m; induction m with
      | zero => intro s; rfl
      | succ m ih =>
        intro s
        simp only [sampleUniformBits, reindexStraight, hre_cast, ih]
    have hunf : signedBodyCore1355 d.k d.hk start =
        castFinish (show start + 513 + bodyDetLen d.k d.hk = start + bodyCoreLen d.k d.hk by
            unfold bodyCoreLen; exact Nat.add_assoc _ _ _)
          ((sampleUniformBits ybCl0 513 start).append
            (signedBodyDet1355 d.k d.hk (start + 513)
              (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
              (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega)))) := by
      unfold signedBodyCore1355; rfl
    rw [hunf, hre_cast, hre_app, hre_samp]
    have hcc : ∀ {a b c} (h1 : a = b) (h2 : b = c) (p : Straight 2031616 start a),
        castFinish h2 (castFinish h1 p) = castFinish (h1.trans h2) p := by
      intro a b c h1 h2 p; subst h1; subst h2; rfl
    rw [hcc]
  pre_noY := hpre_noY
  pre_wf := hpre_wf
  coinWire_ne_y := ybCl0_ne_yWire
  core_update := signedIdealUpdate d.k (wideCoeffs27 d) Q
  core_ideal := Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q)
  core_ideal_eq := rfl
  ideal_eq := hm_ideal
  wires_eq := hphys_wires.trans hm_wires.symm
  noY := by rw [hm_wires]; exact fun hm => yWire_not_mem_bankW d.k (List.mem_reverse.mp hm)
  goodDet := fun s => GoodDet1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s)
  goodCoin := fun c s =>
    GoodCoins1355 d.k (wideCoeffs27 d) Q
      (boolWordToNat (c.take 256))
      (boolWordToNat (c.drop 256))
      (signFlipState d.k s)
  coinBadFrac := fun s => coinBadFrac1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s)
  coinBadFrac_nn := fun s => coinBadFrac1355_nonneg d.k (wideCoeffs27 d) Q (signFlipState d.k s)
  detCoherent := fun start history b0 c hc => by
    have hclen : c.length = 512 := (fourierOutcomes_mem 512 c).mp hc
    rw [reindexStraight_instantiate]
    have hrc : readConstant coefficientAt27 Q ∘ reindexBit (row27 d) =
        readConstant (wideCoeffs27 d) Q := by
      funext r; simp only [Function.comp_def, readConstant, reindexBit, wideCoeffs27_eq_row]
    rw [hrc]
    have hcoh := signedBodyDet1355_catCoherent d.k d.hk (wideCoeffs27 d) Q (start + 513)
      (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
      (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega))
      (Single.historyAfter (start + 513) history (b0 :: c))
    have hv1 := clVecVal_slotVec_history history (b0 :: c) (by simp [hclen]) 1 (by decide)
    have hv2 := clVecVal_slotVec_history history (b0 :: c) (by simp [hclen]) 257 (by decide)
    have hd1 : ((b0 :: c).drop 1).take 256 = c.take 256 := rfl
    have hd2 : ((b0 :: c).drop 257).take 256 = c.drop 256 := by
      change (c.drop 256).take 256 = c.drop 256
      rw [List.take_of_length_le (by simp [hclen])]
    rw [hd1] at hv1; rw [hd2] at hv2
    simpa only [hv1, hv2] using hcoh
  coinAvg := fun s hdet => signedGoodCoins_avg_le d.k (wideCoeffs27 d) Q s hdet
  core_idealY := fun ψ _ => by
    refine Support.linear (fun _ => True) (fun s => s 1 = false) _ (fun s _ => ?_) ψ (fun _ _ => trivial)
    rw [Mixed.lmap_ket']
    apply supportedOn_ket
    unfold signedIdealUpdate
    rw [phaseWordState_frame (bankW d.k) _ _ 1 (yWire_not_mem_bankW d.k),
      pointWrite_frame _ zeroBasisState 1 wire1_not_point]
    rfl
  detCore_wf := fun start =>
    (reindexStraight_wellFormed (row27 d) _).mpr (signedBodyDet1355_static d.k d.hk _ _ _).1

def bodyApprox27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27) :
    CoinApproxWindow 1 (readConstant coefficientAt27 Q) :=
  mkCoinApprox27 Q hQ hn d List.nil (fun _ => 1) (by simp [circuitWires]) (by simp [CircuitWellFormed])
    (fun s hs => by
      rw [Quantum.run_nil, phaseHadamards_uniform (bankW d.k) List.nodup_range' s hs]
      simp [phaseUniformSum, bankW_len, Digit27.width])
    (bodyModel27 Q hQ hn d) rfl (by ext; simp [bodyModel27, Quantum.run])
    (bodyCatWin27 d) rfl (bodyCount27_eq d) (fun _ => by
      simp only [bodyCatWin27, literalProgram, gateProgram, List.map_nil]
      unfold ConditionalCatalyst.compile; rfl)

def leftHeadApprox27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    CoinApproxWindow 1 (readConstant coefficientAt27 Q) :=
  mkCoinApprox27 Q hQ hn leftHeadDigit27 (sineFromPlus3Pi32 top14Bank) (fun v => sineWeight3Pi32 14 (v / 2 ^ 3))
    (fun hm => yWire_not_mem_bankW 16 (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length hm)))
    (sineFromPlus3Pi32H_wellFormed 14 (by decide) top14Bank top14Bank_length top14Bank_nodup)
    (fun s hs => by
      have hdrop : (bankW 16).drop ((bankW 16).length - 14) = top14Bank := by simp [top14Bank, bankW_len]
      have hsb := sineFromPlus3Pi32_bank (bankW 16) (by simp [bankW_len]) List.nodup_range' s hs
      rw [hdrop, bankW_len] at hsb; exact hsb)
    (leftHeadModel27 Q hQ hn) rfl rfl leftHeadCatWin27 rfl c16_eq (fun _ => rfl)

def rightHeadApprox27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    CoinApproxWindow 1 (readConstant coefficientAt27 Q) :=
  mkCoinApprox27 Q hQ hn rightHeadDigit27 (sineFromPlus3Pi32 top14Bank) (fun v => sineWeight3Pi32 14 (v / 2 ^ 3))
    (fun hm => yWire_not_mem_bankW 16 (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length hm)))
    (sineFromPlus3Pi32H_wellFormed 14 (by decide) top14Bank top14Bank_length top14Bank_nodup)
    (fun s hs => by
      have hdrop : (bankW 16).drop ((bankW 16).length - 14) = top14Bank := by simp [top14Bank, bankW_len]
      have hsb := sineFromPlus3Pi32_bank (bankW 16) (by simp [bankW_len]) List.nodup_range' s hs
      rw [hdrop, bankW_len] at hsb; exact hsb)
    (rightHeadModel27 Q hQ hn) rfl rfl rightHeadCatWin27 rfl c16_eq (fun _ => rfl)

def leftApprox27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (CoinApproxWindow 1 (readConstant coefficientAt27 Q)) :=
  leftHeadApprox27 Q hQ hn :: leftTailDigits27.map (bodyApprox27 Q hQ hn)

def rightApprox27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    List (CoinApproxWindow 1 (readConstant coefficientAt27 Q)) :=
  rightHeadApprox27 Q hQ hn :: rightTailDigits27.map (bodyApprox27 Q hQ hn)

theorem leftApprox27_catPhys (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (leftApprox27 Q hQ hn).map CoinApproxWindow.catPhys = leftWins27Cat := by
  simp [leftApprox27, leftWins27Cat, leftHeadApprox27, bodyApprox27, mkCoinApprox27, List.map_map, Function.comp_def]

theorem rightApprox27_catPhys (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (rightApprox27 Q hQ hn).map CoinApproxWindow.catPhys = rightWins27Cat := by
  simp [rightApprox27, rightWins27Cat, rightHeadApprox27, bodyApprox27, mkCoinApprox27, List.map_map, Function.comp_def]

theorem leftApprox27_model (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (leftApprox27 Q hQ hn).map CoinApproxWindow.model = leftModels27 Q hQ hn := by
  simp [leftApprox27, leftModels27, leftHeadApprox27, bodyApprox27, mkCoinApprox27, List.map_map, Function.comp_def]

theorem rightApprox27_model (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    (rightApprox27 Q hQ hn).map CoinApproxWindow.model = rightModels27 Q hQ hn := by
  simp [rightApprox27, rightModels27, rightHeadApprox27, bodyApprox27, mkCoinApprox27, List.map_map, Function.comp_def]

/-! ### Point-distribution propagation (`MaxBound + L1Bound`) across all 27 windows -/

def PointSupported (φ : State) : Prop := SupportedOn (pointFamily zeroBasisState) φ
def pointMass (φ : State) (P : Point) : ℝ := Complex.normSq (φ (pointWrite P zeroBasisState))
def BankPointFamily (bank : List Wire) : BasisState → Prop :=
  fun s => ∃ P input, input.length = bank.length ∧ s = phaseWordState bank input (pointWrite P zeroBasisState)

def MaxBound (M : ℝ) (D : Point → ℝ) : Prop := (∀ P, 0 ≤ D P) ∧ (∀ P, D P ≤ M)
def L1Bound (E : ℝ) (D : Point → ℝ) : Prop := (∀ P, 0 ≤ D P) ∧ (∀ S : Finset Point, ∑ P ∈ S, D P ≤ E)

theorem pointSupported_ybCl0 (φ : State) (hφ : PointSupported φ) :
    SupportedOn (fun s => s ybCl0 = false) φ := fun s hs => by
  obtain ⟨P, rfl⟩ := hφ s hs
  rw [pointWrite_frame P zeroBasisState ybCl0 ybCl0_not_point]; rfl

theorem phaseWordState_bankW_inj {k : Nat} (hk : k = 16 ∨ k = 17) {P₁ P₂ : Point} {in₁ in₂ : List Bool}
    (h1 : in₁.length = k + 1) (h2 : in₂.length = k + 1)
    (heq : phaseWordState (bankW k) in₁ (pointWrite P₁ zeroBasisState) =
           phaseWordState (bankW k) in₂ (pointWrite P₂ zeroBasisState)) :
    P₁ = P₂ ∧ in₁ = in₂ := by
  have hnd : (bankW k).Nodup := List.nodup_range'
  have hnot := bankW_not_point hk
  have hin : in₁ = in₂ := by
    have w1 := phaseWordState_word (bankW k) hnd in₁ (by rw [bankW_len]; exact h1) (pointWrite P₁ zeroBasisState)
    have w2 := phaseWordState_word (bankW k) hnd in₂ (by rw [bankW_len]; exact h2) (pointWrite P₂ zeroBasisState)
    rw [← w1, heq, w2]
  have hP : P₁ = P₂ := by
    have c1 : pointStateCoordinates (phaseWordState (bankW k) in₁ (pointWrite P₁ zeroBasisState)) = fig14PointEncoding P₁ := by
      rw [phaseWordState_pointWrite (bankW k) hnot, pointWrite_coordinates]
    have c2 : pointStateCoordinates (phaseWordState (bankW k) in₂ (pointWrite P₂ zeroBasisState)) = fig14PointEncoding P₂ := by
      rw [phaseWordState_pointWrite (bankW k) hnot, pointWrite_coordinates]
    exact fig14PointEncoding_injective (c1.symm.trans (by rw [heq, c2]))
  exact ⟨hP, hin⟩

theorem signedIdealUpdate_injOn_bankPoint (Q : Point) (hQ : order • Q = 0) (d : Digit27) :
    Set.InjOn (signedIdealUpdate d.k (wideCoeffs27 d) Q) {s | BankPointFamily (bankW d.k) s} := by
  rintro s₁ ⟨P₁, in₁, h1, rfl⟩ s₂ ⟨P₂, in₂, h2, rfl⟩ heq
  have h1' : in₁.length = d.width := by simpa [bankW_len, Digit27.width] using h1
  have h2' : in₂.length = d.width := by simpa [bankW_len, Digit27.width] using h2
  rw [signedIdealUpdate_phaseWord Q hQ d P₁ in₁ h1', signedIdealUpdate_phaseWord Q hQ d P₂ in₂ h2'] at heq
  obtain ⟨hPsum, hin⟩ := phaseWordState_bankW_inj d.hk h1' h2' heq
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

private theorem fourierOutcomes_length_eq (k : Nat) : (fourierOutcomes k).length = 2 ^ k := by
  induction k with
  | zero => simp [fourierOutcomes]
  | succ k ih => simp [fourierOutcomes, ih, pow_succ]; omega

private theorem list_sum_fourierOutcomes_eq_range (k : Nat) (f : Nat → ℝ) :
    ((fourierOutcomes k).map (fun b => f (boolWordToNat b))).sum =
      ∑ u ∈ Finset.range (2 ^ k), f u := by
  induction k generalizing f with
  | zero => simp [fourierOutcomes, boolWordToNat]
  | succ k ih =>
    simp only [fourierOutcomes, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      boolWordToNat, Bool.toNat_false, Bool.toNat_true, zero_add]
    rw [ih (fun n => f (2 * n)), ih (fun n => f (1 + 2 * n))]
    rw [pow_succ, mul_comm (2 ^ k) 2]
    clear ih
    induction (2 ^ k) with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, show 1 + 2 * m = 2 * m + 1 by omega]
      linarith

private theorem flatMap_sum_real {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sqrt2_inv_normSq_pow (k : Nat) :
    Complex.normSq (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ k) = (1 : ℝ) / (2 : ℝ) ^ k := by
  rw [map_pow, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by norm_num), inv_pow, one_div]

theorem bankW_prep_eval (k : Nat) (hk : k = 16 ∨ k = 17) (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run ((bankW k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) •
        ((fourierOutcomes (k + 1)).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (bankW k) input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run ((bankW k).map Gate.H) ψ)
    SupportedOn (BankPointFamily (bankW k)) χ ∧
    ∀ (P : Point) (input : List Bool), input.length = k + 1 →
      χ (phaseWordState (bankW k) input (pointWrite P zeroBasisState)) =
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) * wpre (boolWordToNat input) * ψ (pointWrite P zeroBasisState) := by
  dsimp only
  induction ψ using Finsupp.induction with
  | zero => exact ⟨by simp [SupportedOn], fun _ _ _ => by simp⟩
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
    have hexp : Quantum.run pre (Quantum.run ((bankW k).map Gate.H) (c • ket (pointWrite Q₀ zeroBasisState))) =
        (c * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (k + 1)) •
          ((fourierOutcomes (k + 1)).map (fun input =>
            wpre (boolWordToNat input) • ket (phaseWordState (bankW k) input (pointWrite Q₀ zeroBasisState)))).sum := by
      rw [map_smul, map_smul, hpre Q₀, smul_smul]
    have hsup1 : SupportedOn (BankPointFamily (bankW k))
        (Quantum.run pre (Quantum.run ((bankW k).map Gate.H) (Finsupp.single (pointWrite Q₀ zeroBasisState) c))) := by
      rw [hket, hexp]
      apply Support.smul; apply Support.list_sum; intro input hi
      apply Support.smul; apply supportedOn_ket
      exact ⟨Q₀, input, by rw [bankW_len]; exact (fourierOutcomes_mem _ _).mp hi, rfl⟩
    refine ⟨by rw [map_add, map_add]; exact Support.add hsup1 ih_sup, fun P input hlen => ?_⟩
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hket, hexp, ih_eval P input hlen,
      Finsupp.smul_apply, smul_eq_mul]
    have hinj : ∀ a ∈ fourierOutcomes (k + 1), ∀ b ∈ fourierOutcomes (k + 1),
        phaseWordState (bankW k) a (pointWrite Q₀ zeroBasisState) =
        phaseWordState (bankW k) b (pointWrite Q₀ zeroBasisState) → a = b :=
      fun a ha b hb heq => (phaseWordState_bankW_inj hk ((fourierOutcomes_mem _ _).mp ha) ((fourierOutcomes_mem _ _).mp hb) heq).2
    by_cases hP : P = Q₀
    · subst hP
      rw [list_sum_eval_ket_mem (fourierOutcomes (k + 1)) (fourierOutcomes_nodup (k + 1))
        (fun inp => wpre (boolWordToNat inp))
        (fun inp => phaseWordState (bankW k) inp (pointWrite P zeroBasisState)) hinj input
        ((fourierOutcomes_mem _ _).mpr hlen)]
      simp only [Finsupp.smul_apply, ket, Finsupp.single_eq_same, smul_eq_mul, mul_one]; ring
    · rw [list_sum_eval_ket_not_mem (fourierOutcomes (k + 1)) (fun inp => wpre (boolWordToNat inp))
        (fun inp => phaseWordState (bankW k) inp (pointWrite Q₀ zeroBasisState)) _ (fun a ha hga =>
          hP (phaseWordState_bankW_inj hk ((fourierOutcomes_mem _ _).mp ha) hlen hga).1.symm)]
      have hne_s : pointWrite P zeroBasisState ≠ pointWrite Q₀ zeroBasisState :=
        fun e => hP (pointWrite_injective zeroBasisState e)
      simp only [Finsupp.smul_apply, ket, Finsupp.single_eq_of_ne hne_s, mul_zero, smul_zero, zero_add]

def signedBadList460 (C : Point) (neg : Bool) : List Point :=
  if neg then (badList460 C).map Neg.neg else badList460 C

theorem signedBadList460_length_le (C : Point) (neg : Bool) :
    (signedBadList460 C neg).length ≤
      4 + 8 * badStackOdd460.card +
      16 * 2 ^ (256 - LowQPeripherals.rsubFK) + 3 * 2 ^ (256 - BodyWindow.ybFK) +
      19 * YBlinding.cNat * 2 ^ (256 - LowQPeripherals.rsubFW) +
      3 * YBlinding.cNat * 2 ^ (256 - BodyWindow.ybFW) := by
  unfold signedBadList460; split_ifs
  · rw [List.length_map]; exact badList460_length_le C
  · exact badList460_length_le C

def badBoundW460 (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool) (D : Point → ℝ) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ w) *
    ((fourierOutcomes w).map (fun input =>
      let v := boolWordToNat input
      Complex.normSq (wpre v) * ∑ P ∈ (signedBadList460 (Cfn v) (negFn v)).toFinset, D P)).sum

def signedLateBadList1 (T : Nat) (C : Point) (neg : Bool) : List Point :=
  if neg then (lateBadList1 T C).map Neg.neg else lateBadList1 T C

def signedLateBadList2 (T : Nat) (C : Point) (neg : Bool) : List Point :=
  if neg then (lateBadList2 T C).map Neg.neg else lateBadList2 T C

theorem signedLateBadList1_length_le (T : Nat) (C : Point) (neg : Bool) :
    (signedLateBadList1 T C neg).length ≤ 4 * (badStackOddT T).card := by
  unfold signedLateBadList1; split_ifs
  · rw [List.length_map]; exact lateBadList1_length_le T C
  · exact lateBadList1_length_le T C

theorem signedLateBadList2_length_le (T : Nat) (C : Point) (neg : Bool) :
    (signedLateBadList2 T C neg).length ≤ 4 * (badStackOddT T).card := by
  unfold signedLateBadList2; split_ifs
  · rw [List.length_map]; exact lateBadList2_length_le T C
  · exact lateBadList2_length_le T C

def badBoundWList (L : Point → Bool → List Point) (w : Nat) (wpre : Nat → ℂ)
    (Cfn : Nat → Point) (negFn : Nat → Bool) (D : Point → ℝ) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ w) *
    ((fourierOutcomes w).map (fun input =>
      let v := boolWordToNat input
      Complex.normSq (wpre v) * ∑ P ∈ (L (Cfn v) (negFn v)).toFinset, D P)).sum

def lateBoundW (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool) (D : Point → ℝ) : ℝ :=
  ((List.range' 414 25).map (fun t =>
    ((lateDivWeightPPB t : ℝ) / 1000000000) * badBoundWList (signedLateBadList1 t) w wpre Cfn negFn D +
    ((lateMulWeightPPB t : ℝ) / 1000000000) * badBoundWList (signedLateBadList2 t) w wpre Cfn negFn D)).sum

def stepDistW (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (D : Point → ℝ) (P' : Point) : ℝ :=
  ((1 : ℝ) / (2 : ℝ) ^ w) *
    ((fourierOutcomes w).map (fun input =>
      let v := boolWordToNat input
      Complex.normSq (wpre v) * D (P' - delta v))).sum

theorem phaseWordState_signFlip_goodDet (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27)
    (P : Point) (input : List Bool) (hlen : input.length = d.width)
    (hgood : let v := boolWordToNat input
      let C := constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
      let P' := if v < 2 ^ d.k then -P else P
      GoodPointEnv460 P' C) :
    GoodDet1355 d.k (wideCoeffs27 d) Q (signFlipState d.k (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))) := by
  set t := phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)
  set s' := signFlipState d.k t
  have hbits := signFlipState_bits_val d.k input (by simpa [Digit27.width] using hlen) (pointWrite P zeroBasisState)
  have hPne : P ≠ 0 := by
    intro h0; subst h0; dsimp only at hgood
    by_cases hv : boolWordToNat input < 2 ^ d.k
    · simp only [hv, ↓reduceIte, neg_zero] at hgood; exact hgood.1 rfl
    · simp only [hv, ↓reduceIte] at hgood; exact hgood.1 rfl
  have hcl : CleanOutside1355 s' := by
    intro w hX hY hB
    have hns : w ≠ signW d.k := fun he => by
      subst he; apply hB; simp only [signW]; rcases d.hk with h | h <;> rw [h] <;> omega
    have hnb : w ∉ bitsW d.k := fun hb => by
      rw [bitsW, List.mem_range'_1] at hb; apply hB; rcases d.hk with h | h <;> rw [h] at hb <;> omega
    have hnbk : w ∉ bankW d.k := fun hb => by
      rw [bankW, List.mem_range'_1] at hb; apply hB; rcases d.hk with h | h <;> rw [h] at hb <;> omega
    simp only [s', signFlipState, if_neg hns, if_neg hnb, t]
    rw [phaseWordState_frame (bankW d.k) input _ w hnbk]
    by_cases h8 : w = 838
    · subst h8
      cases hPc : P with
      | zero => exact absurd hPc hPne
      | some hns => exact congrArg Prod.fst (pointWrite_coordinates (.some hns) zeroBasisState)
    · rw [pointWrite_frame P zeroBasisState w (fun hm => by
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hx | hy | rfl
        · exact hX ⟨by omega, by omega⟩
        · exact hY ⟨by omega, by omega⟩
        · exact h8 rfl)]; rfl
  have hs'_eq : s' = phaseWordState (bankW d.k) (wireValues (bankW d.k) s') (pointWrite P zeroBasisState) := by
    have hnd : (bankW d.k).Nodup := List.nodup_range'
    funext w
    by_cases hwb : w ∈ bankW d.k
    · exact (List.map_inj_left.mp (phaseWordState_word (bankW d.k) hnd (wireValues (bankW d.k) s') (List.length_map _) _) w hwb).symm
    · rw [phaseWordState_frame (bankW d.k) _ _ w hwb]
      have hns : w ≠ signW d.k := fun he => hwb (he ▸ by rw [bankW, List.mem_range'_1]; simp [signW])
      have hnb : w ∉ bitsW d.k := fun hb => hwb (by rw [bitsW, List.mem_range'_1] at hb; rw [bankW, List.mem_range'_1]; omega)
      simp only [s', signFlipState, if_neg hns, if_neg hnb, t]
      rw [phaseWordState_frame (bankW d.k) input _ w hwb]
  refine ⟨hcl, P, hs'_eq, ?_⟩
  dsimp only [s', t]
  rw [hbits.1, hbits.2]
  by_cases hv : boolWordToNat input < 2 ^ d.k
  · simpa only [hv, decide_true, ↓reduceIte] using hgood
  · simpa only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] using hgood

theorem badStep460_le_badBoundW460 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) ψ)
    let Cfn : Nat → Point := fun v =>
      constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
    let negFn : Nat → Bool := fun v => decide (v < 2 ^ d.k)
    normSq (restrictState (fun s => ¬ GoodDet1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s)) χ) ≤
      badBoundW460 d.width wpre Cfn negFn (pointMass ψ) := by
  classical
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  dsimp only
  set χ := Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) ψ)
  set Cfn : Nat → Point := fun v =>
    constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
  set negFn : Nat → Bool := fun v => decide (v < 2 ^ d.k)
  set χ_bad := restrictState (fun s => ¬ GoodDet1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s)) χ
  obtain ⟨hχ_sup, hχ_eval⟩ := bankW_prep_eval d.k d.hk pre wpre hpre ψ hψ
  let sliceFinset (input : List Bool) : Finset BasisState :=
    (signedBadList460 (Cfn (boolWordToNat input)) (negFn (boolWordToNat input))).toFinset.image
      (fun P => phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))
  let badFinset : Finset BasisState :=
    (fourierOutcomes d.width).toFinset.biUnion sliceFinset
  have hsub : χ_bad.support ⊆ badFinset := by
    intro s hs
    have hne : χ_bad s ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [restrictState_apply] at hne
    have hng : ¬ GoodDet1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s) := by
      by_contra hg; simp [hg] at hne
    have hχne : χ s ≠ 0 := by simpa [hng] using hne
    obtain ⟨P, input, hlen, rfl⟩ := hχ_sup s hχne
    have hlenW : input.length = d.width := by simpa [bankW_len, Digit27.width] using hlen
    have hnb : ¬ GoodPointEnv460 (if boolWordToNat input < 2 ^ d.k then -P else P) (Cfn (boolWordToNat input)) :=
      fun hg => hng (phaseWordState_signFlip_goodDet Q hQ hn d P input hlenW hg)
    have hCne : Cfn (boolWordToNat input) ≠ 0 := wide27_nonzero Q hQ hn d _
    have hmem_bl := not_goodPointEnv460_mem_badList460 hCne hnb
    have hmem_sbl : P ∈ signedBadList460 (Cfn (boolWordToNat input)) (negFn (boolWordToNat input)) := by
      unfold signedBadList460
      by_cases hv : boolWordToNat input < 2 ^ d.k
      · simp only [negFn, hv, decide_true, ↓reduceIte] at hmem_bl ⊢
        exact List.mem_map.mpr ⟨-P, hmem_bl, neg_neg P⟩
      · simp only [negFn, hv, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem_bl ⊢
        exact hmem_bl
    exact Finset.mem_biUnion.mpr ⟨input, List.mem_toFinset.mpr ((fourierOutcomes_mem d.width input).mpr hlenW),
      Finset.mem_image.mpr ⟨P, List.mem_toFinset.mpr hmem_sbl, rfl⟩⟩
  have hmass_eq : normSq χ_bad = ∑ s ∈ χ_bad.support, Complex.normSq (χ_bad s) := by
    unfold normSq Quantum.inner; rw [Finsupp.sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro s _; rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hle1 : normSq χ_bad ≤ ∑ s ∈ badFinset, Complex.normSq (χ s) := by
    rw [hmass_eq]
    calc ∑ s ∈ χ_bad.support, Complex.normSq (χ_bad s)
        ≤ ∑ s ∈ χ_bad.support, Complex.normSq (χ s) := by
          apply Finset.sum_le_sum; intro s _
          dsimp only [χ_bad]; rw [restrictState_apply]; split_ifs
          · simp [Complex.normSq_nonneg]
          · exact le_rfl
      _ ≤ ∑ s ∈ badFinset, Complex.normSq (χ s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)
  have hle2 : ∑ s ∈ badFinset, Complex.normSq (χ s) ≤
      ∑ input ∈ (fourierOutcomes d.width).toFinset, ∑ s ∈ sliceFinset input, Complex.normSq (χ s) := by
    dsimp only [badFinset]
    refine Finset.induction_on (fourierOutcomes d.width).toFinset (by simp) (fun a s ha ih => ?_)
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := sliceFinset a) (s₂ := s.biUnion sliceFinset) (f := fun x => Complex.normSq (χ x))
    have hnn : 0 ≤ ∑ x ∈ sliceFinset a ∩ s.biUnion sliceFinset, Complex.normSq (χ x) :=
      Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    linarith
  have hslice_eq : ∀ input ∈ (fourierOutcomes d.width).toFinset,
      ∑ s ∈ sliceFinset input, Complex.normSq (χ s) =
        ((1 : ℝ) / (2 : ℝ) ^ d.width) * (Complex.normSq (wpre (boolWordToNat input)) *
          ∑ P ∈ (signedBadList460 (Cfn (boolWordToNat input)) (negFn (boolWordToNat input))).toFinset, pointMass ψ P) := by
    intro input hi
    have hlenW : input.length = d.width := (fourierOutcomes_mem d.width input).mp (List.mem_toFinset.mp hi)
    dsimp only [sliceFinset]
    rw [Finset.sum_image (fun P₁ _ P₂ _ heq => (phaseWordState_bankW_inj d.hk hlenW hlenW heq).1), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro P _
    dsimp only [χ]
    rw [hχ_eval P input hlenW, map_mul, map_mul, sqrt2_inv_normSq_pow]
    unfold pointMass Digit27.width; ring
  have hsum_eq : ∑ input ∈ (fourierOutcomes d.width).toFinset, ∑ s ∈ sliceFinset input, Complex.normSq (χ s) =
      badBoundW460 d.width wpre Cfn negFn (pointMass ψ) := by
    rw [Finset.sum_congr rfl hslice_eq, ← Finset.mul_sum]
    unfold badBoundW460; congr 1
    exact List.sum_toFinset _ (fourierOutcomes_nodup d.width)
  linarith

private theorem indicatorMass_le_badBoundWList (Q : Point) (d : Digit27)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ)
    (Pred : BasisState → Prop) (L : Point → Bool → List Point)
    (hcov : ∀ (P : Point) (input : List Bool), input.length = d.width →
      Pred (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) →
      P ∈ L (constantPoint Q (wideCoeffs27 d (rows1355 d.k (if boolWordToNat input < 2 ^ d.k then 2 ^ d.k - 1 - boolWordToNat input else boolWordToNat input - 2 ^ d.k))))
            (decide (boolWordToNat input < 2 ^ d.k))) :
    let χ := Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) ψ)
    let Cfn : Nat → Point := fun v =>
      constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
    let negFn : Nat → Bool := fun v => decide (v < 2 ^ d.k)
    (∑ s ∈ χ.support, (if Pred s then (1 : ℝ) else 0) * Complex.normSq (χ s)) ≤
      badBoundWList L d.width wpre Cfn negFn (pointMass ψ) := by
  classical
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  dsimp only
  set χ := Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) ψ)
  set Cfn : Nat → Point := fun v =>
    constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
  set negFn : Nat → Bool := fun v => decide (v < 2 ^ d.k)
  obtain ⟨hχ_sup, hχ_eval⟩ := bankW_prep_eval d.k d.hk pre wpre hpre ψ hψ
  let sliceFinset (input : List Bool) : Finset BasisState :=
    (L (Cfn (boolWordToNat input)) (negFn (boolWordToNat input))).toFinset.image
      (fun P => phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))
  let badFinset : Finset BasisState :=
    (fourierOutcomes d.width).toFinset.biUnion sliceFinset
  have hsub : χ.support.filter Pred ⊆ badFinset := by
    intro s hs
    obtain ⟨hsup, hp⟩ := Finset.mem_filter.mp hs
    obtain ⟨P, input, hlen, rfl⟩ := hχ_sup s (Finsupp.mem_support_iff.mp hsup)
    have hlenW : input.length = d.width := by simpa [bankW_len, Digit27.width] using hlen
    exact Finset.mem_biUnion.mpr ⟨input, List.mem_toFinset.mpr ((fourierOutcomes_mem d.width input).mpr hlenW),
      Finset.mem_image.mpr ⟨P, List.mem_toFinset.mpr (hcov P input hlenW hp), rfl⟩⟩
  have hle1 : (∑ s ∈ χ.support, (if Pred s then (1 : ℝ) else 0) * Complex.normSq (χ s)) ≤
      ∑ s ∈ badFinset, Complex.normSq (χ s) := by
    have hfilt : (∑ s ∈ χ.support, (if Pred s then (1 : ℝ) else 0) * Complex.normSq (χ s)) =
        ∑ s ∈ χ.support.filter Pred, Complex.normSq (χ s) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp
    rw [hfilt]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)
  have hle2 : ∑ s ∈ badFinset, Complex.normSq (χ s) ≤
      ∑ input ∈ (fourierOutcomes d.width).toFinset, ∑ s ∈ sliceFinset input, Complex.normSq (χ s) := by
    dsimp only [badFinset]
    refine Finset.induction_on (fourierOutcomes d.width).toFinset (by simp) (fun a s ha ih => ?_)
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := sliceFinset a) (s₂ := s.biUnion sliceFinset) (f := fun x => Complex.normSq (χ x))
    have hnn : 0 ≤ ∑ x ∈ sliceFinset a ∩ s.biUnion sliceFinset, Complex.normSq (χ x) :=
      Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    linarith
  have hslice_eq : ∀ input ∈ (fourierOutcomes d.width).toFinset,
      ∑ s ∈ sliceFinset input, Complex.normSq (χ s) =
        ((1 : ℝ) / (2 : ℝ) ^ d.width) * (Complex.normSq (wpre (boolWordToNat input)) *
          ∑ P ∈ (L (Cfn (boolWordToNat input)) (negFn (boolWordToNat input))).toFinset, pointMass ψ P) := by
    intro input hi
    have hlenW : input.length = d.width := (fourierOutcomes_mem d.width input).mp (List.mem_toFinset.mp hi)
    dsimp only [sliceFinset]
    rw [Finset.sum_image (fun P₁ _ P₂ _ heq => (phaseWordState_bankW_inj d.hk hlenW hlenW heq).1), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro P _
    dsimp only [χ]
    rw [hχ_eval P input hlenW, map_mul, map_mul, sqrt2_inv_normSq_pow]
    unfold pointMass Digit27.width; ring
  have hsum_eq : ∑ input ∈ (fourierOutcomes d.width).toFinset, ∑ s ∈ sliceFinset input, Complex.normSq (χ s) =
      badBoundWList L d.width wpre Cfn negFn (pointMass ψ) := by
    rw [Finset.sum_congr rfl hslice_eq, ← Finset.mul_sum]
    unfold badBoundWList; congr 1
    exact List.sum_toFinset _ (fourierOutcomes_nodup d.width)
  linarith

theorem weightedCoinStep_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre : ∀ P : Point, Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)))).sum)
    (ψ : State) (hψ : PointSupported ψ) :
    let χ := Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) ψ)
    let Cfn : Nat → Point := fun v =>
      constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
    let negFn : Nat → Bool := fun v => decide (v < 2 ^ d.k)
    weightedMass (fun s => coinBadFrac1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s)) χ ≤
      coinBaseFrac * normSq χ + lateBoundW d.width wpre Cfn negFn (pointMass ψ) := by
  classical
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  dsimp only
  set χ := Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) ψ)
  set Cfn : Nat → Point := fun v =>
    constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k)))
  set negFn : Nat → Bool := fun v => decide (v < 2 ^ d.k)
  let Pred1 (T : Nat) (s : BasisState) : Prop :=
    let s' := signFlipState d.k s
    match pointStateCoordinates s', constantPoint Q (wideCoeffs27 d (rows1355 d.k (tableAddressValue (bitsW d.k) s'))) with
    | (false, xP, _), .some (x := xC) _ =>
        xP ≠ xC ∧ (ECDSAAdd.SkywalkNat.step^[T] (ECDSAAdd.SkywalkNat.init (PMFusedStep1.oddLiftNat (xC - xP).val) ECDSAAdd.p)).u ≠ 0
    | _, _ => False
  let Pred2 (T : Nat) (s : BasisState) : Prop :=
    let s' := signFlipState d.k s
    match pointStateCoordinates s', constantPoint Q (wideCoeffs27 d (rows1355 d.k (tableAddressValue (bitsW d.k) s'))) with
    | (false, xP, yP), .some (x := xC) (y := yC) _ =>
        let yP' : ShorECDLP.Fp := if s' (signW d.k) then -yP else yP
        xP ≠ xC ∧ Secp256k1.genericX xP yP' xC yC ≠ xC ∧
        (ECDSAAdd.SkywalkNat.step^[T] (ECDSAAdd.SkywalkNat.init (PMFusedStep1.oddLiftNat (xC - Secp256k1.genericX xP yP' xC yC).val) ECDSAAdd.p)).u ≠ 0
    | _, _ => False
  have hpoint_eq (s : BasisState) :
      coinBadFrac1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s) =
        coinBaseFrac +
        ((List.range' 414 25).map (fun t =>
          ((lateDivWeightPPB t : ℝ) / 1000000000) * (if Pred1 t s then (1 : ℝ) else 0) +
          ((lateMulWeightPPB t : ℝ) / 1000000000) * (if Pred2 t s then (1 : ℝ) else 0))).sum := by
    have hsum_zero : ∀ (ts : List Nat), (ts.map (fun _ => (0 : ℝ))).sum = 0 := fun ts => by
      induction ts with | nil => rfl | cons _ _ ih => simp [ih]
    have hsum_add : ∀ (ts : List Nat) (f g : Nat → ℝ),
        (ts.map f).sum + (ts.map g).sum = (ts.map (fun t => f t + g t)).sum := fun ts f g => by
      induction ts with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    have hite (n : Nat) (c : ℝ) : (if n = 0 then (0 : ℝ) else c) = c * (if ¬n = 0 then 1 else 0) := by
      by_cases h : n = 0 <;> simp [h]
    unfold coinBadFrac1355
    dsimp only [Pred1, Pred2]
    cases pointStateCoordinates (signFlipState d.k s) with
    | mk inf xy =>
      cases inf
      · cases xy with
        | mk xP yP =>
          cases constantPoint Q (wideCoeffs27 d (rows1355 d.k (tableAddressValue (bitsW d.k) (signFlipState d.k s)))) with
          | zero => simp [hsum_zero]
          | @some xC yC hC =>
            dsimp only
            by_cases hx : xP = xC
            · simp [hx, hsum_zero]
            · simp only [hx, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
              unfold lateDenomWeightDiv lateDenomWeightMul
              generalize List.range' 414 25 = ts
              by_cases hxR : Secp256k1.genericX xP (if signFlipState d.k s (signW d.k) = true then -yP else yP) xC yC = xC
              · simp only [hxR, ↓reduceIte, not_true_eq_false, false_and, mul_zero, add_zero]
                apply congrArg (coinBaseFrac + ·); apply congrArg List.sum; apply List.map_congr_left; intro t _
                rw [hite]
              · simp only [hxR, ↓reduceIte, not_false_eq_true, true_and]
                rw [hsum_add]; apply congrArg (coinBaseFrac + ·); apply congrArg List.sum; apply List.map_congr_left; intro t _
                rw [hite, hite]
      · simp [hsum_zero]
  have hcoord_pw (P : Point) (input : List Bool) :
      pointStateCoordinates (signFlipState d.k (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))) =
        pointStateCoordinates (pointWrite P zeroBasisState) := by
    rw [signFlipState_pointStateCoordinates d.k d.hk]
    have hfr (w : Wire) (hw : w ∈ pointLogicalWires) :
        phaseWordState (bankW d.k) input (pointWrite P zeroBasisState) w = pointWrite P zeroBasisState w :=
      phaseWordState_frame (bankW d.k) input _ w (fun hb => bankW_not_point d.hk w hb hw)
    simp only [pointStateCoordinates,
      show wireValues (List.range' 263 256) (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) =
        wireValues (List.range' 263 256) (pointWrite P zeroBasisState) from
        List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionX, hw])),
      show wireValues (List.range' 580 256) (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)) =
        wireValues (List.range' 580 256) (pointWrite P zeroBasisState) from
        List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionYInf, hw])),
      hfr 838 (by simp [pointLogicalWires, pointCorrectionYInf])]
  have hcov1 (T : Nat) (P : Point) (input : List Bool) (hlen : input.length = d.width)
      (hp : Pred1 T (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))) :
      P ∈ signedLateBadList1 T (Cfn (boolWordToNat input)) (negFn (boolWordToNat input)) := by
    have hbits := signFlipState_bits_val d.k input (by simpa [Digit27.width] using hlen) (pointWrite P zeroBasisState)
    dsimp only [Pred1] at hp
    rw [hcoord_pw, hbits.2] at hp
    cases hP : P with
    | zero => rw [hP, pointWrite_coordinates] at hp; exact False.elim hp
    | @some xP yP hnsP =>
      rw [hP, pointWrite_coordinates] at hp
      cases hC_eq : Cfn (boolWordToNat input) with
      | zero => dsimp only [Cfn] at hC_eq; rw [hC_eq] at hp; exact False.elim hp
      | @some xC yC hnsC =>
        dsimp only [Cfn] at hC_eq; rw [hC_eq] at hp
        obtain ⟨hxne, hu⟩ := hp
        unfold signedLateBadList1
        by_cases hv : boolWordToNat input < 2 ^ d.k
        · simp only [negFn, hv, decide_true, ↓reduceIte]
          have hns_neg : curve.toAffine.Nonsingular xP (-yP) := by
            simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hnsP
          have hm := mem_lateBadList1 hns_neg hnsC hxne hu
          refine List.mem_map.mpr ⟨.some hns_neg, hm, ?_⟩
          rw [WeierstrassCurve.Affine.Point.neg_some]
          simp [WeierstrassCurve.Affine.negY, curve]
        · simp only [negFn, hv, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact mem_lateBadList1 hnsP hnsC hxne hu
  have hcov2 (T : Nat) (P : Point) (input : List Bool) (hlen : input.length = d.width)
      (hp : Pred2 T (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState))) :
      P ∈ signedLateBadList2 T (Cfn (boolWordToNat input)) (negFn (boolWordToNat input)) := by
    have hbits := signFlipState_bits_val d.k input (by simpa [Digit27.width] using hlen) (pointWrite P zeroBasisState)
    dsimp only [Pred2] at hp
    rw [hcoord_pw, hbits.1, hbits.2] at hp
    cases hP : P with
    | zero => rw [hP, pointWrite_coordinates] at hp; exact False.elim hp
    | @some xP yP hnsP =>
      rw [hP, pointWrite_coordinates] at hp
      cases hC_eq : Cfn (boolWordToNat input) with
      | zero => dsimp only [Cfn] at hC_eq; rw [hC_eq] at hp; exact False.elim hp
      | @some xC yC hnsC =>
        dsimp only [Cfn] at hC_eq; rw [hC_eq] at hp
        obtain ⟨hxne, hxRne, hu⟩ := hp
        unfold signedLateBadList2
        by_cases hv : boolWordToNat input < 2 ^ d.k
        · simp only [negFn, hv, decide_true, ↓reduceIte] at hxRne hu ⊢
          have hns_neg : curve.toAffine.Nonsingular xP (-yP) := by
            simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hnsP
          have hm := mem_lateBadList2 hns_neg hnsC hxne hxRne hu
          refine List.mem_map.mpr ⟨.some hns_neg, hm, ?_⟩
          rw [WeierstrassCurve.Affine.Point.neg_some]
          simp [WeierstrassCurve.Affine.negY, curve]
        · simp only [negFn, hv, decide_false, Bool.false_eq_true, ↓reduceIte] at hxRne hu ⊢
          exact mem_lateBadList2 hnsP hnsC hxne hxRne hu
  have hb1 := fun T => indicatorMass_le_badBoundWList Q d pre wpre hpre ψ hψ (Pred1 T) (signedLateBadList1 T) (hcov1 T)
  have hb2 := fun T => indicatorMass_le_badBoundWList Q d pre wpre hpre ψ hψ (Pred2 T) (signedLateBadList2 T) (hcov2 T)
  have hnorm_full : normSq χ = ∑ s ∈ χ.support, Complex.normSq (χ s) :=
    ApproximatePhase34.mass_on χ χ.support (Finset.Subset.refl _)
  have hwm_eq : weightedMass (fun s => coinBadFrac1355 d.k (wideCoeffs27 d) Q (signFlipState d.k s)) χ =
      coinBaseFrac * normSq χ +
      ((List.range' 414 25).map (fun t =>
        ((lateDivWeightPPB t : ℝ) / 1000000000) *
          (∑ s ∈ χ.support, (if Pred1 t s then (1 : ℝ) else 0) * Complex.normSq (χ s)) +
        ((lateMulWeightPPB t : ℝ) / 1000000000) *
          (∑ s ∈ χ.support, (if Pred2 t s then (1 : ℝ) else 0) * Complex.normSq (χ s)))).sum := by
    have hswap : ∀ (ts : List Nat) (f : Nat → BasisState → ℝ),
        (ts.map (fun t => ∑ s ∈ χ.support, f t s)).sum =
        ∑ s ∈ χ.support, (ts.map (fun t => f t s)).sum := fun ts f => by
      induction ts with
      | nil => simp
      | cons t rest ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    have hmul_sum : ∀ (ts : List Nat) (f : Nat → ℝ) (c : ℝ),
        (ts.map f).sum * c = (ts.map (fun t => f t * c)).sum := fun ts f c => by
      induction ts with
      | nil => simp
      | cons t rest ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
    unfold weightedMass; rw [hnorm_full, Finset.mul_sum]
    have hrhs : ((List.range' 414 25).map (fun t =>
        ((lateDivWeightPPB t : ℝ) / 1000000000) *
          (∑ s ∈ χ.support, (if Pred1 t s then (1 : ℝ) else 0) * Complex.normSq (χ s)) +
        ((lateMulWeightPPB t : ℝ) / 1000000000) *
          (∑ s ∈ χ.support, (if Pred2 t s then (1 : ℝ) else 0) * Complex.normSq (χ s)))).sum =
        ∑ s ∈ χ.support, ((List.range' 414 25).map (fun t =>
          (((lateDivWeightPPB t : ℝ) / 1000000000) * (if Pred1 t s then (1 : ℝ) else 0) +
           ((lateMulWeightPPB t : ℝ) / 1000000000) * (if Pred2 t s then (1 : ℝ) else 0)) *
            Complex.normSq (χ s))).sum := by
      rw [← hswap]
      apply congrArg List.sum; apply List.map_congr_left; intro t _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hrhs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _
    dsimp only; rw [hpoint_eq s, add_mul, hmul_sum]
  rw [hwm_eq]; unfold lateBoundW
  refine add_le_add le_rfl (list_sum_map_le _ _ _ fun t _ => ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (hb1 t) (by positivity))
    (mul_le_mul_of_nonneg_left (hb2 t) (by positivity))

private theorem sum_fourierOutcomes_one (w : Nat) :
    ((fourierOutcomes w).map (fun _ => Complex.normSq (1 : ℂ))).sum = (2 : ℝ) ^ w := by
  have hmap : (fourierOutcomes w).map (fun _ => Complex.normSq (1 : ℂ)) =
      List.replicate (fourierOutcomes w).length (1 : ℝ) := by simp [List.map_const']
  rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one, fourierOutcomes_length_eq]; norm_cast

private theorem sum_fourierOutcomes17_sine :
    ((fourierOutcomes 17).map (fun input =>
      Complex.normSq (sineWeight3Pi32 14 (boolWordToNat input / 2 ^ 3)))).sum = (2 : ℝ) ^ 17 := by
  rw [show (17 : Nat) = 3 + 14 from rfl, fourierOutcomes_add 3 14, flatMap_sum_real]
  have hinner : ∀ a ∈ fourierOutcomes 3,
      ((fourierOutcomes 14).map (fun b =>
        Complex.normSq (sineWeight3Pi32 14 (boolWordToNat (a ++ b) / 2 ^ 3)))).sum = 16384 := by
    intro a ha
    have hal : a.length = 3 := (fourierOutcomes_mem 3 a).mp ha
    have hcongr : ∀ b ∈ fourierOutcomes 14,
        Complex.normSq (sineWeight3Pi32 14 (boolWordToNat (a ++ b) / 2 ^ 3)) =
          Complex.normSq (sineWeight3Pi32 14 (boolWordToNat b)) := by
      intro b _
      rw [boolWordToNat_append, hal, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 3),
        Nat.div_eq_of_lt (by simpa [hal] using boolWordToNat_lt_pow_two a), Nat.zero_add]
    rw [List.map_congr_left hcongr,
      list_sum_fourierOutcomes_eq_range 14 (fun u => Complex.normSq (sineWeight3Pi32 14 u)),
      Window3Pi32.sineWeight3Pi32_sum_normSq 14 (by decide)]
    norm_num
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left hinner]
  have hrep : (fourierOutcomes 3).map (fun _ => (16384 : ℝ)) =
      List.replicate (fourierOutcomes 3).length (16384 : ℝ) := by simp [List.map_const']
  rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq]; norm_num

theorem maxBound_stepDistW (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (M : ℝ) (hM : 0 ≤ M)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D : Point → ℝ) (hD : MaxBound M D) :
    MaxBound M (stepDistW w wpre delta D) := by
  refine ⟨fun P' => mul_nonneg (by positivity) (List.sum_nonneg (fun r hr => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact mul_nonneg (Complex.normSq_nonneg _) (hD.1 _))), fun P' => ?_⟩
  unfold stepDistW
  have h1 : ((fourierOutcomes w).map (fun inp =>
      Complex.normSq (wpre (boolWordToNat inp)) * D (P' - delta (boolWordToNat inp)))).sum ≤
      ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)) * M)).sum :=
    list_sum_map_le _ _ _ (fun inp _ => mul_le_mul_of_nonneg_left (hD.2 _) (Complex.normSq_nonneg _))
  have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
      (xs.map (fun x => f x * r)).sum = (xs.map f).sum * r := fun xs f r => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, add_mul]
  rw [hmr, hw] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)).trans_eq (by field_simp)

theorem l1Bound_stepDistW (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point) (E : ℝ) (hE : 0 ≤ E)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D : Point → ℝ) (hD : L1Bound E D) :
    L1Bound E (stepDistW w wpre delta D) := by
  refine ⟨fun P' => mul_nonneg (by positivity) (List.sum_nonneg (fun r hr => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact mul_nonneg (Complex.normSq_nonneg _) (hD.1 _))), fun S => ?_⟩
  have hswap : ∀ (xs : List (List Bool)) (f : List Bool → Point → ℝ),
      ∑ P' ∈ S, (xs.map (fun inp => f inp P')).sum = (xs.map (fun inp => ∑ P' ∈ S, f inp P')).sum := by
    intro xs f; induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  unfold stepDistW
  rw [← Finset.mul_sum, hswap]
  have h1 : ((fourierOutcomes w).map (fun inp =>
      ∑ P' ∈ S, Complex.normSq (wpre (boolWordToNat inp)) * D (P' - delta (boolWordToNat inp)))).sum ≤
      ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)) * E)).sum := by
    apply list_sum_map_le; intro inp _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    have hinj : Function.Injective (fun P' : Point => P' - delta (boolWordToNat inp)) :=
      fun a b hab => sub_left_inj.mp hab
    have himg : ∑ P' ∈ S, D (P' - delta (boolWordToNat inp)) =
        ∑ P ∈ S.image (fun P' => P' - delta (boolWordToNat inp)), D P :=
      (Finset.sum_image (fun a _ b _ h => hinj h)).symm
    rw [himg]; exact hD.2 _
  have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
      (xs.map (fun x => f x * r)).sum = (xs.map f).sum * r := fun xs f r => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, add_mul]
  rw [hmr, hw] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)).trans_eq (by field_simp)

theorem badBoundW460_decomp (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D₁ D₂ : Point → ℝ) (hD₁ : MaxBound M D₁) (hD₂ : L1Bound E D₂) :
    badBoundW460 w wpre Cfn negFn (fun P => D₁ P + D₂ P) ≤
      (4 + 8 * (badStackOdd460.card : ℝ) +
       16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) +
       19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) +
       3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW)) * M + E := by
  unfold badBoundW460
  let B : ℝ := 4 + 8 * (badStackOdd460.card : ℝ) +
    16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) +
    19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) +
    3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW)
  have h1 : ((fourierOutcomes w).map (fun inp =>
      let v := boolWordToNat inp
      Complex.normSq (wpre v) * ∑ P ∈ (signedBadList460 (Cfn v) (negFn v)).toFinset, (D₁ P + D₂ P))).sum ≤
      ((fourierOutcomes w).map (fun inp =>
        Complex.normSq (wpre (boolWordToNat inp)) * (B * M + E))).sum := by
    apply list_sum_map_le; intro inp _
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    rw [Finset.sum_add_distrib]
    have hA : ∑ P ∈ (signedBadList460 (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset, D₁ P ≤
        B * M := by
      have hs1 : ∑ P ∈ (signedBadList460 (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset, D₁ P ≤
          ((signedBadList460 (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset.card : ℝ) * M := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (fun P _ => hD₁.2 P)
      have hc1 : ((signedBadList460 (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset.card : ℝ) ≤ B := by
        have hlen := (List.toFinset_card_le _).trans (signedBadList460_length_le (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp)))
        dsimp only [B]; exact_mod_cast hlen
      exact hs1.trans (mul_le_mul_of_nonneg_right hc1 hM)
    have hB : ∑ P ∈ (signedBadList460 (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset, D₂ P ≤ E :=
      hD₂.2 _
    linarith
  have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
      (xs.map (fun x => f x * r)).sum = (xs.map f).sum * r := fun xs f r => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, add_mul]
  rw [hmr, hw] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)).trans_eq (by dsimp only [B]; field_simp)

theorem badBoundWList_decomp (L : Point → Bool → List Point) (B : ℝ)
    (hB : ∀ C neg, ((L C neg).length : ℝ) ≤ B)
    (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D₁ D₂ : Point → ℝ) (hD₁ : MaxBound M D₁) (hD₂ : L1Bound E D₂) :
    badBoundWList L w wpre Cfn negFn (fun P => D₁ P + D₂ P) ≤ B * M + E := by
  unfold badBoundWList
  have h1 : ((fourierOutcomes w).map (fun inp =>
      let v := boolWordToNat inp
      Complex.normSq (wpre v) * ∑ P ∈ (L (Cfn v) (negFn v)).toFinset, (D₁ P + D₂ P))).sum ≤
      ((fourierOutcomes w).map (fun inp =>
        Complex.normSq (wpre (boolWordToNat inp)) * (B * M + E))).sum := by
    apply list_sum_map_le; intro inp _
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    rw [Finset.sum_add_distrib]
    have hA : ∑ P ∈ (L (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset, D₁ P ≤ B * M := by
      have hs1 : ∑ P ∈ (L (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset, D₁ P ≤
          ((L (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset.card : ℝ) * M := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun P _ => hD₁.2 P)
      have hc1 : ((L (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset.card : ℝ) ≤ B :=
        ((Nat.cast_le (α := ℝ)).mpr (List.toFinset_card_le _)).trans (hB _ _)
      exact hs1.trans (mul_le_mul_of_nonneg_right hc1 hM)
    have hB' : ∑ P ∈ (L (Cfn (boolWordToNat inp)) (negFn (boolWordToNat inp))).toFinset, D₂ P ≤ E := hD₂.2 _
    linarith
  have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
      (xs.map (fun x => f x * r)).sum = (xs.map f).sum * r := fun xs f r => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, add_mul]
  rw [hmr, hw] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ w)).trans_eq (by field_simp)

theorem lateBoundW_decomp (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hw : ((fourierOutcomes w).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ w)
    (D₁ D₂ : Point → ℝ) (hD₁ : MaxBound M D₁) (hD₂ : L1Bound E D₂) :
    lateBoundW w wpre Cfn negFn (fun P => D₁ P + D₂ P) ≤
      ((List.range' 414 25).map (fun t =>
        (((lateDivWeightPPB t + lateMulWeightPPB t : Nat) : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum * M +
      ((((List.range' 414 25).map (fun t => lateDivWeightPPB t + lateMulWeightPPB t)).sum : Nat) : ℝ) / 1000000000 * E := by
  have hb1 (T : Nat) := badBoundWList_decomp (signedLateBadList1 T) (4 * ((badStackOddT T).card : ℝ))
    (fun C neg => by exact_mod_cast signedLateBadList1_length_le T C neg) w wpre Cfn negFn M E hM hE hw D₁ D₂ hD₁ hD₂
  have hb2 (T : Nat) := badBoundWList_decomp (signedLateBadList2 T) (4 * ((badStackOddT T).card : ℝ))
    (fun C neg => by exact_mod_cast signedLateBadList2_length_le T C neg) w wpre Cfn negFn M E hM hE hw D₁ D₂ hD₁ hD₂
  unfold lateBoundW
  have haux : ∀ (ts : List Nat),
      (ts.map (fun t =>
        ((lateDivWeightPPB t : ℝ) / 1000000000) * badBoundWList (signedLateBadList1 t) w wpre Cfn negFn (fun P => D₁ P + D₂ P) +
        ((lateMulWeightPPB t : ℝ) / 1000000000) * badBoundWList (signedLateBadList2 t) w wpre Cfn negFn (fun P => D₁ P + D₂ P))).sum ≤
      (ts.map (fun t => (((lateDivWeightPPB t + lateMulWeightPPB t : Nat) : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum * M +
      (((ts.map (fun t => lateDivWeightPPB t + lateMulWeightPPB t)).sum : Nat) : ℝ) / 1000000000 * E := by
    intro ts; induction ts with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      simp only [Nat.cast_add] at ih
      have h1 := mul_le_mul_of_nonneg_left (hb1 t) (by positivity : (0 : ℝ) ≤ (lateDivWeightPPB t : ℝ) / 1000000000)
      have h2 := mul_le_mul_of_nonneg_left (hb2 t) (by positivity : (0 : ℝ) ≤ (lateMulWeightPPB t : ℝ) / 1000000000)
      have hrhs :
          ((lateDivWeightPPB t : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ) * M + E) +
          ((lateMulWeightPPB t : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ) * M + E) +
          ((rest.map (fun t => (((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum * M +
          (((rest.map (fun t => lateDivWeightPPB t + lateMulWeightPPB t)).sum : Nat) : ℝ) / 1000000000 * E) =
          ((((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)) +
          (rest.map (fun t => (((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum) * M +
          ((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ) +
          (((rest.map (fun t => lateDivWeightPPB t + lateMulWeightPPB t)).sum : Nat) : ℝ)) / 1000000000 * E := by ring
      linarith
  exact haux (List.range' 414 25)

private theorem badMass_perWindow_le :
    (4 + 8 * (badStackOdd460.card : ℝ) +
      16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) +
      19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) +
      3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW) +
      ((List.range' 414 25).map (fun t =>
        (((lateDivWeightPPB t + lateMulWeightPPB t : Nat) : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum) * ((1 : ℝ) / (2 : ℝ) ^ 256) +
      (1 + ((((List.range' 414 25).map (fun t => lateDivWeightPPB t + lateMulWeightPPB t)).sum : Nat) : ℝ) / 1000000000) * ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256) +
      coinBaseFrac ≤
      85503089 / 1000000000000 := by
  have hcard := badStackOdd460_card
  have hppb_sum : ((List.range' 414 25).map (fun t => lateDivWeightPPB t + lateMulWeightPPB t)).sum = 5561876 := by decide
  have hprod_sum : ((List.range' 414 25).map (fun t => (lateDivWeightPPB t + lateMulWeightPPB t) * 4 * lateSkyNum12 t)).sum = 1393563665318252 := by decide
  have hlate_card : ((List.range' 414 25).map (fun t =>
      (((lateDivWeightPPB t + lateMulWeightPPB t : Nat) : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum ≤
      (1393563665318252 : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256 := by
    have haux : ∀ (ts : List Nat),
        (∀ t ∈ ts, ((badStackOddT t).card : ℝ) ≤ (lateSkyNum12 t : ℝ) / 10 ^ 12 * (2 : ℝ) ^ 256) →
        (ts.map (fun t => (((lateDivWeightPPB t + lateMulWeightPPB t : Nat) : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum ≤
        (((ts.map (fun t => (lateDivWeightPPB t + lateMulWeightPPB t) * 4 * lateSkyNum12 t)).sum : Nat) : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256 := by
      intro ts hts; induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        have ht := hts t List.mem_cons_self
        have hih := ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))
        simp only [Nat.cast_add] at hih
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity : (0 : ℝ) ≤ ((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) / 1000000000)
        have heq : (((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) / 1000000000) * (4 * ((lateSkyNum12 t : ℝ) / 10 ^ 12 * (2 : ℝ) ^ 256)) =
            ((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) * 4 * (lateSkyNum12 t : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256 := by ring
        have hrhs : (((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) * 4 * (lateSkyNum12 t : ℝ) +
            (((rest.map (fun t => (lateDivWeightPPB t + lateMulWeightPPB t) * 4 * lateSkyNum12 t)).sum : Nat) : ℝ)) / 10 ^ 21 * (2 : ℝ) ^ 256 =
            ((lateDivWeightPPB t : ℝ) + (lateMulWeightPPB t : ℝ)) * 4 * (lateSkyNum12 t : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256 +
            (((rest.map (fun t => (lateDivWeightPPB t + lateMulWeightPPB t) * 4 * lateSkyNum12 t)).sum : Nat) : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256 := by ring
        linarith
    have h := haux (List.range' 414 25) (fun t ht => badStackOddT_late_card t ht)
    rw [hprod_sum] at h; simpa only [Nat.cast_ofNat] using h
  rw [hppb_sum]
  have h1 : (4 + 8 * (badStackOdd460.card : ℝ) +
      16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) +
      19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) +
      3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW) +
      ((List.range' 414 25).map (fun t =>
        (((lateDivWeightPPB t + lateMulWeightPPB t : Nat) : ℝ) / 1000000000) * (4 * ((badStackOddT t).card : ℝ)))).sum) * ((1 : ℝ) / (2 : ℝ) ^ 256) ≤
      (4 + 8 * ((6771636143 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256) +
      16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) +
      19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) +
      3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW) +
      (1393563665318252 : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256) * ((1 : ℝ) / (2 : ℝ) ^ 256) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (4 + 8 * ((6771636143 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256) +
      16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) +
      19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) +
      3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW) +
      (1393563665318252 : ℝ) / 10 ^ 21 * (2 : ℝ) ^ 256) * ((1 : ℝ) / (2 : ℝ) ^ 256) =
      4 / (2 : ℝ) ^ 256 + 8 * ((6771636143 : ℝ) / 10 ^ 15) +
      16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) / (2 : ℝ) ^ 256 + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) / (2 : ℝ) ^ 256 +
      19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) / (2 : ℝ) ^ 256 +
      3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW) / (2 : ℝ) ^ 256 +
      (1393563665318252 : ℝ) / 10 ^ 21 := by
    have hp : (2 : ℝ) ^ 256 ≠ 0 := by positivity
    field_simp [hp]
  have h3 : (4 : ℝ) / (2 : ℝ) ^ 256 + 8 * ((6771636143 : ℝ) / 10 ^ 15) +
      16 * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFK) / (2 : ℝ) ^ 256 + 3 * (2 : ℝ) ^ (256 - BodyWindow.ybFK) / (2 : ℝ) ^ 256 +
      19 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - LowQPeripherals.rsubFW) / (2 : ℝ) ^ 256 +
      3 * (YBlinding.cNat : ℝ) * (2 : ℝ) ^ (256 - BodyWindow.ybFW) / (2 : ℝ) ^ 256 +
      (1393563665318252 : ℝ) / 10 ^ 21 +
      (1 + ((5561876 : Nat) : ℝ) / 1000000000) * ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256) +
      coinBaseFrac ≤ 85503089 / 1000000000000 := by
    norm_num [LowQPeripherals.rsubFK, BodyWindow.ybFK, LowQPeripherals.rsubFW, BodyWindow.ybFW, YBlinding.cNat, coinBaseFrac]
  linarith

private theorem badBoundWList_linear_sum (L : Point → Bool → List Point)
    (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    (S.map (fun x => badBoundWList L w wpre Cfn negFn (pointMass x.2))).sum ≤ badBoundWList L w wpre Cfn negFn D := by
  have hsum_comm : ∀ (xs : List (List Bool × State)) (ys : List (List Bool)) (f : (List Bool × State) → List Bool → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro xs ys f; induction xs with
    | nil => simp only [List.map_nil, List.sum_nil]; symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction ys with | nil => simp | cons _ _ ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hmul : ∀ (xs : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := fun xs r f => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  have hswapF : ∀ (xs : List (List Bool × State)) (T : Finset Point) (f : (List Bool × State) → Point → ℝ),
      (xs.map (fun x => ∑ P ∈ T, f x P)).sum = ∑ P ∈ T, (xs.map (fun x => f x P)).sum := by
    intro xs T f; induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  unfold badBoundWList
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply list_sum_map_le; intro inp _
  rw [hmul, hswapF]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  exact Finset.sum_le_sum (fun P _ => hD P)

private theorem lateBoundW_linear_sum (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    (S.map (fun x => lateBoundW w wpre Cfn negFn (pointMass x.2))).sum ≤ lateBoundW w wpre Cfn negFn D := by
  have hsum_comm : ∀ (xs : List (List Bool × State)) (ys : List Nat) (f : (List Bool × State) → Nat → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro xs ys f; induction xs with
    | nil => simp only [List.map_nil, List.sum_nil]; symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction ys with | nil => simp | cons _ _ ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hadd : ∀ (T : List (List Bool × State)) (f g : (List Bool × State) → ℝ),
      (T.map (fun x => f x + g x)).sum = (T.map f).sum + (T.map g).sum := by
    intro T f g; induction T with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hmul : ∀ (T : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (T.map (fun x => r * f x)).sum = r * (T.map f).sum := by
    intro T r f; induction T with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  unfold lateBoundW
  rw [hsum_comm]
  apply list_sum_map_le; intro t _
  rw [hadd, hmul, hmul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (badBoundWList_linear_sum (signedLateBadList1 t) w wpre Cfn negFn S D hD) (by positivity))
    (mul_le_mul_of_nonneg_left (badBoundWList_linear_sum (signedLateBadList2 t) w wpre Cfn negFn S D hD) (by positivity))

private theorem badBoundW460_linear_sum (w : Nat) (wpre : Nat → ℂ) (Cfn : Nat → Point) (negFn : Nat → Bool)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) :
    (S.map (fun x => badBoundW460 w wpre Cfn negFn (pointMass x.2))).sum ≤ badBoundW460 w wpre Cfn negFn D := by
  have hsum_comm : ∀ (xs : List (List Bool × State)) (ys : List (List Bool)) (f : (List Bool × State) → List Bool → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro xs ys f; induction xs with
    | nil => simp only [List.map_nil, List.sum_nil]; symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction ys with | nil => simp | cons _ _ ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hmul : ∀ (xs : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := fun xs r f => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  have hswapF : ∀ (xs : List (List Bool × State)) (T : Finset Point) (f : (List Bool × State) → Point → ℝ),
      (xs.map (fun x => ∑ P ∈ T, f x P)).sum = ∑ P ∈ T, (xs.map (fun x => f x P)).sum := by
    intro xs T f; induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  unfold badBoundW460
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply list_sum_map_le; intro inp _
  rw [hmul, hswapF]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  exact Finset.sum_le_sum (fun P _ => hD P)

private theorem stepDistW_linear_sum (w : Nat) (wpre : Nat → ℂ) (delta : Nat → Point)
    (S : List (List Bool × State)) (D : Point → ℝ)
    (hD : ∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D P) (P' : Point) :
    (S.map (fun x => stepDistW w wpre delta (pointMass x.2) P')).sum ≤ stepDistW w wpre delta D P' := by
  have hsum_comm : ∀ (xs : List (List Bool × State)) (ys : List (List Bool)) (f : (List Bool × State) → List Bool → ℝ),
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
    intro xs ys f; induction xs with
    | nil => simp only [List.map_nil, List.sum_nil]; symm; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction ys with | nil => simp | cons _ _ ihy => simp only [List.map_cons, List.sum_cons]; linarith
  have hmul : ∀ (xs : List (List Bool × State)) (r : ℝ) (f : (List Bool × State) → ℝ),
      (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := fun xs r f => by
    induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
  unfold stepDistW
  rw [hmul, hsum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply list_sum_map_le; intro inp _
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (hD _) (Complex.normSq_nonneg _)

private theorem fourierClear_phaseWord_clean (ws : List Wire) (b : List Bool) (s : BasisState)
    (hcl : Clean ws s) : fourierClear ws.reverse (phaseWordState ws b s) = s := by
  funext w; rw [fourierClear_apply]
  by_cases hw : w ∈ ws
  · simp [hw, hcl w hw]
  · simp [hw, phaseWordState_frame ws b s w hw]

/-- Predicate capturing a well-behaved `CoinApproxWindow` in `Schedule27` for linear `trajBadSum` propagation. -/
structure GoodWin27Data (Q : Point) (w : CoinApproxWindow 1 (readConstant coefficientAt27 Q)) where
  d : Digit27
  wpre : Nat → ℂ
  width_eq : w.model.physical.wires.length = d.width
  wpre_eq : w.wpre = wpre
  wpre_sum : ((fourierOutcomes d.width).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ d.width
  bad_le : ∀ φ, PointSupported φ →
    let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ)
    normSq (restrictState (fun s => ¬ w.goodDet s) χ) + weightedMass w.coinBadFrac χ ≤
      badBoundW460 d.width wpre
        (fun v => constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k))))
        (fun v => decide (v < 2 ^ d.k)) (pointMass φ) +
      lateBoundW d.width wpre
        (fun v => constantPoint Q (wideCoeffs27 d (rows1355 d.k (if v < 2 ^ d.k then 2 ^ d.k - 1 - v else v - 2 ^ d.k))))
        (fun v => decide (v < 2 ^ d.k)) (pointMass φ) +
      coinBaseFrac * normSq φ
  pure_pt : ∀ b ∈ fourierOutcomes w.model.physical.wires.length, ∀ φ, PointSupported φ →
    PointSupported (Finsupp.lmapDomain ℂ ℂ (fun s =>
      fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) φ)
  pure_pm : ∀ b ∈ fourierOutcomes w.model.physical.wires.length, ∀ φ, PointSupported φ → ∀ P',
    pointMass (Finsupp.lmapDomain ℂ ℂ (fun s =>
      fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) φ) P' =
      pointMass φ (P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat b))
  pure_norm : ∀ b ∈ fourierOutcomes w.model.physical.wires.length, ∀ φ, PointSupported φ →
    normSq (Finsupp.lmapDomain ℂ ℂ (fun s =>
      fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) φ) = normSq φ

def GoodWin27 (Q : Point) (w : CoinApproxWindow 1 (readConstant coefficientAt27 Q)) : Prop :=
  Nonempty (GoodWin27Data Q w)

private theorem mkGoodWin27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (d : Digit27)
    (pre : Circuit) (wpre : Nat → ℂ)
    (hpre_noY : (1 : Wire) ∉ circuitWires pre) (hpre_wf : CircuitWellFormed pre)
    (hw_sum : ((fourierOutcomes d.width).map (fun inp => Complex.normSq (wpre (boolWordToNat inp)))).sum = (2 : ℝ) ^ d.width)
    (hpre_exp_gen : ∀ s : BasisState, Clean (bankW d.k) s →
      Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) (ket s)) =
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
          ((fourierOutcomes d.width).map (fun input =>
            wpre (boolWordToNat input) • ket (phaseWordState (bankW d.k) input s))).sum)
    (m : WindowModel (readConstant coefficientAt27 Q))
    (hm_wires : m.physical.wires = (bankW d.k).reverse)
    (hm_ideal : m.ideal = (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q)).comp (Quantum.run pre))
    (phys : Window 2031616) (hphys_wires : phys.wires = (bankW d.k).reverse)
    (hphys_count : phys.count = bodyCoreLen d.k d.hk)
    (hphys_prog : ∀ start, phys.program start =
      (ConditionalCatalyst.compile 1 (literalProgram pre)).append
        (castFinish (congrArg (start + ·) hphys_count.symm)
          (reindexStraight (row27 d) (signedBodyCore1355 d.k d.hk start)))) :
    GoodWin27 Q (mkCoinApprox27 Q hQ hn d pre wpre hpre_noY hpre_wf hpre_exp_gen m hm_wires hm_ideal phys hphys_wires hphys_count hphys_prog) := by
  have hH_wf : CircuitWellFormed ((bankW d.k).map Gate.H) := by
    intro g hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial
  have hpre_exp : ∀ P : Point, Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) (ket (pointWrite P zeroBasisState))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ d.width) •
        ((fourierOutcomes d.width).map (fun input =>
          wpre (boolWordToNat input) • ket (phaseWordState (bankW d.k) input (pointWrite P zeroBasisState)))).sum :=
    fun P => hpre_exp_gen (pointWrite P zeroBasisState) (pointWrite_zero_cleanW d.hk P)
  have hshift (b : List Bool) (hb : b.length = d.width) (P : Point) :
      fourierClear (bankW d.k).reverse
        (signedIdealUpdate d.k (wideCoeffs27 d) Q (phaseWordState (bankW d.k) b (pointWrite P zeroBasisState))) =
      pointWrite (P + Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat b)) zeroBasisState := by
    rw [signedIdealUpdate_phaseWord Q hQ d P b hb]
    exact fourierClear_phaseWord_clean (bankW d.k) b _ (pointWrite_zero_cleanW d.hk _)
  have hinj (b : List Bool) (hb : b.length = d.width) :
      Set.InjOn (fun s => fourierClear (bankW d.k).reverse (signedIdealUpdate d.k (wideCoeffs27 d) Q (phaseWordState (bankW d.k) b s)))
        (pointFamily zeroBasisState) := by
    rintro s₁ ⟨P₁, rfl⟩ s₂ ⟨P₂, rfl⟩ heq
    dsimp only at heq
    rw [hshift b hb P₁, hshift b hb P₂] at heq
    have hP := add_right_cancel (pointWrite_injective zeroBasisState heq)
    subst hP; rfl
  refine ⟨⟨d, wpre, by simp [mkCoinApprox27, hm_wires, bankW_len, Digit27.width], rfl, hw_sum, ?_, ?_, ?_, ?_⟩⟩
  · intro φ hφ
    dsimp only [mkCoinApprox27]
    rw [hm_wires, List.reverse_reverse]
    have hb := badStep460_le_badBoundW460 Q hQ hn d pre wpre hpre_exp φ hφ
    have hwc := weightedCoinStep_le Q hQ hn d pre wpre hpre_exp φ hφ
    have hn1 : normSq (Quantum.run pre (Quantum.run ((bankW d.k).map Gate.H) φ)) = normSq φ := by
      rw [Quantum.normSq_run pre hpre_wf, Quantum.normSq_run _ hH_wf]
    dsimp only at hb hwc
    rw [hn1] at hwc
    linarith
  · intro b hb φ hφ
    dsimp only [mkCoinApprox27]
    rw [hm_wires, List.reverse_reverse]
    have hbl : b.length = d.width := by
      have := (fourierOutcomes_mem _ b).mp hb; simpa [mkCoinApprox27, hm_wires, bankW_len, Digit27.width] using this
    refine Support.linear _ _ _ (fun s hs => ?_) φ hφ
    obtain ⟨P, rfl⟩ := hs
    rw [Mixed.lmap_ket', hshift b hbl P]
    exact supportedOn_ket _ _ ⟨_, rfl⟩
  · intro b hb φ hφ P'
    dsimp only [mkCoinApprox27]
    rw [hm_wires, List.reverse_reverse]
    have hbl : b.length = d.width := by
      have := (fourierOutcomes_mem _ b).mp hb; simpa [mkCoinApprox27, hm_wires, bankW_len, Digit27.width] using this
    let f : BasisState → BasisState := fun s =>
      fourierClear (bankW d.k).reverse (signedIdealUpdate d.k (wideCoeffs27 d) Q (phaseWordState (bankW d.k) b s))
    let P₀ : Point := P' - Width16Schedule.increment (d.base Q) d.width d.exponent (boolWordToNat b)
    have hfP0 : f (pointWrite P₀ zeroBasisState) = pointWrite P' zeroBasisState := by
      dsimp only [f, P₀]; rw [hshift b hbl, sub_add_cancel]
    unfold pointMass
    change Complex.normSq (Finsupp.mapDomain f φ (pointWrite P' zeroBasisState)) = Complex.normSq (φ (pointWrite P₀ zeroBasisState))
    rw [← hfP0]
    have hsub : (↑φ.support : Set BasisState) ⊆ pointFamily zeroBasisState := fun s hs => hφ s (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hs))
    rw [Finsupp.mapDomain_apply' (pointFamily zeroBasisState) φ hsub (hinj b hbl) ⟨P₀, rfl⟩]
  · intro b hb φ hφ
    dsimp only [mkCoinApprox27]
    rw [hm_wires, List.reverse_reverse]
    have hbl : b.length = d.width := by
      have := (fourierOutcomes_mem _ b).mp hb; simpa [mkCoinApprox27, hm_wires, bankW_len, Digit27.width] using this
    exact normSq_lmapDomain_injOn _ ((hinj b hbl).mono (fun s hs => hφ s (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hs))))

/-- Linear inductive propagation of `trajBadSum` across any list of `GoodWin27` windows (NO `sqrt` per window!). -/
theorem trajBadSum_goodWins_bound (Q : Point)
    (ws : List (CoinApproxWindow 1 (readConstant coefficientAt27 Q)))
    (hws : ∀ w ∈ ws, GoodWin27 Q w) :
    ∀ (S : List (List Bool × State)) (D₁ D₂ : Point → ℝ),
      (∀ x ∈ S, PointSupported x.2) →
      MaxBound ((1 : ℝ) / (2 : ℝ) ^ 256) D₁ →
      L1Bound ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256) D₂ →
      (∀ P, (S.map (fun x => pointMass x.2 P)).sum ≤ D₁ P + D₂ P) →
      (S.map (fun x => normSq x.2)).sum ≤ 1 →
      (S.map (fun x => trajBadSum ws x.2)).sum ≤ (ws.length : ℝ) * (85503089 / 1000000000000 : ℝ) := by
  induction ws with
  | nil =>
    intro S _ _ _ _ _ _ _
    have hz : (S.map (fun x => trajBadSum ([] : List (CoinApproxWindow 1 (readConstant coefficientAt27 Q))) x.2)).sum = 0 := by
      induction S with | nil => rfl | cons _ _ ih => simp [trajBadSum, ih]
    rw [hz]; simp
  | cons w ws ih =>
    intro S D₁ D₂ hS hD₁ hD₂ hdom hnorm
    obtain ⟨hgw⟩ := hws w List.mem_cons_self
    have hadd_sum : ∀ (T : List (List Bool × State)) (f g : (List Bool × State) → ℝ),
        (T.map (fun x => f x + g x)).sum = (T.map f).sum + (T.map g).sum := by
      intro T f g; induction T with | nil => simp | cons _ _ ihT => simp only [List.map_cons, List.sum_cons, ihT]; ring
    have hbad_sum : (S.map (fun x =>
        let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)
        normSq (restrictState (fun s => ¬ w.goodDet s) χ) + weightedMass w.coinBadFrac χ)).sum ≤
        85503089 / 1000000000000 := by
      have h1 := list_sum_map_le S _ _ (fun x hx => hgw.bad_le x.2 (hS x hx))
      let Cfn : Nat → Point := fun v => constantPoint Q (wideCoeffs27 hgw.d (rows1355 hgw.d.k (if v < 2 ^ hgw.d.k then 2 ^ hgw.d.k - 1 - v else v - 2 ^ hgw.d.k)))
      let negFn : Nat → Bool := fun v => decide (v < 2 ^ hgw.d.k)
      have hsplit : ∀ (T : List (List Bool × State)) (f g : (List Bool × State) → ℝ) (c : ℝ),
          (T.map (fun x => f x + c * g x)).sum = (T.map f).sum + c * (T.map g).sum := by
        intro T f g c; induction T with | nil => simp | cons _ _ ihT => simp only [List.map_cons, List.sum_cons, ihT]; ring
      change _ ≤ (S.map (fun x =>
          (badBoundW460 hgw.d.width hgw.wpre Cfn negFn (pointMass x.2) +
           lateBoundW hgw.d.width hgw.wpre Cfn negFn (pointMass x.2)) +
          coinBaseFrac * normSq x.2)).sum at h1
      rw [hsplit S (fun x => badBoundW460 hgw.d.width hgw.wpre Cfn negFn (pointMass x.2) +
          lateBoundW hgw.d.width hgw.wpre Cfn negFn (pointMass x.2))
        (fun x => normSq x.2) coinBaseFrac, hadd_sum, hadd_sum] at h1
      have h2 := badBoundW460_linear_sum hgw.d.width hgw.wpre Cfn negFn S (fun P => D₁ P + D₂ P) hdom
      have h2L := lateBoundW_linear_sum hgw.d.width hgw.wpre Cfn negFn S (fun P => D₁ P + D₂ P) hdom
      have h3 := badBoundW460_decomp hgw.d.width hgw.wpre Cfn negFn ((1 : ℝ) / (2 : ℝ) ^ 256) ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256)
        (by positivity) (by positivity) hgw.wpre_sum D₁ D₂ hD₁ hD₂
      have h3L := lateBoundW_decomp hgw.d.width hgw.wpre Cfn negFn ((1 : ℝ) / (2 : ℝ) ^ 256) ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256)
        (by positivity) (by positivity) hgw.wpre_sum D₁ D₂ hD₁ hD₂
      have h4 : coinBaseFrac * (S.map (fun x => normSq x.2)).sum ≤ coinBaseFrac := by
        have hcb : 0 ≤ coinBaseFrac := by unfold coinBaseFrac; norm_num
        nlinarith
      rw [hadd_sum]
      linarith [badMass_perWindow_le]
    let stepSt (b : List Bool) (φ : State) : State :=
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.model.physical.wires.length) * w.wpre (boolWordToNat b)) •
        Finsupp.lmapDomain ℂ ℂ (fun s =>
          fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) φ
    let S' : List (List Bool × State) :=
      S.flatMap (fun x => (fourierOutcomes w.model.physical.wires.length).map (fun b => (List.nil, stepSt b x.2)))
    let D₁' := stepDistW hgw.d.width hgw.wpre (Width16Schedule.increment (hgw.d.base Q) hgw.d.width hgw.d.exponent) D₁
    let D₂' := stepDistW hgw.d.width hgw.wpre (Width16Schedule.increment (hgw.d.base Q) hgw.d.width hgw.d.exponent) D₂
    have hS'_pt : ∀ x ∈ S', PointSupported x.2 := by
      intro y hy
      obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact Support.smul _ (hgw.pure_pt b hb x.2 (hS x hx))
    have hD₁' : MaxBound ((1 : ℝ) / (2 : ℝ) ^ 256) D₁' :=
      maxBound_stepDistW _ _ _ _ (by positivity) hgw.wpre_sum D₁ hD₁
    have hD₂' : L1Bound ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256) D₂' :=
      l1Bound_stepDistW _ _ _ _ (by positivity) hgw.wpre_sum D₂ hD₂
    have hstep_add : ∀ P', stepDistW hgw.d.width hgw.wpre (Width16Schedule.increment (hgw.d.base Q) hgw.d.width hgw.d.exponent)
        (fun P => D₁ P + D₂ P) P' = D₁' P' + D₂' P' := by
      intro P'; dsimp only [D₁', D₂', stepDistW]
      rw [← mul_add]; congr 1
      have hadd : ∀ (xs : List (List Bool)) (f g : List Bool → ℝ),
          (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
        intro xs f g; induction xs with | nil => simp | cons _ _ ihx => simp [ihx]; ring
      rw [← hadd]; apply congrArg List.sum; apply List.map_congr_left; intro inp _; ring
    have hmul_list : ∀ {α : Type} (xs : List α) (r : ℝ) (f : α → ℝ),
        (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := by
      intro α xs r f; induction xs with | nil => simp | cons _ _ ihx => simp [ihx, mul_add]
    have hdom' : ∀ P', (S'.map (fun x => pointMass x.2 P')).sum ≤ D₁' P' + D₂' P' := by
      intro P'
      dsimp only [S']; rw [flatMap_sum_real]
      have hcongr : ∀ x ∈ S, (((fourierOutcomes w.model.physical.wires.length).map (fun b =>
          (([] : List Bool), stepSt b x.2))).map (fun y => pointMass y.2 P')).sum =
          stepDistW hgw.d.width hgw.wpre (Width16Schedule.increment (hgw.d.base Q) hgw.d.width hgw.d.exponent) (pointMass x.2) P' := by
        intro x hx; rw [List.map_map]; dsimp only [Function.comp_def, stepDistW]
        have hpm_b : ∀ b ∈ fourierOutcomes w.model.physical.wires.length,
            pointMass (stepSt b x.2) P' =
              ((1 : ℝ) / (2 : ℝ) ^ hgw.d.width) *
                (Complex.normSq (hgw.wpre (boolWordToNat b)) *
                  pointMass x.2 (P' - Width16Schedule.increment (hgw.d.base Q) hgw.d.width hgw.d.exponent (boolWordToNat b))) := by
          intro b hb
          dsimp only [stepSt, pointMass]
          rw [Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, sqrt2_inv_normSq_pow, hgw.width_eq, hgw.wpre_eq,
            ← pointMass, hgw.pure_pm b hb x.2 (hS x hx) P']; dsimp only [pointMass]; ring
        rw [List.map_congr_left hpm_b, hmul_list, hgw.width_eq]
      rw [List.map_congr_left hcongr]
      exact (stepDistW_linear_sum _ _ _ S (fun P => D₁ P + D₂ P) hdom P').trans_eq (hstep_add P')
    have hnorm' : (S'.map (fun x => normSq x.2)).sum ≤ 1 := by
      dsimp only [S']; rw [flatMap_sum_real]
      have hcongr : ∀ x ∈ S, (((fourierOutcomes w.model.physical.wires.length).map (fun b =>
          (([] : List Bool), stepSt b x.2))).map (fun y => normSq y.2)).sum = normSq x.2 := by
        intro x hx; rw [List.map_map]; dsimp only [Function.comp_def]
        have hn_b : ∀ b ∈ fourierOutcomes w.model.physical.wires.length,
            normSq (stepSt b x.2) =
              ((1 : ℝ) / (2 : ℝ) ^ hgw.d.width) * (Complex.normSq (hgw.wpre (boolWordToNat b)) * normSq x.2) := by
          intro b hb
          dsimp only [stepSt]
          rw [normSq_smul, map_mul, sqrt2_inv_normSq_pow, hgw.width_eq, hgw.wpre_eq, hgw.pure_norm b hb x.2 (hS x hx)]; ring
        rw [List.map_congr_left hn_b, hmul_list, hgw.width_eq]
        have hmr : ∀ (xs : List (List Bool)) (f : List Bool → ℝ) (r : ℝ),
            (xs.map (fun u => f u * r)).sum = (xs.map f).sum * r := by
          intro xs f r; induction xs with | nil => simp | cons _ _ ihx => simp [ihx, add_mul]
        rw [hmr, hgw.wpre_sum]
        have hp : (2 : ℝ) ^ hgw.d.width ≠ 0 := by positivity
        field_simp [hp]
      rw [List.map_congr_left hcongr]; exact hnorm
    have htail := ih (fun v hv => hws v (List.mem_cons_of_mem _ hv)) S' D₁' D₂' hS'_pt hD₁' hD₂' hdom' hnorm'
    have hS'_eq : (S'.map (fun x => trajBadSum ws x.2)).sum =
        (S.map (fun x => ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              trajBadSum ws (Finsupp.lmapDomain ℂ ℂ (fun s =>
                fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) x.2))).sum)).sum := by
      dsimp only [S']; rw [flatMap_sum_real]
      apply congrArg List.sum; apply List.map_congr_left; intro x _
      rw [List.map_map]; dsimp only [Function.comp_def, stepSt]
      have hsc : ∀ b ∈ fourierOutcomes w.model.physical.wires.length,
          trajBadSum ws
              ((((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.model.physical.wires.length) * w.wpre (boolWordToNat b)) •
                (Finsupp.lmapDomain ℂ ℂ (fun s =>
                  fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) x.2)) =
          ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
            (Complex.normSq (w.wpre (boolWordToNat b)) *
              trajBadSum ws (Finsupp.lmapDomain ℂ ℂ (fun s =>
                fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) x.2)) := by
        intro b _
        rw [trajBadSum_smul, map_mul, sqrt2_inv_normSq_pow]; ring
      rw [List.map_congr_left hsc, hmul_list]
    have hhead : (S.map (fun x => trajBadSum (w :: ws) x.2)).sum =
        (S.map (fun x =>
          let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)
          normSq (restrictState (fun s => ¬ w.goodDet s) χ) + weightedMass w.coinBadFrac χ)).sum +
        (S'.map (fun x => trajBadSum ws x.2)).sum := by
      rw [hS'_eq, ← hadd_sum]; rfl
    rw [hhead]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

def S0_r0 : List (List Bool × State) :=
  (fourierOutcomes 256).map (fun c =>
    (List.nil, (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)))

theorem S0_r0_pointSupported : ∀ x ∈ S0_r0, PointSupported x.2 := by
  intro x hx; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  exact Support.smul _ (supportedOn_ket _ _ ⟨_, rfl⟩)

theorem S0_r0_normSq_sum : (S0_r0.map (fun x => normSq x.2)).sum ≤ 1 := by
  unfold S0_r0; rw [List.map_map]; simp only [Function.comp_def]
  have hcongr : ∀ c ∈ fourierOutcomes 256,
      normSq ((((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)) =
        (1 : ℝ) / (2 : ℝ) ^ 256 := fun c _ => by
    rw [normSq_smul, normSq_ket, mul_one, sqrt2_inv_normSq_pow]
  rw [List.map_congr_left hcongr]
  have hrep : (fourierOutcomes 256).map (fun _ => (1 : ℝ) / (2 : ℝ) ^ 256) =
      List.replicate (fourierOutcomes 256).length ((1 : ℝ) / (2 : ℝ) ^ 256) := by simp [List.map_const']
  rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq]; norm_num

def D0_unif : Point → ℝ := fun _ => (1 : ℝ) / (2 : ℝ) ^ 256
def D0_ov : Point → ℝ := fun P => if P ∈ r0OverlapSet then (1 : ℝ) / (2 : ℝ) ^ 256 else 0

theorem D0_unif_maxBound : MaxBound ((1 : ℝ) / (2 : ℝ) ^ 256) D0_unif :=
  ⟨fun _ => by unfold D0_unif; positivity, fun _ => le_rfl⟩

theorem D0_ov_l1Bound : L1Bound ((2 : ℝ) ^ 129 / (2 : ℝ) ^ 256) D0_ov := by
  refine ⟨fun P => by unfold D0_ov; split_ifs <;> positivity, fun S => ?_⟩
  have h1 : ∑ P ∈ S, D0_ov P = ((S ∩ r0OverlapSet).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ 256) := by
    unfold D0_ov
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
  have hc : ((S ∩ r0OverlapSet).card : ℝ) ≤ (2 : ℝ) ^ 129 := by
    have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := r0OverlapSet))).trans r0OverlapSet_card
    exact_mod_cast this
  rw [h1]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

theorem S0_r0_pointMass_le (P : Point) :
    (S0_r0.map (fun x => pointMass x.2 P)).sum ≤ D0_unif P + D0_ov P := by
  unfold S0_r0; rw [List.map_map]; simp only [Function.comp_def]
  have hper : ∀ c ∈ fourierOutcomes 256,
      pointMass ((((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)) P =
        if r0Point (boolWordToNat c) = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0 := by
    intro c _
    unfold pointMass
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases he : r0Point (boolWordToNat c) = P
    · rw [if_pos he, he]; simp [ket, sqrt2_inv_normSq_pow]
    · have hne : pointWrite P zeroBasisState ≠ pointWrite (r0Point (boolWordToNat c)) zeroBasisState :=
        fun e => he (pointWrite_injective zeroBasisState e).symm
      rw [if_neg he]; simp [ket, Finsupp.single_eq_of_ne hne]
  rw [List.map_congr_left hper,
    list_sum_fourierOutcomes_eq_range 256 (fun u => if r0Point u = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0)]
  rw [show (2 ^ 256 : Nat) = 2 ^ 255 + 2 ^ 255 by ring, Finset.sum_range_add]
  have hlow_atmost1 : ∑ u ∈ Finset.range (2 ^ 255), (if r0Point u = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0) ≤
      if ∃ a : Fin (2 ^ 255), r0Point a.val = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0 := by
    by_cases hex : ∃ a : Fin (2 ^ 255), r0Point a.val = P
    · rw [if_pos hex]
      obtain ⟨a, ha⟩ := hex
      have hsingle : ∀ u ∈ Finset.range (2 ^ 255), u ≠ a.val →
          (if r0Point u = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0) = 0 := by
        intro u hu hne; rw [if_neg]; intro he
        have := r0Point_low_inj ⟨u, Finset.mem_range.mp hu⟩ a (he.trans ha.symm)
        exact hne (congrArg Fin.val this)
      rw [Finset.sum_eq_single a.val hsingle (fun hna => absurd (Finset.mem_range.mpr a.isLt) hna), if_pos ha]
    · rw [if_neg hex]
      have hz : ∀ u ∈ Finset.range (2 ^ 255), (if r0Point u = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0) = 0 := by
        intro u hu; rw [if_neg]; intro he; exact hex ⟨⟨u, Finset.mem_range.mp hu⟩, he⟩
      rw [Finset.sum_eq_zero hz]
  have hhi_atmost1 : ∑ u ∈ Finset.range (2 ^ 255), (if r0Point (2 ^ 255 + u) = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0) ≤
      if ∃ b : Fin (2 ^ 255), r0Point (2 ^ 255 + b.val) = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0 := by
    by_cases hex : ∃ b : Fin (2 ^ 255), r0Point (2 ^ 255 + b.val) = P
    · rw [if_pos hex]
      obtain ⟨b, hb⟩ := hex
      have hsingle : ∀ u ∈ Finset.range (2 ^ 255), u ≠ b.val →
          (if r0Point (2 ^ 255 + u) = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0) = 0 := by
        intro u hu hne; rw [if_neg]; intro he
        have := r0Point_high_inj ⟨u, Finset.mem_range.mp hu⟩ b (he.trans hb.symm)
        exact hne (congrArg Fin.val this)
      rw [Finset.sum_eq_single b.val hsingle (fun hnb => absurd (Finset.mem_range.mpr b.isLt) hnb), if_pos hb]
    · rw [if_neg hex]
      have hz : ∀ u ∈ Finset.range (2 ^ 255), (if r0Point (2 ^ 255 + u) = P then (1 : ℝ) / (2 : ℝ) ^ 256 else 0) = 0 := by
        intro u hu; rw [if_neg]; intro he; exact hex ⟨⟨u, Finset.mem_range.mp hu⟩, he⟩
      rw [Finset.sum_eq_zero hz]
  unfold D0_unif D0_ov
  by_cases h1 : ∃ a : Fin (2 ^ 255), r0Point a.val = P
  · by_cases h2 : ∃ b : Fin (2 ^ 255), r0Point (2 ^ 255 + b.val) = P
    · obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
      have hov : P ∈ r0OverlapSet := ha ▸ r0Point_both_mem_overlap a b (ha.trans hb.symm)
      rw [if_pos ⟨a, ha⟩] at hlow_atmost1
      rw [if_pos ⟨b, hb⟩] at hhi_atmost1
      rw [if_pos hov]; linarith
    · rw [if_pos h1] at hlow_atmost1; rw [if_neg h2] at hhi_atmost1
      split_ifs <;> linarith [show (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ 256 by positivity]
  · rw [if_neg h1] at hlow_atmost1
    by_cases h2 : ∃ b : Fin (2 ^ 255), r0Point (2 ^ 255 + b.val) = P
    · rw [if_pos h2] at hhi_atmost1; split_ifs <;> linarith [show (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ 256 by positivity]
    · rw [if_neg h2] at hhi_atmost1; split_ifs <;> linarith [show (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ 256 by positivity]

theorem totalTrajBadSum27_bound (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    2 * Real.sqrt ((S0_r0.map (fun x => trajBadSum (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) x.2)).sum) ≤
      960954402 / 10000000000 := by
  have hgoodL : ∀ w ∈ leftApprox27 Q hQ hn, GoodWin27 Q w := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mkGoodWin27 Q hQ hn leftHeadDigit27 (sineFromPlus3Pi32 top14Bank) (fun v => sineWeight3Pi32 14 (v / 2 ^ 3))
        (fun hm => yWire_not_mem_bankW 16 (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length hm)))
        (sineFromPlus3Pi32H_wellFormed 14 (by decide) top14Bank top14Bank_length top14Bank_nodup) sum_fourierOutcomes17_sine
        (fun s hs => by
          have hdrop : (bankW 16).drop ((bankW 16).length - 14) = top14Bank := by simp [top14Bank, bankW_len]
          have hsb := sineFromPlus3Pi32_bank (bankW 16) (by simp [bankW_len]) List.nodup_range' s hs
          rw [hdrop, bankW_len] at hsb; exact hsb)
        (leftHeadModel27 Q hQ hn) rfl rfl leftHeadCatWin27 rfl c16_eq (fun _ => rfl)
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
      exact mkGoodWin27 Q hQ hn d List.nil (fun _ => 1) (by simp [circuitWires]) (by simp [CircuitWellFormed])
        (sum_fourierOutcomes_one d.width)
        (fun s hs => by
          rw [Quantum.run_nil, phaseHadamards_uniform (bankW d.k) List.nodup_range' s hs]
          simp [phaseUniformSum, bankW_len, Digit27.width])
        (bodyModel27 Q hQ hn d) rfl (by ext; simp [bodyModel27, Quantum.run])
        (bodyCatWin27 d) rfl (bodyCount27_eq d) (fun _ => by
          simp only [bodyCatWin27, literalProgram, gateProgram, List.map_nil]
          unfold ConditionalCatalyst.compile; rfl)
  have hgoodR : ∀ w ∈ rightApprox27 Q hQ hn, GoodWin27 Q w := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mkGoodWin27 Q hQ hn rightHeadDigit27 (sineFromPlus3Pi32 top14Bank) (fun v => sineWeight3Pi32 14 (v / 2 ^ 3))
        (fun hm => yWire_not_mem_bankW 16 (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length hm)))
        (sineFromPlus3Pi32H_wellFormed 14 (by decide) top14Bank top14Bank_length top14Bank_nodup) sum_fourierOutcomes17_sine
        (fun s hs => by
          have hdrop : (bankW 16).drop ((bankW 16).length - 14) = top14Bank := by simp [top14Bank, bankW_len]
          have hsb := sineFromPlus3Pi32_bank (bankW 16) (by simp [bankW_len]) List.nodup_range' s hs
          rw [hdrop, bankW_len] at hsb; exact hsb)
        (rightHeadModel27 Q hQ hn) rfl rfl rightHeadCatWin27 rfl c16_eq (fun _ => rfl)
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
      exact mkGoodWin27 Q hQ hn d List.nil (fun _ => 1) (by simp [circuitWires]) (by simp [CircuitWellFormed])
        (sum_fourierOutcomes_one d.width)
        (fun s hs => by
          rw [Quantum.run_nil, phaseHadamards_uniform (bankW d.k) List.nodup_range' s hs]
          simp [phaseUniformSum, bankW_len, Digit27.width])
        (bodyModel27 Q hQ hn d) rfl (by ext; simp [bodyModel27, Quantum.run])
        (bodyCatWin27 d) rfl (bodyCount27_eq d) (fun _ => by
          simp only [bodyCatWin27, literalProgram, gateProgram, List.map_nil]
          unfold ConditionalCatalyst.compile; rfl)
  have hgoodAll : ∀ w ∈ leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn, GoodWin27 Q w := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact hgoodL w h
    · exact hgoodR w h
  have hlin := trajBadSum_goodWins_bound Q (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) hgoodAll
    S0_r0 D0_unif D0_ov S0_r0_pointSupported D0_unif_maxBound D0_ov_l1Bound S0_r0_pointMass_le S0_r0_normSq_sum
  have hlenAll : (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn).length = 27 := by
    simp [leftApprox27, rightApprox27, leftTailDigits27, rightTailDigits27]
  rw [hlenAll] at hlin
  have hnum : (27 : ℝ) * (85503089 / 1000000000000 : ℝ) ≤ (480477201 / 10000000000 : ℝ) ^ 2 := by norm_num
  have hrt := (Real.sqrt_le_sqrt (hlin.trans hnum)).trans_eq (Real.sqrt_sq (by norm_num))
  linarith

/-! ## Section 5. Physical Execution (`r0Prepare` + Two Axes), Event Upper Bound, and Readout -/

def resetTerminal27 : Instrument :=
  (measureResetWithCorrection resetWires1355 (fun _ => List.nil)).run

theorem resetTerminal27_mass (ψ : State) : resetTerminal27.bornMass ψ = normSq ψ := by
  have hr := resetProgram_run 2031616 0 resetWires1355 (fun _ => false) Fin.elim0
  rw [resetTerminal27, ← hr]
  exact AdaptiveCircuit.run_preservesBornMass _
    ((resetProgram 2031616 0 resetWires1355).instantiate_wellFormed _ _ (resetProgram_wellFormed _ _ _)) ψ

def fineEvent27Cat (accept : Nat → Nat → Bool) (history : List Bool) : Bool :=
  pairAccept trialPositions27Cat.left.toList trialPositions27Cat.right.toList accept history

private theorem approx27_mem_cases (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : CoinApproxWindow 1 (readConstant coefficientAt27 Q))
    (hw : w ∈ leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) :
    w = leftHeadApprox27 Q hQ hn ∨ w = rightHeadApprox27 Q hQ hn ∨ ∃ d : Digit27, w = bodyApprox27 Q hQ hn d := by
  rcases List.mem_append.mp hw with hL | hR
  · rcases List.mem_cons.mp hL with rfl | hL
    · exact Or.inl rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hL; exact Or.inr (Or.inr ⟨d, rfl⟩)
  · rcases List.mem_cons.mp hR with rfl | hR
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hR; exact Or.inr (Or.inr ⟨d, rfl⟩)

private theorem bankW_sub_bankW17 {k : Nat} (hk : k = 16 ∨ k = 17) : bankW k ⊆ bankW 17 := by
  intro q hq; simp only [bankW, List.mem_range'_1] at hq ⊢; rcases hk with rfl | rfl <;> omega

private theorem idealBasisInv27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    IdealBasisInv 1 (readConstant coefficientAt27 Q) (bankW 17)
      (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) (pointFamily zeroBasisState) where
  clean_bank := fun s ⟨P, hP⟩ => hP ▸ pointWrite_zero_cleanW (.inr rfl) P
  clean_y := fun s ⟨P, hP⟩ => by rw [hP, pointWrite_frame P zeroBasisState 1 wire1_not_point]; rfl
  clean_coin := fun w hw s ⟨P, hP⟩ => by
    have hcl : s ybCl0 = false := pointSupported_ybCl0 (ket s) (supportedOn_ket _ _ ⟨P, hP⟩) s (by simp [ket])
    rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩ <;> exact hcl
  sub_bank := fun w hw => by
    rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩
    · dsimp only [leftHeadApprox27, mkCoinApprox27, leftHeadModel27]; rw [List.reverse_reverse]; exact bankW_sub_bankW17 (.inl rfl)
    · dsimp only [rightHeadApprox27, mkCoinApprox27, rightHeadModel27]; rw [List.reverse_reverse]; exact bankW_sub_bankW17 (.inl rfl)
    · dsimp only [bodyApprox27, mkCoinApprox27, bodyModel27]; rw [List.reverse_reverse]; exact bankW_sub_bankW17 d.hk
  coin_not_bank := fun w hw => by
    rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩ <;> exact ybCl0_not_bankW (.inr rfl)
  inj_update := fun w hw => by
    have hfor (d : Digit27) : Set.InjOn (signedIdealUpdate d.k (wideCoeffs27 d) Q)
        {t | ∃ s b, pointFamily zeroBasisState s ∧ b.length = (bankW d.k).reverse.length ∧
          t = phaseWordState (bankW d.k).reverse.reverse b s} := by
      refine (signedIdealUpdate_injOn_bankPoint Q hQ d).mono ?_
      rintro t ⟨s, b, ⟨P, rfl⟩, hbl, rfl⟩
      rw [List.reverse_reverse]
      exact ⟨P, b, by simpa [List.length_reverse] using hbl, rfl⟩
    rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩
    · exact hfor leftHeadDigit27
    · exact hfor rightHeadDigit27
    · exact hfor d
  clear_pres := fun w hw s b ⟨P, hP⟩ hbl => by
    have hfor (d : Digit27) (hb : b.length = (bankW d.k).reverse.length) :
        pointFamily zeroBasisState
          (fourierClear (bankW d.k).reverse
            (signedIdealUpdate d.k (wideCoeffs27 d) Q (phaseWordState (bankW d.k).reverse.reverse b (pointWrite P zeroBasisState)))) := by
      rw [List.reverse_reverse]
      have hbw : b.length = d.width := by rw [hb, List.length_reverse, bankW_len]; rfl
      rw [signedIdealUpdate_phaseWord Q hQ d P b hbw]
      exact ⟨_, fourierClear_phaseWord_clean (bankW d.k) b _ (pointWrite_zero_cleanW d.hk _)⟩
    subst hP
    rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩
    · exact hfor leftHeadDigit27 hbl
    · exact hfor rightHeadDigit27 hbl
    · exact hfor d hbl

private theorem det_bank27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ∀ w ∈ leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn, ∀ start, ∀ q ∈ bankW 17,
      q ∉ w.model.physical.wires → q ∉ ChallengeMigration.straightWires (w.detCore start) := by
  have hfor (d : Digit27) (start : Nat) (q : Wire) (hq17 : q ∈ bankW 17) (hqn : q ∉ (bankW d.k).reverse) :
      q ∉ ChallengeMigration.straightWires (reindexStraight (row27 d)
        (signedBodyDet1355 d.k d.hk (start + 513)
          (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
          (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega)))) := by
    rw [straightWires_reindex]
    intro hm
    have hs := (mem_support1342k_iff d.k q).mp ((signedBodyDet1355_static d.k d.hk _ _ _).2.2.2.2 hm)
    simp only [bankW, List.mem_reverse, List.mem_range'_1] at hq17 hqn
    rcases d.hk with h16 | h17
    · exact hs.2 h16 (by omega)
    · exact hqn (by omega)
  intro w hw start q hq hqn
  rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩
  · exact hfor leftHeadDigit27 start q hq hqn
  · exact hfor rightHeadDigit27 start q hq hqn
  · exact hfor d start q hq hqn

private theorem pre_bank27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ∀ w ∈ leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn, ∀ q ∈ bankW 17,
      q ∉ w.model.physical.wires → q ∉ circuitWires w.pre := by
  intro w hw q _ hqn
  rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩
  · intro hm
    exact hqn (List.mem_reverse.mpr (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length hm)))
  · intro hm
    exact hqn (List.mem_reverse.mpr (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length hm)))
  · simp [bodyApprox27, mkCoinApprox27, circuitWires]

private theorem step_cl27 (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ∀ w ∈ leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn, ∀ pr bits φ,
      SupportedOn (Clean (bankW 17)) φ → SupportedOn (Clean (bankW 17)) (w.model.step pr bits φ) := by
  have hfor (d : Digit27) (pr bits : List Bool) (ψ : State) :
      SupportedOn (Clean (bankW 17))
        (fourierBranch .inverse (bankW d.k).reverse pr bits (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q) ψ)) := by
    change SupportedOn (Clean (bankW 17))
      (((fourierBranch .inverse (bankW d.k).reverse pr bits).comp (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate d.k (wideCoeffs27 d) Q))) ψ)
    refine Support.linear (fun _ => True) (Clean (bankW 17)) _ (fun s _ => ?_) ψ (fun _ _ => trivial)
    simp only [LinearMap.comp_apply, Mixed.lmap_ket', fourierBranch_ket]
    apply Support.smul; apply supportedOn_ket
    unfold signedIdealUpdate
    rw [fourierClear_phaseWord_clean (bankW d.k) _ _ (pointWrite_zero_cleanW d.hk _)]
    exact pointWrite_zero_cleanW (.inr rfl) _
  intro w hw pr bits φ _
  rcases approx27_mem_cases Q hQ hn w hw with rfl | rfl | ⟨d, rfl⟩
  · exact hfor leftHeadDigit27 pr bits _
  · exact hfor rightHeadDigit27 pr bits _
  · exact hfor d pr bits _

private theorem clVecVal_slotVec256_zero (c : List Bool) (hc : c.length = 256) :
    clVecVal (slotVec 256 0 0 1 256 (fun i => by omega))
      (Single.historyAfter 256 Fin.elim0 c) = boolWordToNat c := by
  have haux : ∀ (off m : Nat) (hm : off + m ≤ 256),
      clVecVal (slotVec m off 0 1 256 (fun i => by omega))
        (Single.historyAfter 256 Fin.elim0 c) =
        boolWordToNat ((c.drop off).take m) := by
    intro off m
    induction m generalizing off with
    | zero => intro _; simp [clVecVal, boolWordToNat]
    | succ m ih =>
      intro hm
      have hlen_d : off < c.length := by omega
      have htake : (c.drop off).take (m + 1) = c[off] :: (c.drop (off + 1)).take m := by
        rw [List.drop_eq_getElem_cons hlen_d, List.take_succ_cons]
      rw [htake, boolWordToNat]
      change ((Single.historyAfter 256 Fin.elim0 c ⟨off, by omega⟩).toNat +
        2 * clVecVal (fun i : Fin m => slotVec (m + 1) off 0 1 256 (fun j => by omega) i.succ)
          (Single.historyAfter 256 Fin.elim0 c)) = _
      have h0 : Single.historyAfter 256 Fin.elim0 c ⟨off, by omega⟩ = c[off] := by
        simp only [Single.historyAfter, List.ofFn_zero, List.nil_append,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_d, Option.getD_some]
      have htail : (fun i : Fin m => slotVec (m + 1) off 0 1 256 (fun j => by omega) i.succ) =
          slotVec m (off + 1) 0 1 256 (fun j => by omega) := by
        funext i; apply Fin.ext; simp [slotVec]; omega
      rw [h0, htail, ih (off + 1) (by omega)]
  have h := haux 0 256 (le_refl 256)
  rw [List.drop_zero] at h
  rw [h, ← hc, List.take_length]

private theorem list_sqrt_sum_sq_add_27 {α : Type} (xs : List α) (f g : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) (hg : ∀ x ∈ xs, 0 ≤ g x) :
    Real.sqrt ((xs.map (fun x => (f x + g x) ^ 2)).sum) ≤
      Real.sqrt ((xs.map (fun x => (f x) ^ 2)).sum) +
      Real.sqrt ((xs.map (fun x => (g x) ^ 2)).sum) := by
  have hF : 0 ≤ (xs.map (fun x => (f x) ^ 2)).sum :=
    List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
  have hG : 0 ≤ (xs.map (fun x => (g x) ^ 2)).sum :=
    List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
  have hcs : ((xs.map (fun x => f x * g x)).sum) ^ 2 ≤
      (xs.map (fun x => (f x) ^ 2)).sum * (xs.map (fun x => (g x) ^ 2)).sum := by
    clear hF hG
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (fun y hy => hg y (List.mem_cons_of_mem _ hy))
      have hF' : 0 ≤ (xs.map (fun y => (f y) ^ 2)).sum :=
        List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
      have hG' : 0 ≤ (xs.map (fun y => (g y) ^ 2)).sum :=
        List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
      set A := (xs.map (fun y => (f y) ^ 2)).sum
      set B := (xs.map (fun y => (g y) ^ 2)).sum
      set C := (xs.map (fun y => f y * g y)).sum
      have hC_nn : 0 ≤ C := List.sum_nonneg (fun r hr => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        exact mul_nonneg (hf y (List.mem_cons_of_mem _ hy)) (hg y (List.mem_cons_of_mem _ hy)))
      have hsq : C ≤ Real.sqrt A * Real.sqrt B := by
        rw [← Real.sqrt_mul hF']
        exact (Real.sqrt_sq hC_nn).symm.trans_le (Real.sqrt_le_sqrt h1)
      have haux : 0 ≤ (f x * Real.sqrt B - g x * Real.sqrt A) ^ 2 := sq_nonneg _
      have hexp : (f x * Real.sqrt B - g x * Real.sqrt A) ^ 2 =
          (f x) ^ 2 * B + (g x) ^ 2 * A - 2 * f x * g x * (Real.sqrt A * Real.sqrt B) := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hG', Real.sq_sqrt hF']; ring
      have hcross : f x * g x * C ≤ f x * g x * (Real.sqrt A * Real.sqrt B) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (hf x List.mem_cons_self) (hg x List.mem_cons_self))
      nlinarith
  have hfg_nn : 0 ≤ (xs.map (fun x => f x * g x)).sum :=
    List.sum_nonneg (fun r hr => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr; exact mul_nonneg (hf y hy) (hg y hy))
  have hfg : (xs.map (fun x => f x * g x)).sum ≤
      Real.sqrt ((xs.map (fun x => (f x) ^ 2)).sum) * Real.sqrt ((xs.map (fun x => (g x) ^ 2)).sum) := by
    rw [← Real.sqrt_mul hF]
    exact (Real.sqrt_sq hfg_nn).symm.trans_le (Real.sqrt_le_sqrt hcs)
  have hexp : (xs.map (fun x => (f x + g x) ^ 2)).sum =
      (xs.map (fun x => (f x) ^ 2)).sum + 2 * (xs.map (fun x => f x * g x)).sum +
      (xs.map (fun x => (g x) ^ 2)).sum := by
    clear hcs hfg_nn hfg hf hg hF hG
    induction xs with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsq_le : (xs.map (fun x => (f x + g x) ^ 2)).sum ≤
      (Real.sqrt ((xs.map (fun x => (f x) ^ 2)).sum) + Real.sqrt ((xs.map (fun x => (g x) ^ 2)).sum)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hF, Real.sq_sqrt hG]; linarith
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem program27Cat_event_sqrt_upper (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (accept : Nat → Nat → Bool) :
    Real.sqrt (Instrument.bornMass ((program27Cat.instantiate (readConstant coefficientAt27 Q) Fin.elim0).run.filter
      (fun b => fineEvent27Cat accept b.history)) (ket zeroBasisState)) ≤
      Real.sqrt (windowedEventMass3 Q zeroBasisState 256 207 accept) + 960954402 / 10000000000 := by
  set read := readConstant coefficientAt27 Q
  let term27 (lhs rhs : List Bool) : Instrument :=
    if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then resetTerminal27 else List.nil
  have hterm_sub : ∀ (lhs rhs : List Bool), SubUnital (term27 lhs rhs) :=
    fun _ _ => subUnital_ite _ _ (fun φ => le_of_eq (resetTerminal27_mass φ))
  have hterm_prep : ∀ (lhs rhs : List Bool) (φ : State), SupportedOn (fun u => u 1 = false) φ →
      (term27 lhs rhs).bornMass (LocalFour.Prep 1 φ) = (term27 lhs rhs).bornMass φ := by
    intro lhs rhs φ _; dsimp only [term27]; split_ifs
    · rw [resetTerminal27_mass, resetTerminal27_mass, LocalFour.normSq_prep]
    · simp [Instrument.bornMass]
  let err27 (φ : State) : ℝ := 2 * Real.sqrt (trajBadSum (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) φ)
  -- Per-`R0` bound for ANY post-`r0Prepare` history `h2 : Fin r0TotalLen → Bool` and any `c ∈ fourierOutcomes 256`:
  have hper_r0 (h2 : Fin r0TotalLen → Bool) (c : List Bool) :
      let ψc := (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)
      let afterInstr : Instrument :=
        ((((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
            (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h2).run.seq
          resetTerminal27).filter (fun b => fineEvent27Cat accept (List.ofFn h2 ++ b.history))
      Real.sqrt (afterInstr.bornMass (LocalFour.Prep 1 ψc)) ≤
        Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) + err27 ψc := by
    intro ψc afterInstr
    have hglob := coinSelectedTwoAxes_globalUnion_sqrt_upper (bankW 17) (yWire_not_mem_bankW 17)
      (pointFamily zeroBasisState) (leftApprox27 Q hQ hn) (rightApprox27 Q hQ hn)
      (idealBasisInv27 Q hQ hn) (det_bank27 Q hQ hn) (pre_bank27 Q hQ hn) (step_cl27 Q hQ hn)
      r0TotalLen h2 term27 hterm_sub hterm_prep
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) (pointWrite (r0Point (boolWordToNat c)) zeroBasisState) ⟨_, rfl⟩
    have hrhs_eq : (coinSelectedTwoAxes (leftApprox27 Q hQ hn) (rightApprox27 Q hQ hn) r0TotalLen h2 term27).bornMass (LocalFour.Prep 1 ψc) =
        afterInstr.bornMass (LocalFour.Prep 1 ψc) := by
      rw [coinSelectedTwoAxes_fixed_filter (leftApprox27 Q hQ hn) (rightApprox27 Q hQ hn) r0TotalLen h2 resetTerminal27 accept]
      unfold coinPhysicalAxes
      rw [leftApprox27_catPhys, rightApprox27_catPhys]
      have hposL : Single.axisPositions leftWins27Cat r0TotalLen = leftPositions27Cat := by
        rw [Single.axisPositions, leftWins27Cat_meta]; rfl
      have hposR : Single.axisPositions rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) = rightPositions27Cat := by
        rw [Single.axisPositions, rightWins27Cat_meta]; rfl
      rw [hposL, hposR]; rfl
    have hlhs_eq : (idealTwoAxes ((leftApprox27 Q hQ hn).map CoinApproxWindow.model)
          ((rightApprox27 Q hQ hn).map CoinApproxWindow.model) term27).bornMass ψc =
        ((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept := by
      have hsc : (idealTwoAxes ((leftApprox27 Q hQ hn).map CoinApproxWindow.model)
            ((rightApprox27 Q hQ hn).map CoinApproxWindow.model) term27).bornMass ψc =
          Complex.normSq (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) *
          (idealTwoAxes ((leftApprox27 Q hQ hn).map CoinApproxWindow.model)
            ((rightApprox27 Q hQ hn).map CoinApproxWindow.model) term27).bornMass
            (ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)) := by
        dsimp only [ψc]
        have hsm : ∀ (I : Instrument) (z : ℂ) (φ : State), I.bornMass (z • φ) = Complex.normSq z * I.bornMass φ := by
          intro I z φ; induction I with
          | nil => simp [Instrument.bornMass]
          | cons b bs ih =>
            change normSq (b.kraus (z • φ)) + Instrument.bornMass bs (z • φ) =
              Complex.normSq z * (normSq (b.kraus φ) + Instrument.bornMass bs φ)
            rw [map_smul, normSq_smul, ih, mul_add]
        exact hsm _ _ _
      rw [hsc, sqrt2_inv_normSq_pow]
      apply congrArg (((1 : ℝ) / (2 : ℝ) ^ 256) * ·)
      have heq := windowed_idealTwoAxes_event_mass3_anyBias Q zeroBasisState
        (ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))
        (leftHeadModel27R0 Q hQ hn (r0Point (boolWordToNat c))) (leftTailDigits27.map (bodyModel27 Q hQ hn))
        (rightHeadModel27 Q hQ hn) (rightTailDigits27.map (bodyModel27 Q hQ hn))
        (leftHeadModel27R0_rule Q hQ hn _) (rightHeadModel27_rule Q hQ hn)
        (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw <;>
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact bodyModel27_rule Q hQ hn d)
        (leftModels27R0_weights Q hQ hn _) (rightModels27_weights Q hQ hn)
        resetTerminal27 resetTerminal27_mass accept
      have hpl : precision (leftHeadModel27R0 Q hQ hn (r0Point (boolWordToNat c)) :: leftTailDigits27.map (bodyModel27 Q hQ hn)) = 256 := by
        simp [precision, leftHeadModel27R0, leftHeadModel27, leftTailDigits27, List.ofFn_succ, bodyModel27, Digit27.k, bankW_len]
      have hpr : precision (rightHeadModel27 Q hQ hn :: rightTailDigits27.map (bodyModel27 Q hQ hn)) = 207 := by
        simp [precision, rightHeadModel27, rightTailDigits27, List.ofFn_succ, bodyModel27, Digit27.k, bankW_len]
      rw [hpl, hpr] at heq
      rw [leftApprox27_model, rightApprox27_model]
      simpa only [term27, leftModels27, rightModels27, idealTwoAxes_leftR0_eq] using heq
    change Real.sqrt ((coinSelectedTwoAxes (leftApprox27 Q hQ hn) (rightApprox27 Q hQ hn) r0TotalLen h2 term27).bornMass
        (LocalFour.Prep 1 ψc)) ≤
      Real.sqrt ((idealTwoAxes ((leftApprox27 Q hQ hn).map CoinApproxWindow.model)
        ((rightApprox27 Q hQ hn).map CoinApproxWindow.model) term27).bornMass ψc) + err27 ψc at hglob
    rw [hrhs_eq, hlhs_eq] at hglob
    exact hglob
  -- Now expand `program27Cat` through `Catalyst.prepare 1` -> `sampleUniformBits 2 256 0` -> `r0Body` -> `afterR0`!
  let afterR0 : Straight 2031616 r0TotalLen cursor27Cat :=
    castFinish rfl
      (((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
        (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).append
        (resetProgram 2031616 (r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355))
  have hprog_mass : Instrument.bornMass ((program27Cat.instantiate read Fin.elim0).run.filter
        (fun b => fineEvent27Cat accept b.history)) (ket zeroBasisState) ≤
      ((fourierOutcomes 256).map (fun c =>
        (Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) +
          err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) ^ 2)).sum := by
    have hassoc_run : ∀ {s1 s2 s3 : Nat}
        (p1 : Straight 2031616 0 s1) (p2 : Straight 2031616 s1 s2) (p3 : Straight 2031616 s2 s3),
        (((p1.append p2).append p3).instantiate read Fin.elim0).run =
          (p1.instantiate read Fin.elim0).run.flatMap (fun a =>
            ((p2.append p3).instantiate read (Single.historyAfter s1 Fin.elim0 a.history)).run.map a.seq) := by
      intro s1 s2 s3 p1 p2 p3
      rw [Single.append_run_history, Single.append_run_history]
      simp only [List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
      apply List.flatMap_congr; intro a ha
      have halen : a.history.length = s1 := by
        have := straight_history_length p1 read Fin.elim0 a ha
        simpa only [Nat.zero_add, Nat.sub_zero] using this
      rw [Single.append_run_history]
      simp only [List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
      apply List.flatMap_congr; intro b _
      have hh : Single.historyAfter s2 Fin.elim0 (a.seq b).history =
          Single.historyAfter s2 (Single.historyAfter s1 Fin.elim0 a.history) b.history := by
        have hof : List.ofFn (Single.historyAfter s1 Fin.elim0 a.history) = a.history := by
          simpa only [List.ofFn_zero, List.nil_append] using Single.historyAfter_list Fin.elim0 a.history (by simpa using halen)
        funext i; simp only [Single.historyAfter, InstrumentBranch.seq, List.ofFn_zero, List.nil_append, hof]
      rw [hh]
      apply List.map_congr_left; intro c _
      rcases a with ⟨ah, ak⟩; rcases b with ⟨bh, bk⟩; rcases c with ⟨ch, ck⟩
      simp only [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
    have hrun_eq : (program27Cat.instantiate read Fin.elim0).run =
        (((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).instantiate read Fin.elim0).run.flatMap
          (fun a =>
            let h2 : Fin r0TotalLen → Bool := Single.historyAfter r0TotalLen Fin.elim0 a.history
            ((((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
                (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h2).run.seq
              resetTerminal27).map (fun b => a.seq b))).map
          (fun b => ({ history := List.nil, kraus := Quantum.run (Catalyst.prepare 1) } : InstrumentBranch).seq b) := by
      unfold program27Cat
      have hlit_run : ∀ (gs : Circuit) (p : Straight 2031616 0 cursor27Cat),
          ((AndGadget.literals gs p).instantiate read Fin.elim0).run =
            (p.instantiate read Fin.elim0).run.map
              (fun b => ({ history := List.nil, kraus := Quantum.run gs } : InstrumentBranch).seq b) := by
        intro gs p; induction gs with
        | nil =>
          have h1 : ∀ b : InstrumentBranch, ({ history := List.nil, kraus := Quantum.run ([] : Circuit) } : InstrumentBranch).seq b = b := by
            intro ⟨bh, bk⟩; simp [InstrumentBranch.seq, Quantum.run]
          simp [AndGadget.literals, h1]
        | cons g gs ih =>
          have hstep : ((AndGadget.literals (g :: gs) p).instantiate read Fin.elim0).run =
              AdaptiveCircuit.run (AdaptiveCircuit.seq (.unitary [g] .done) ((AndGadget.literals gs p).instantiate read Fin.elim0)) := rfl
          rw [hstep, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_unitary_done, ih]
          simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def]
          apply List.map_congr_left; intro ⟨ah, ak⟩ _
          simp only [InstrumentBranch.seq, List.nil_append, Quantum.run, LinearMap.id_comp, LinearMap.comp_assoc]
      rw [hlit_run, castFinish_instantiate, Single.append_run_history]
      apply congrArg (List.map (fun b => ({ history := List.nil, kraus := Quantum.run (Catalyst.prepare 1) } : InstrumentBranch).seq b))
      have hres : ∀ h : Fin (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) → Bool,
          ((resetProgram 2031616 _ resetWires1355).instantiate read h).run = resetTerminal27 := fun h =>
        resetProgram_run 2031616 _ resetWires1355 read h
      simp only [hres]
      rw [hassoc_run]
      simp only [Instrument.seq, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
      apply List.flatMap_congr; intro a _
      have h0eq : ∀ (s0 : Nat) (hs0 : s0 = r0TotalLen),
          (((CatAxis.axisCat 1 leftWins27Cat s0 List.nil).append
            (CatAxis.axisCat 1 rightWins27Cat (s0 + axisCount leftWins27Cat) List.nil)).instantiate read
              (Single.historyAfter s0 Fin.elim0 a.history)).run.flatMap (fun b => resetTerminal27.map (a.seq b).seq) =
          (((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
            (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read
              (Single.historyAfter r0TotalLen Fin.elim0 a.history)).run.flatMap (fun b => resetTerminal27.map (fun t => a.seq (b.seq t))) := by
        rintro s0 rfl
        apply List.flatMap_congr; intro b _
        apply List.map_congr_left; intro t _
        rcases a with ⟨ah, ak⟩; rcases b with ⟨bh, bk⟩; rcases t with ⟨th, tk⟩
        simp only [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
      exact h0eq (0 + r0TotalLen) (Nat.zero_add r0TotalLen)
    rw [hrun_eq, prefix_filter_mass]
    change Instrument.bornMass ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).instantiate read Fin.elim0).run.flatMap _).filter _)
      (LocalFour.Prep 1 (ket zeroBasisState)) ≤ _
    rw [List.filter_flatMap]
    have hborn_flat : ∀ {α : Type} (xs : List α) (g : α → Instrument) (ψ : State),
        Instrument.bornMass (xs.flatMap g) ψ = (xs.map (fun x => (g x).bornMass ψ)).sum := by
      intro α xs g ψ; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [Instrument.bornMass, List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]
        exact congrArg _ ih
    have hborn_map_seq : ∀ (a : InstrumentBranch) (I : Instrument) (ψ : State),
        Instrument.bornMass (I.map a.seq) ψ = I.bornMass (a.kraus ψ) := by
      intro a I ψ; simp [Instrument.bornMass, InstrumentBranch.seq, List.map_map, Function.comp_def]
    rw [hborn_flat]
    -- Expand `r0Prepare` into `sampleUniformBits 2 256 0` followed by `r0Body`!
    let r0Vec : ClVec 256 256 := slotVec 256 0 0 1 256 (fun i => by omega)
    let r0Body : Straight 2031616 256 (256 + r0ComputeLen) :=
      (r0Compute 2 3 256 r0Vec).append
        ((clLoadWord pointX (fun i => r0OutX 256 ⟨i.val, pointX_len ▸ i.isLt⟩)).append
         (clLoadWord pointY (fun i => r0OutY 256 ⟨i.val, pointY_len ▸ i.isLt⟩)))
    have hr0_run : ((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).instantiate read Fin.elim0).run =
        ((sampleUniformBits (n := 2031616) 2 256 0).instantiate read Fin.elim0).run.flatMap (fun sBr =>
          ((r0Body.instantiate read (Single.historyAfter 256 Fin.elim0 sBr.history)).run).map sBr.seq) := by
      have hunf : r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0 =
          castStraight (show 0 + 256 + r0ComputeLen = 0 + r0TotalLen by unfold r0TotalLen; omega)
            (((sampleUniformBits 2 256 0).append (r0Compute 2 3 256 r0Vec)).append
              ((clLoadWord pointX (fun i => r0OutX 256 ⟨i.val, pointX_len ▸ i.isLt⟩)).append
               (clLoadWord pointY (fun i => r0OutY 256 ⟨i.val, pointY_len ▸ i.isLt⟩)))) := by
        unfold r0Prepare; rfl
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 0 e1),
          ((castStraight heq p).instantiate read Fin.elim0).run = (p.instantiate read Fin.elim0).run := by
        intro e1 e2 heq p; subst heq; rfl
      rw [hunf, hcast]
      exact hassoc_run (sampleUniformBits 2 256 0) (r0Compute 2 3 256 r0Vec)
        ((clLoadWord pointX (fun i => r0OutX 256 ⟨i.val, pointX_len ▸ i.isLt⟩)).append
         (clLoadWord pointY (fun i => r0OutY 256 ⟨i.val, pointY_len ▸ i.isLt⟩)))
    rw [hr0_run, flatMap_sum_real]
    have hsamp := sampleUniformBits_run (n := 2031616) 2 256 0 read Fin.elim0
    have hprep2 : SupportedOn (fun s => s 2 = false) (LocalFour.Prep 1 (ket zeroBasisState)) := by
      unfold LocalFour.Prep
      exact Schedule26Bridge.circuit_preserves_pred (Catalyst.prepare 1) (fun s => s 2 = false)
        (fun u v b hv hu => by
          have hv1 : v = 1 := by
            simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
              List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> rfl
          subst hv1; simp [upd, hu]) zeroBasisState rfl
    have hstep_forall : ∀ (bs : List InstrumentBranch) (cs : List (List Bool)),
        List.Forall₂ (fun sBr c =>
          sBr.history = c ∧
          ∀ φ : State, SupportedOn (fun s => s 2 = false) φ →
            sBr.kraus φ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 256) • φ) bs cs →
        (∀ c ∈ cs, c.length = 256) →
        (bs.map (fun sBr =>
          (((r0Body.instantiate read (Single.historyAfter 256 Fin.elim0 sBr.history)).run.map sBr.seq).map (fun a =>
            let h2 : Fin r0TotalLen → Bool := Single.historyAfter r0TotalLen Fin.elim0 a.history
            Instrument.bornMass ((((((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
                  (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h2).run.seq
                resetTerminal27).map (fun b => a.seq b)).filter (fun b => fineEvent27Cat accept b.history))
              (LocalFour.Prep 1 (ket zeroBasisState)))).sum)).sum ≤
        (cs.map (fun c =>
          (Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) +
            err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) ^ 2)).sum := by
      intro bs cs hal hclens
      induction hal with
      | nil => simp
      | cons hhd htl ih_l =>
        rename_i sBr c bs' cs'
        have hcl : c.length = 256 := hclens c List.mem_cons_self
        have iht := ih_l (fun x hx => hclens x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons]
        have hper_c : (((r0Body.instantiate read (Single.historyAfter 256 Fin.elim0 sBr.history)).run.map sBr.seq).map (fun a =>
            let h2 : Fin r0TotalLen → Bool := Single.historyAfter r0TotalLen Fin.elim0 a.history
            Instrument.bornMass ((((((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
                  (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h2).run.seq
                resetTerminal27).map (fun b => a.seq b)).filter (fun b => fineEvent27Cat accept b.history))
              (LocalFour.Prep 1 (ket zeroBasisState)))).sum ≤
            (Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) +
              err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) ^ 2 := by
          rw [hhd.1, List.map_map]
          have hsim := r0Prepare_body_sim 1 2 3 (by decide) (by decide) (by decide)
            (by simp [List.mem_range'_1]) (by simp [List.mem_range'_1]) 0 read (Single.historyAfter 256 Fin.elim0 c)
          obtain ⟨zs, hzal, hzsum⟩ := hsim
          have hrv : clVecVal r0Vec (Single.historyAfter 256 Fin.elim0 c) = boolWordToNat c :=
            clVecVal_slotVec256_zero c hcl
          set B := (Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) +
            err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) ^ 2
          have hsum_zs : ∀ (rb : List InstrumentBranch) (zs' : List ℂ),
              List.Forall₂ (fun b z =>
                b.history.length = r0ComputeLen ∧
                b.kraus (LocalFour.Prep 1 (ket zeroBasisState)) =
                  z • LocalFour.Prep 1 (ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) rb zs' →
              (rb.map (fun b =>
                let a := sBr.seq b
                let h2 : Fin r0TotalLen → Bool := Single.historyAfter r0TotalLen Fin.elim0 a.history
                Instrument.bornMass ((((((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
                      (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h2).run.seq
                    resetTerminal27).map (fun x => a.seq x)).filter (fun x => fineEvent27Cat accept x.history))
                  (LocalFour.Prep 1 (ket zeroBasisState)))).sum ≤
                (zs'.map Complex.normSq).sum * B := by
            intro rb zs' halz
            induction halz with
            | nil => simp
            | cons hz1 hzt ihz =>
              rename_i b z rb' zs''
              simp only [List.map_cons, List.sum_cons, add_mul]
              have hterm :
                  let a := sBr.seq b
                  let h2 : Fin r0TotalLen → Bool := Single.historyAfter r0TotalLen Fin.elim0 a.history
                  Instrument.bornMass ((((((CatAxis.axisCat 1 leftWins27Cat r0TotalLen List.nil).append
                        (CatAxis.axisCat 1 rightWins27Cat (r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h2).run.seq
                      resetTerminal27).map (fun x => a.seq x)).filter (fun x => fineEvent27Cat accept x.history))
                    (LocalFour.Prep 1 (ket zeroBasisState)) ≤ Complex.normSq z * B := by
                dsimp only
                set a := sBr.seq b
                set h2 : Fin r0TotalLen → Bool := Single.historyAfter r0TotalLen Fin.elim0 a.history
                have hal_eq : a.history.length = r0TotalLen := by
                  simp only [a, InstrumentBranch.seq, List.length_append, hhd.1, hcl, hz1.1]; unfold r0TotalLen; rfl
                have hof : List.ofFn h2 = a.history := by
                  simpa only [List.ofFn_zero, List.nil_append] using Single.historyAfter_list Fin.elim0 a.history (by simpa using hal_eq)
                rw [List.filter_map, hborn_map_seq]
                have hact : a.kraus (LocalFour.Prep 1 (ket zeroBasisState)) =
                    z • LocalFour.Prep 1 ((((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256) • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)) := by
                  simp only [a, InstrumentBranch.seq, LinearMap.comp_apply]
                  rw [hhd.2 _ hprep2, map_smul, hz1.2, smul_comm, map_smul]
                rw [hact]
                have hsm : ∀ (I : Instrument) (w : ℂ) (φ : State), I.bornMass (w • φ) = Complex.normSq w * I.bornMass φ := by
                  intro I w φ; induction I with
                  | nil => simp [Instrument.bornMass]
                  | cons x xs ih =>
                    change normSq (x.kraus (w • φ)) + Instrument.bornMass xs (w • φ) =
                      Complex.normSq w * (normSq (x.kraus φ) + Instrument.bornMass xs φ)
                    rw [map_smul, normSq_smul, ih, mul_add]
                rw [hsm]
                apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg z)
                have hfil : Function.comp (fun x : InstrumentBranch => fineEvent27Cat accept x.history) (fun x => a.seq x) =
                    fun x : InstrumentBranch => fineEvent27Cat accept (List.ofFn h2 ++ x.history) := by
                  funext x; simp [InstrumentBranch.seq, hof]
                rw [hfil]
                have hp := hper_r0 h2 c
                have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2
                rwa [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at hsq
              linarith
          have halz' : List.Forall₂ (fun b z =>
              b.history.length = r0ComputeLen ∧
              b.kraus (LocalFour.Prep 1 (ket zeroBasisState)) =
                z • LocalFour.Prep 1 (ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)))
              (r0Body.instantiate read (Single.historyAfter 256 Fin.elim0 c)).run zs := by
            simpa only [r0Body, r0Vec, hrv, pointX, pointY] using hzal
          have hfin := hsum_zs _ zs halz'
          rw [hzsum, one_mul] at hfin
          exact hfin
        linarith
    exact hstep_forall _ _ hsamp (fun c hc => (fourierOutcomes_mem 256 c).mp hc)
  have hmink := list_sqrt_sum_sq_add_27 (fourierOutcomes 256)
    (fun _ => Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept))
    (fun c => err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState)))
    (fun _ _ => Real.sqrt_nonneg _)
    (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hI_eq : Real.sqrt (((fourierOutcomes 256).map (fun _ =>
      (Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept)) ^ 2)).sum) =
      Real.sqrt (windowedEventMass3 Q zeroBasisState 256 207 accept) := by
    have hwm_nn : 0 ≤ windowedEventMass3 Q zeroBasisState 256 207 accept := by
      unfold windowedEventMass3
      apply List.sum_nonneg; intro r hr; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      apply List.sum_nonneg; intro s hs; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
      split_ifs; exact ApproximatePhase34.mass_nonneg _; exact le_rfl
    have hsq : (Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept)) ^ 2 =
        ((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept :=
      Real.sq_sqrt (mul_nonneg (by positivity) hwm_nn)
    simp_rw [hsq]
    have hrep : (fourierOutcomes 256).map (fun _ => ((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) =
        List.replicate (fourierOutcomes 256).length (((1 : ℝ) / (2 : ℝ) ^ 256) * windowedEventMass3 Q zeroBasisState 256 207 accept) := by
      simp [List.map_const']
    rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq]; congr 1; push_cast; ring
  have hE_eq : Real.sqrt (((fourierOutcomes 256).map (fun c =>
      (err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) ^ 2)).sum) =
      2 * Real.sqrt ((S0_r0.map (fun x => trajBadSum (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) x.2)).sum) := by
    have hsq4 : ((fourierOutcomes 256).map (fun c =>
        (err27 (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 256 • ket (pointWrite (r0Point (boolWordToNat c)) zeroBasisState))) ^ 2)).sum =
        4 * (S0_r0.map (fun x => trajBadSum (leftApprox27 Q hQ hn ++ rightApprox27 Q hQ hn) x.2)).sum := by
      unfold S0_r0; rw [List.map_map]; dsimp only [Function.comp_def]
      have hmul : ∀ (xs : List (List Bool)) (r : ℝ) (f : List Bool → ℝ),
          r * (xs.map f).sum = (xs.map (fun x => r * f x)).sum := fun xs r f => by
        induction xs with | nil => simp | cons _ _ ih => simp [ih, mul_add]
      rw [hmul]; apply congrArg List.sum; apply List.map_congr_left; intro c _
      dsimp only [err27]
      rw [mul_pow, Real.sq_sqrt (trajBadSum_nonneg _ _)]; norm_num
    rw [hsq4, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hbad := totalTrajBadSum27_bound Q hQ hn
  have hrt := (Real.sqrt_le_sqrt hprog_mass).trans hmink
  rw [hI_eq, hE_eq] at hrt
  linarith

theorem program27Cat_clean (read : ConstantBit 2031616 → Bool) (b : InstrumentBranch)
    (hb : b ∈ (program27Cat.instantiate read Fin.elim0).run) (ψ : State) :
    SupportedOn RoundedReadout.CleanReadout (b.kraus ψ) := by
  unfold program27Cat at hb
  rw [LocalFour.literals_instantiate_run, castFinish_instantiate, Single.append_run_history] at hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rw [resetProgram_run] at hc
  have h := resetRegister_clean resetWires1355 resetWires1355_nodup c hc
    (a.kraus (Quantum.run (Catalyst.prepare 1) ψ))
  intro s hs
  exact ⟨h s hs 0 (by simp [resetWires1355]), h s hs 1 (by simp [resetWires1355])⟩

theorem verified_of_reads27Cat (p : ℤ × ℤ) (hp : p ∈ offsets28)
    (Q : Point) (d : Nat) (hd : Q = d • G) (hist : List Bool) (a b : Nat)
    (hl : readWord hist (Readout7.wordAt7 leftBits27Cat p.1).toList = some a)
    (hr : readWord hist (Readout7.wordAt7 rightBits27Mid p.2).toList = some b)
    (hm : (d : ZMod order) ∈ fixedCandidates params256_207 a b) :
    (verifiedCandidate rawLayout27Cat Q hist).isSome := by
  classical
  apply List.find?_isSome.mpr
  refine ⟨(d : ZMod order), ?_, ?_⟩
  · unfold candidates
    apply List.mem_flatMap.mpr
    refine ⟨⟨Readout7.wordAt7 leftBits27Cat p.1, Readout7.wordAt7 rightBits27Mid p.2⟩,
      List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    simpa only [decodeTrial, trialCandidates, rawLayout27Cat, hl, hr,
      fixedCandidates_take, Finset.mem_toList] using hm
  · simp only [decide_eq_true_eq, ZMod.val_natCast]
    rw [hd]
    exact nsmul_eq_nsmul_iff_modEq.mpr (by rw [generator_order]; exact Nat.mod_mod _ _)

theorem readout27Cat_wellFormed : readout27Cat.WellFormed := by
  unfold readout27Cat readoutL27 readoutR27
  rw [castFinish_wellFormed]
  apply straight_append_wellFormed
  · rw [castFinish_wellFormed]; exact Readout7.suffix7_wellFormed _ _ _ _
  · rw [castFinish_wellFormed]; exact Readout7.suffix7_wellFormed _ _ _ _

theorem suffix27Cat_accept (Q : Point) (d : Nat) (hd : Q = d • G)
    (read : ConstantBit 2031616 → Bool) (history : Fin cursor27Cat → Bool)
    (ψ : State) (hψ : SupportedOn RoundedReadout.CleanReadout ψ)
    (hf : fineEvent27Cat (pairRecovered28 d) (List.ofFn history) = true)
    (b : InstrumentBranch) (hb : b ∈ (readout27Cat.instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) :
    (verifiedCandidate rawLayout27Cat Q (List.ofFn history ++ b.history)).isSome := by
  have hrl := NeighborReadout.input_read leftBits27Cat history
  have hrr := NeighborReadout.input_read rightBits27Cat history
  rw [leftBits27Cat_vals] at hrl; rw [rightBits27Cat_vals] at hrr
  obtain ⟨a, ha, hrec⟩ := Rounded.pairAccept_value _ _ _ _ _ hrr hf
  have ha_eq : a = NeighborReadout.inputValue leftBits27Cat history := Option.some.inj (ha.symm.trans hrl)
  rw [ha_eq] at hrec
  unfold pairRecovered28 at hrec
  obtain ⟨p, hp, hmem⟩ := of_decide_eq_true hrec
  have hpb := offsets28_bounds p hp
  unfold readout27Cat at hb; rw [castFinish_instantiate] at hb
  obtain ⟨h₁, bL, bR, hbL, hbR, he₁, rfl⟩ := straight_append_branch readoutL27 readoutR27 read history b hb
  have hbLn : bL.kraus ψ ≠ 0 := fun h => hn (by simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero])
  have hreadL := Readout7.suffix7_reads 2031616 cursor27Cat 256 leftBits27Cat read history ψ hψ bL
    (by simpa only [readoutL27, castFinish_instantiate] using hbL) hbLn p.1 hpb.1
  have hbRn : bR.kraus ψ ≠ 0 := by simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hreadL.1] using hn
  have hreadR := Readout7.suffix7_reads 2031616 cursor27Mid 207 rightBits27Mid read h₁ ψ hψ bR
    (by simpa only [readoutR27, castFinish_instantiate] using hbR) hbRn p.2 ⟨by omega, hpb.2.2⟩
  have hfull : List.ofFn history ++ (bL.seq bR).history = List.ofFn h₁ ++ bR.history := by
    simp only [InstrumentBranch.seq, ← List.append_assoc, ← he₁]
  have hL_final : readWord (List.ofFn history ++ (bL.seq bR).history)
      (Readout7.wordAt7 leftBits27Cat p.1).toList =
      some (neighborWord 256 (NeighborReadout.inputValue leftBits27Cat history) p.1) := by
    rw [hfull, NeighborReadout.readWord_append_left (List.ofFn h₁) bR.history _ (by
      intro x hx; have hlt := Readout7.wordAt7_lt leftBits27Cat p.1 x hx
      rw [List.length_ofFn]; exact hlt), he₁]
    exact hreadL.2
  have hvalR : NeighborReadout.inputValue rightBits27Mid h₁ =
      NeighborReadout.inputValue rightBits27Cat history := by
    have hbit : ∀ i : Fin 207, h₁ (rightBits27Mid[i.val]) = history (rightBits27Cat[i.val]) := by
      intro i
      have hidx : (rightBits27Mid[i.val]).val = (rightBits27Cat[i.val]).val := by simp [rightBits27Mid]
      have hget := congrArg (fun l : List Bool => l[(rightBits27Cat[i.val]).val]?) he₁
      dsimp only at hget
      have hlt1 : (rightBits27Cat[i.val]).val < cursor27Mid := (rightBits27Cat[i.val]).isLt.trans_le (Nat.le_add_right _ _)
      have hlt0 : (rightBits27Cat[i.val]).val < cursor27Cat := (rightBits27Cat[i.val]).isLt
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt1), List.getElem_ofFn,
          List.getElem?_append_left (by simpa only [List.length_ofFn] using hlt0),
          List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hlt0), List.getElem_ofFn] at hget
      have hfin : (⟨(rightBits27Cat[i.val]).val, hlt1⟩ : Fin cursor27Mid) = rightBits27Mid[i.val] := Fin.ext hidx.symm
      rw [hfin] at hget; exact Option.some.inj hget
    unfold NeighborReadout.inputValue
    apply congrArg boolWordToNat; apply List.ext_getElem (by simp)
    intro i hi1 _; simp only [List.getElem_map, Vector.getElem_toList]
    exact hbit ⟨i, by simpa using hi1⟩
  have hR_final : readWord (List.ofFn history ++ (bL.seq bR).history)
      (Readout7.wordAt7 rightBits27Mid p.2).toList =
      some (neighborWord 207 (NeighborReadout.inputValue rightBits27Cat history) p.2) := by
    rw [hfull, ← hvalR]; exact hreadR.2
  exact verified_of_reads27Cat p hp Q d hd _ _ _ hL_final hR_final hmem

/-! ## Section 6. Static Budgets (`wellFormed`, `slots`, `support`, `tCount`, `cost18`, `measurements`) -/

def IsWin27Cat (w : Window 2031616) : Prop :=
  w = leftHeadCatWin27 ∨ w = rightHeadCatWin27 ∨ ∃ d, w = bodyCatWin27 d

theorem bodyCatWin27_wellFormed (d : Digit27) (start : Nat) : ((bodyCatWin27 d).program start).WellFormed := by
  dsimp only [bodyCatWin27]; rw [castFinish_wellFormed]
  exact (reindexStraight_wellFormed (row27 d) _).mpr (signedBodyCore1355_static d.k d.hk start).1

theorem bodyCatWin27_support (d : Digit27) (start : Nat) :
    straightWires ((bodyCatWin27 d).program start) ⊆ List.range 1322 := by
  dsimp only [bodyCatWin27]
  have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
      straightWires (castFinish heq p) = straightWires p := by intro _ _ heq _; subst heq; rfl
  rw [hcf, straightWires_reindex]
  exact (signedBodyCore1355_static d.k d.hk start).2.2.2.2.trans (support1342k_sub_1342 d.k)

theorem bodyCatWin27_slots (d : Digit27) (start : Nat) :
    ((bodyCatWin27 d).program start).gateSlots ≤ 30000020000 := by
  dsimp only [bodyCatWin27]
  have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
      (castFinish heq p).gateSlots = p.gateSlots := by intro _ _ heq _; subst heq; rfl
  rw [hcf, reindexStraight_gateSlots]
  exact (signedBodyCore1355_static d.k d.hk start).2.2.2.1

theorem bodyCatWin27_tCount (d : Digit27) (start : Nat) (read : ConstantBit 2031616 → Bool) (h : Fin start → Bool) :
    (((bodyCatWin27 d).program start).instantiate read h).tCount ≤ d.tBound := by
  dsimp only [bodyCatWin27]; rw [castFinish_instantiate, reindexStraight_instantiate]
  exact (signedBodyCore1355_static d.k d.hk start).2.2.1 _ h

theorem bodyCatWin27_cost18 (d : Digit27) (start : Nat) : cost26 ((bodyCatWin27 d).program start) = 0 := by
  apply cost26_zero_of_removed21
  dsimp only [bodyCatWin27]
  have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
      removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
  rw [hcf, removed18_reindex]
  exact (signedBodyCore1355_static d.k d.hk start).2.1

private theorem sineFromPlus3Pi32_weight7_eq_weight4 {n s : Nat} (ws : List Wire) :
    ConditionalCatalyst.weight7 (literalProgram (n := n) (s := s) (sineFromPlus3Pi32 ws)) =
      ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) (sineFromPlus3Pi32 ws)) := by
  have hno : ∀ c ts k, ∀ x ∈ SineCircuit.cPhaseLoop c ts k, ∀ a b t, x ≠ .CCX a b t := by
    intro c ts; induction ts with
    | nil => intro _ _ hx; cases hx
    | cons u us ih =>
      intro k x hx a b t
      simp only [SineCircuit.cPhaseLoop, SineCircuit.cPhaseBlock, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | hx
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · exact ih (k - 1) x hx a b t
  have hno2 : ∀ ts k, ∀ x ∈ SineCircuit.centerLoop ts k, ∀ a b t, x ≠ .CCX a b t := by
    intro ts; induction ts with
    | nil => intro _ _ hx; cases hx
    | cons u us ih =>
      intro k x hx a b t; simp only [SineCircuit.centerLoop, List.mem_cons] at hx
      rcases hx with rfl | hx
      · intro h; cases h
      · exact ih (k - 1) x hx a b t
  have hnoCCX : ∀ g ∈ sineFromPlus3Pi32 ws, ∀ a b t, g ≠ .CCX a b t := by
    intro g hg a b t
    simp only [Window3Pi32.sineFromPlus3Pi32, Window3Pi32.sineFromPlus3Pi32H, SineCircuit.cPhaseBlock,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((((((h1 | hx) | hx) | rfl) | h2) | rfl) | hx) | hx)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h
    · exact hno _ _ 15 g hx a b t
    · exact hno _ _ 14 g hx a b t
    · intro h; cases h
    · rcases h2 with rfl | rfl | rfl | rfl <;> intro h <;> cases h
    · intro h; cases h
    · exact hno2 _ 15 g hx a b t
    · exact hno2 _ 14 g hx a b t
  have hgen : ∀ (cs : Circuit), (∀ g ∈ cs, ∀ a b t, g ≠ .CCX a b t) →
      ConditionalCatalyst.weight7 (literalProgram (n := n) (s := s) cs) =
        ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) cs) := by
    intro cs hcs; induction cs with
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

private theorem sineHeadCatWin_static (d : Digit27) (hdk : d.k = 16) (start : Nat) :
    let prog := (ConditionalCatalyst.compile 1 (literalProgram (sineFromPlus3Pi32 top14Bank))).append
      ((bodyCatWin27 d).program start)
    prog.WellFormed ∧
    prog.gateSlots ≤ 30000021000 ∧
    (∀ read h, (prog.instantiate read h).tCount ≤ 4958552 + 82) ∧
    (∀ read h, (prog.instantiate read h).wires ⊆ List.range 1322) ∧
    cost26 prog = 0 := by
  intro prog
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply straight_append_wellFormed
    · apply ConditionalCatalyst.compile_wellFormed 1 _ _
        (literalProgram_wellFormed _ (sineFromPlus3Pi32H_wellFormed 14 (by decide) top14Bank top14Bank_length top14Bank_nodup))
      apply LocalFour.fresh_of_not_mem_straightWires
      intro hm
      exact yWire_not_mem_bankW 16 (top14Bank_sub_bank (sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length
        (Schedule26Bridge.literalProgram_straightWires _ hm)))
    · exact bodyCatWin27_wellFormed d start
  · rw [Straight.gateSlots_append]
    have hs : (ConditionalCatalyst.compile 1 (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank))).gateSlots ≤ 1000 := by
      have hs1 := ConditionalCatalyst.compile_slots 1 (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank))
      have hs2 := ConditionalCatalyst.phaseTwos_le_slots (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank))
      have hs3 : (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank)).gateSlots = 142 := by
        rw [ChallengeMigration.literalProgram_slots, sineFromPlus3Pi32, sineFromPlus3Pi32H_length 14 (by decide) top14Bank top14Bank_length]
      omega
    exact (Nat.add_le_add hs (bodyCatWin27_slots d start)).trans (by omega)
  · intro read h
    have h1 := CatAxis.append_tCount_le
      (ConditionalCatalyst.compile 1 (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank)))
      ((bodyCatWin27 d).program start) read h 4958552
      (fun h' => by have ht := bodyCatWin27_tCount d start read h'; unfold Digit27.tBound at ht; rwa [if_pos hdk] at ht)
    have hsine_t : ((ConditionalCatalyst.compile 1 (literalProgram (n := 2031616) (s := start)
        (sineFromPlus3Pi32 top14Bank))).instantiate read h).tCount ≤ 82 := by
      have ht := ConditionalCatalyst.compile_t 1 (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank)) read h
      rw [sineFromPlus3Pi32_weight7_eq_weight4, sineFromPlus3Pi32_weight4 top14Bank top14Bank_length] at ht; exact ht
    dsimp only [prog]; omega
  · intro read h
    apply outer_append_support _ _ read h (List.range 1322)
    · have hw1 : Within (List.range 1322) (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 top14Bank)) :=
        LocalFour.within_of_straightWires _ _
          ((Schedule26Bridge.literalProgram_straightWires _).trans
            ((sineFromPlus3Pi32H_wires 14 (by decide) top14Bank top14Bank_length).trans top14Bank_sub_range))
      have hsup := (ConditionalCatalyst.compile_within 1 _ _ hw1).instantiate read h
      intro u hu
      rcases List.mem_cons.mp (hsup hu) with rfl | hm
      · exact List.mem_range.mpr (by decide)
      · exact hm
    · intro h'; exact (straight_instantiate_support _ read h').trans (bodyCatWin27_support d start)
  · rw [cost26_append, CatAxis.cost26_compile, sineFromPlus3Pi32,
      cost26_zero_of_removed21 _ (literalProgram_removed _ (sineFromPlus3Pi32H_largePhase_false 14 (by decide) top14Bank 21 (by decide))), zero_add]
    exact bodyCatWin27_cost18 d start

theorem win27Cat_wellFormed (w : Window 2031616) (hw : IsWin27Cat w) (start : Nat) :
    (w.program start).WellFormed := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · exact (sineHeadCatWin_static leftHeadDigit27 rfl start).1
  · exact (sineHeadCatWin_static rightHeadDigit27 rfl start).1
  · exact bodyCatWin27_wellFormed d start

theorem win27Cat_bank_support (w : Window 2031616) (hw : IsWin27Cat w) : w.wires ⊆ List.range 1322 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · intro v hv; exact bankW_sub_support1342 (.inl rfl) (List.mem_reverse.mp hv)
  · intro v hv; exact bankW_sub_support1342 (.inl rfl) (List.mem_reverse.mp hv)
  · intro v hv; exact bankW_sub_support1342 d.hk (List.mem_reverse.mp hv)

theorem win27Cat_noY (w : Window 2031616) (hw : IsWin27Cat w) : (1 : Wire) ∉ w.wires := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · exact fun hm => yWire_not_mem_bankW 16 (List.mem_reverse.mp hm)
  · exact fun hm => yWire_not_mem_bankW 16 (List.mem_reverse.mp hm)
  · exact fun hm => yWire_not_mem_bankW d.k (List.mem_reverse.mp hm)

theorem win27Cat_support (w : Window 2031616) (hw : IsWin27Cat w) (start : Nat)
    (read : ConstantBit 2031616 → Bool) (history : Fin start → Bool) :
    ((w.program start).instantiate read history).wires ⊆ List.range 1322 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · exact (sineHeadCatWin_static leftHeadDigit27 rfl start).2.2.2.1 read history
  · exact (sineHeadCatWin_static rightHeadDigit27 rfl start).2.2.2.1 read history
  · exact (straight_instantiate_support _ read history).trans (bodyCatWin27_support d start)

theorem win27Cat_cost18 (w : Window 2031616) (hw : IsWin27Cat w) (start : Nat) :
    cost26 (w.program start) = 0 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · exact (sineHeadCatWin_static leftHeadDigit27 rfl start).2.2.2.2
  · exact (sineHeadCatWin_static rightHeadDigit27 rfl start).2.2.2.2
  · exact bodyCatWin27_cost18 d start

theorem program27Cat_wellFormed : program27Cat.WellFormed := by
  unfold program27Cat
  apply Catalyst.literals_wellFormed _ _ (LocalFour.prepare_wellFormed 1)
  rw [castFinish_wellFormed]
  apply straight_append_wellFormed _ _ _ (resetProgram_wellFormed _ _ _)
  apply straight_append_wellFormed
  · apply straight_append_wellFormed
    · exact r0Prepare_wf 2 3 (by decide) pointX pointY pointX_len pointY_len 0
    · exact CatAxis.axisCat_wellFormed 1 leftWins27Cat
        (fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact win27Cat_noY _ (Or.inl rfl)
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_noY _ (Or.inr (Or.inr ⟨d, rfl⟩)))
        (fun w hw start => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact win27Cat_wellFormed _ (Or.inl rfl) start
          · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_wellFormed _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) _ _
  · exact CatAxis.axisCat_wellFormed 1 rightWins27Cat
      (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact win27Cat_noY _ (Or.inr (Or.inl rfl))
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_noY _ (Or.inr (Or.inr ⟨d, rfl⟩)))
      (fun w hw start => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact win27Cat_wellFormed _ (Or.inr (Or.inl rfl)) start
        · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_wellFormed _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) _ _

theorem full27Cat_wellFormed : fullProgram27Cat.WellFormed :=
  straight_append_wellFormed _ _ program27Cat_wellFormed readout27Cat_wellFormed

theorem strong_success27Cat (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((rawEntry27Cat.instantiate Q).run.filter (fun b => (verifiedCandidate rawLayout27Cat Q b.history).isSome))
      (ket zeroBasisState) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm order d, generator_nsmul_eq_zero, nsmul_zero]
  rw [rawEntry27Cat, Single.fixedEntry_instantiate]
  have hneighbor : 1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((program27Cat.instantiate (readConstant coefficientAt27 Q) Fin.elim0).run.filter
        (fun b => fineEvent27Cat (pairRecovered28 d) b.history)) (ket zeroBasisState) := by
    have hideal_succ : (99998526492 / 100000000000 : ℝ) ≤ windowedEventMass3 Q zeroBasisState 256 207 (pairRecovered28 d) := by
      rw [windowedEventMass3_distribution Q d hd zeroBasisState 256 207]
      exact Window3Pi32.sine3Pi32_pair_success_256_207_tight28 Q d hn hd
    have hideal_compl : windowedEventMass3 Q zeroBasisState 256 207 (pairRecovered28 d) +
        windowedEventMass3 Q zeroBasisState 256 207 (fun a b => !pairRecovered28 d a b) = 1 := by
      rw [windowedEventMass3_distribution Q d hd zeroBasisState 256 207,
        windowedEventMass3_distribution Q d hd zeroBasisState 256 207]
      have hadd : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
            if pairRecovered28 d a.val b.val then sinePairMass3 14 order 256 207 d (a, b) else 0) +
          (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
            if !pairRecovered28 d a.val b.val then sinePairMass3 14 order 256 207 d (a, b) else 0) =
          ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), sinePairMass3 14 order 256 207 d (a, b) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro b _
        cases pairRecovered28 d a.val b.val <;> simp
      rw [hadd]
      have hswap : ∀ k : Fin order,
          ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
            Complex.normSq (sinePhaseAmplitude3 14 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude3 14 207 (((d * k.val % order : Nat) : ℝ) / order) b.val) = 1 := by
        intro k
        rw [← Finset.sum_mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => Complex.normSq (sinePhaseAmplitude3 14 256 _ a)),
          Fin.sum_univ_eq_sum_range (fun b => Complex.normSq (sinePhaseAmplitude3 14 207 _ b)),
          Window3Pi32.sinePhaseAmplitude3_parseval 14 256 (by decide) (by decide),
          Window3Pi32.sinePhaseAmplitude3_parseval 14 207 (by decide) (by decide), mul_one]
      simp only [sinePairMass3]; simp_rw [← Finset.mul_sum]
      have hcomm1 : (∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207), ∑ k : Fin order,
            Complex.normSq (sinePhaseAmplitude3 14 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude3 14 207 (((d * k.val % order : Nat) : ℝ) / order) b.val)) =
          ∑ k : Fin order, ∑ a : Fin (2 ^ 256), ∑ b : Fin (2 ^ 207),
            Complex.normSq (sinePhaseAmplitude3 14 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude3 14 207 (((d * k.val % order : Nat) : ℝ) / order) b.val) := by
        trans (∑ a : Fin (2 ^ 256), ∑ k : Fin order, ∑ b : Fin (2 ^ 207),
            Complex.normSq (sinePhaseAmplitude3 14 256 ((k.val : ℝ) / order) a.val) *
            Complex.normSq (sinePhaseAmplitude3 14 207 (((d * k.val % order : Nat) : ℝ) / order) b.val))
        · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        · exact Finset.sum_comm
      rw [hcomm1]; simp_rw [hswap]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr order_prime.ne_zero)
    have hideal_fail : windowedEventMass3 Q zeroBasisState 256 207 (fun a b => !pairRecovered28 d a b) ≤ 1473508 / 100000000000 := by
      linarith
    have hread_some : ∀ (h : List Bool) (ws : List Nat), (∀ i ∈ ws, i < h.length) → ∃ v, readWord h ws = some v := by
      intro h ws; induction ws with
      | nil => intro _; exact ⟨0, rfl⟩
      | cons i rest ih =>
        intro hlt
        obtain ⟨v, hv⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
        have hi : i < h.length := hlt i List.mem_cons_self
        refine ⟨(if h[i] then 1 else 0) + 2 * v, ?_⟩
        simp [readWord, List.getElem?_eq_getElem hi, hv]
    set runL := (program27Cat.instantiate (readConstant coefficientAt27 Q) Fin.elim0).run
    have hfilt_compl : runL.filter (fun b => fineEvent27Cat (fun a c => !pairRecovered28 d a c) b.history) =
        runL.filter (fun b => !fineEvent27Cat (pairRecovered28 d) b.history) := by
      apply List.filter_congr; intro b hb
      have hlen : b.history.length = cursor27Cat := by
        have h := straight_history_length program27Cat (readConstant coefficientAt27 Q) Fin.elim0 b hb
        simpa only [Nat.zero_add, Nat.sub_zero] using h
      obtain ⟨va, hva⟩ := hread_some b.history trialPositions27Cat.left.toList (fun i hi => by
        rw [hlen]; exact (leftPositions27Cat_bound i hi).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      obtain ⟨vb, hvb⟩ := hread_some b.history trialPositions27Cat.right.toList (fun i hi => by
        rw [hlen]; exact (rightPositions27Cat_bound i hi).trans_le (Nat.le_add_right _ _))
      simp [fineEvent27Cat, pairAccept, hva, hvb]
    have hphys_compl : Instrument.bornMass (runL.filter (fun b => fineEvent27Cat (pairRecovered28 d) b.history)) (ket zeroBasisState) +
        Instrument.bornMass (runL.filter (fun b => fineEvent27Cat (fun a c => !pairRecovered28 d a c) b.history)) (ket zeroBasisState) = 1 := by
      rw [hfilt_compl]
      have hsplit : ∀ (I : Instrument) (p : InstrumentBranch → Bool) (ψ : State),
          Instrument.bornMass (I.filter p) ψ + Instrument.bornMass (I.filter (fun b => !p b)) ψ = I.bornMass ψ := by
        intro I p ψ; induction I with
        | nil => simp [Instrument.bornMass]
        | cons b bs ih =>
          cases hp : p b <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ite_true, ite_false, Instrument.bornMass, List.map_cons, List.sum_cons] at ih ⊢ <;> linarith
      rw [hsplit]
      have hp := AdaptiveCircuit.run_preservesBornMass _
        (program27Cat.instantiate_wellFormed (readConstant coefficientAt27 Q) Fin.elim0 program27Cat_wellFormed)
        (ket zeroBasisState)
      simpa only [runL, normSq_ket] using hp
    have hup := program27Cat_event_sqrt_upper Q hQ hn (fun a b => !pairRecovered28 d a b)
    have hideal_sqrt : Real.sqrt (windowedEventMass3 Q zeroBasisState 256 207 (fun a b => !pairRecovered28 d a b)) ≤ 38386300 / 10000000000 := by
      have hsq : windowedEventMass3 Q zeroBasisState 256 207 (fun a b => !pairRecovered28 d a b) ≤ (38386300 / 10000000000 : ℝ) ^ 2 :=
        hideal_fail.trans (by norm_num)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have hphys_sqrt : Real.sqrt (Instrument.bornMass (runL.filter (fun b => fineEvent27Cat (fun a c => !pairRecovered28 d a c) b.history)) (ket zeroBasisState)) ≤ 999340702 / 10000000000 := by
      linarith
    have hphys_fail : Instrument.bornMass (runL.filter (fun b => fineEvent27Cat (fun a c => !pairRecovered28 d a c) b.history)) (ket zeroBasisState) ≤ (999340702 / 10000000000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hphys_sqrt 2
      rwa [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at h
    linarith
  apply hneighbor.trans
  unfold fullProgram27Cat
  rw [Single.append_run_history]
  apply Rounded.appended_mass_lower
  · intro a _
    exact AdaptiveCircuit.run_preservesBornMass _
      (readout27Cat.instantiate_wellFormed _ _ readout27Cat_wellFormed) _
  · intro a ha hf b hb hne
    have hlen : a.history.length = cursor27Cat := by
      have h := straight_history_length program27Cat (readConstant coefficientAt27 Q) Fin.elim0 a ha
      simpa only [Nat.zero_add, Nat.sub_zero] using h
    have hh : List.ofFn (Single.historyAfter cursor27Cat Fin.elim0 a.history) = a.history := by
      simpa only [List.ofFn_zero, List.nil_append] using Single.historyAfter_list Fin.elim0 a.history
        (by simpa only [Nat.zero_add] using hlen)
    have h := suffix27Cat_accept Q d hd (readConstant coefficientAt27 Q)
      (Single.historyAfter cursor27Cat Fin.elim0 a.history) (a.kraus (ket zeroBasisState))
      (program27Cat_clean _ a ha _) (by simpa only [hh] using hf) b hb hne
    simpa only [hh, InstrumentBranch.seq] using h

private theorem axisCat_slots_tight {n : Nat} (y : Wire) (ws : List (Window n)) (B : Nat)
    (hb : ∀ w ∈ ws, ∀ start, (w.program start).gateSlots ≤ B)
    (start : Nat) (prior : List (Fin start)) :
    (CatAxis.axisCat y ws start prior).gateSlots ≤
      ws.length * B + (ws.map (fun w => w.wires.length)).sum +
        4 * metadataSlots 0 (ws.map (fun w => (w.count, w.wires.length))) prior.length := by
  induction ws generalizing start with
  | nil => simp [CatAxis.axisCat, Straight.gateSlots, metadataSlots]
  | cons w ws ih =>
    unfold CatAxis.axisCat
    simp only [castFinish_gateSlots, Straight.gateSlots_append, prepareOuterBank_slots,
      List.length_reverse, List.length_cons, List.map_cons, List.sum_cons, metadataSlots]
    have hprog := hb w List.mem_cons_self start
    have hf1 := ConditionalCatalyst.compile_slots y
      (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))
    have hf2 := ConditionalCatalyst.phaseTwos_le_slots
      (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))
    have hf3 := fourierProgram_slots n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hbp : (bankPrior w.count prior).length = prior.length := by simp [bankPrior]
    rw [hbp] at hf3
    have hih := ih (fun v hv => hb v (List.mem_cons_of_mem _ hv))
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    have hnp : (nextPrior w.count w.wires.length prior).length = w.wires.length + prior.length := by
      simp [nextPrior]
    rw [hnp, Nat.add_comm w.wires.length prior.length] at hih
    have hmul : (ws.length + 1) * B = ws.length * B + B := by rw [Nat.add_mul, one_mul]
    omega

theorem full27Cat_slots : fullProgram27Cat.gateSlots ≤ 1000000000000 := by
  have hL := axisCat_slots_tight 1 leftWins27Cat 30000021000
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (sineHeadCatWin_static leftHeadDigit27 rfl start).2.1
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact (bodyCatWin27_slots d start).trans (by omega))
    (0 + r0TotalLen) List.nil
  have hR := axisCat_slots_tight 1 rightWins27Cat 30000021000
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (sineHeadCatWin_static rightHeadDigit27 rfl start).2.1
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact (bodyCatWin27_slots d start).trans (by omega))
    (0 + r0TotalLen + axisCount leftWins27Cat) List.nil
  rw [leftWins27Cat_meta, List.length_nil] at hL
  rw [rightWins27Cat_meta, List.length_nil] at hR
  have hLlen : leftWins27Cat.length = 15 := by simp [leftWins27Cat, leftTailDigits27]
  have hRlen : rightWins27Cat.length = 12 := by simp [rightWins27Cat, rightTailDigits27]
  have hLws : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  have hRws : (rightWins27Cat.map (fun w => w.wires.length)).sum = 207 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  have hLnum : metadataSlots 0 leftMeta27Cat 0 ≤ 1000000 := by
    simp only [leftMeta27Cat, List.replicate, List.cons_append, List.nil_append, metadataSlots, fourierSlots]
    omega
  have hRnum : metadataSlots 0 rightMeta27Cat 0 ≤ 1000000 := by
    simp only [rightMeta27Cat, List.replicate, List.cons_append, List.nil_append, metadataSlots, fourierSlots]
    omega
  rw [hLlen, hLws] at hL; rw [hRlen, hRws] at hR
  have hr0 := r0Prepare_slots (n := 2031616) 2 3 (by decide) pointX pointY pointX_len pointY_len 0
  have hro : readout27Cat.gateSlots = 32424 := by
    unfold readout27Cat readoutL27 readoutR27
    rw [castFinish_gateSlots, Straight.gateSlots_append, castFinish_gateSlots, castFinish_gateSlots,
      Readout7.suffix7_slots, Readout7.suffix7_slots]
  unfold fullProgram27Cat program27Cat
  rw [Straight.gateSlots_append, AndGadget.literals_slots, castFinish_gateSlots,
    Straight.gateSlots_append, Straight.gateSlots_append, Straight.gateSlots_append,
    resetProgram_gateSlots, hro]
  have hres : resetWires1355.length = 2 := rfl
  have hprep : (Catalyst.prepare 1).length = 2 := rfl
  omega

theorem full27Cat_support (read : ConstantBit 2031616 → Bool) (history : Fin 0 → Bool) :
    (fullProgram27Cat.instantiate read history).wires ⊆ List.range 1322 := by
  apply outer_append_support _ _ read history (List.range 1322)
  · unfold program27Cat
    have hlit : Within (List.range 1322)
        (AndGadget.literals (Catalyst.prepare 1)
          (castFinish cursor27Cat_eq
            ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
                (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)).append
                (CatAxis.axisCat 1 rightWins27Cat (0 + r0TotalLen + axisCount leftWins27Cat) List.nil)).append
                (resetProgram 2031616 (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355)))) := by
      apply Catalyst.literals_within
      · intro u hu
        simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
          List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> exact List.mem_range.mpr (by decide)
      · apply within_of_instantiate; intro r h0
        rw [castFinish_instantiate]
        apply outer_append_support _ _ r h0 (List.range 1322) _
          (fun h3 => resetProgram_support _ _ _ _ r h3 resetWires1355_sub_range)
        apply outer_append_support _ _ r h0 (List.range 1322)
        · apply outer_append_support _ _ r h0 (List.range 1322)
          · refine (straight_instantiate_support _ r h0).trans ?_
            exact r0Prepare_wires 2 3 (by decide) pointX pointY (List.range 1322) pointX_len pointY_len 0
              (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide))
              (fun w hw => by rw [pointX, List.mem_range'_1] at hw; exact List.mem_range.mpr (by omega))
              (fun w hw => by rw [pointY, List.mem_range'_1] at hw; exact List.mem_range.mpr (by omega))
          · intro h1
            exact CatAxis.axisCat_support 1 leftWins27Cat (List.range 1322) (List.mem_range.mpr (by decide))
              (fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact win27Cat_bank_support _ (Or.inl rfl)
                · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_bank_support _ (Or.inr (Or.inr ⟨d, rfl⟩)))
              (fun w hw start r' h' => by
                rcases List.mem_cons.mp hw with rfl | hw
                · exact win27Cat_support _ (Or.inl rfl) start r' h'
                · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_support _ (Or.inr (Or.inr ⟨d, rfl⟩)) start r' h')
              (0 + r0TotalLen) List.nil r h1
        · intro h2
          exact CatAxis.axisCat_support 1 rightWins27Cat (List.range 1322) (List.mem_range.mpr (by decide))
            (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact win27Cat_bank_support _ (Or.inr (Or.inl rfl))
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_bank_support _ (Or.inr (Or.inr ⟨d, rfl⟩)))
            (fun w hw start r' h' => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact win27Cat_support _ (Or.inr (Or.inl rfl)) start r' h'
              · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_support _ (Or.inr (Or.inr ⟨d, rfl⟩)) start r' h')
            (0 + r0TotalLen + axisCount leftWins27Cat) List.nil r h2
    exact hlit.instantiate read history
  · intro h
    unfold readout27Cat readoutL27 readoutR27
    rw [castFinish_instantiate]
    have h01 : ([0, 1] : List Wire) ⊆ List.range 1322 := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact List.mem_range.mpr (by decide)
    apply outer_append_support _ _ read h (List.range 1322)
    · rw [castFinish_instantiate]; exact (Readout7.suffix7_support _ _ _ _ read h).trans h01
    · intro h1; rw [castFinish_instantiate]; exact (Readout7.suffix7_support _ _ _ _ read h1).trans h01

theorem source27Cat_within : Within (List.range 1322) rawEntry27Cat.program := by
  unfold rawEntry27Cat Single.fixedEntry; dsimp only
  exact Width16Actual.within_reindex fullProgram27Cat _ (List.range 1322)
    (within_of_instantiate fullProgram27Cat (List.range 1322) full27Cat_support)

def leftTCountMeta27Cat : List (Nat × Nat) :=
  (4958552 + 82, 17) :: List.replicate 13 (4958552, 17) ++ [(5396520, 18)]

def rightTCountMeta27Cat : List (Nat × Nat) :=
  (4958552 + 82, 17) :: List.replicate 8 (4958552, 17) ++ List.replicate 3 (5396520, 18)

theorem exact_trimmed_tCount27Cat :
    CatAxis.metadataTrimmedWeight26 leftTCountMeta27Cat 0 +
      CatAxis.metadataTrimmedWeight26 rightTCountMeta27Cat 0 = 135643404 := by
  decide +kernel

theorem left27Cat_tCount_relation :
    List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1)
      leftWins27Cat leftTCountMeta27Cat := by
  refine .cons ⟨by simp [leftHeadCatWin27, bankW_len],
    fun start read h => (sineHeadCatWin_static leftHeadDigit27 rfl start).2.2.1 read h⟩ ?_
  have hmap : List.replicate 13 (4958552, 17) ++ [(5396520, 18)] =
      leftTailDigits27.map (fun d => (d.tBound, d.width)) := by
    simp [leftTailDigits27, List.ofFn_succ, List.replicate, Digit27.tBound, Digit27.width, Digit27.k]
  change List.Forall₂ _ (leftTailDigits27.map bodyCatWin27) (List.replicate 13 (4958552, 17) ++ [(5396520, 18)])
  rw [hmap]
  induction leftTailDigits27 with
  | nil => exact .nil
  | cons d ds ih =>
    exact .cons ⟨by simp [bodyCatWin27, Digit27.width, bankW_len], bodyCatWin27_tCount d⟩ ih

theorem right27Cat_tCount_relation :
    List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1)
      rightWins27Cat rightTCountMeta27Cat := by
  refine .cons ⟨by simp [rightHeadCatWin27, bankW_len],
    fun start read h => (sineHeadCatWin_static rightHeadDigit27 rfl start).2.2.1 read h⟩ ?_
  have hmap : List.replicate 8 (4958552, 17) ++ List.replicate 3 (5396520, 18) =
      rightTailDigits27.map (fun d => (d.tBound, d.width)) := by
    simp [rightTailDigits27, List.ofFn_succ, List.replicate, Digit27.tBound, Digit27.width, Digit27.k]
  change List.Forall₂ _ (rightTailDigits27.map bodyCatWin27) (List.replicate 8 (4958552, 17) ++ List.replicate 3 (5396520, 18))
  rw [hmap]
  induction rightTailDigits27 with
  | nil => exact .nil
  | cons d ds ih =>
    exact .cons ⟨by simp [bodyCatWin27, Digit27.width, bankW_len], bodyCatWin27_tCount d⟩ ih

theorem full27Cat_trim18_tCount (read : ConstantBit 2031616 → Bool) (h : Fin 0 → Bool) :
    ((trim 26 fullProgram27Cat).instantiate read h).tCount ≤ 135643405 := by
  unfold fullProgram27Cat program27Cat
  have hprep_nf : ∀ g ∈ Catalyst.prepare 1, largePhase 26 g = false := by decide
  rw [CatAxis.trim26_append, CatAxis.trim26_literals_false _ _ hprep_nf]
  have hro_t : ∀ h' : Fin cursor27Cat → Bool, ((trim 26 readout27Cat).instantiate read h').tCount ≤ 0 := by
    intro h'
    have h1 := trim26_t readout27Cat read h'
    have h2 : (readout27Cat.instantiate read h').tCount = 0 := by
      unfold readout27Cat readoutL27 readoutR27
      rw [castFinish_instantiate]
      apply Readout56.append_t_zero _ _ read
      · intro h0; rw [castFinish_instantiate]; exact Readout7.suffix7_t _ _ _ _ read h0
      · intro h1; rw [castFinish_instantiate]; exact Readout7.suffix7_t _ _ _ _ read h1
    omega
  have h1 := CatAxis.append_tCount_le
    (AndGadget.literals (Catalyst.prepare 1)
      (trim 26 (castFinish cursor27Cat_eq
        ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
            (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)).append
            (CatAxis.axisCat 1 rightWins27Cat (0 + r0TotalLen + axisCount leftWins27Cat) List.nil)).append
            (resetProgram 2031616 (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355)))))
    (trim 26 readout27Cat) read h 0 hro_t
  rw [Catalyst.literals_t] at h1
  have hprep_t : ShorECDLP.tCount (Catalyst.prepare 1) = 1 := by decide
  rw [hprep_t] at h1
  have hbody_t : ((trim 26 (castFinish cursor27Cat_eq
      ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
          (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)).append
          (CatAxis.axisCat 1 rightWins27Cat (0 + r0TotalLen + axisCount leftWins27Cat) List.nil)).append
          (resetProgram 2031616 (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355)))).instantiate read h).tCount ≤ 135643404 := by
    rw [CatAxis.trim26_castFinish, castFinish_instantiate, CatAxis.trim26_append, CatAxis.trim26_append, CatAxis.trim26_append]
    have hres_t : ∀ h' : Fin (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) → Bool,
        ((trim 26 (resetProgram 2031616 _ resetWires1355)).instantiate read h').tCount ≤ 0 := by
      intro h'
      have hrt : ∀ (n start : Nat) (ws : List Wire) (r : ConstantBit n → Bool) (hist : Fin start → Bool),
          ((resetProgram n start ws).instantiate r hist).tCount = 0 := by
        intro n start ws r; induction ws generalizing start with
        | nil => intro hist; simp [resetProgram, Straight.instantiate, AdaptiveCircuit.tCount]
        | cons w ws ih =>
          intro hist
          simp only [resetProgram, castFinish_instantiate, Straight.instantiate, AdaptiveCircuit.tCount,
            ShorECDLP.tCount, tCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, ih, max_self]
      have hle := trim26_t (resetProgram 2031616 _ resetWires1355) read h'
      rwa [hrt] at hle
    have hR_t : ∀ h' : Fin (0 + r0TotalLen + axisCount leftWins27Cat) → Bool,
        ((trim 26 (CatAxis.axisCat 1 rightWins27Cat (0 + r0TotalLen + axisCount leftWins27Cat) List.nil)).instantiate read h').tCount ≤
          CatAxis.metadataTrimmedWeight26 rightTCountMeta27Cat 0 := fun h' => by
      have hax := CatAxis.axisCat_tCount_trim26 1 rightWins27Cat rightTCountMeta27Cat
        right27Cat_tCount_relation (0 + r0TotalLen + axisCount leftWins27Cat) List.nil read h'
      rwa [List.length_nil] at hax
    have hL_t : ∀ h' : Fin (0 + r0TotalLen) → Bool,
        ((trim 26 (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)).instantiate read h').tCount ≤
          CatAxis.metadataTrimmedWeight26 leftTCountMeta27Cat 0 := fun h' => by
      have hax := CatAxis.axisCat_tCount_trim26 1 leftWins27Cat leftTCountMeta27Cat
        left27Cat_tCount_relation (0 + r0TotalLen) List.nil read h'
      rwa [List.length_nil] at hax
    have hr0_t : ((trim 26 (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)).instantiate read h).tCount ≤ 0 := by
      have hle := trim26_t (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0) read h
      rwa [r0Prepare_tCount 2 3 (by decide) pointX pointY pointX_len pointY_len 0 read h] at hle
    let pR0 := trim 26 (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)
    let pL := trim 26 (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)
    let pR := trim 26 (CatAxis.axisCat 1 rightWins27Cat (0 + r0TotalLen + axisCount leftWins27Cat) List.nil)
    let pRes := trim 26 (resetProgram 2031616 (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355)
    have hr0_t' : (pR0.instantiate read h).tCount ≤ 0 := hr0_t
    have h1 := CatAxis.append_tCount_le ((pR0.append pL).append pR) pRes read h 0 hres_t
    have h2 := CatAxis.append_tCount_le (pR0.append pL) pR read h _ hR_t
    have h3 := CatAxis.append_tCount_le pR0 pL read h _ hL_t
    have hex := exact_trimmed_tCount27Cat
    change (((pR0.append pL).append pR).append pRes |>.instantiate read h).tCount ≤ 135643404
    omega
  omega

private theorem joint_error18_256_207_tight : account26 256 0 + account26 207 0 ≤ 19159 / 1000000000 := by
  have hz : account26 25 0 = 0 := by norm_num [account26, potential26, unit26]
  rw [show 256 = 25 + 231 from rfl, show 207 = 25 + 182 from rfl,
    account26_append, account26_append, hz]
  norm_num only [zero_add]
  have h1 := account26_geometric 231 25 (by decide)
  have h2 := account26_geometric 182 25 (by decide)
  have hp1 : potential26 (25 + 231 + 2) ≤ unit26 / 16 := by
    unfold potential26 unit26
    rw [show max 27 (25 + 231 + 2) = 258 by decide]
    have h31 : (2 : ℝ) ^ 31 ≤ (2 : ℝ) ^ 258 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 27 / 16 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 31 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h31
  have hp2 : potential26 (25 + 182 + 2) ≤ unit26 / 16 := by
    unfold potential26 unit26
    rw [show max 27 (25 + 182 + 2) = 209 by decide]
    have h31 : (2 : ℝ) ^ 31 ≤ (2 : ℝ) ^ 209 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 27 / 16 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 31 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h31
  have hp27 : potential26 (25 + 2) = unit26 := by norm_num [potential26, unit26]
  rw [hp27] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  have hu : (409 + 1 / 4 : ℝ) * unit26 ≤ 19159 / 1000000000 := by norm_num [unit26]
  linarith

theorem source27Cat_cost18 : cost26 rawEntry27Cat.program ≤ 19159 / 1000000000 := by
  have hL := CatAxis.axisCat_cost26_exact 1 leftWins27Cat
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact win27Cat_cost18 _ (Or.inl rfl) start
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_cost18 _ (Or.inr (Or.inr ⟨d, rfl⟩)) start) (0 + r0TotalLen) List.nil
  have hR := CatAxis.axisCat_cost26_exact 1 rightWins27Cat
    (fun w hw start => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact win27Cat_cost18 _ (Or.inr (Or.inl rfl)) start
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact win27Cat_cost18 _ (Or.inr (Or.inr ⟨d, rfl⟩)) start)
    (0 + r0TotalLen + axisCount leftWins27Cat) List.nil
  have hlw : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  have hrw : (rightWins27Cat.map (fun w => w.wires.length)).sum = 207 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  rw [hlw, List.length_nil] at hL; rw [hrw, List.length_nil] at hR
  have hr0 : cost26 (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0) = 0 :=
    cost26_zero_of_removed21 _ (r0Prepare_removed 2 3 (by decide) pointX pointY pointX_len pointY_len 0)
  have hreset : cost26 (resetProgram 2031616 (0 + r0TotalLen + axisCount leftWins27Cat + axisCount rightWins27Cat) resetWires1355) = 0 := by
    apply cost26_zero_of_residue
    have hz : ∀ (n start : Nat) (ws : List Wire), residue (resetProgram n start ws) = 0 := by
      intro n start ws; induction ws generalizing start with
      | nil => simp [resetProgram, residue]
      | cons w ws ih => simpa [resetProgram, residue_cast, residue] using ih (start + 1)
    exact hz _ _ _
  have hro : cost26 readout27Cat = 0 := by
    apply cost26_zero_of_residue
    simp only [readout27Cat, readoutL27, readoutR27, residue_cast, residue_append, Readout7.residue_suffix7]
  unfold rawEntry27Cat Single.fixedEntry; dsimp only
  rw [cost26_reindex]
  simp only [fullProgram27Cat, cost26_append, program27Cat]
  rw [CatAxis.cost26_literals _ _ (by decide)]
  simp only [cost26_cast, cost26_append, zero_add, add_zero, hr0, hreset, hro, hL, hR]
  exact joint_error18_256_207_tight

theorem source27Cat_cursor_le : rawEntry27Cat.finalCursor ≤ 7900000000 := by
  have hfc : rawEntry27Cat.finalCursor = cursor27Cat + 9264 := by
    unfold rawEntry27Cat; rw [Single.fixedEntry_cursor]
  have hr0 := r0TotalLen_le
  have h16 := c16_le
  have h17 := c17_le
  have hL := leftWins27Cat_count_eq
  have hR := rightWins27Cat_count_eq
  have hres : resetWires1355.length = 2 := rfl
  unfold cursor27Cat at hfc
  rw [hL, hR, hres] at hfc
  generalize r0TotalLen = r0, c16 = a16, c17 = a17 at hfc hr0 h16 h17
  omega

/-! ## Section 7. Raw Certificate, `trim 21`, Specialization, and Final `1,342 × 148,806,902` Certificate -/

section Cert27
attribute [local irreducible] List.ofFn rawEntry27Cat fullProgram27Cat program27Cat readout27Cat

def rawBounds27Cat : Bounds := ⟨1322, 7000000000000, 7900000000⟩

theorem raw_certificate27Cat : Certificate rawLimits27 rawLayout27Cat rawEntry27Cat rawBounds27Cat where
  gateBudget := by
    rw [rawEntry27Cat, Single.fixedEntry_slots]
    exact full27Cat_slots.trans (by unfold rawLimits27 officialLimits; dsimp only; omega)
  recordBudget := source27Cat_cursor_le.trans (by unfold rawLimits27 officialLimits; dsimp only; omega)
  tableBudget := by rw [rawEntry27Cat, Single.fixedEntry_rows]; unfold rawLimits27; exact le_rfl
  candidateBudget := by
    change rawLayout27Cat.trials.length * (2 * (order / 2 ^ 207 + 2)) ≤ 56 * (2 ^ 49 + 2)
    have hl : rawLayout27Cat.trials.length = 28 := by simp only [rawLayout27Cat, List.length_map, offsets28_length]
    rw [hl]; exact Window3Pi32.decoder_budget28
  wellFormed := by rw [rawEntry27Cat, Single.fixedEntry_wellFormed]; exact full27Cat_wellFormed
  resources := by
    intro Q
    have hs := source27Cat_within.instantiate (readConstant rawEntry27Cat.coefficients.get Q) Fin.elim0
    have hq : (rawEntry27Cat.instantiate Q).qubitCount ≤ 1322 := by
      have ht : (rawEntry27Cat.instantiate Q).wires.dedup.toFinset ⊆ (List.range 1322).toFinset := by
        intro v hv; exact List.mem_toFinset.mpr (hs (by simpa only [List.mem_toFinset, List.mem_dedup] using hv))
      have hc := (Finset.card_le_card ht).trans (List.toFinset_card_le _)
      rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at hc
      simpa only [AdaptiveCircuit.qubitCount, List.length_range] using hc
    refine ⟨hq, ?_, ?_⟩
    · have ht := Width16Actual.straight_t_bound rawEntry27Cat.program
        (readConstant rawEntry27Cat.coefficients.get Q) Fin.elim0
      have hb : rawEntry27Cat.program.gateSlots ≤ 1000000000000 := by
        rw [rawEntry27Cat, Single.fixedEntry_slots]; exact full27Cat_slots
      exact ht.trans (by change _ ≤ 7000000000000; omega)
    · have hm := source27Cat_cursor_le
      change (rawEntry27Cat.program.instantiate _ _).measurementCount ≤ 7900000000
      rw [Straight.measurementCount]; omega
  success := by
    intro Q d hn hd
    exact (by norm_num : (99 / 100 : ℝ) ≤ 1 - (999340702 / 10000000000 : ℝ) ^ 2).trans (strong_success27Cat Q d hn hd)

def entryTrim18 (e : StraightEntry) : StraightEntry where
  coefficients := e.coefficients
  finalCursor := e.finalCursor
  program := trim 26 e.program

theorem trim18_certificate_generic (limits : Limits) (layout : DecodeLayout) (entry : StraightEntry)
    (bounds : Bounds) (ws : List Wire) (cert : Certificate limits layout entry bounds)
    (hs : Within ws entry.program) (hcost : cost26 entry.program ≤ 19159 / 1000000000)
    (hstrong : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass ((entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState)) :
    Certificate limits layout (entryTrim18 entry) ⟨ws.length, bounds.tModel, entry.finalCursor⟩ where
  gateBudget := (trim26_slots entry.program).trans cert.gateBudget
  recordBudget := cert.recordBudget
  tableBudget := cert.tableBudget
  candidateBudget := cert.candidateBudget
  wellFormed := trim26_wellFormed entry.program cert.wellFormed
  resources := by
    intro Q
    have hsup := (trim26_within entry.program ws hs).instantiate (readConstant entry.coefficients.get Q) Fin.elim0
    have hc : (((entryTrim18 entry).instantiate Q).wires.dedup.toFinset).card ≤ ws.length := by
      apply (Finset.card_le_card ?_).trans (List.toFinset_card_le ws)
      intro w hw; exact List.mem_toFinset.mpr (hsup (by simpa only [List.mem_toFinset, List.mem_dedup] using hw))
    have hqc : ((entryTrim18 entry).instantiate Q).qubitCount ≤ ws.length := by
      rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at hc; exact hc
    refine ⟨hqc, (trim26_t entry.program _ _).trans (cert.resources Q).2.1, ?_⟩
    have he := (entryTrim18 entry).program.measurementCount (readConstant entry.coefficients.get Q) Fin.elim0
    simpa only [Nat.add_zero] using he.le
  success := by
    intro Q d hn hd
    let acc : (Fin entry.finalCursor → Bool) → Bool := fun h => (verifiedCandidate layout Q (List.ofFn h)).isSome
    have h := trim26_expectation_sqrt (readConstant entry.coefficients.get Q) entry.program
      Fin.elim0 (ket zeroBasisState) (fun h => !acc h) cert.wellFormed
    have hA := ComplementLoss.expectation_compl (readConstant entry.coefficients.get Q)
      entry.program Fin.elim0 (ket zeroBasisState) acc cert.wellFormed
    have hB := ComplementLoss.expectation_compl (readConstant entry.coefficients.get Q)
      (trim 26 entry.program) Fin.elim0 (ket zeroBasisState) acc (trim26_wellFormed entry.program cert.wellFormed)
    dsimp only [acc] at hA hB h
    rw [expectation_verified, normSq_ket] at hA hB
    rw [normSq_ket, Real.sqrt_one, mul_one] at h
    have hS := hstrong Q d hn hd
    change 1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((entry.program.instantiate (readConstant entry.coefficients.get Q) Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) at hS
    have hf : expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome) ≤
        (999340702 / 10000000000 : ℝ) ^ 2 := by linarith
    have hf_sqrt : Real.sqrt (expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤
        999340702 / 10000000000 :=
      (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq (by norm_num))
    have ht_sqrt : Real.sqrt (expectation (readConstant entry.coefficients.get Q) (trim 26 entry.program) Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤ 1 / 10 := by
      linarith
    have ht_fail : expectation (readConstant entry.coefficients.get Q) (trim 26 entry.program) Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome) ≤ 1 / 100 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_sqrt 2
      rw [Real.sq_sqrt (ComplementLoss.expectation_nonneg _ _ _ _ _)] at hsq
      linarith [show ((1 / 10 : ℝ) ^ 2) = 1 / 100 by norm_num]
    change 99 / 100 ≤ Instrument.bornMass
      (((trim 26 entry.program).instantiate (readConstant entry.coefficients.get Q) Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState)
    linarith

private theorem entryTrim18_fixedEntry_coefficients {n e : Nat} (f : Fin n → PointCoeff) (p : Straight n 0 e) :
    (entryTrim18 (Single.fixedEntry f p)).coefficients = List.ofFn f := rfl

theorem trimmed27Cat_coefficients :
    (entryTrim18 rawEntry27Cat).coefficients = List.ofFn coefficientAt27 := by
  rw [rawEntry27Cat]; exact entryTrim18_fixedEntry_coefficients coefficientAt27 fullProgram27Cat

theorem trim18_reindex {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    trim 26 (reindexStraight f p) = reindexStraight f (trim 26 p) := by
  induction p with
  | done => rfl
  | measure w p ih => simp only [reindexStraight, trim, ih]
  | recordGate i v g p ih => simp only [reindexStraight, trim]; split_ifs <;> simp [reindexStraight, ih]
  | gate g p ih =>
    cases g with
    | literal g => cases h : largePhase 26 g <;> simp [reindexStraight, reindexGate, trim, h, ih]
    | whenBit r v g => cases h : largePhase 26 g <;> simp [reindexStraight, reindexGate, trim, h, ih]

private theorem trim18_fixedEntry_tCount {n e : Nat} (coeffs : Fin n → PointCoeff)
    (p : Straight n 0 e) (Q : Point) (B : Nat)
    (hp : ∀ read, ((trim 26 p).instantiate read Fin.elim0).tCount ≤ B) :
    ((entryTrim18 (Single.fixedEntry coeffs p)).instantiate Q).tCount ≤ B := by
  change ((trim 26 (Single.fixedEntry coeffs p).program).instantiate _ Fin.elim0).tCount ≤ B
  unfold Single.fixedEntry; dsimp only
  rw [trim18_reindex, reindexStraight_instantiate]
  exact hp _

theorem trimmed27Cat_tCount (Q : Point) :
    ((entryTrim18 rawEntry27Cat).instantiate Q).tCount ≤ 135643405 := by
  rw [rawEntry27Cat]
  exact trim18_fixedEntry_tCount coefficientAt27 fullProgram27Cat Q 135643405
    (fun r => full27Cat_trim18_tCount r Fin.elim0)

theorem trim18_certificate27Cat :
    Certificate rawLimits27 rawLayout27Cat (entryTrim18 rawEntry27Cat) ⟨1322, 135643405, 7900000000⟩ := by
  have hbase := trim18_certificate_generic rawLimits27 rawLayout27Cat rawEntry27Cat rawBounds27Cat
    (List.range 1322) raw_certificate27Cat source27Cat_within source27Cat_cost18 strong_success27Cat
  refine ⟨hbase.gateBudget, hbase.recordBudget, hbase.tableBudget, hbase.candidateBudget,
    hbase.wellFormed, ?_, hbase.success⟩
  intro Q
  have hq : ((entryTrim18 rawEntry27Cat).instantiate Q).qubitCount ≤ 1322 := by
    simpa only [List.length_range] using (hbase.resources Q).1
  have hm : ((entryTrim18 rawEntry27Cat).instantiate Q).measurementCount ≤ 7900000000 :=
    (hbase.resources Q).2.2.trans source27Cat_cursor_le
  exact ⟨hq, trimmed27Cat_tCount Q, hm⟩

end Cert27

end
end ShorECDLP.Entrant.Schedule27

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
namespace ShorECDLP.Entrant.Opt

open Classical Quantum Challenge Secp256k1 AndGadget WEXCredit ConditionalCatalyst ApproximatePhase34 WeightedPhase28 ComplementLoss
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution Width16Schedule Width16Schedule.Specialization Width16Actual RoundedReadout
open SineCircuit SineBounds Readout7 Window3Pi32 Window3Pi32Bridge Trim18 Schedule26Bridge CatAxis ApproxCat LocalFour
open ShorECDLP.Entrant.YBlinding ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.LowQPeripherals ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.R0Blinding
open ShorECDLP.Entrant.BadStackOdd460 ShorECDLP.Entrant.CoinApproxCat ShorECDLP.Entrant.SignWrappedBody
open scoped Classical
noncomputable section

def selWire (w : Wire) : Bool :=
  decide (w = 855 ∨ w = 856 ∨ w = 857 ∨ w = 858 ∨ w = 872)

def selGate : Gate → Bool
  | .P _ k w => decide (k = 26) && selWire w
  | _ => false

def optDrop (g : Gate) : Bool := ApproximatePhase34.largePhase 26 g || selGate g

def trimOpt {n s e : Nat} : Straight n s e → Straight n s e
  | .done => .done
  | .gate (.literal g) p => if optDrop g then trimOpt p else .gate (.literal g) (trimOpt p)
  | .gate (.whenBit r v g) p => if optDrop g then trimOpt p else .gate (.whenBit r v g) (trimOpt p)
  | .recordGate i v g p => if optDrop g then trimOpt p else .recordGate i v g (trimOpt p)
  | .measure w p => .measure w (trimOpt p)

def chargeOpt : Gate → ℝ
  | .P _ k w => if optDrop (.P .forward k w) then
       (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) else 0
  | _ => 0

def costOpt {n s e : Nat} : Straight n s e → ℝ
  | .done => 0
  | .gate (.literal g) p => chargeOpt g + costOpt p
  | .gate (.whenBit _ _ g) p => chargeOpt g + costOpt p
  | .recordGate _ _ g p => chargeOpt g + costOpt p
  | .measure _ p => costOpt p

theorem chargeOpt_nonneg (g : Gate) : 0 ≤ chargeOpt g := by
  cases g with
  | P dir k w => simp only [chargeOpt]; split_ifs <;> positivity
  | _ => simp [chargeOpt]

theorem optDrop_forward_of {dir : PhaseDir} {k : Nat} {w : Wire}
    (h : optDrop (.P dir k w) = true) : optDrop (.P .forward k w) = true := by
  cases dir <;> simpa [optDrop] using h

theorem optDrop_forward_false {dir : PhaseDir} {k : Nat} {w : Wire}
    (h : optDrop (.P dir k w) = false) : optDrop (.P .forward k w) = false := by
  cases dir <;> simpa [optDrop] using h

theorem chargeOpt_false (g : Gate) (h : optDrop g = false) : chargeOpt g = 0 := by
  cases g with
  | P dir k w => simp [chargeOpt, optDrop_forward_false h]
  | _ => simp [chargeOpt]

theorem chargeOpt_phase {dir : PhaseDir} {k : Nat} {w : Wire}
    (h : optDrop (.P dir k w) = true) :
    (phaseAngle dir k / 2) ^ 2 ≤ (chargeOpt (.P dir k w)) ^ 2 := by
  have hc : chargeOpt (.P dir k w) = (6283186 / 1000000 : ℝ) / 2 ^ (k + 1) := by
    simp [chargeOpt, optDrop_forward_of h]
  rw [hc]
  have hk : 26 ≤ k := by
    simp only [optDrop, largePhase, Bool.or_eq_true, decide_eq_true_eq, selGate,
      Bool.and_eq_true] at h
    rcases h with hk | ⟨hk, _⟩ <;> omega
  have hpi := Real.pi_lt_d6
  have hb : 2 * Real.pi / (2 : ℝ) ^ k / 2 ≤ (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ, div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hz : 0 ≤ 2 * Real.pi / (2 : ℝ) ^ k / 2 := by positivity
  cases dir <;> simp only [phaseAngle, neg_div, neg_sq] <;> nlinarith

theorem costOpt_nonneg {n s e} (p : Straight n s e) : 0 ≤ costOpt p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> exact add_nonneg (chargeOpt_nonneg _) ih
  | recordGate i v g p ih => exact add_nonneg (chargeOpt_nonneg _) ih
  | measure w p ih => exact ih

theorem costOpt_append {n s m e} (p : Straight n s m) (q : Straight n m e) :
    costOpt (p.append q) = costOpt p + costOpt q := by
  induction p with
  | done => simp [Straight.append, costOpt]
  | gate g p ih => cases g <;> simp [Straight.append, costOpt, ih, add_assoc]
  | recordGate => simp_all [Straight.append, costOpt, add_assoc]
  | measure => simp_all [Straight.append, costOpt]

theorem costOpt_cast {n s e f} (p : Straight n s e) (h : e = f) : costOpt (castFinish h p) = costOpt p := by
  subst f; rfl

theorem costOpt_prepare {n s e} (ws : List Wire) (p : Straight n s e) :
    costOpt (prepareOuterBank ws p) = costOpt p := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change chargeOpt (.H w) + costOpt (prepareOuterBank ws p) = costOpt p
    simp only [chargeOpt_false (.H w) rfl, zero_add]
    exact ih

theorem costOpt_reindex {n m s e} (f : Fin n → Fin m) (p : Straight n s e) :
    costOpt (reindexStraight f p) = costOpt p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp_all [reindexStraight, reindexGate, costOpt]
  | recordGate => simp_all [reindexStraight, costOpt]
  | measure => simp_all [reindexStraight, costOpt]

theorem chargedOpt_sqrt {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (g : Gate) (hg : optDrop g = true) :
    Real.sqrt (expectation read p history psi accept) ≤
      Real.sqrt (expectation read p history (applyGate g psi) accept) +
        chargeOpt g * Real.sqrt (normSq psi) := by
  cases g with
  | X _ => simp [optDrop, largePhase, selGate] at hg
  | H _ => simp [optDrop, largePhase, selGate] at hg
  | CX _ _ => simp [optDrop, largePhase, selGate] at hg
  | CCX _ _ _ => simp [optDrop, largePhase, selGate] at hg
  | P dir k t =>
    simp only [optDrop, largePhase, Bool.or_eq_true, decide_eq_true_eq, selGate,
      Bool.and_eq_true, decide_eq_true_eq] at hg
    have ha := chargeOpt_phase (dir := dir) (k := k) (w := t) (by
      simp only [optDrop, largePhase, selGate, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      rcases hg with hk | ⟨hk, hw⟩
      · exact Or.inl (by simp [show 26 < k by omega])
      · exact Or.inr ⟨by simp [hk], hw⟩)
    have hw : Complex.normSq (Complex.exp (Complex.I * ((-(phaseAngle dir k / 2) : ℝ) : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
    let phi := Complex.exp (Complex.I * ((-(phaseAngle dir k / 2) : ℝ) : ℂ)) • applyGate (.P dir k t) psi
    have hphi : expectation read p history phi accept =
        expectation read p history (applyGate (.P dir k t) psi) accept := by
      simp only [phi, AndGadget.expectation_smul, hw, one_mul]
    have hdiff : normSq (psi - phi) ≤ (chargeOpt (.P dir k t)) ^ 2 * normSq psi := by
      have hneg : psi - phi = -(phi - psi) := by abel
      rw [hneg, normSq_neg]
      exact (phase_centered_mass dir k t psi).trans (mul_le_mul_of_nonneg_right ha (mass_nonneg psi))
    have hsplit : psi = phi + (psi - phi) := by abel
    have hadd := expectation_sqrt_add read p history phi (psi - phi) accept
    rw [← hsplit, hphi] at hadd
    have hrem : Real.sqrt (expectation read p history (psi - phi) accept) ≤
        chargeOpt (.P dir k t) * Real.sqrt (normSq psi) := by
      have hle := (expectation_le_mass read p history (psi - phi) accept hp).trans hdiff
      have hs := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (chargeOpt_nonneg _)] at hs
      exact hs
    linarith

theorem trimOpt_expectation_sqrt {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    Real.sqrt (expectation read (trimOpt p) history psi accept) ≤
      Real.sqrt (expectation read p history psi accept) + costOpt p * Real.sqrt (normSq psi) := by
  induction p generalizing psi with
  | done => simp [trimOpt, costOpt, expectation]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    have hc := costOpt_nonneg p
    set E0' := expectation read (trimOpt p) (Fin.lastCases false history) (xResetKraus w false psi) accept
    set E1' := expectation read (trimOpt p) (Fin.lastCases true history) (xResetKraus w true psi) accept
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
    have hsq0 : E0' ≤ (Real.sqrt E0 + costOpt p * Real.sqrt M0) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
      rwa [Real.sq_sqrt hE0'] at this
    have hsq1 : E1' ≤ (Real.sqrt E1 + costOpt p * Real.sqrt M1) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt hE1'] at this
    simp only [trimOpt, costOpt, expectation]
    have hsum : Real.sqrt (E0' + E1') ≤
        Real.sqrt ((Real.sqrt E0 + costOpt p * Real.sqrt M0) ^ 2 + (Real.sqrt E1 + costOpt p * Real.sqrt M1) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add hsq0 hsq1)
    have hmink := sqrt_sum_sq_add_two (Real.sqrt E0) (Real.sqrt E1)
      (costOpt p * Real.sqrt M0) (costOpt p * Real.sqrt M1)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) (by positivity)
    have heq1 : Real.sqrt E0 ^ 2 + Real.sqrt E1 ^ 2 = E0 + E1 := by
      rw [Real.sq_sqrt hE0, Real.sq_sqrt hE1]
    have heq2 : Real.sqrt ((costOpt p * Real.sqrt M0) ^ 2 + (costOpt p * Real.sqrt M1) ^ 2) =
        costOpt p * Real.sqrt (normSq psi) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt hM1, ← mul_add, hm,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    rw [heq1, heq2] at hmink
    exact hsum.trans hmink
  | recordGate i v g p ih =>
    by_cases hg : optDrop g = true
    · have hi := ih history psi accept hp.2
      have hs := chargedOpt_sqrt read p history psi accept hp.2 g hg
      have hc := chargeOpt_nonneg g
      simp only [trimOpt, hg, if_true, costOpt, expectation]
      by_cases hr : history i = v
      · simp only [hr, if_true, run_singleton]; linarith
      · simp only [hr, if_false, Quantum.run_nil]
        have : 0 ≤ chargeOpt g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
        linarith
    · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
      have hz := chargeOpt_false g hgf
      have hi := ih history (Quantum.run (if history i = v then [g] else []) psi) accept hp.2
      have hn : normSq (Quantum.run (if history i = v then [g] else []) psi) = normSq psi := by
        apply normSq_run
        split_ifs
        · simpa [CircuitWellFormed] using hp.1
        · simp [CircuitWellFormed]
      rw [hn] at hi
      simpa only [trimOpt, hgf, Bool.false_eq_true, if_false, costOpt, hz, zero_add, expectation] using hi
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : optDrop g = true
      · have hi := ih history psi accept hp.2
        have hs := chargedOpt_sqrt read p history psi accept hp.2 g hg
        simp only [trimOpt, hg, if_true, costOpt, expectation, TemplateGate.instantiate, run_singleton]
        linarith
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        have hz := chargeOpt_false g hgf
        have hi := ih history (Quantum.run [g] psi) accept hp.2
        have hn : normSq (Quantum.run [g] psi) = normSq psi := by
          apply normSq_run; simpa [CircuitWellFormed] using hp.1
        rw [hn] at hi
        simpa only [trimOpt, hgf, Bool.false_eq_true, if_false, costOpt, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi
    | whenBit r v g =>
      by_cases hg : optDrop g = true
      · have hi := ih history psi accept hp.2
        have hs := chargedOpt_sqrt read p history psi accept hp.2 g hg
        have hc := chargeOpt_nonneg g
        simp only [trimOpt, hg, if_true, costOpt, expectation, TemplateGate.instantiate]
        by_cases hr : read r = v
        · simp only [hr, if_true, run_singleton]; linarith
        · simp only [hr, if_false, Quantum.run_nil]
          have : 0 ≤ chargeOpt g * Real.sqrt (normSq psi) := mul_nonneg hc (Real.sqrt_nonneg _)
          linarith
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        have hz := chargeOpt_false g hgf
        have hi := ih history (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) accept hp.2
        have hn : normSq (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) = normSq psi :=
          normSq_template read (.whenBit r v g) hp.1 psi
        rw [hn] at hi
        simpa only [trimOpt, hgf, Bool.false_eq_true, if_false, costOpt, hz, zero_add, expectation,
          TemplateGate.instantiate] using hi

theorem trimOpt_t {n s e} (p : Straight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((trimOpt p).instantiate read history).tCount ≤ (p.instantiate read history).tCount := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g <;> simp only [trimOpt] <;> split_ifs <;>
      simp only [Straight.instantiate, AdaptiveCircuit.tCount] <;> (have h := ih history; omega)
  | recordGate i v g p ih =>
    simp only [trimOpt]; split_ifs <;>
      simp only [Straight.instantiate, AdaptiveCircuit.tCount] <;> (have h := ih history; omega)
  | measure w p ih =>
    simp only [trimOpt, Straight.instantiate, AdaptiveCircuit.tCount]
    exact max_le_max (ih _) (ih _)

theorem trimOpt_slots {n s e} (p : Straight n s e) : (trimOpt p).gateSlots ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [trimOpt]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
    | whenBit r v g => simp only [trimOpt]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | recordGate i v g p ih => simp only [trimOpt]; split_ifs <;> simp only [Straight.gateSlots] <;> omega
  | measure w p ih => exact ih

theorem trimOpt_wellFormed {n s e} (p : Straight n s e) (hp : p.WellFormed) :
    (trimOpt p).WellFormed := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => simp only [trimOpt]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
    | whenBit r v g => simp only [trimOpt]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | recordGate i v g p ih => simp only [trimOpt]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | measure w p ih => exact ih hp

theorem trimOpt_within {n s e} (p : Straight n s e) (ws : List Wire) (hp : Within ws p) :
    Within ws (trimOpt p) := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g => simp only [trimOpt]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
    | whenBit r v g => simp only [trimOpt]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | recordGate i v g p ih => simp only [trimOpt]; split_ifs; exact ih hp.2; exact ⟨hp.1, ih hp.2⟩
  | measure w p ih => exact ⟨hp.1, ih hp.2⟩

theorem optDrop_replacement_true (y : Wire) (g : Gate) (hg : optDrop g = true) :
    ConditionalCatalyst.replacement y g = [g] := by
  cases g with
  | P d k t =>
    simp only [optDrop, largePhase, Bool.or_eq_true, decide_eq_true_eq, selGate,
      Bool.and_eq_true] at hg
    have hk : k ≠ 2 := by
      rcases hg with hk | ⟨hk, _⟩ <;> omega
    unfold ConditionalCatalyst.replacement
    split <;> simp_all
  | _ => simp [optDrop, largePhase, selGate] at hg

theorem optDrop_replacement_false (y : Wire) (g : Gate) (hg : optDrop g = false) :
    ∀ x ∈ ConditionalCatalyst.replacement y g, optDrop x = false := by
  intro x hx
  unfold ConditionalCatalyst.replacement at hx
  split at hx
  · simp [Catalyst.kick, controlledZ] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · simp [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint, Gate.adjoint] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hx; subst hx; exact hg

theorem trimOpt_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    trimOpt (p.append q) = (trimOpt p).append (trimOpt q) := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => simp only [Straight.append, trimOpt]; split_ifs <;> simp [Straight.append, ih]
    | whenBit r v g => simp only [Straight.append, trimOpt]; split_ifs <;> simp [Straight.append, ih]
  | recordGate i v g p ih => simp only [Straight.append, trimOpt]; split_ifs <;> simp [Straight.append, ih]
  | measure w p ih => simp only [Straight.append, trimOpt, ih]

theorem trimOpt_castFinish {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    trimOpt (castFinish h p) = castFinish h (trimOpt p) := by
  subst f; rfl

theorem trimOpt_prepareOuterBank {n s e : Nat} (ws : List Wire) (p : Straight n s e) :
    trimOpt (prepareOuterBank ws p) = prepareOuterBank ws (trimOpt p) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change trimOpt (.gate (.literal (.H w)) (prepareOuterBank ws p)) =
      .gate (.literal (.H w)) (prepareOuterBank ws (trimOpt p))
    simp [trimOpt, optDrop, largePhase, selGate, ih]

theorem trimOpt_literals_false {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, optDrop g = false) :
    trimOpt (AndGadget.literals gs p) = AndGadget.literals gs (trimOpt p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change trimOpt (.gate (.literal g) (AndGadget.literals gs p)) =
      .gate (.literal g) (AndGadget.literals gs (trimOpt p))
    simp only [trimOpt, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trimOpt_whenLiterals_false {n s e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, optDrop g = false) :
    trimOpt (ConditionalCatalyst.whenLiterals r v gs p) =
      ConditionalCatalyst.whenLiterals r v gs (trimOpt p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, trimOpt, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trimOpt_recordLiterals_false {n s e : Nat} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, optDrop g = false) :
    trimOpt (ConditionalCatalyst.recordLiterals i v gs p) =
      ConditionalCatalyst.recordLiterals i v gs (trimOpt p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, trimOpt, h g List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem trimOpt_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    trimOpt (ConditionalCatalyst.compile y p) = ConditionalCatalyst.compile y (trimOpt p) := by
  induction p with
  | done => rfl
  | measure w p ih => simp only [ConditionalCatalyst.compile, trimOpt, ih]
  | recordGate i v g p ih =>
    by_cases hg : optDrop g = true
    · simp only [ConditionalCatalyst.compile, optDrop_replacement_true y g hg,
        ConditionalCatalyst.recordLiterals, trimOpt, hg, ↓reduceIte, ih]
    · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, trimOpt, hgf, Bool.false_eq_true, ↓reduceIte]
      rw [trimOpt_recordLiterals_false i v _ _ (optDrop_replacement_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : optDrop g = true
      · simp only [ConditionalCatalyst.compile, optDrop_replacement_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, trimOpt, hg, ↓reduceIte, ih]
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, trimOpt, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [trimOpt_literals_false _ _ (optDrop_replacement_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : optDrop g = true
      · simp only [ConditionalCatalyst.compile, optDrop_replacement_true y g hg,
          ConditionalCatalyst.whenLiterals, trimOpt, hg, ↓reduceIte, ih]
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, trimOpt, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [trimOpt_whenLiterals_false r v _ _ (optDrop_replacement_false y g hgf), ih]

theorem costOpt_literals_false {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, optDrop g = false) :
    costOpt (AndGadget.literals gs p) = costOpt p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change chargeOpt g + costOpt (AndGadget.literals gs p) = costOpt p
    rw [chargeOpt_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem costOpt_whenLiterals_false {n s e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, optDrop g = false) :
    costOpt (ConditionalCatalyst.whenLiterals r v gs p) = costOpt p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change chargeOpt g + costOpt (ConditionalCatalyst.whenLiterals r v gs p) = costOpt p
    rw [chargeOpt_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem costOpt_recordLiterals_false {n s e : Nat} (i : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) (h : ∀ g ∈ gs, optDrop g = false) :
    costOpt (ConditionalCatalyst.recordLiterals i v gs p) = costOpt p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change chargeOpt g + costOpt (ConditionalCatalyst.recordLiterals i v gs p) = costOpt p
    rw [chargeOpt_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), zero_add]

theorem costOpt_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    costOpt (ConditionalCatalyst.compile y p) = costOpt p := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih
  | recordGate i v g p ih =>
    by_cases hg : optDrop g = true
    · simp only [ConditionalCatalyst.compile, optDrop_replacement_true y g hg,
        ConditionalCatalyst.recordLiterals, costOpt, ih]
    · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, costOpt, chargeOpt_false g hgf, zero_add]
      rw [costOpt_recordLiterals_false i v _ _ (optDrop_replacement_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : optDrop g = true
      · simp only [ConditionalCatalyst.compile, optDrop_replacement_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, costOpt, ih]
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, costOpt, chargeOpt_false g hgf, zero_add]
        rw [costOpt_literals_false _ _ (optDrop_replacement_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : optDrop g = true
      · simp only [ConditionalCatalyst.compile, optDrop_replacement_true y g hg,
          ConditionalCatalyst.whenLiterals, costOpt, ih]
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, costOpt, chargeOpt_false g hgf, zero_add]
        rw [costOpt_whenLiterals_false r v _ _ (optDrop_replacement_false y g hgf), ih]


theorem weightedGate_optDrop (g : Gate) (hg : optDrop g = true) :
    ConditionalCatalyst.weightedGate g = 1 := by
  cases g with
  | P d k t =>
    simp only [optDrop, largePhase, Bool.or_eq_true, decide_eq_true_eq, selGate,
      Bool.and_eq_true] at hg
    have hk : k ≠ 2 := by rcases hg with hk | ⟨hk, _⟩ <;> omega
    simp [ConditionalCatalyst.weightedGate, ConditionalCatalyst.phaseTwoGate_P, hk, ShorECDLP.tCost]
  | _ => simp [optDrop, largePhase, selGate] at hg

def dropCount {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => (if optDrop g then 1 else 0) + dropCount p
  | .gate (.whenBit _ _ g) p => (if optDrop g then 1 else 0) + dropCount p
  | .recordGate _ _ g p => (if optDrop g then 1 else 0) + dropCount p
  | .measure _ p => dropCount p

def selCountS {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => (if selGate g then 1 else 0) + selCountS p
  | .gate (.whenBit _ _ g) p => (if selGate g then 1 else 0) + selCountS p
  | .recordGate _ _ g p => (if selGate g then 1 else 0) + selCountS p
  | .measure _ p => selCountS p

theorem weight7_trimOpt_eq {n s e : Nat} (p : Straight n s e) :
    ConditionalCatalyst.weight7 (trimOpt p) + dropCount p = ConditionalCatalyst.weight7 p := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih
  | recordGate i v g p ih =>
    by_cases hg : optDrop g = true
    · have hw := weightedGate_optDrop g hg
      simp only [trimOpt, hg, if_true, dropCount, ConditionalCatalyst.weight7, hw]
      omega
    · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
      simp only [trimOpt, hgf, Bool.false_eq_true, if_false, dropCount, ConditionalCatalyst.weight7]
      omega
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : optDrop g = true
      · have hw := weightedGate_optDrop g hg
        simp only [trimOpt, hg, if_true, dropCount, ConditionalCatalyst.weight7, hw]
        omega
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        simp only [trimOpt, hgf, Bool.false_eq_true, if_false, dropCount, ConditionalCatalyst.weight7]
        omega
    | whenBit r v g =>
      by_cases hg : optDrop g = true
      · have hw := weightedGate_optDrop g hg
        simp only [trimOpt, hg, if_true, dropCount, ConditionalCatalyst.weight7, hw]
        omega
      · have hgf : optDrop g = false := Bool.eq_false_iff.mpr hg
        simp only [trimOpt, hgf, Bool.false_eq_true, if_false, dropCount, ConditionalCatalyst.weight7]
        omega

theorem optDrop_iff_nat (g : Gate) :
    (if optDrop g then (1 : Nat) else 0) =
      (ApproximatePhase34.largePhase 26 g).toNat + (if selGate g then 1 else 0) := by
  cases g with
  | P d k w =>
    by_cases hk : 26 < k
    · have hl : ApproximatePhase34.largePhase 26 (.P d k w) = true := by simp [ApproximatePhase34.largePhase, hk]
      have ho : optDrop (.P d k w) = true := by simp [optDrop, hl]
      have hs : selGate (.P d k w) = false := by simp [selGate, show k ≠ 26 by omega]
      simp [ho, hl, hs]
    · have hl : ApproximatePhase34.largePhase 26 (.P d k w) = false := by simp [ApproximatePhase34.largePhase, hk]
      by_cases hk26 : k = 26
      · subst hk26
        by_cases hw : selWire w = true
        · have ho : optDrop (.P d 26 w) = true := by simp [optDrop, ApproximatePhase34.largePhase, selGate, hw]
          have hs : selGate (.P d 26 w) = true := by simp [selGate, hw]
          simp [ho, hl, hs]
        · have hw' : selWire w = false := Bool.eq_false_iff.mpr (by simpa using hw)
          have ho : optDrop (.P d 26 w) = false := by simp [optDrop, ApproximatePhase34.largePhase, selGate, hw']
          have hs : selGate (.P d 26 w) = false := by simp [selGate, hw']
          simp [ho, hl, hs]
      · have ho : optDrop (.P d k w) = false := by simp [optDrop, ApproximatePhase34.largePhase, hk, selGate, hk26]
        have hs : selGate (.P d k w) = false := by simp [selGate, hk26]
        simp [ho, hl, hs]
  | _ => simp [optDrop, ApproximatePhase34.largePhase, selGate]

theorem dropCount_eq_removed_sel {n s e : Nat} (p : Straight n s e) :
    dropCount p = removed 26 p + selCountS p := by
  induction p with
  | done => rfl
  | measure w p ih => simp [dropCount, removed, selCountS, ih]
  | recordGate i v g p ih =>
    simp only [dropCount, removed, selCountS, ih]
    have hg := optDrop_iff_nat g
    omega
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [dropCount, removed, selCountS, ih]
      have hg := optDrop_iff_nat g
      omega
    | whenBit r v g =>
      simp only [dropCount, removed, selCountS, ih]
      have hg := optDrop_iff_nat g
      omega

theorem chargeOpt_eq_charge26_sel (g : Gate) :
    chargeOpt g = Trim18.charge26 g + if selGate g then (6283186 / 1000000 : ℝ) / 2 ^ 27 else 0 := by
  cases g with
  | P d k w =>
    by_cases hk26 : k = 26
    · subst hk26
      by_cases hs : selWire w = true
      · have ho : optDrop (.P d 26 w) = true := by simp [optDrop, ApproximatePhase34.largePhase, selGate, hs]
        have hof : optDrop (.P .forward 26 w) = true := optDrop_forward_of ho
        have hsel : selGate (.P d 26 w) = true := by simp [selGate, hs]
        simp [chargeOpt, optDrop_forward_of ho, Trim18.charge26, hsel]
      · have hs' : selWire w = false := Bool.eq_false_iff.mpr (by simpa using hs)
        have ho : optDrop (.P .forward 26 w) = false := by simp [optDrop, ApproximatePhase34.largePhase, selGate, hs']
        have hsel : selGate (.P d 26 w) = false := by simp [selGate, hs']
        simp [chargeOpt, ho, Trim18.charge26, hsel]
    · by_cases hk : 26 < k
      · have ho : optDrop (.P d k w) = true := by simp [optDrop, ApproximatePhase34.largePhase, hk]
        have hof : optDrop (.P .forward k w) = true := optDrop_forward_of ho
        have hs : selGate (.P d k w) = false := by simp [selGate, hk26]
        simp [chargeOpt, hof, Trim18.charge26, hk, hs]
      · have ho : optDrop (.P .forward k w) = false := by
          simp [optDrop, ApproximatePhase34.largePhase, hk, selGate, hk26]
        have hs : selGate (.P d k w) = false := by simp [selGate, hk26]
        simp [chargeOpt, ho, Trim18.charge26, hk, hs]
  | _ => simp [chargeOpt, Trim18.charge26, selGate]

theorem costOpt_eq_cost26_sel {n s e : Nat} (p : Straight n s e) :
    costOpt p = Trim18.cost26 p + ((selCountS p : Nat) : ℝ) * ((6283186 / 1000000 : ℝ) / 2 ^ 27) := by
  induction p with
  | done => simp [costOpt, Trim18.cost26, selCountS]
  | measure w p ih => simpa [costOpt, Trim18.cost26, selCountS] using ih
  | recordGate i v g p ih =>
    simp only [costOpt, Trim18.cost26, selCountS, ih, chargeOpt_eq_charge26_sel]
    push_cast
    split_ifs <;> ring
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [costOpt, Trim18.cost26, selCountS, ih, chargeOpt_eq_charge26_sel]
      push_cast
      split_ifs <;> ring
    | whenBit r v g =>
      simp only [costOpt, Trim18.cost26, selCountS, ih, chargeOpt_eq_charge26_sel]
      push_cast
      split_ifs <;> ring

def selCountFourier : List Wire → Nat → Nat
  | [], _ => 0
  | w :: ws, p => (if (selWire w && decide (25 ≤ p)) then 1 else 0) + selCountFourier ws (p + 1)

theorem selCountS_castFinish {n s e f} (h : e = f) (p : Straight n s e) :
    selCountS (castFinish h p) = selCountS p := by subst f; rfl

theorem sel_step_arith (k len : Nat) :
    (if k = 26 then (1 : Nat) else 0) +
      (if k + 1 ≤ 26 ∧ 26 < k + 1 + len then 1 else 0) =
    (if k ≤ 26 ∧ 26 < k + (len + 1) then 1 else 0) := by
  split_ifs <;> omega

theorem selCountS_feedback (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (next : Straight n s e) :
    selCountS (feedbackProgram dir w indices k next) =
      selCountS next + (if (selWire w && decide (k ≤ 26 ∧ 26 < k + indices.length)) then 1 else 0) := by
  induction indices generalizing k with
  | nil =>
    simp only [feedbackProgram, List.length_nil, add_zero]
    have hzero : (selWire w && decide (k ≤ 26 ∧ 26 < k + 0)) = false := by
      by_cases hs : selWire w = true
      · have hc : decide (k ≤ 26 ∧ 26 < k + 0) = false := by
          have : ¬ (k ≤ 26 ∧ 26 < k + 0) := by omega
          simp
        simp [hs]
      · have hs' : selWire w = false := Bool.eq_false_iff.mpr (by simpa using hs)
        simp [hs']
    simp
  | cons i is ih =>
    simp only [feedbackProgram, selCountS, List.length_cons]
    rw [ih (k + 1)]
    by_cases hs : selWire w = true
    · simp only [selGate, hs, Bool.and_true, Bool.true_and, decide_eq_true_eq]
      rw [← add_assoc, add_comm (if k = 26 then (1 : Nat) else 0) (selCountS next), add_assoc]
      exact congrArg (selCountS next + ·) (sel_step_arith k is.length)
    · have hs' : selWire w = false := Bool.eq_false_iff.mpr (by simpa using hs)
      simp [selGate, hs']

theorem selCountS_fourier (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    selCountS (fourierProgram n dir ws start prior) = selCountFourier ws prior.length := by
  induction ws generalizing start prior with
  | nil => rfl
  | cons w ws ih =>
    simp only [fourierProgram, selCountS_castFinish, selCountS_feedback, selCountS]
    have hlen : (Fin.last start :: prior.map Fin.castSucc).length = prior.length + 1 := by
      simp
    rw [ih (start + 1) (Fin.last start :: prior.map Fin.castSucc), hlen]
    simp only [selCountFourier]
    have hcond : decide (2 ≤ 26 ∧ 26 < 2 + prior.length) = decide (25 ≤ prior.length) := by
      by_cases h : 25 ≤ prior.length
      · rw [decide_eq_true_iff.mpr (by omega), decide_eq_true_iff.mpr h]
      · rw [decide_eq_false_iff_not.mpr (by omega), decide_eq_false_iff_not.mpr h]
    rw [hcond]
    simp [add_comm]


theorem weight7_trimOpt_fourier (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    ConditionalCatalyst.weight7 (trimOpt (fourierProgram n dir ws start prior)) =
      fourierWeight ws.length prior.length - droppedSlots26 ws.length prior.length -
        selCountFourier ws prior.length := by
  have h1 := weight7_trimOpt_eq (fourierProgram n dir ws start prior)
  have h2 := dropCount_eq_removed_sel (fourierProgram n dir ws start prior)
  have h3 := removed_fourier26 n dir ws start prior
  have h4 := selCountS_fourier n dir ws start prior
  have h5 := weight7_fourierProgram n dir ws start prior
  rw [h2, h3, h4, h5] at h1
  omega

theorem tCount_trimOpt_compile_fourier (y : Wire) (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((trimOpt (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior))).instantiate read h).tCount ≤
      fourierWeight ws.length prior.length - droppedSlots26 ws.length prior.length -
        selCountFourier ws prior.length := by
  rw [trimOpt_compile]
  have ht := ConditionalCatalyst.compile_t y (trimOpt (fourierProgram n dir ws start prior)) read h
  exact ht.trans (le_of_eq (weight7_trimOpt_fourier n dir ws start prior))

theorem costOpt_fourier_exact (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    costOpt (fourierProgram n dir ws start prior) =
      Trim18.account26 ws.length prior.length +
        ((selCountFourier ws prior.length : Nat) : ℝ) * Trim18.unit26 := by
  rw [costOpt_eq_cost26_sel]
  rw [Trim18.cost26_fourier_exact]
  rw [selCountS_fourier]
  rfl

def selCountAxis : List (Single.Window n) → Nat → Nat
  | [], _ => 0
  | w :: ws, p => selCountFourier w.wires p + selCountAxis ws (p + w.wires.length)

def metadataOptWeight {n : Nat} : List (Single.Window n) → List (Nat × Nat) → Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | w :: ws, (cost, width) :: spec, prior =>
      cost + (fourierWeight width prior - droppedSlots26 width prior -
          selCountFourier w.wires prior) + metadataOptWeight ws spec (prior + width)

theorem axisCat_costOpt_exact {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hz : ∀ w ∈ ws, ∀ start, costOpt (w.program start) = 0)
    (start : Nat) (prior : List (Fin start)) :
    costOpt (axisCat y ws start prior) =
      Trim18.account26 ((ws.map (fun w => w.wires.length)).sum) prior.length +
        ((selCountAxis ws prior.length : Nat) : ℝ) * Trim18.unit26 := by
  induction ws generalizing start prior with
  | nil => simp [axisCat, costOpt, Trim18.account26, selCountAxis]
  | cons w ws ih =>
    simp only [axisCat, costOpt_cast, costOpt_append, costOpt_prepare, costOpt_compile]
    rw [hz w List.mem_cons_self start, zero_add]
    have hf := costOpt_fourier_exact n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hi := ih (fun v hv s => hz v (List.mem_cons_of_mem w hv) s)
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    rw [hf, hi]
    simp only [bankPrior, nextPrior, List.length_append, List.length_reverse, List.length_ofFn,
      List.length_map, List.map_cons, List.sum_cons, Trim18.account26_append, selCountAxis]
    rw [Nat.add_comm w.wires.length prior.length]
    push_cast
    ring

theorem axisCat_tCount_trimOpt {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (spec : List (Nat × Nat))
    (hrel : List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1) ws spec)
    (start : Nat) (prior : List (Fin start)) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((trimOpt (axisCat y ws start prior)).instantiate read h).tCount ≤
      metadataOptWeight ws spec prior.length := by
  induction ws generalizing spec start with
  | nil =>
    cases hrel
    simp [axisCat, trimOpt, Straight.instantiate, AdaptiveCircuit.tCount, metadataOptWeight]
  | cons w ws ih =>
    cases hrel with
    | cons hhd htl =>
      rename_i k rest
      simp only [axisCat, trimOpt_castFinish, castFinish_instantiate, trimOpt_append,
        trimOpt_prepareOuterBank, metadataOptWeight]
      have htail : ∀ h' : Fin (start + w.count + w.wires.length) → Bool,
          ((trimOpt (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior))).instantiate read h').tCount ≤
            metadataOptWeight ws rest (prior.length + k.2) := by
        intro h'
        have hh := ih rest htl (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior) h'
        rw [nextPrior_length] at hh
        exact hh.trans (le_of_eq (congrArg (fun m => metadataOptWeight ws rest (prior.length + m)) hhd.1))
      have hmid : ∀ h' : Fin (start + w.count) → Bool,
          (((castFinish (by simp) (trimOpt (ConditionalCatalyst.compile y
              (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))))).append
            (trimOpt (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior)))).instantiate read h').tCount ≤
            (fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
                selCountFourier w.wires prior.length) +
              metadataOptWeight ws rest (prior.length + k.2) := by
        intro h'
        have h1 := append_tCount_le
          (castFinish (by simp) (trimOpt (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))))
          _ read h' _ htail
        rw [castFinish_instantiate] at h1
        have hf := tCount_trimOpt_compile_fourier y n .inverse w.wires (start + w.count) (bankPrior w.count prior) read h'
        rw [bankPrior_length] at hf
        have hf' : ((trimOpt (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))).instantiate read h').tCount ≤
            fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
              selCountFourier w.wires prior.length :=
          hf.trans (le_of_eq (by rw [hhd.1]))
        omega
      have h1 := append_tCount_le (prepareOuterBank w.wires.reverse (trimOpt (w.program start))) _ read h _ hmid
      rw [prepareOuterBank_tCount] at h1
      have hw := (trimOpt_t (w.program start) read h).trans (hhd.2 start read h)
      omega


theorem exact_trimmed_tCount27CatOpt :
    metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
        ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 +
      metadataOptWeight ShorECDLP.Entrant.Schedule27.rightWins27Cat
        ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat 0 = 135643300 := by decide

theorem trimOpt_reindex {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    trimOpt (reindexStraight f p) = reindexStraight f (trimOpt p) := by
  induction p with
  | done => rfl
  | measure w p ih => simp only [reindexStraight, trimOpt, ih]
  | recordGate i v g p ih => simp only [reindexStraight, trimOpt]; split_ifs <;> simp [reindexStraight, ih]
  | gate g p ih =>
    cases g with
    | literal g => cases h : optDrop g <;> simp [reindexStraight, reindexGate, trimOpt, h, ih]
    | whenBit r v g => cases h : optDrop g <;> simp [reindexStraight, reindexGate, trimOpt, h, ih]

theorem full27Cat_trimOpt_tCount (read : ConstantBit 2031616 → Bool) (h : Fin 0 → Bool) :
    ((trimOpt ShorECDLP.Entrant.Schedule27.fullProgram27Cat).instantiate read h).tCount ≤ 135643301 := by
  unfold ShorECDLP.Entrant.Schedule27.fullProgram27Cat ShorECDLP.Entrant.Schedule27.program27Cat
  have hprep_nf : ∀ g ∈ Catalyst.prepare 1, optDrop g = false := by decide
  rw [trimOpt_append, trimOpt_literals_false _ _ hprep_nf]
  have hro_t : ∀ h' : Fin ShorECDLP.Entrant.Schedule27.cursor27Cat → Bool,
      ((trimOpt ShorECDLP.Entrant.Schedule27.readout27Cat).instantiate read h').tCount ≤ 0 := by
    intro h'
    have h1 := trimOpt_t ShorECDLP.Entrant.Schedule27.readout27Cat read h'
    have h2 : (ShorECDLP.Entrant.Schedule27.readout27Cat.instantiate read h').tCount = 0 := by
      unfold ShorECDLP.Entrant.Schedule27.readout27Cat
        ShorECDLP.Entrant.Schedule27.readoutL27 ShorECDLP.Entrant.Schedule27.readoutR27
      rw [castFinish_instantiate]
      apply Readout56.append_t_zero _ _ read
      · intro h0; rw [castFinish_instantiate]; exact Readout7.suffix7_t _ _ _ _ read h0
      · intro h1; rw [castFinish_instantiate]; exact Readout7.suffix7_t _ _ _ _ read h1
    omega
  have hce : 0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
      axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat +
      ShorECDLP.Entrant.Schedule27.resetWires1355.length =
      ShorECDLP.Entrant.Schedule27.cursor27Cat := by
    unfold ShorECDLP.Entrant.Schedule27.cursor27Cat; omega
  have h1 := CatAxis.append_tCount_le
    (AndGadget.literals (Catalyst.prepare 1)
      (trimOpt (castFinish hce
        ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
            (resetProgram 2031616
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
                axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat) ShorECDLP.Entrant.Schedule27.resetWires1355)))))
    (trimOpt ShorECDLP.Entrant.Schedule27.readout27Cat) read h 0 hro_t
  rw [Catalyst.literals_t] at h1
  have hprep_t : ShorECDLP.tCount (Catalyst.prepare 1) = 1 := by decide
  rw [hprep_t] at h1
  have hbody_t : ((trimOpt (castFinish hce
      ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
          (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
          (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
            (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
          (resetProgram 2031616
            (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
              axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
            ShorECDLP.Entrant.Schedule27.resetWires1355)))).instantiate read h).tCount ≤ 135643300 := by
    rw [trimOpt_castFinish, castFinish_instantiate, trimOpt_append, trimOpt_append, trimOpt_append]
    have hres_t : ∀ h' : Fin (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
        axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat) → Bool,
        ((trimOpt (resetProgram 2031616 _ ShorECDLP.Entrant.Schedule27.resetWires1355)).instantiate read h').tCount ≤ 0 := by
      intro h'
      have hrt : ∀ (n start : Nat) (ws : List Wire) (r : ConstantBit n → Bool) (hist : Fin start → Bool),
          ((resetProgram n start ws).instantiate r hist).tCount = 0 := by
        intro n start ws r; induction ws generalizing start with
        | nil => intro hist; simp [resetProgram, Straight.instantiate, AdaptiveCircuit.tCount]
        | cons w ws ih =>
          intro hist
          simp only [resetProgram, castFinish_instantiate, Straight.instantiate, AdaptiveCircuit.tCount,
            ih, max_self]
      have hle := trimOpt_t (resetProgram 2031616 _ ShorECDLP.Entrant.Schedule27.resetWires1355) read h'
      rwa [hrt] at hle
    have hR_t : ∀ h' : Fin (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) → Bool,
        ((trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
          (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).instantiate read h').tCount ≤
          metadataOptWeight ShorECDLP.Entrant.Schedule27.rightWins27Cat
            ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat 0 := fun h' => by
      have hax := axisCat_tCount_trimOpt 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
        ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat
        (ShorECDLP.Entrant.Schedule27.right27Cat_tCount_relation)
        (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil read h'
      rwa [List.length_nil] at hax
    have hL_t : ∀ h' : Fin (0 + r0TotalLen) → Bool,
        ((trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
          (0 + r0TotalLen) List.nil)).instantiate read h').tCount ≤
          metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
            ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 := fun h' => by
      have hax := axisCat_tCount_trimOpt 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
        ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat
        (ShorECDLP.Entrant.Schedule27.left27Cat_tCount_relation)
        (0 + r0TotalLen) List.nil read h'
      rwa [List.length_nil] at hax
    have hr0_t : ((trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)).instantiate read h).tCount ≤ 0 := by
      have hle := trimOpt_t (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0) read h
      rwa [r0Prepare_tCount 2 3 (by decide) pointX pointY pointX_len pointY_len 0 read h] at hle
    let pR0 := trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)
    let pL := trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)
    let pR := trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
      (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)
    let pRes := trimOpt (resetProgram 2031616
      (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
        axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
      ShorECDLP.Entrant.Schedule27.resetWires1355)
    have hr0_t' : (pR0.instantiate read h).tCount ≤ 0 := hr0_t
    have h1 := CatAxis.append_tCount_le ((pR0.append pL).append pR) pRes read h 0 hres_t
    have h2 := CatAxis.append_tCount_le (pR0.append pL) pR read h _ hR_t
    have h3 := CatAxis.append_tCount_le pR0 pL read h _ hL_t
    have hex := exact_trimmed_tCount27CatOpt
    change (((pR0.append pL).append pR).append pRes |>.instantiate read h).tCount ≤ 135643300
    omega
  omega


theorem optDrop_false_of_largePhase21_false (g : Gate)
    (h : ApproximatePhase34.largePhase 21 g = false) : optDrop g = false := by
  cases g with
  | P d k w =>
    have hk : ¬ 21 < k := by
      by_contra hc; simp [ApproximatePhase34.largePhase, hc] at h
    have h1 : ¬ 26 < k := by omega
    have h2 : k ≠ 26 := by omega
    simp [optDrop, ApproximatePhase34.largePhase, selGate, h1, h2]
  | _ => simp [optDrop, ApproximatePhase34.largePhase, selGate] at h ⊢

theorem chargeOpt_zero_of_largePhase21_false (g : Gate)
    (h : ApproximatePhase34.largePhase 21 g = false) : chargeOpt g = 0 := by
  cases g with
  | P d k w =>
    have hk : ¬ 21 < k := by
      by_contra hc; simp [ApproximatePhase34.largePhase, hc] at h
    have h1 : ¬ 26 < k := by omega
    have h2 : k ≠ 26 := by omega
    have hof : optDrop (.P .forward k w) = false := by
      simp [optDrop, ApproximatePhase34.largePhase, selGate, h1, h2]
    simp [chargeOpt, hof]
  | _ => simp [chargeOpt]

theorem costOpt_zero_of_removed21 {n s e : Nat} (p : Straight n s e) (h : removed 21 p = 0) :
    costOpt p = 0 := by
  induction p with
  | done => rfl
  | measure _ p ih => exact ih h
  | recordGate i v g p ih =>
    simp only [removed] at h
    have hg : ApproximatePhase34.largePhase 21 g = false := by
      cases h1 : ApproximatePhase34.largePhase 21 g <;> simp_all
    simp only [costOpt, chargeOpt_zero_of_largePhase21_false g hg, zero_add]
    exact ih (by omega)
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [removed] at h
      have hg : ApproximatePhase34.largePhase 21 g = false := by
        cases h1 : ApproximatePhase34.largePhase 21 g <;> simp_all
      simp only [costOpt, chargeOpt_zero_of_largePhase21_false g hg, zero_add]
      exact ih (by omega)
    | whenBit r v g =>
      simp only [removed] at h
      have hg : ApproximatePhase34.largePhase 21 g = false := by
        cases h1 : ApproximatePhase34.largePhase 21 g <;> simp_all
      simp only [costOpt, chargeOpt_zero_of_largePhase21_false g hg, zero_add]
      exact ih (by omega)

theorem costOpt_zero_of_residue {n s e} (p : Straight n s e) (h : residue p = 0) :
    costOpt p = 0 := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih h
  | recordGate i v g p ih =>
    have ht : residue p = 0 := by simp only [residue] at h; omega
    have hg : chargeOpt g = 0 := by cases g <;> simp_all [residue, tCost, chargeOpt]
    simp [costOpt, hg, ih ht]
  | gate g p ih =>
    have ht : residue p = 0 := by cases g <;> simp only [residue] at h <;> omega
    cases g with
    | literal g =>
      have hg : chargeOpt g = 0 := by cases g <;> simp_all [residue, primitivePhaseCost, chargeOpt]
      simp [costOpt, hg, ih ht]
    | whenBit r v g =>
      have hg : chargeOpt g = 0 := by cases g <;> simp_all [residue, tCost, chargeOpt]
      simp [costOpt, hg, ih ht]

theorem costOpt_literalProgram_false {n s : Nat} (c : Circuit)
    (h : ∀ g ∈ c, optDrop g = false) :
    costOpt (literalProgram (n := n) (s := s) c) = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change costOpt (.gate (.literal g) (literalProgram (n := n) (s := s) gs)) = 0
    simp [costOpt, chargeOpt_false g (h g List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem win27Cat_costOpt (w : Window 2031616) (hw : ShorECDLP.Entrant.Schedule27.IsWin27Cat w) (start : Nat) :
    costOpt (w.program start) = 0 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · dsimp only [ShorECDLP.Entrant.Schedule27.leftHeadCatWin27]
    rw [costOpt_append, costOpt_compile (n := 2031616)]
    have hs : costOpt (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 ShorECDLP.Entrant.Schedule27.top14Bank)) = 0 := by
      apply costOpt_literalProgram_false
      intro g hg
      exact optDrop_false_of_largePhase21_false g
        (sineFromPlus3Pi32H_largePhase_false 14 (by decide) ShorECDLP.Entrant.Schedule27.top14Bank 21 (by decide) g hg)
    have hb : costOpt ((ShorECDLP.Entrant.Schedule27.bodyCatWin27 ShorECDLP.Entrant.Schedule27.leftHeadDigit27).program start) = 0 := by
      apply costOpt_zero_of_removed21
      dsimp only [ShorECDLP.Entrant.Schedule27.bodyCatWin27]
      have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
          removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
      rw [hcf, removed18_reindex]
      exact (signedBodyCore1355_static 16 (.inl rfl) start).2.1
    rw [hs, hb, add_zero]
  · dsimp only [ShorECDLP.Entrant.Schedule27.rightHeadCatWin27]
    rw [costOpt_append, costOpt_compile (n := 2031616)]
    have hs : costOpt (literalProgram (n := 2031616) (s := start) (sineFromPlus3Pi32 ShorECDLP.Entrant.Schedule27.top14Bank)) = 0 := by
      apply costOpt_literalProgram_false
      intro g hg
      exact optDrop_false_of_largePhase21_false g
        (sineFromPlus3Pi32H_largePhase_false 14 (by decide) ShorECDLP.Entrant.Schedule27.top14Bank 21 (by decide) g hg)
    have hb : costOpt ((ShorECDLP.Entrant.Schedule27.bodyCatWin27 ShorECDLP.Entrant.Schedule27.rightHeadDigit27).program start) = 0 := by
      apply costOpt_zero_of_removed21
      dsimp only [ShorECDLP.Entrant.Schedule27.bodyCatWin27]
      have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
          removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
      rw [hcf, removed18_reindex]
      exact (signedBodyCore1355_static 16 (.inl rfl) start).2.1
    rw [hs, hb, add_zero]
  · dsimp only [ShorECDLP.Entrant.Schedule27.bodyCatWin27]
    apply costOpt_zero_of_removed21
    have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
        removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
    rw [hcf, removed18_reindex]
    exact (signedBodyCore1355_static d.k d.hk start).2.1

private theorem joint_error18_256_207_tight_opt : Trim18.account26 256 0 + Trim18.account26 207 0 ≤ 19147 / 1000000000 := by
  have hz : Trim18.account26 25 0 = 0 := by norm_num [Trim18.account26, Trim18.potential26, Trim18.unit26]
  rw [show 256 = 25 + 231 from rfl, show 207 = 25 + 182 from rfl,
    Trim18.account26_append, Trim18.account26_append, hz]
  norm_num only [zero_add]
  have h1 := Trim18.account26_geometric 231 25 (by decide)
  have h2 := Trim18.account26_geometric 182 25 (by decide)
  have hp1 : Trim18.potential26 (25 + 231 + 2) ≤ Trim18.unit26 / 2 ^ 34 := by
    unfold Trim18.potential26 Trim18.unit26
    rw [show max 27 (25 + 231 + 2) = 258 by decide]
    have h61 : (2 : ℝ) ^ 61 ≤ (2 : ℝ) ^ 258 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 27 / 2 ^ 34 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 61 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h61
  have hp2 : Trim18.potential26 (25 + 182 + 2) ≤ Trim18.unit26 / 2 ^ 34 := by
    unfold Trim18.potential26 Trim18.unit26
    rw [show max 27 (25 + 182 + 2) = 209 by decide]
    have h61 : (2 : ℝ) ^ 61 ≤ (2 : ℝ) ^ 209 := pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (6283186 / 1000000 : ℝ) / 2 ^ 27 / 2 ^ 34 = (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 61 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h61
  have hp27 : Trim18.potential26 (25 + 2) = Trim18.unit26 := by norm_num [Trim18.potential26, Trim18.unit26]
  rw [hp27] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  have hu : (409 + 4 / 2 ^ 34 : ℝ) * Trim18.unit26 ≤ 19147 / 1000000000 := by norm_num [Trim18.unit26]
  linarith

theorem source27Cat_costOpt_opt : costOpt ShorECDLP.Entrant.Schedule27.rawEntry27Cat.program ≤ 24016 / 1000000000 := by
  have hL := axisCat_costOpt_exact 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
    (fun w hw start => win27Cat_costOpt w (by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl rfl
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact Or.inr (Or.inr ⟨d, rfl⟩)) start)
    (0 + r0TotalLen) List.nil
  have hR := axisCat_costOpt_exact 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
    (fun w hw start => win27Cat_costOpt w (by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        exact Or.inr (Or.inr ⟨d, rfl⟩)) start)
    (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil
  have hlw : (ShorECDLP.Entrant.Schedule27.leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) ShorECDLP.Entrant.Schedule27.leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, ShorECDLP.Entrant.Schedule27.leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  have hrw : (ShorECDLP.Entrant.Schedule27.rightWins27Cat.map (fun w => w.wires.length)).sum = 207 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) ShorECDLP.Entrant.Schedule27.rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, ShorECDLP.Entrant.Schedule27.rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  have hcL : selCountAxis ShorECDLP.Entrant.Schedule27.leftWins27Cat 0 = 57 := by decide
  have hcR : selCountAxis ShorECDLP.Entrant.Schedule27.rightWins27Cat 0 = 47 := by decide
  rw [hlw, List.length_nil] at hL; rw [hrw, List.length_nil] at hR
  rw [hcL] at hL; rw [hcR] at hR
  have hr0 : costOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0) = 0 :=
    costOpt_zero_of_removed21 _ (r0Prepare_removed 2 3 (by decide) pointX pointY pointX_len pointY_len 0)
  have hreset : costOpt (resetProgram 2031616
      (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
        axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
      ShorECDLP.Entrant.Schedule27.resetWires1355) = 0 := by
    apply costOpt_zero_of_residue
    have hz : ∀ (n start : Nat) (ws : List Wire), residue (resetProgram n start ws) = 0 := by
      intro n start ws; induction ws generalizing start with
      | nil => simp [resetProgram, residue]
      | cons w ws ih => simpa [resetProgram, residue_cast, residue] using ih (start + 1)
    exact hz _ _ _
  have hro : costOpt ShorECDLP.Entrant.Schedule27.readout27Cat = 0 := by
    apply costOpt_zero_of_residue
    simp only [ShorECDLP.Entrant.Schedule27.readout27Cat,
      ShorECDLP.Entrant.Schedule27.readoutL27,
      ShorECDLP.Entrant.Schedule27.readoutR27, residue_cast, residue_append, Readout7.residue_suffix7]
  unfold ShorECDLP.Entrant.Schedule27.rawEntry27Cat Single.fixedEntry; dsimp only
  rw [costOpt_reindex]
  simp only [ShorECDLP.Entrant.Schedule27.fullProgram27Cat, costOpt_append,
    ShorECDLP.Entrant.Schedule27.program27Cat]
  rw [costOpt_literals_false _ _ (by decide : ∀ g ∈ Catalyst.prepare 1, optDrop g = false)]
  simp only [costOpt_cast, costOpt_append, zero_add, add_zero, hr0, hreset, hro, hL, hR]
  have hj := joint_error18_256_207_tight_opt
  have hunit : ((57 : Nat) : ℝ) * Trim18.unit26 + ((47 : Nat) : ℝ) * Trim18.unit26 =
      (104 : ℝ) * ((6283186 / 1000000 : ℝ) / 2 ^ 27) := by norm_num [Trim18.unit26]
  have h104 : (104 : ℝ) * ((6283186 / 1000000 : ℝ) / 2 ^ 27) ≤ 4869 / 1000000000 := by
    norm_num
  linarith



/-! ## Moat cut: drop the first 309 remaining unselected `k = 26` gates. -/

def extraGate : Gate → Bool
  | .P _ k w => decide (k = 26) && !selWire w
  | _ => false

def extraCount {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) p => (if extraGate g then 1 else 0) + extraCount p
  | .gate (.whenBit _ _ g) p => (if extraGate g then 1 else 0) + extraCount p
  | .recordGate _ _ g p => (if extraGate g then 1 else 0) + extraCount p
  | .measure _ p => extraCount p

def dropN {n s e : Nat} : Nat → Straight n s e → Straight n s e
  | 0, p => p
  | _ + 1, .done => .done
  | k + 1, .gate (.literal g) p =>
      if extraGate g then dropN k p else .gate (.literal g) (dropN (k + 1) p)
  | k + 1, .gate (.whenBit r v g) p =>
      if extraGate g then dropN k p else .gate (.whenBit r v g) (dropN (k + 1) p)
  | k + 1, .recordGate i v g p =>
      if extraGate g then dropN k p else .recordGate i v g (dropN (k + 1) p)
  | k + 1, .measure w p => .measure w (dropN (k + 1) p)

theorem extraGate_optDrop_false (g : Gate) (h : extraGate g = true) : optDrop g = false := by
  cases g with
  | P d k w =>
    simp only [extraGate, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk : k = 26 := h.1
    have hw : selWire w = false := by
      cases hs : selWire w <;> simp_all
    subst hk
    simp [optDrop, largePhase, selGate, hw]
  | _ => simp [extraGate] at h

theorem extraCount_trimOpt {n s e : Nat} (p : Straight n s e) :
    extraCount (trimOpt p) = extraCount p := by
  induction p with
  | done => rfl
  | measure w p ih => simpa [trimOpt, extraCount] using ih
  | recordGate i v g p ih =>
    by_cases hg : extraGate g = true
    · have ho := extraGate_optDrop_false g hg
      simp [trimOpt, extraCount, hg, ho, ih]
    · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
      by_cases ho : optDrop g = true
      · simp [trimOpt, extraCount, hgf, ho, ih]
      · have hof : optDrop g = false := Bool.eq_false_iff.mpr ho
        simp [trimOpt, extraCount, hgf, hof, ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : extraGate g = true
      · have ho := extraGate_optDrop_false g hg
        simp [trimOpt, extraCount, hg, ho, ih]
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        by_cases ho : optDrop g = true
        · simp [trimOpt, extraCount, hgf, ho, ih]
        · have hof : optDrop g = false := Bool.eq_false_iff.mpr ho
          simp [trimOpt, extraCount, hgf, hof, ih]
    | whenBit r v g =>
      by_cases hg : extraGate g = true
      · have ho := extraGate_optDrop_false g hg
        simp [trimOpt, extraCount, hg, ho, ih]
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        by_cases ho : optDrop g = true
        · simp [trimOpt, extraCount, hgf, ho, ih]
        · have hof : optDrop g = false := Bool.eq_false_iff.mpr ho
          simp [trimOpt, extraCount, hgf, hof, ih]

theorem extraCount_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    extraCount (p.append q) = extraCount p + extraCount q := by
  induction p with
  | done => simp [Straight.append, extraCount]
  | gate g p ih => cases g <;> simp [Straight.append, extraCount, ih, Nat.add_assoc]
  | recordGate => simp_all [Straight.append, extraCount, Nat.add_assoc]
  | measure => simp_all [Straight.append, extraCount]

theorem extraCount_cast {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    extraCount (castFinish h p) = extraCount p := by
  subst f; rfl

theorem extraCount_reindex {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    extraCount (reindexStraight f p) = extraCount p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp_all [reindexStraight, reindexGate, extraCount]
  | recordGate => simp_all [reindexStraight, extraCount]
  | measure => simp_all [reindexStraight, extraCount]

theorem extraCount_prepare {n s e : Nat} (ws : List Wire) (p : Straight n s e) :
    extraCount (prepareOuterBank ws p) = extraCount p := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change extraCount (.gate (.literal (.H w)) (prepareOuterBank ws p)) = extraCount p
    simp [extraCount, extraGate, ih]

theorem extraGate_false_of_largePhase21_false (g : Gate)
    (h : ApproximatePhase34.largePhase 21 g = false) : extraGate g = false := by
  cases g with
  | P d k w =>
    have hk : ¬ 21 < k := by
      by_contra hc; simp [ApproximatePhase34.largePhase, hc] at h
    have hne : k ≠ 26 := by omega
    simp [extraGate, hne]
  | _ => simp [extraGate]

theorem extraCount_zero_of_removed21 {n s e : Nat} (p : Straight n s e)
    (h : removed 21 p = 0) : extraCount p = 0 := by
  induction p with
  | done => rfl
  | measure _ p ih => exact ih h
  | recordGate i v g p ih =>
    simp only [removed] at h
    have hg : ApproximatePhase34.largePhase 21 g = false := by
      cases h1 : ApproximatePhase34.largePhase 21 g <;> simp_all
    simp [extraCount, extraGate_false_of_largePhase21_false g hg, ih (by omega)]
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [removed] at h
      have hg : ApproximatePhase34.largePhase 21 g = false := by
        cases h1 : ApproximatePhase34.largePhase 21 g <;> simp_all
      simp [extraCount, extraGate_false_of_largePhase21_false g hg, ih (by omega)]
    | whenBit r v g =>
      simp only [removed] at h
      have hg : ApproximatePhase34.largePhase 21 g = false := by
        cases h1 : ApproximatePhase34.largePhase 21 g <;> simp_all
      simp [extraCount, extraGate_false_of_largePhase21_false g hg, ih (by omega)]

theorem extraCount_zero_of_residue {n s e : Nat} (p : Straight n s e)
    (h : residue p = 0) : extraCount p = 0 := by
  induction p with
  | done => rfl
  | measure w p ih => exact ih h
  | recordGate i v g p ih =>
    have ht : residue p = 0 := by simp only [residue] at h; omega
    have hg : extraGate g = false := by
      cases g <;> simp_all [residue, tCost, extraGate]
    simp [extraCount, hg, ih ht]
  | gate g p ih =>
    have ht : residue p = 0 := by cases g <;> simp only [residue] at h <;> omega
    cases g with
    | literal g =>
      have hg : extraGate g = false := by
        cases g <;> simp_all [residue, primitivePhaseCost, extraGate]
      simp [extraCount, hg, ih ht]
    | whenBit r v g =>
      have hg : extraGate g = false := by
        cases g <;> simp_all [residue, tCost, extraGate]
      simp [extraCount, hg, ih ht]

theorem extraCount_literalProgram_false {n s : Nat} (c : Circuit)
    (h : ∀ g ∈ c, extraGate g = false) :
    extraCount (literalProgram (n := n) (s := s) c) = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change extraCount (.gate (.literal g) (literalProgram (n := n) (s := s) gs)) = 0
    simp [extraCount, h g List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem extraGate_replacement_true (y : Wire) (g : Gate) (hg : extraGate g = true) :
    ConditionalCatalyst.replacement y g = [g] := by
  cases g with
  | P d k t =>
    simp only [extraGate, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hk : k ≠ 2 := by omega
    unfold ConditionalCatalyst.replacement
    split <;> simp_all
  | _ => simp [extraGate] at hg

theorem extraGate_kick_false (t q : Wire) :
    ∀ x ∈ Catalyst.kick t q, extraGate x = false := by
  intro x hx
  simp [Catalyst.kick, controlledZ] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem extraGate_inverseKick_false (t q : Wire) :
    ∀ x ∈ ConditionalCatalyst.inverseKick t q, extraGate x = false := by
  intro x hx
  simp [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint,
    Gate.adjoint] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem extraGate_replacement_false (y : Wire) (g : Gate) (hg : extraGate g = false) :
    ∀ x ∈ ConditionalCatalyst.replacement y g, extraGate x = false := by
  intro x hx
  unfold ConditionalCatalyst.replacement at hx
  split at hx
  · exact extraGate_kick_false _ _ x hx
  · exact extraGate_inverseKick_false _ _ x hx
  · simp only [List.mem_singleton] at hx; subst hx; exact hg

theorem extraCount_literals_false {n s e : Nat} (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, extraGate g = false) :
    extraCount (AndGadget.literals gs p) = extraCount p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change extraCount (.gate (.literal g) (AndGadget.literals gs p)) = extraCount p
    simp [extraCount, h g List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem extraCount_whenLiterals_false {n s e : Nat} (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (h : ∀ g ∈ gs, extraGate g = false) :
    extraCount (ConditionalCatalyst.whenLiterals r v gs p) = extraCount p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, extraCount, h g List.mem_cons_self,
      Bool.false_eq_true, ↓reduceIte, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      Nat.zero_add]

theorem extraCount_recordLiterals_false {n s e : Nat} (i : Fin s) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (h : ∀ g ∈ gs, extraGate g = false) :
    extraCount (ConditionalCatalyst.recordLiterals i v gs p) = extraCount p := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, extraCount, h g List.mem_cons_self,
      Bool.false_eq_true, ↓reduceIte, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      Nat.zero_add]

theorem extraCount_compile {n s e : Nat} (y : Wire) (p : Straight n s e) :
    extraCount (ConditionalCatalyst.compile y p) = extraCount p := by
  induction p with
  | done => rfl
  | measure w p ih => simpa [ConditionalCatalyst.compile, extraCount] using ih
  | recordGate i v g p ih =>
    by_cases hg : extraGate g = true
    · simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
        ConditionalCatalyst.recordLiterals, extraCount, hg, ↓reduceIte, ih]
    · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
      simp only [ConditionalCatalyst.compile, extraCount, hgf, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      rw [extraCount_recordLiterals_false i v _ _ (extraGate_replacement_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases hg : extraGate g = true
      · simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
          AndGadget.literals, List.foldr_cons, List.foldr_nil, extraCount, hg, ↓reduceIte, ih]
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, extraCount, hgf, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        rw [extraCount_literals_false _ _ (extraGate_replacement_false y g hgf), ih]
    | whenBit r v g =>
      by_cases hg : extraGate g = true
      · simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
          ConditionalCatalyst.whenLiterals, extraCount, hg, ↓reduceIte, ih]
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, extraCount, hgf, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        rw [extraCount_whenLiterals_false r v _ _ (extraGate_replacement_false y g hgf), ih]

theorem dropN_zero {n s e : Nat} (p : Straight n s e) : dropN 0 p = p := by
  induction p with
  | done => rfl
  | measure w p ih => simp [dropN]
  | recordGate i v g p ih => simp [dropN]
  | gate g p ih => cases g <;> simp [dropN]

theorem dropN_cast {n s e f : Nat} (k : Nat) (h : e = f) (p : Straight n s e) :
    dropN k (castFinish h p) = castFinish h (dropN k p) := by
  subst f; rfl

theorem dropN_reindex {n m s e : Nat} (f : Fin n → Fin m) (k : Nat) (p : Straight n s e) :
    dropN k (reindexStraight f p) = reindexStraight f (dropN k p) := by
  induction p generalizing k with
  | done => cases k <;> rfl
  | measure w p ih => cases k <;> simp [reindexStraight, dropN, ih]
  | recordGate i v g p ih =>
    cases k with
    | zero => rfl
    | succ k =>
      by_cases hg : extraGate g = true
      · simp [reindexStraight, dropN, hg, ih]
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp [reindexStraight, dropN, hgf, ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => rfl
      | succ k =>
        by_cases hg : extraGate g = true
        · simp [reindexStraight, reindexGate, dropN, hg, ih]
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp [reindexStraight, reindexGate, dropN, hgf, ih]
    | whenBit r v g =>
      cases k with
      | zero => rfl
      | succ k =>
        by_cases hg : extraGate g = true
        · simp [reindexStraight, reindexGate, dropN, hg, ih]
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp [reindexStraight, reindexGate, dropN, hgf, ih]

theorem dropN_append {n s m e : Nat} (k : Nat) (p : Straight n s m) (q : Straight n m e) :
    dropN k (p.append q) = (dropN k p).append (dropN (k - extraCount p) q) := by
  induction p generalizing k with
  | done =>
    cases k with
    | zero => simp [Straight.append, dropN_zero, extraCount]
    | succ k => simp [Straight.append, dropN, extraCount, dropN_zero]
  | measure w p ih =>
    cases k with
    | zero => simp [Straight.append, dropN_zero]
    | succ k => simp [Straight.append, dropN, extraCount, ih]
  | recordGate i v g p ih =>
    cases k with
    | zero => simp [Straight.append, dropN_zero]
    | succ k =>
      by_cases hg : extraGate g = true
      · simp only [Straight.append, dropN, extraCount, hg, ↓reduceIte]
        have hsub : (k + 1) - (1 + extraCount p) = k - extraCount p := by omega
        rw [hsub]
        exact ih k q
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp [Straight.append, dropN, extraCount, hgf, ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => simp [Straight.append, dropN_zero]
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [Straight.append, dropN, extraCount, hg, ↓reduceIte]
          have hsub : (k + 1) - (1 + extraCount p) = k - extraCount p := by omega
          rw [hsub]
          exact ih k q
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp [Straight.append, dropN, extraCount, hgf, ih]
    | whenBit r v g =>
      cases k with
      | zero => simp [Straight.append, dropN_zero]
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [Straight.append, dropN, extraCount, hg, ↓reduceIte]
          have hsub : (k + 1) - (1 + extraCount p) = k - extraCount p := by omega
          rw [hsub]
          exact ih k q
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp [Straight.append, dropN, extraCount, hgf, ih]

theorem dropN_prepare {n s e : Nat} (k : Nat) (ws : List Wire) (p : Straight n s e) :
    dropN k (prepareOuterBank ws p) = prepareOuterBank ws (dropN k p) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      change dropN (k + 1) (.gate (.literal (.H w)) (prepareOuterBank ws p)) =
        .gate (.literal (.H w)) (prepareOuterBank ws (dropN (k + 1) p))
      simp [dropN, extraGate, ih]

theorem dropN_literals_false {n s e : Nat} (k : Nat) (gs : Circuit) (p : Straight n s e)
    (h : ∀ g ∈ gs, extraGate g = false) :
    dropN k (AndGadget.literals gs p) = AndGadget.literals gs (dropN k p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      change dropN (k + 1) (.gate (.literal g) (AndGadget.literals gs p)) =
        .gate (.literal g) (AndGadget.literals gs (dropN (k + 1) p))
      simp [dropN, h g List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dropN_whenLiterals_false {n s e : Nat} (k : Nat) (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (h : ∀ g ∈ gs, extraGate g = false) :
    dropN k (ConditionalCatalyst.whenLiterals r v gs p) =
      ConditionalCatalyst.whenLiterals r v gs (dropN k p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      simp only [ConditionalCatalyst.whenLiterals, dropN, h g List.mem_cons_self,
        Bool.false_eq_true, ↓reduceIte,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dropN_recordLiterals_false {n s e : Nat} (k : Nat) (i : Fin s) (v : Bool)
    (gs : Circuit) (p : Straight n s e) (h : ∀ g ∈ gs, extraGate g = false) :
    dropN k (ConditionalCatalyst.recordLiterals i v gs p) =
      ConditionalCatalyst.recordLiterals i v gs (dropN k p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      simp only [ConditionalCatalyst.recordLiterals, dropN, h g List.mem_cons_self,
        Bool.false_eq_true, ↓reduceIte,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dropN_compile {n s e : Nat} (y : Wire) (k : Nat) (p : Straight n s e) :
    dropN k (ConditionalCatalyst.compile y p) =
      ConditionalCatalyst.compile y (dropN k p) := by
  induction p generalizing k with
  | done =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k => simp [ConditionalCatalyst.compile, dropN]
  | measure w p ih =>
    cases k with
    | zero => simp [ConditionalCatalyst.compile, dropN_zero]
    | succ k => simp [ConditionalCatalyst.compile, dropN, ih]
  | recordGate i v g p ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      by_cases hg : extraGate g = true
      · simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
          ConditionalCatalyst.recordLiterals, dropN, hg, ↓reduceIte, ih]
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, dropN, hgf, Bool.false_eq_true, ↓reduceIte]
        rw [dropN_recordLiterals_false (k + 1) i v _ _
          (extraGate_replacement_false y g hgf), ih]
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => simp [dropN_zero]
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
            AndGadget.literals, List.foldr_cons, List.foldr_nil, dropN, hg, ↓reduceIte, ih]
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [ConditionalCatalyst.compile, dropN, hgf, Bool.false_eq_true, ↓reduceIte]
          rw [dropN_literals_false (k + 1) _ _
            (extraGate_replacement_false y g hgf), ih]
    | whenBit r v g =>
      cases k with
      | zero => simp [dropN_zero]
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
            ConditionalCatalyst.whenLiterals, dropN, hg, ↓reduceIte, ih]
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [ConditionalCatalyst.compile, dropN, hgf, Bool.false_eq_true, ↓reduceIte]
          rw [dropN_whenLiterals_false (k + 1) r v _ _
            (extraGate_replacement_false y g hgf), ih]

theorem dropN_wellFormed {n s e : Nat} (k : Nat) (p : Straight n s e) (hp : p.WellFormed) :
    (dropN k p).WellFormed := by
  induction p generalizing k with
  | done => cases k <;> trivial
  | measure w p ih =>
    cases k with
    | zero => exact hp
    | succ k => exact ih (k + 1) hp
  | recordGate i v g p ih =>
    cases k with
    | zero => exact hp
    | succ k =>
      by_cases hg : extraGate g = true
      · simpa [dropN, hg] using ih k hp.2
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hp.1, ih (k + 1) hp.2⟩
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => exact hp
      | succ k =>
        by_cases hg : extraGate g = true
        · simpa [dropN, hg] using ih k hp.2
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hp.1, ih (k + 1) hp.2⟩
    | whenBit r v g =>
      cases k with
      | zero => exact hp
      | succ k =>
        by_cases hg : extraGate g = true
        · simpa [dropN, hg] using ih k hp.2
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hp.1, ih (k + 1) hp.2⟩

theorem dropN_within {n s e : Nat} (k : Nat) (p : Straight n s e) (ws : List Wire)
    (hp : Within ws p) : Within ws (dropN k p) := by
  induction p generalizing k with
  | done => cases k <;> trivial
  | measure w p ih =>
    cases k with
    | zero => exact hp
    | succ k => exact ⟨hp.1, ih (k + 1) hp.2⟩
  | recordGate i v g p ih =>
    cases k with
    | zero => exact hp
    | succ k =>
      by_cases hg : extraGate g = true
      · simpa [dropN, hg] using ih k hp.2
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hp.1, ih (k + 1) hp.2⟩
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => exact hp
      | succ k =>
        by_cases hg : extraGate g = true
        · simpa [dropN, hg] using ih k hp.2
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hp.1, ih (k + 1) hp.2⟩
    | whenBit r v g =>
      cases k with
      | zero => exact hp
      | succ k =>
        by_cases hg : extraGate g = true
        · simpa [dropN, hg] using ih k hp.2
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hp.1, ih (k + 1) hp.2⟩

theorem dropN_slots {n s e : Nat} (k : Nat) (p : Straight n s e) :
    (dropN k p).gateSlots ≤ p.gateSlots := by
  induction p generalizing k with
  | done => cases k <;> exact le_rfl
  | measure w p ih =>
    cases k with
    | zero => exact le_rfl
    | succ k => exact ih (k + 1)
  | recordGate i v g p ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      by_cases hg : extraGate g = true
      · simp only [dropN, hg, ↓reduceIte, Straight.gateSlots]
        exact (ih k).trans (Nat.le_add_left _ _)
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, Straight.gateSlots]
        exact Nat.add_le_add_left (ih (k + 1)) 1
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => exact le_rfl
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [dropN, hg, ↓reduceIte, Straight.gateSlots]
          exact (ih k).trans (Nat.le_add_left _ _)
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, Straight.gateSlots]
          exact Nat.add_le_add_left (ih (k + 1)) 1
    | whenBit r v g =>
      cases k with
      | zero => exact le_rfl
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [dropN, hg, ↓reduceIte, Straight.gateSlots]
          exact (ih k).trans (Nat.le_add_left _ _)
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, Straight.gateSlots]
          exact Nat.add_le_add_left (ih (k + 1)) 1

theorem dropN_t {n s e : Nat} (k : Nat) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((dropN k p).instantiate read history).tCount ≤ (p.instantiate read history).tCount := by
  induction p generalizing k with
  | done => cases k <;> exact le_rfl
  | measure w p ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      simp only [dropN, Straight.instantiate, AdaptiveCircuit.tCount]
      exact max_le_max (ih (k + 1) _) (ih (k + 1) _)
  | recordGate i v g p ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      by_cases hg : extraGate g = true
      · simp only [dropN, hg, ↓reduceIte, Straight.instantiate, AdaptiveCircuit.tCount]
        have := ih k history
        split_ifs <;> omega
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, Straight.instantiate,
          AdaptiveCircuit.tCount]
        have := ih (k + 1) history
        split_ifs <;> omega
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => exact le_rfl
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [dropN, hg, ↓reduceIte, Straight.instantiate, AdaptiveCircuit.tCount]
          have := ih k history
          omega
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, Straight.instantiate,
            AdaptiveCircuit.tCount]
          have := ih (k + 1) history
          omega
    | whenBit r v g =>
      cases k with
      | zero => exact le_rfl
      | succ k =>
        by_cases hg : extraGate g = true
        · simp only [dropN, hg, ↓reduceIte, Straight.instantiate, AdaptiveCircuit.tCount,
            TemplateGate.instantiate]
          have := ih k history
          split_ifs <;> omega
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, Straight.instantiate,
            AdaptiveCircuit.tCount, TemplateGate.instantiate]
          have := ih (k + 1) history
          split_ifs <;> omega

theorem weightedGate_extra (g : Gate) (hg : extraGate g = true) :
    ConditionalCatalyst.weightedGate g = 1 := by
  cases g with
  | P d k t =>
    simp only [extraGate, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hk : k ≠ 2 := by omega
    simp [ConditionalCatalyst.weightedGate, ConditionalCatalyst.phaseTwoGate_P, hk, tCost]
  | _ => simp [extraGate] at hg

theorem chargedExtra_sqrt {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (g : Gate) (hg : extraGate g = true) :
    Real.sqrt (expectation read p history psi accept) ≤
      Real.sqrt (expectation read p history (applyGate g psi) accept) +
        Trim18.unit26 * Real.sqrt (normSq psi) := by
  cases g with
  | X _ => simp [extraGate] at hg
  | H _ => simp [extraGate] at hg
  | CX _ _ => simp [extraGate] at hg
  | CCX _ _ _ => simp [extraGate] at hg
  | P dir k t =>
    simp only [extraGate, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hk : k = 26 := hg.1
    subst hk
    have ha : (phaseAngle dir 26 / 2) ^ 2 ≤ (Trim18.unit26) ^ 2 := by
      have hpi := Real.pi_lt_d6
      have hb : 2 * Real.pi / (2 : ℝ) ^ 26 / 2 ≤
          (6283186 / 1000000 : ℝ) / (2 : ℝ) ^ 27 := by
        rw [pow_succ, div_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have hz : 0 ≤ 2 * Real.pi / (2 : ℝ) ^ 26 / 2 := by positivity
      cases dir <;> simp only [phaseAngle, neg_div, neg_sq, Trim18.unit26] <;> nlinarith
    have hw : Complex.normSq (Complex.exp (Complex.I * ((-(phaseAngle dir 26 / 2) : ℝ) : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
    let phi := Complex.exp (Complex.I * ((-(phaseAngle dir 26 / 2) : ℝ) : ℂ)) •
      applyGate (.P dir 26 t) psi
    have hphi : expectation read p history phi accept =
        expectation read p history (applyGate (.P dir 26 t) psi) accept := by
      simp only [phi, AndGadget.expectation_smul, hw, one_mul]
    have hdiff : normSq (psi - phi) ≤ (Trim18.unit26) ^ 2 * normSq psi := by
      have hneg : psi - phi = -(phi - psi) := by abel
      rw [hneg, normSq_neg]
      exact (phase_centered_mass dir 26 t psi).trans
        (mul_le_mul_of_nonneg_right ha (mass_nonneg psi))
    have hsplit : psi = phi + (psi - phi) := by abel
    have hadd := expectation_sqrt_add read p history phi (psi - phi) accept
    rw [← hsplit, hphi] at hadd
    have hrem : Real.sqrt (expectation read p history (psi - phi) accept) ≤
        Trim18.unit26 * Real.sqrt (normSq psi) := by
      have hle := (expectation_le_mass read p history (psi - phi) accept hp).trans hdiff
      have hs := Real.sqrt_le_sqrt hle
      have hu : 0 ≤ Trim18.unit26 := by unfold Trim18.unit26; positivity
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu] at hs
      exact hs
    linarith

theorem dropN_expectation_sqrt {n s e} (k : Nat) (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    Real.sqrt (expectation read (dropN k p) history psi accept) ≤
      Real.sqrt (expectation read p history psi accept) +
        (k : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) := by
  induction p generalizing k psi with
  | done =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      simp only [dropN, expectation]
      have hcharge : 0 ≤ ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) := by
        have hu : 0 ≤ Trim18.unit26 := by unfold Trim18.unit26; norm_num
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu) (Real.sqrt_nonneg _)
      split_ifs
      · simpa using hcharge
      · simpa using hcharge
  | measure w p ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      have hp0 := hp
      have h0 := ih (k + 1) (Fin.lastCases false history) (xResetKraus w false psi) accept hp
      have h1 := ih (k + 1) (Fin.lastCases true history) (xResetKraus w true psi) accept hp
      have hm := normSq_xResetKraus_false_add_true w psi
      set E0' := expectation read (dropN (k + 1) p) (Fin.lastCases false history)
        (xResetKraus w false psi) accept
      set E1' := expectation read (dropN (k + 1) p) (Fin.lastCases true history)
        (xResetKraus w true psi) accept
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
      have hsq0 : E0' ≤ (Real.sqrt E0 + ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M0) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
        rwa [Real.sq_sqrt hE0'] at this
      have hsq1 : E1' ≤ (Real.sqrt E1 + ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M1) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt hE1'] at this
      simp only [dropN, expectation]
      have hsum : Real.sqrt (E0' + E1') ≤
          Real.sqrt ((Real.sqrt E0 + ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M0) ^ 2 +
            (Real.sqrt E1 + ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M1) ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add hsq0 hsq1)
      have hmink := sqrt_sum_sq_add_two (Real.sqrt E0) (Real.sqrt E1)
        (((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M0)
        (((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (by unfold Trim18.unit26; norm_num)) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (by unfold Trim18.unit26; norm_num)) (Real.sqrt_nonneg _))
      have heq1 : Real.sqrt E0 ^ 2 + Real.sqrt E1 ^ 2 = E0 + E1 := by
        rw [Real.sq_sqrt hE0, Real.sq_sqrt hE1]
      have hc : 0 ≤ ((k + 1 : Nat) : ℝ) * Trim18.unit26 := by
        have hu : 0 ≤ Trim18.unit26 := by unfold Trim18.unit26; norm_num
        exact mul_nonneg (Nat.cast_nonneg _) hu
      have heq2 : Real.sqrt ((((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M0) ^ 2 +
          (((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt M1) ^ 2) =
          ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) := by
        simp only [mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt hM1]
        rw [← mul_add, hm]
        have hsq : ((k + 1 : Nat) : ℝ) ^ 2 * Trim18.unit26 ^ 2 =
            (((k + 1 : Nat) : ℝ) * Trim18.unit26) ^ 2 := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
      rw [heq1, heq2] at hmink
      exact hsum.trans hmink
  | recordGate i v g p ih =>
    cases k with
    | zero => simp [dropN_zero]
    | succ k =>
      by_cases hg : extraGate g = true
      · have hi := ih k history psi accept hp.2
        have hs := chargedExtra_sqrt read p history psi accept hp.2 g hg
        simp only [dropN, hg, ↓reduceIte, expectation]
        have hk1 : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by norm_num
        have hmono :
            (k : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) ≤
              ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) := by
          rw [hk1]
          have hu : 0 ≤ Trim18.unit26 := by unfold Trim18.unit26; positivity
          nlinarith [Real.sqrt_nonneg (normSq psi)]
        by_cases hr : history i = v
        · simp only [hr, ↓reduceIte, run_singleton]
          rw [hk1]
          nlinarith [Real.sqrt_nonneg (normSq psi),
            show 0 ≤ Trim18.unit26 by unfold Trim18.unit26; positivity]
        · simp only [hr, ↓reduceIte, Quantum.run_nil]
          exact hi.trans (by linarith)
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        have hi := ih (k + 1) history
          (Quantum.run (if history i = v then [g] else []) psi) accept hp.2
        have hn : normSq (Quantum.run (if history i = v then [g] else []) psi) = normSq psi := by
          apply normSq_run
          split_ifs
          · simpa [CircuitWellFormed] using hp.1
          · simp [CircuitWellFormed]
        rw [hn] at hi
        simpa only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, expectation] using hi
  | gate g p ih =>
    cases g with
    | literal g =>
      cases k with
      | zero => simp [dropN_zero]
      | succ k =>
        by_cases hg : extraGate g = true
        · have hi := ih k history psi accept hp.2
          have hs := chargedExtra_sqrt read p history psi accept hp.2 g hg
          simp only [dropN, hg, ↓reduceIte, expectation, TemplateGate.instantiate, run_singleton]
          have hk1 : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by norm_num
          rw [hk1]
          nlinarith [Real.sqrt_nonneg (normSq psi),
            show 0 ≤ Trim18.unit26 by unfold Trim18.unit26; positivity]
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          have hi := ih (k + 1) history (Quantum.run [g] psi) accept hp.2
          have hn : normSq (Quantum.run [g] psi) = normSq psi := by
            apply normSq_run; simpa [CircuitWellFormed] using hp.1
          rw [hn] at hi
          simpa only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, expectation,
            TemplateGate.instantiate] using hi
    | whenBit r v g =>
      cases k with
      | zero => simp [dropN_zero]
      | succ k =>
        by_cases hg : extraGate g = true
        · have hi := ih k history psi accept hp.2
          have hs := chargedExtra_sqrt read p history psi accept hp.2 g hg
          simp only [dropN, hg, ↓reduceIte, expectation, TemplateGate.instantiate]
          have hk1 : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by norm_num
          have hmono :
              (k : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) ≤
                ((k + 1 : Nat) : ℝ) * Trim18.unit26 * Real.sqrt (normSq psi) := by
            rw [hk1]
            have hu : 0 ≤ Trim18.unit26 := by unfold Trim18.unit26; positivity
            nlinarith [Real.sqrt_nonneg (normSq psi)]
          by_cases hr : read r = v
          · simp only [hr, ↓reduceIte, run_singleton]
            rw [hk1]
            nlinarith [Real.sqrt_nonneg (normSq psi),
              show 0 ≤ Trim18.unit26 by unfold Trim18.unit26; positivity]
          · simp only [hr, ↓reduceIte, Quantum.run_nil]
            exact hi.trans (by linarith)
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          have hi := ih (k + 1) history
            (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) accept hp.2
          have hn : normSq (Quantum.run ((TemplateGate.whenBit r v g).instantiate read) psi) =
              normSq psi := by
            apply normSq_template read (.whenBit r v g) hp.1 psi
          rw [hn] at hi
          simpa only [dropN, hgf, Bool.false_eq_true, ↓reduceIte, expectation,
            TemplateGate.instantiate] using hi

theorem tCount_dropN_compile {n s e : Nat} (y : Wire) (budget : Nat) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((dropN budget (ConditionalCatalyst.compile y p)).instantiate read history).tCount +
        min budget (extraCount p) ≤
      ConditionalCatalyst.weight7 p := by
  induction p generalizing budget with
  | done =>
    cases budget with
    | zero =>
      simp [ConditionalCatalyst.compile, dropN_zero, extraCount, ConditionalCatalyst.weight7,
        Straight.instantiate, AdaptiveCircuit.tCount]
    | succ k0 =>
      simp [ConditionalCatalyst.compile, dropN, extraCount, ConditionalCatalyst.weight7,
        Straight.instantiate, AdaptiveCircuit.tCount]
  | measure w p ih =>
    cases budget with
    | zero =>
      simpa [dropN_zero] using
        ConditionalCatalyst.compile_t y (.measure w p) read history
    | succ k0 =>
      simp only [ConditionalCatalyst.compile, dropN, extraCount, ConditionalCatalyst.weight7,
        Straight.instantiate, AdaptiveCircuit.tCount]
      have hf := ih (k0 + 1) (Fin.lastCases false history)
      have ht := ih (k0 + 1) (Fin.lastCases true history)
      omega
  | recordGate i v g p ih =>
    cases budget with
    | zero =>
      simpa [dropN_zero] using
        ConditionalCatalyst.compile_t y (.recordGate i v g p) read history
    | succ k0 =>
      by_cases hg : extraGate g = true
      · have hw := weightedGate_extra g hg
        simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
          ConditionalCatalyst.recordLiterals, dropN, hg, ↓reduceIte, extraCount,
          ConditionalCatalyst.weight7, hw]
        have ih' := ih k0 history
        have hmin : min (k0 + 1) (extraCount p + 1) = min k0 (extraCount p) + 1 := by omega
        omega
      · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
        simp only [ConditionalCatalyst.compile, dropN, hgf, Bool.false_eq_true, ↓reduceIte,
          extraCount, ConditionalCatalyst.weight7]
        rw [dropN_recordLiterals_false (k0 + 1) i v _ _
          (extraGate_replacement_false y g hgf)]
        have ht := ConditionalCatalyst.recordLiterals_t read i v
          (ConditionalCatalyst.replacement y g)
          (dropN (k0 + 1) (ConditionalCatalyst.compile y p)) history
        have hr := ConditionalCatalyst.replacement_t y g
        have ih' := ih (k0 + 1) history
        omega
  | gate g p ih =>
    cases g with
    | literal g =>
      cases budget with
      | zero =>
        simpa [dropN_zero] using
          ConditionalCatalyst.compile_t y (.gate (.literal g) p) read history
      | succ k0 =>
        by_cases hg : extraGate g = true
        · have hw := weightedGate_extra g hg
          simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
            AndGadget.literals, List.foldr_cons, List.foldr_nil, dropN, hg, ↓reduceIte,
            extraCount, ConditionalCatalyst.weight7, hw]
          have ih' := ih k0 history
          have hmin : min (k0 + 1) (extraCount p + 1) = min k0 (extraCount p) + 1 := by omega
          omega
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [ConditionalCatalyst.compile, dropN, hgf, Bool.false_eq_true, ↓reduceIte,
            extraCount, ConditionalCatalyst.weight7]
          rw [dropN_literals_false (k0 + 1) _ _
            (extraGate_replacement_false y g hgf)]
          have ht := AndGadget.literals_t read (ConditionalCatalyst.replacement y g)
            (dropN (k0 + 1) (ConditionalCatalyst.compile y p)) history
          have hr := ConditionalCatalyst.replacement_t y g
          have ih' := ih (k0 + 1) history
          omega
    | whenBit r v g =>
      cases budget with
      | zero =>
        simpa [dropN_zero] using
          ConditionalCatalyst.compile_t y (.gate (.whenBit r v g) p) read history
      | succ k0 =>
        by_cases hg : extraGate g = true
        · have hw := weightedGate_extra g hg
          simp only [ConditionalCatalyst.compile, extraGate_replacement_true y g hg,
            ConditionalCatalyst.whenLiterals, dropN, hg, ↓reduceIte, extraCount,
            ConditionalCatalyst.weight7, hw]
          have ih' := ih k0 history
          have hmin : min (k0 + 1) (extraCount p + 1) = min k0 (extraCount p) + 1 := by omega
          omega
        · have hgf : extraGate g = false := Bool.eq_false_iff.mpr hg
          simp only [ConditionalCatalyst.compile, dropN, hgf, Bool.false_eq_true, ↓reduceIte,
            extraCount, ConditionalCatalyst.weight7]
          rw [dropN_whenLiterals_false (k0 + 1) r v _ _
            (extraGate_replacement_false y g hgf)]
          have ht := ConditionalCatalyst.whenLiterals_t read r v
            (ConditionalCatalyst.replacement y g)
            (dropN (k0 + 1) (ConditionalCatalyst.compile y p)) history
          have hr := ConditionalCatalyst.replacement_t y g
          have ih' := ih (k0 + 1) history
          omega

def extraCountFourier : List Wire → Nat → Nat
  | [], _ => 0
  | w :: ws, p => (if (!selWire w && decide (25 ≤ p)) then 1 else 0) + extraCountFourier ws (p + 1)

theorem extra_step_arith (k len : Nat) :
    (if k = 26 then (1 : Nat) else 0) +
      (if k + 1 ≤ 26 ∧ 26 < k + 1 + len then 1 else 0) =
    (if k ≤ 26 ∧ 26 < k + (len + 1) then 1 else 0) := by
  split_ifs <;> omega

theorem extraCount_feedback {n s e : Nat} (dir : PhaseDir) (w : Wire) (indices : List (Fin s))
    (k : Nat) (next : Straight n s e) :
    extraCount (feedbackProgram dir w indices k next) =
      extraCount next +
        (if (!selWire w && decide (k ≤ 26 ∧ 26 < k + indices.length)) then 1 else 0) := by
  induction indices generalizing k with
  | nil =>
    simp only [feedbackProgram, List.length_nil, add_zero]
    have hzero : (!selWire w && decide (k ≤ 26 ∧ 26 < k + 0)) = false := by
      have : ¬ (k ≤ 26 ∧ 26 < k + 0) := by omega
      simp [this]
    simp [hzero]
  | cons i is ih =>
    simp only [feedbackProgram, extraCount, List.length_cons]
    rw [ih (k + 1)]
    by_cases hs : selWire w = true
    · simp [extraGate, hs]
    · have hs' : selWire w = false := Bool.eq_false_iff.mpr (by simpa using hs)
      simp only [extraGate, hs', Bool.not_false, Bool.true_and, Bool.and_true, decide_eq_true_eq]
      rw [← add_assoc, add_comm (if k = 26 then (1 : Nat) else 0) (extraCount next), add_assoc]
      exact congrArg (extraCount next + ·) (extra_step_arith k is.length)

theorem extraCount_fourier (n : Nat) (dir : PhaseDir) (ws : List Wire)
    (start : Nat) (prior : List (Fin start)) :
    extraCount (fourierProgram n dir ws start prior) = extraCountFourier ws prior.length := by
  induction ws generalizing start prior with
  | nil => rfl
  | cons w ws ih =>
    simp only [fourierProgram, extraCount_cast, extraCount_feedback, extraCount]
    have hlen : (Fin.last start :: prior.map Fin.castSucc).length = prior.length + 1 := by simp
    rw [ih (start + 1) (Fin.last start :: prior.map Fin.castSucc), hlen]
    simp only [extraCountFourier]
    have hcond : decide (2 ≤ 26 ∧ 26 < 2 + prior.length) = decide (25 ≤ prior.length) := by
      by_cases h : 25 ≤ prior.length
      · rw [decide_eq_true_iff.mpr (by omega), decide_eq_true_iff.mpr h]
      · rw [decide_eq_false_iff_not.mpr (by omega), decide_eq_false_iff_not.mpr h]
    rw [hcond]
    simp [add_comm]

theorem extraCount_trimOpt_compile_fourier (y : Wire) (n : Nat) (dir : PhaseDir)
    (ws : List Wire) (start : Nat) (prior : List (Fin start)) :
    extraCount (trimOpt (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior))) =
      extraCountFourier ws prior.length := by
  rw [trimOpt_compile, extraCount_compile, extraCount_trimOpt, extraCount_fourier]

theorem tCount_dropN_trimOpt_compile_fourier (y : Wire) (n : Nat) (dir : PhaseDir)
    (ws : List Wire) (start : Nat) (prior : List (Fin start)) (budget : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((dropN budget (trimOpt (ConditionalCatalyst.compile y
        (fourierProgram n dir ws start prior)))).instantiate read h).tCount +
        min budget (extraCountFourier ws prior.length) ≤
      fourierWeight ws.length prior.length - droppedSlots26 ws.length prior.length -
        selCountFourier ws prior.length := by
  rw [trimOpt_compile]
  have ht := tCount_dropN_compile y budget
    (trimOpt (fourierProgram n dir ws start prior)) read h
  have hw := weight7_trimOpt_fourier n dir ws start prior
  have hc := extraCount_trimOpt (fourierProgram n dir ws start prior)
  rw [hc, extraCount_fourier] at ht
  exact ht.trans (le_of_eq hw)

def extraCountAxis : List (Single.Window n) → Nat → Nat
  | [], _ => 0
  | w :: ws, p => extraCountFourier w.wires p + extraCountAxis ws (p + w.wires.length)

theorem win27Cat_extraCount (w : Window 2031616)
    (hw : ShorECDLP.Entrant.Schedule27.IsWin27Cat w) (start : Nat) :
    extraCount (w.program start) = 0 := by
  rcases hw with rfl | rfl | ⟨d, rfl⟩
  · dsimp only [ShorECDLP.Entrant.Schedule27.leftHeadCatWin27]
    rw [extraCount_append, extraCount_compile]
    have hs : extraCount (literalProgram (n := 2031616) (s := start)
        (sineFromPlus3Pi32 ShorECDLP.Entrant.Schedule27.top14Bank)) = 0 := by
      apply extraCount_literalProgram_false
      intro g hg
      exact extraGate_false_of_largePhase21_false g
        (sineFromPlus3Pi32H_largePhase_false 14 (by decide)
          ShorECDLP.Entrant.Schedule27.top14Bank 21 (by decide) g hg)
    have hb : extraCount ((ShorECDLP.Entrant.Schedule27.bodyCatWin27
        ShorECDLP.Entrant.Schedule27.leftHeadDigit27).program start) = 0 := by
      apply extraCount_zero_of_removed21
      dsimp only [ShorECDLP.Entrant.Schedule27.bodyCatWin27]
      have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
          removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
      rw [hcf, removed18_reindex]
      exact (signedBodyCore1355_static 16 (.inl rfl) start).2.1
    rw [hs, hb]
  · dsimp only [ShorECDLP.Entrant.Schedule27.rightHeadCatWin27]
    rw [extraCount_append, extraCount_compile]
    have hs : extraCount (literalProgram (n := 2031616) (s := start)
        (sineFromPlus3Pi32 ShorECDLP.Entrant.Schedule27.top14Bank)) = 0 := by
      apply extraCount_literalProgram_false
      intro g hg
      exact extraGate_false_of_largePhase21_false g
        (sineFromPlus3Pi32H_largePhase_false 14 (by decide)
          ShorECDLP.Entrant.Schedule27.top14Bank 21 (by decide) g hg)
    have hb : extraCount ((ShorECDLP.Entrant.Schedule27.bodyCatWin27
        ShorECDLP.Entrant.Schedule27.rightHeadDigit27).program start) = 0 := by
      apply extraCount_zero_of_removed21
      dsimp only [ShorECDLP.Entrant.Schedule27.bodyCatWin27]
      have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
          removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
      rw [hcf, removed18_reindex]
      exact (signedBodyCore1355_static 16 (.inl rfl) start).2.1
    rw [hs, hb]
  · dsimp only [ShorECDLP.Entrant.Schedule27.bodyCatWin27]
    apply extraCount_zero_of_removed21
    have hcf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight 2031616 start e1),
        removed 21 (castFinish heq p) = removed 21 p := by intro _ _ heq _; subst heq; rfl
    rw [hcf, removed18_reindex]
    exact (signedBodyCore1355_static d.k d.hk start).2.1

theorem extraCount_trimOpt_axisCat {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hz : ∀ w ∈ ws, ∀ start, extraCount (w.program start) = 0)
    (start : Nat) (prior : List (Fin start)) :
    extraCount (trimOpt (axisCat y ws start prior)) = extraCountAxis ws prior.length := by
  induction ws generalizing start prior with
  | nil => simp [axisCat, trimOpt, extraCount, extraCountAxis]
  | cons w ws ih =>
    simp only [axisCat, trimOpt_castFinish, extraCount_cast, trimOpt_append, extraCount_append,
      trimOpt_prepareOuterBank, extraCount_prepare, extraCountAxis]
    have hw := hz w List.mem_cons_self start
    rw [extraCount_trimOpt, hw, Nat.zero_add]
    have hf := extraCount_trimOpt_compile_fourier y n .inverse w.wires (start + w.count)
      (bankPrior w.count prior)
    rw [hf, bankPrior_length]
    have hi := ih (fun v hv s => hz v (List.mem_cons_of_mem w hv) s)
      (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior)
    rw [hi, nextPrior_length]

theorem min_budget_split (b a c : Nat) :
    min b a + min (b - a) c = min b (a + c) := by
  omega

theorem axisCat_tCount_dropN {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (spec : List (Nat × Nat))
    (hrel : List.Forall₂ (fun w k => w.wires.length = k.2 ∧
        ∀ start read h, ((w.program start).instantiate read h).tCount ≤ k.1) ws spec)
    (hz : ∀ w ∈ ws, ∀ start, extraCount (w.program start) = 0)
    (budget : Nat) (start : Nat) (prior : List (Fin start))
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((dropN budget (trimOpt (axisCat y ws start prior))).instantiate read h).tCount +
        min budget (extraCountAxis ws prior.length) ≤
      metadataOptWeight ws spec prior.length := by
  induction ws generalizing spec start budget with
  | nil =>
    cases hrel
    have hax : axisCat y ([] : List (Single.Window n)) start prior = .done := rfl
    rw [hax]
    have htr : trimOpt (Straight.done : Straight n start start) = .done := rfl
    rw [htr]
    cases budget with
    | zero =>
      rw [dropN_zero]
      simp [Straight.instantiate, AdaptiveCircuit.tCount, metadataOptWeight, extraCountAxis]
    | succ budget =>
      have hd : dropN (budget + 1) (Straight.done : Straight n start start) = .done := rfl
      rw [hd]
      simp [Straight.instantiate, AdaptiveCircuit.tCount, metadataOptWeight, extraCountAxis]
  | cons w ws ih =>
    cases hrel with
    | cons hhd htl =>
      rename_i k rest
      simp only [axisCat, trimOpt_castFinish, dropN_cast, castFinish_instantiate, trimOpt_append,
        trimOpt_prepareOuterBank, metadataOptWeight, extraCountAxis]
      have hwin : extraCount (trimOpt (w.program start)) = 0 := by
        rw [extraCount_trimOpt]; exact hz w List.mem_cons_self start
      have hprep : extraCount (prepareOuterBank w.wires.reverse (trimOpt (w.program start))) = 0 := by
        rw [extraCount_prepare, hwin]
      have hfourier : extraCount (trimOpt (ConditionalCatalyst.compile y
          (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)))) =
          extraCountFourier w.wires prior.length := by
        rw [extraCount_trimOpt_compile_fourier, bankPrior_length]
      rw [dropN_append, dropN_prepare]
      have htailBudget :
          budget - extraCount (prepareOuterBank w.wires.reverse (trimOpt (w.program start))) =
            budget := by rw [hprep, Nat.sub_zero]
      rw [htailBudget, dropN_append]
      simp only [dropN_cast, extraCount_cast]
      rw [hfourier]
      have htail : ∀ h' : Fin (start + w.count + w.wires.length) → Bool,
          ((dropN (budget - extraCountFourier w.wires prior.length)
              (trimOpt (axisCat y ws (start + w.count + w.wires.length)
                (nextPrior w.count w.wires.length prior)))).instantiate read h').tCount +
              min (budget - extraCountFourier w.wires prior.length)
                (extraCountAxis ws (prior.length + k.2)) ≤
            metadataOptWeight ws rest (prior.length + k.2) := by
        intro h'
        have hh := ih rest htl (fun v hv s => hz v (List.mem_cons_of_mem w hv) s)
          (budget - extraCountFourier w.wires prior.length)
          (start + w.count + w.wires.length) (nextPrior w.count w.wires.length prior) h'
        rw [nextPrior_length] at hh
        have hmeta : metadataOptWeight ws rest (prior.length + w.wires.length) =
            metadataOptWeight ws rest (prior.length + k.2) := by rw [hhd.1]
        have hextra : extraCountAxis ws (prior.length + w.wires.length) =
            extraCountAxis ws (prior.length + k.2) := by rw [hhd.1]
        rw [← hmeta, ← hextra]
        exact hh
      have hfour : ∀ h' : Fin (start + w.count) → Bool,
          ((dropN budget (trimOpt (ConditionalCatalyst.compile y
              (fourierProgram n .inverse w.wires (start + w.count)
                (bankPrior w.count prior))))).instantiate read h').tCount +
              min budget (extraCountFourier w.wires prior.length) ≤
            fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
              selCountFourier w.wires prior.length := by
        intro h'
        have hf := tCount_dropN_trimOpt_compile_fourier y n .inverse w.wires
          (start + w.count) (bankPrior w.count prior) budget read h'
        rw [bankPrior_length] at hf
        exact hf.trans (le_of_eq (by rw [hhd.1]))
      have hmid : ∀ h' : Fin (start + w.count) → Bool,
          ((((castFinish (by simp) (dropN budget (trimOpt (ConditionalCatalyst.compile y
                (fourierProgram n .inverse w.wires (start + w.count)
                  (bankPrior w.count prior)))))).append
              (dropN (budget - extraCountFourier w.wires prior.length)
                (trimOpt (axisCat y ws (start + w.count + w.wires.length)
                  (nextPrior w.count w.wires.length prior))))).instantiate read h').tCount) +
              min budget (extraCountFourier w.wires prior.length +
                extraCountAxis ws (prior.length + k.2)) ≤
            (fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
                selCountFourier w.wires prior.length) +
              metadataOptWeight ws rest (prior.length + k.2) := by
        intro h'
        have hminR :
            min (budget - extraCountFourier w.wires prior.length)
              (extraCountAxis ws (prior.length + k.2)) ≤
              metadataOptWeight ws rest (prior.length + k.2) := by
          have := htail (fun _ => false)
          omega
        have htail_le : ∀ h'' : Fin (start + w.count + w.wires.length) → Bool,
            ((dropN (budget - extraCountFourier w.wires prior.length)
                (trimOpt (axisCat y ws (start + w.count + w.wires.length)
                  (nextPrior w.count w.wires.length prior)))).instantiate read h'').tCount ≤
              metadataOptWeight ws rest (prior.length + k.2) -
                min (budget - extraCountFourier w.wires prior.length)
                  (extraCountAxis ws (prior.length + k.2)) := by
          intro h''
          exact Nat.le_sub_of_add_le (htail h'')
        have h1 := append_tCount_le
          (castFinish (by simp) (dropN budget (trimOpt (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count)
              (bankPrior w.count prior))))))
          (dropN (budget - extraCountFourier w.wires prior.length)
            (trimOpt (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior))))
          read h'
          (metadataOptWeight ws rest (prior.length + k.2) -
            min (budget - extraCountFourier w.wires prior.length)
              (extraCountAxis ws (prior.length + k.2)))
          htail_le
        rw [castFinish_instantiate] at h1
        have hf := hfour h'
        have hs := min_budget_split budget (extraCountFourier w.wires prior.length)
          (extraCountAxis ws (prior.length + k.2))
        have hcancel :
            metadataOptWeight ws rest (prior.length + k.2) -
                min (budget - extraCountFourier w.wires prior.length)
                  (extraCountAxis ws (prior.length + k.2)) +
              min (budget - extraCountFourier w.wires prior.length)
                (extraCountAxis ws (prior.length + k.2)) =
              metadataOptWeight ws rest (prior.length + k.2) :=
          Nat.sub_add_cancel hminR
        omega
      have h1 := append_tCount_le
        (prepareOuterBank w.wires.reverse (dropN budget (trimOpt (w.program start))))
        ((castFinish (by simp) (dropN budget (trimOpt (ConditionalCatalyst.compile y
            (fourierProgram n .inverse w.wires (start + w.count)
              (bankPrior w.count prior)))))).append
          (dropN (budget - extraCountFourier w.wires prior.length)
            (trimOpt (axisCat y ws (start + w.count + w.wires.length)
              (nextPrior w.count w.wires.length prior)))))
        read h
        ((fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
            selCountFourier w.wires prior.length) +
          metadataOptWeight ws rest (prior.length + k.2) -
          min budget (extraCountFourier w.wires prior.length +
            extraCountAxis ws (prior.length + k.2)))
        (fun h' => by
          have := hmid h'
          omega)
      rw [prepareOuterBank_tCount] at h1
      have hw := (dropN_t budget (trimOpt (w.program start)) read h).trans
        ((trimOpt_t (w.program start) read h).trans (hhd.2 start read h))
      have hs := min_budget_split budget (extraCountFourier w.wires prior.length)
        (extraCountAxis ws (prior.length + w.wires.length))
      have hextra : extraCountAxis ws (prior.length + w.wires.length) =
          extraCountAxis ws (prior.length + k.2) := by rw [hhd.1]
      rw [hextra] at hs
      rw [hextra]
      have hminA :
          min budget (extraCountFourier w.wires prior.length +
            extraCountAxis ws (prior.length + k.2)) ≤
            (fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
                selCountFourier w.wires prior.length) +
              metadataOptWeight ws rest (prior.length + k.2) := by
        have := hmid (fun _ => false)
        omega
      have hcancel :
          ((fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
                selCountFourier w.wires prior.length) +
              metadataOptWeight ws rest (prior.length + k.2)) -
              min budget (extraCountFourier w.wires prior.length +
                extraCountAxis ws (prior.length + k.2)) +
            min budget (extraCountFourier w.wires prior.length +
              extraCountAxis ws (prior.length + k.2)) =
            (fourierWeight k.2 prior.length - droppedSlots26 k.2 prior.length -
                selCountFourier w.wires prior.length) +
              metadataOptWeight ws rest (prior.length + k.2) :=
        Nat.sub_add_cancel hminA
      omega

theorem extraCountAxis_left :
    extraCountAxis ShorECDLP.Entrant.Schedule27.leftWins27Cat 0 = 174 := by
  decide

theorem extraCountAxis_right :
    extraCountAxis ShorECDLP.Entrant.Schedule27.rightWins27Cat 0 = 135 := by
  decide

theorem winExtra_left :
    ∀ w ∈ ShorECDLP.Entrant.Schedule27.leftWins27Cat, ∀ start,
      extraCount (w.program start) = 0 := by
  intro w hw start
  apply win27Cat_extraCount
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inl rfl
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
    exact Or.inr (Or.inr ⟨d, rfl⟩)

theorem winExtra_right :
    ∀ w ∈ ShorECDLP.Entrant.Schedule27.rightWins27Cat, ∀ start,
      extraCount (w.program start) = 0 := by
  intro w hw start
  apply win27Cat_extraCount
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
    exact Or.inr (Or.inr ⟨d, rfl⟩)

theorem full27Cat_dropN_tCount (read : ConstantBit 2031616 → Bool) (h : Fin 0 → Bool) :
    ((dropN 309 (trimOpt ShorECDLP.Entrant.Schedule27.fullProgram27Cat)).instantiate read h).tCount ≤
      135642992 := by
  unfold ShorECDLP.Entrant.Schedule27.fullProgram27Cat ShorECDLP.Entrant.Schedule27.program27Cat
  have hprep_nf : ∀ g ∈ Catalyst.prepare 1, optDrop g = false := by decide
  have hprep_ex : ∀ g ∈ Catalyst.prepare 1, extraGate g = false := by decide
  rw [trimOpt_append, trimOpt_literals_false _ _ hprep_nf]
  have hce : 0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
      axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat +
      ShorECDLP.Entrant.Schedule27.resetWires1355.length =
      ShorECDLP.Entrant.Schedule27.cursor27Cat := by
    unfold ShorECDLP.Entrant.Schedule27.cursor27Cat; omega
  have hr0z : extraCount (trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)) = 0 := by
    rw [extraCount_trimOpt]
    exact extraCount_zero_of_removed21 _
      (r0Prepare_removed 2 3 (by decide) pointX pointY pointX_len pointY_len 0)
  have hresz : extraCount (trimOpt (resetProgram 2031616
      (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
        axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
      ShorECDLP.Entrant.Schedule27.resetWires1355)) = 0 := by
    rw [extraCount_trimOpt]
    apply extraCount_zero_of_residue
    have hz : ∀ (n start : Nat) (ws : List Wire), residue (resetProgram n start ws) = 0 := by
      intro n start ws; induction ws generalizing start with
      | nil => simp [resetProgram, residue]
      | cons w ws ih => simpa [resetProgram, residue_cast, residue] using ih (start + 1)
    exact hz _ _ _
  have hroz : extraCount (trimOpt ShorECDLP.Entrant.Schedule27.readout27Cat) = 0 := by
    rw [extraCount_trimOpt]
    apply extraCount_zero_of_residue
    simp only [ShorECDLP.Entrant.Schedule27.readout27Cat,
      ShorECDLP.Entrant.Schedule27.readoutL27,
      ShorECDLP.Entrant.Schedule27.readoutR27, residue_cast, residue_append, Readout7.residue_suffix7]
  have hLz : extraCount (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
      (0 + r0TotalLen) List.nil)) = 174 := by
    have hax := extraCount_trimOpt_axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
      winExtra_left (0 + r0TotalLen) List.nil
    rw [List.length_nil] at hax
    exact hax.trans extraCountAxis_left
  have hRz : extraCount (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
      (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)) = 135 := by
    have hax := extraCount_trimOpt_axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
      winExtra_right
      (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil
    rw [List.length_nil] at hax
    exact hax.trans extraCountAxis_right
  have hbodyCount :
      extraCount (trimOpt (castFinish hce
        ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
            (resetProgram 2031616
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
                axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
              ShorECDLP.Entrant.Schedule27.resetWires1355)))) = 309 := by
    rw [trimOpt_castFinish, extraCount_cast, trimOpt_append, trimOpt_append, trimOpt_append,
      extraCount_append, extraCount_append, extraCount_append, hr0z, hLz, hRz, hresz]
  have hprefCount :
      extraCount (AndGadget.literals (Catalyst.prepare 1)
        (trimOpt (castFinish hce
          ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
              (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
              (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
                (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
              (resetProgram 2031616
                (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
                  axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
                ShorECDLP.Entrant.Schedule27.resetWires1355))))) = 309 := by
    rw [extraCount_literals_false _ _ hprep_ex, hbodyCount]
  rw [dropN_append, dropN_literals_false 309 _ _ hprep_ex, hprefCount]
  -- 309 - 309 = 0, so the readout is unchanged and all 309 drops stay in the body.
  have hsub : 309 - 309 = 0 := by decide
  rw [hsub, dropN_zero]
  have hro_t : ∀ h' : Fin ShorECDLP.Entrant.Schedule27.cursor27Cat → Bool,
      ((trimOpt ShorECDLP.Entrant.Schedule27.readout27Cat).instantiate read h').tCount ≤ 0 := by
    intro h'
    have h1 := trimOpt_t ShorECDLP.Entrant.Schedule27.readout27Cat read h'
    have h2 : (ShorECDLP.Entrant.Schedule27.readout27Cat.instantiate read h').tCount = 0 := by
      unfold ShorECDLP.Entrant.Schedule27.readout27Cat
        ShorECDLP.Entrant.Schedule27.readoutL27 ShorECDLP.Entrant.Schedule27.readoutR27
      rw [castFinish_instantiate]
      apply Readout56.append_t_zero _ _ read
      · intro h0; rw [castFinish_instantiate]; exact Readout7.suffix7_t _ _ _ _ read h0
      · intro h1; rw [castFinish_instantiate]; exact Readout7.suffix7_t _ _ _ _ read h1
    omega
  have h1 := CatAxis.append_tCount_le
    (AndGadget.literals (Catalyst.prepare 1)
      (dropN 309 (trimOpt (castFinish hce
        ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
            (resetProgram 2031616
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
                axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
              ShorECDLP.Entrant.Schedule27.resetWires1355))))))
    (trimOpt ShorECDLP.Entrant.Schedule27.readout27Cat) read h 0 hro_t
  rw [Catalyst.literals_t] at h1
  have hprep_t : ShorECDLP.tCount (Catalyst.prepare 1) = 1 := by decide
  rw [hprep_t] at h1
  have hbody_t :
      ((dropN 309 (trimOpt (castFinish hce
        ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
            (resetProgram 2031616
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
                axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
              ShorECDLP.Entrant.Schedule27.resetWires1355))))).instantiate read h).tCount ≤
        135642991 :=
    show ((dropN 309 (trimOpt (castFinish hce
        ((((r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat (0 + r0TotalLen) List.nil)).append
            (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil)).append
            (resetProgram 2031616
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
                axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
              ShorECDLP.Entrant.Schedule27.resetWires1355))))).instantiate read h).tCount ≤
        135642991 from by
          rw [trimOpt_castFinish, dropN_cast, castFinish_instantiate]
          rw [trimOpt_append, trimOpt_append, trimOpt_append]
          rw [dropN_append, dropN_append, dropN_append]
          have hLextra :
              extraCount
                ((trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)).append
                  (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
                    (0 + r0TotalLen) List.nil))) = 174 := by
            rw [extraCount_append, hr0z, hLz]
          have hRextra :
              extraCount
                ((((trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)).append
                    (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
                      (0 + r0TotalLen) List.nil))).append
                  (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
                    (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat)
                    List.nil)))) = 309 := by
            rw [extraCount_append, extraCount_append, hr0z, hLz, hRz]
          rw [hr0z, hLextra, hRextra, dropN_zero]
          have hres_t : ∀ h' : Fin (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
              axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat) → Bool,
              ((trimOpt (resetProgram 2031616 _ ShorECDLP.Entrant.Schedule27.resetWires1355)).instantiate
                read h').tCount ≤ 0 := by
            intro h'
            have hrt : ∀ (n start : Nat) (ws : List Wire) (r : ConstantBit n → Bool) (hist : Fin start → Bool),
                ((resetProgram n start ws).instantiate r hist).tCount = 0 := by
              intro n start ws r; induction ws generalizing start with
              | nil => intro hist; simp [resetProgram, Straight.instantiate, AdaptiveCircuit.tCount]
              | cons w ws ih =>
                intro hist
                simp only [resetProgram, castFinish_instantiate, Straight.instantiate, AdaptiveCircuit.tCount,
                  ih, max_self]
            have hle := trimOpt_t (resetProgram 2031616 _ ShorECDLP.Entrant.Schedule27.resetWires1355) read h'
            rwa [hrt] at hle
          have hR_t : ∀ h' : Fin (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) → Bool,
              ((dropN 135 (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
                (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil))).instantiate
                read h').tCount ≤
                metadataOptWeight ShorECDLP.Entrant.Schedule27.rightWins27Cat
                  ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat 0 - 135 := fun h' => by
            have hax := axisCat_tCount_dropN 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat
              (ShorECDLP.Entrant.Schedule27.right27Cat_tCount_relation)
              winExtra_right 135
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil read h'
            rw [List.length_nil, extraCountAxis_right] at hax
            have ht := hax
            omega
          have hL_t : ∀ h' : Fin (0 + r0TotalLen) → Bool,
              ((dropN 309 (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
                (0 + r0TotalLen) List.nil))).instantiate read h').tCount + 174 ≤
                metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
                  ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 := fun h' => by
            have hax := axisCat_tCount_dropN 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
              ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat
              (ShorECDLP.Entrant.Schedule27.left27Cat_tCount_relation)
              winExtra_left 309 (0 + r0TotalLen) List.nil read h'
            rw [List.length_nil, extraCountAxis_left] at hax
            simpa using hax
          have hr0_t :
              ((dropN 309 (trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0))).instantiate
                read h).tCount ≤ 0 := by
            have hle := dropN_t 309
              (trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0)) read h
            have hle2 := trimOpt_t (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0) read h
            have hz := r0Prepare_tCount 2 3 (by decide) pointX pointY pointX_len pointY_len 0 read h
            omega
          let pR0 := dropN 309 (trimOpt (r0Prepare (n := 2031616) 2 3 pointX pointY pointX_len pointY_len 0))
          let pL := dropN 309 (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.leftWins27Cat
            (0 + r0TotalLen) List.nil))
          let pR := dropN 135 (trimOpt (CatAxis.axisCat 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
            (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat) List.nil))
          let pRes := trimOpt (resetProgram 2031616
            (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat +
              axisCount ShorECDLP.Entrant.Schedule27.rightWins27Cat)
            ShorECDLP.Entrant.Schedule27.resetWires1355)
          have hA := CatAxis.append_tCount_le ((pR0.append pL).append pR) pRes read h 0 hres_t
          have hB := CatAxis.append_tCount_le (pR0.append pL) pR read h
            (metadataOptWeight ShorECDLP.Entrant.Schedule27.rightWins27Cat
              ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat 0 - 135) hR_t
          have hleft_ge :
              174 ≤ metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
                ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 := by
            have := hL_t (fun _ => false)
            omega
          have hC := CatAxis.append_tCount_le pR0 pL read h
            (metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
              ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 - 174)
            (fun h' => by
              have ht := hL_t h'
              have hp : (pL.instantiate read h').tCount + 174 ≤
                  metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
                    ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 := by
                simpa [pL] using ht
              exact Nat.le_sub_of_add_le hp)
          have hex := exact_trimmed_tCount27CatOpt
          have hr0_t' : (pR0.instantiate read h).tCount ≤ 0 := hr0_t
          have hright_ge :
              135 ≤ metadataOptWeight ShorECDLP.Entrant.Schedule27.rightWins27Cat
                ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat 0 := by
            have hax := axisCat_tCount_dropN 1 ShorECDLP.Entrant.Schedule27.rightWins27Cat
              ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat
              (ShorECDLP.Entrant.Schedule27.right27Cat_tCount_relation)
              winExtra_right 135
              (0 + r0TotalLen + axisCount ShorECDLP.Entrant.Schedule27.leftWins27Cat)
              List.nil read (fun _ => false)
            rw [List.length_nil, extraCountAxis_right] at hax
            have ht := hax
            omega
          have hmeta :
              (metadataOptWeight ShorECDLP.Entrant.Schedule27.leftWins27Cat
                  ShorECDLP.Entrant.Schedule27.leftTCountMeta27Cat 0 - 174) +
                (metadataOptWeight ShorECDLP.Entrant.Schedule27.rightWins27Cat
                  ShorECDLP.Entrant.Schedule27.rightTCountMeta27Cat 0 - 135) = 135642991 := by
            have := hex
            omega
          change ((((pR0.append pL).append pR).append pRes).instantiate read h).tCount ≤ 135642991
          omega
  omega


def entryTrimOpt (e : StraightEntry) : StraightEntry where
  coefficients := e.coefficients
  finalCursor := e.finalCursor
  program := dropN 309 (trimOpt e.program)

private theorem entryTrimOpt_fixedEntry_coefficients {n e : Nat} (f : Fin n → PointCoeff) (p : Straight n 0 e) :
    (entryTrimOpt (Single.fixedEntry f p)).coefficients = List.ofFn f := rfl

theorem trimmed27Cat_coefficients_opt :
    (entryTrimOpt ShorECDLP.Entrant.Schedule27.rawEntry27Cat).coefficients =
      List.ofFn ShorECDLP.Entrant.Schedule27.coefficientAt27 := by
  rw [ShorECDLP.Entrant.Schedule27.rawEntry27Cat]
  exact entryTrimOpt_fixedEntry_coefficients ShorECDLP.Entrant.Schedule27.coefficientAt27
    ShorECDLP.Entrant.Schedule27.fullProgram27Cat

theorem trimOpt_fixedEntry_tCount {n e : Nat} (coeffs : Fin n → PointCoeff)
    (p : Straight n 0 e) (Q : Point) (B : Nat)
    (hp : ∀ read, ((dropN 309 (trimOpt p)).instantiate read Fin.elim0).tCount ≤ B) :
    ((entryTrimOpt (Single.fixedEntry coeffs p)).instantiate Q).tCount ≤ B := by
  change ((dropN 309 (trimOpt (Single.fixedEntry coeffs p).program)).instantiate _ Fin.elim0).tCount ≤ B
  unfold Single.fixedEntry; dsimp only
  rw [trimOpt_reindex, dropN_reindex, reindexStraight_instantiate]
  exact hp _

theorem trimmed27Cat_tCount_opt (Q : Point) :
    ((entryTrimOpt ShorECDLP.Entrant.Schedule27.rawEntry27Cat).instantiate Q).tCount ≤ 135642992 := by
  rw [ShorECDLP.Entrant.Schedule27.rawEntry27Cat]
  exact trimOpt_fixedEntry_tCount ShorECDLP.Entrant.Schedule27.coefficientAt27
    ShorECDLP.Entrant.Schedule27.fullProgram27Cat Q 135642992
    (fun r => full27Cat_dropN_tCount r Fin.elim0)

theorem trimOpt_certificate_generic (limits : Limits) (layout : DecodeLayout) (entry : StraightEntry)
    (bounds : Bounds) (ws : List Wire) (cert : Certificate limits layout entry bounds)
    (hs : Within ws entry.program) (hcost : costOpt entry.program ≤ 24016 / 1000000000)
    (hstrong : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass ((entry.instantiate Q).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState)) :
    Certificate limits layout (entryTrimOpt entry) ⟨ws.length, bounds.tModel, entry.finalCursor⟩ where
  gateBudget := (dropN_slots 309 (trimOpt entry.program)).trans ((trimOpt_slots entry.program).trans cert.gateBudget)
  recordBudget := cert.recordBudget
  tableBudget := cert.tableBudget
  candidateBudget := cert.candidateBudget
  wellFormed := dropN_wellFormed 309 (trimOpt entry.program) (trimOpt_wellFormed entry.program cert.wellFormed)
  resources := by
    intro Q
    have hsup := (dropN_within 309 (trimOpt entry.program) ws (trimOpt_within entry.program ws hs)).instantiate
      (readConstant entry.coefficients.get Q) Fin.elim0
    have hc : (((entryTrimOpt entry).instantiate Q).wires.dedup.toFinset).card ≤ ws.length := by
      apply (Finset.card_le_card ?_).trans (List.toFinset_card_le ws)
      intro w hw; exact List.mem_toFinset.mpr (hsup (by simpa only [List.mem_toFinset, List.mem_dedup] using hw))
    have hqc : ((entryTrimOpt entry).instantiate Q).qubitCount ≤ ws.length := by
      rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at hc; exact hc
    refine ⟨hqc, (dropN_t 309 (trimOpt entry.program) _ _).trans
      ((trimOpt_t entry.program _ _).trans (cert.resources Q).2.1), ?_⟩
    have he := (entryTrimOpt entry).program.measurementCount (readConstant entry.coefficients.get Q) Fin.elim0
    simpa only [Nat.add_zero] using he.le
  success := by
    intro Q d hn hd
    let acc : (Fin entry.finalCursor → Bool) → Bool := fun h => (verifiedCandidate layout Q (List.ofFn h)).isSome
    have htrim := trimOpt_expectation_sqrt (readConstant entry.coefficients.get Q) entry.program
      Fin.elim0 (ket zeroBasisState) (fun h => !acc h) cert.wellFormed
    have hdrop := dropN_expectation_sqrt 309 (readConstant entry.coefficients.get Q) (trimOpt entry.program)
      Fin.elim0 (ket zeroBasisState) (fun h => !acc h) (trimOpt_wellFormed entry.program cert.wellFormed)
    have hA := ComplementLoss.expectation_compl (readConstant entry.coefficients.get Q)
      entry.program Fin.elim0 (ket zeroBasisState) acc cert.wellFormed
    have hB := ComplementLoss.expectation_compl (readConstant entry.coefficients.get Q)
      (dropN 309 (trimOpt entry.program)) Fin.elim0 (ket zeroBasisState) acc
      (dropN_wellFormed 309 (trimOpt entry.program) (trimOpt_wellFormed entry.program cert.wellFormed))
    dsimp only [acc] at hA hB htrim hdrop
    rw [expectation_verified, normSq_ket] at hA hB
    rw [normSq_ket, Real.sqrt_one, mul_one] at htrim hdrop
    have hS := hstrong Q d hn hd
    change 1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
      ((entry.program.instantiate (readConstant entry.coefficients.get Q) Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) at hS
    have hf : expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome) ≤
        (999340702 / 10000000000 : ℝ) ^ 2 := by linarith
    have hf_sqrt : Real.sqrt (expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤
        999340702 / 10000000000 :=
      (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq (by norm_num))
    have hthree : (309 : ℝ) * Trim18.unit26 ≤ 14466 / 1000000000 := by
      norm_num [Trim18.unit26]
    have ht_sqrt : Real.sqrt (expectation (readConstant entry.coefficients.get Q)
        (dropN 309 (trimOpt entry.program)) Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤ 1 / 10 := by
      have hsum : (999340702 / 10000000000 : ℝ) + 24016 / 1000000000 + 14466 / 1000000000 ≤ 1 / 10 := by
        norm_num
      have hchain :
          Real.sqrt (expectation (readConstant entry.coefficients.get Q)
            (dropN 309 (trimOpt entry.program)) Fin.elim0
            (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) ≤
            Real.sqrt (expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
              (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) +
              costOpt entry.program + ((309 : Nat) : ℝ) * Trim18.unit26 := by
        linarith [hdrop, htrim]
      have hbound :
          Real.sqrt (expectation (readConstant entry.coefficients.get Q) entry.program Fin.elim0
              (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome)) +
              costOpt entry.program + ((309 : Nat) : ℝ) * Trim18.unit26 ≤
            999340702 / 10000000000 + 24016 / 1000000000 + 14466 / 1000000000 := by
        have hthree' : ((309 : Nat) : ℝ) * Trim18.unit26 ≤ 14466 / 1000000000 := by
          simpa using hthree
        linarith [hf_sqrt, hcost, hthree']
      exact hchain.trans (hbound.trans hsum)
    have ht_fail : expectation (readConstant entry.coefficients.get Q)
        (dropN 309 (trimOpt entry.program)) Fin.elim0
        (ket zeroBasisState) (fun h => !(verifiedCandidate layout Q (List.ofFn h)).isSome) ≤ 1 / 100 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_sqrt 2
      rw [Real.sq_sqrt (ComplementLoss.expectation_nonneg _ _ _ _ _)] at hsq
      linarith [show ((1 / 10 : ℝ) ^ 2) = 1 / 100 by norm_num]
    change 99 / 100 ≤ Instrument.bornMass
      (((dropN 309 (trimOpt entry.program)).instantiate (readConstant entry.coefficients.get Q) Fin.elim0).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState)
    linarith


attribute [local irreducible] ShorECDLP.Entrant.Schedule27.rawEntry27Cat
  ShorECDLP.Entrant.Schedule27.fullProgram27Cat ShorECDLP.Entrant.Schedule27.program27Cat
  ShorECDLP.Entrant.Schedule27.readout27Cat ShorECDLP.Entrant.Schedule27.rawLayout27Cat
  ShorECDLP.Entrant.Schedule27.rawBounds27Cat

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem trimOpt_certificate27Cat
    (hstrong : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      1 - (999340702 / 10000000000 : ℝ) ^ 2 ≤ Instrument.bornMass
        ((ShorECDLP.Entrant.Schedule27.rawEntry27Cat.instantiate Q).run.filter
          (fun b => (verifiedCandidate ShorECDLP.Entrant.Schedule27.rawLayout27Cat Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate ShorECDLP.Entrant.Schedule27.rawLimits27
      ShorECDLP.Entrant.Schedule27.rawLayout27Cat
      (entryTrimOpt ShorECDLP.Entrant.Schedule27.rawEntry27Cat)
      ⟨1322, 135642992, 7900000000⟩ := by
  have hbase := trimOpt_certificate_generic ShorECDLP.Entrant.Schedule27.rawLimits27
    ShorECDLP.Entrant.Schedule27.rawLayout27Cat
    ShorECDLP.Entrant.Schedule27.rawEntry27Cat
    ShorECDLP.Entrant.Schedule27.rawBounds27Cat (List.range 1322)
    ShorECDLP.Entrant.Schedule27.raw_certificate27Cat
    ShorECDLP.Entrant.Schedule27.source27Cat_within
    source27Cat_costOpt_opt hstrong
  refine ⟨hbase.gateBudget, hbase.recordBudget, hbase.tableBudget, hbase.candidateBudget,
    hbase.wellFormed, ?_, hbase.success⟩
  intro Q
  have hq : ((entryTrimOpt ShorECDLP.Entrant.Schedule27.rawEntry27Cat).instantiate Q).qubitCount ≤ 1322 := by
    simpa only [List.length_range] using (hbase.resources Q).1
  have hm : ((entryTrimOpt ShorECDLP.Entrant.Schedule27.rawEntry27Cat).instantiate Q).measurementCount ≤ 7900000000 :=
    (hbase.resources Q).2.2.trans ShorECDLP.Entrant.Schedule27.source27Cat_cursor_le
  exact ⟨hq, trimmed27Cat_tCount_opt Q, hm⟩

end
end ShorECDLP.Entrant.Opt

namespace ShorECDLP.Entrant.Schedule27Actual
open Quantum Challenge Secp256k1 AndGadget WEXCredit ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Schedule27 Trim18
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
attribute [local irreducible] List.ofFn Single.fixedEntry
  Readout7.suffix7 CatAxis.axisCat ConditionalCatalyst.compile
  Schedule27.rawEntry27Cat Schedule27.fullProgram27Cat Schedule27.program27Cat Schedule27.readout27Cat
  Schedule27.entryTrim18 Schedule27.rawLayout27Cat Schedule27.rawBounds27Cat Schedule27.specializeEntry27

def entry : StraightEntry :=
  specializeEntry27 (Opt.entryTrimOpt rawEntry27Cat) Opt.trimmed27Cat_coefficients_opt

def layout : DecodeLayout := rawLayout27Cat

def bounds : Bounds := ⟨1322, 135642992, 7900000000⟩

theorem certificate : Certificate officialLimits layout entry bounds :=
  specializeEntry27_certificate (Opt.entryTrimOpt rawEntry27Cat) Opt.trimmed27Cat_coefficients_opt
    rawLayout27Cat bounds (Opt.trimOpt_certificate27Cat strong_success27Cat)

end
end ShorECDLP.Entrant.Schedule27Actual

namespace ShorECDLP.Entrant
open Challenge
noncomputable section
def bounds : Bounds := ⟨1322, 135642992, 7900000000⟩
def entry : StraightEntry := Schedule27Actual.entry
def layout : DecodeLayout := Schedule27Actual.layout
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem certificate : Certificate officialLimits layout entry bounds :=
  Schedule27Actual.certificate
end
end ShorECDLP.Entrant
