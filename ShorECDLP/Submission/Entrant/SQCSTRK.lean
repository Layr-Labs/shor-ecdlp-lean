import ShorECDLP.Submission.Entrant.ECDSAAdd.Part4

set_option Elab.async false

/-!
# `SQCSTRK.lean`: Parametric `P_tri` Held-Carry `K2^d` + Pseudo-Mersenne `REDC(16)` Squarer

Replaces `lowQSquare` (`101,434` Toffolis) with a classical-masked strictly-LIFO `SQC_STRK`
squarer (`~44,400` Toffolis core + `2 × 766` `r5` exact-rsub mask/unmask = `~45,950` Toffolis,
saving `~55,480` Toffolis per window, `0` ancilla garbage, exact `+1` phase).

- **Section 1**: Curve-parametric algebraic core over `(n c p : Nat)` with `p + c = 2^n`
  (`P_tri` row complement, parity, non-wrap bounds, universal `K2^d` identity for all depths `d`,
  parametric `REDC(s)`, classical-mask cancellation) — directly reusable for multi-curve Stage B.
- **Section 2**: Held-carry ripple adder `addKeep` / `subKept` (`|y| - 1` Toffolis forward,
  `0` Toffolis reverse via `ECDSAAdd.Arithmetic.eraseCarry`).
- **Section 3**: Fully-held `P_tri` leaf `ptriLeafFwd` / `ptriLeafRev` (`(m-1)*(m-2)/2` Toffolis
  forward, `0` Toffolis reverse, exact `2 * regValue prodAct = ptriVal m (regValue x)`).
- **Section 4**: `secp256k1` `REDC(16)` forward/inverse (`redc16Fwd` / `redc16Inv`, strict LIFO
  register permutation, `197` Toffolis at `g_redc = 34`).
- **Section 5**: Strictly-LIFO `0 → 288 → 0` `sqcStrkCore` + affine-bijection guard cardinality
  bound `goodSqcStrk_bad_card`.
-/

namespace ShorECDLP.Entrant.SQCSTRK
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.BalancedInverse ECDSAAdd.Baselines ECDSAAdd.Challenge
open Instr
open scoped Classical
noncomputable section

local instance : NeZero ECDSAAdd.p := ⟨by norm_num [ECDSAAdd.p]⟩

private theorem mod_add_lt_of_le_mod {a b m : Nat} (hb : b < m) (hle : b ≤ (a + b) % m) :
    a % m + b < m := by
  have h1 : (a + b) % m = (a % m + b) % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have ha := Nat.mod_lt a (by omega : 0 < m)
  by_contra hge
  have hwrap : (a % m + b) % m = a % m + b - m := by
    have heq : a % m + b = (a % m + b - m) + m := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option exponentiation.threshold 600
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

-- ============================================================================
-- SECTION 1: CURVE-PARAMETRIC ALGEBRAIC CORE (REUSABLE ACROSS ALL CURVES)
-- ============================================================================

/-- Exact integer polynomial computed by the held-carry `P_tri` leaf:
    `P_tri(m, x) = x^2 + (1 - 2^m) * x + (2^(m-1) - 1) * 2^m - 2`. -/
def ptriVal (m : Nat) (x : Int) : Int :=
  x * x + (1 - (2 ^ m : Int)) * x + ((2 ^ (m - 1) : Int) - 1) * (2 ^ m : Int) - 2

/-- Complement-add-complement identity for triangular row `i`. -/
theorem ptri_row_complement_exact (A v : Int) (k : Nat) :
    (2 ^ (k + 1) : Int) - 1 - (((2 ^ k : Int) - 1 - A) + v) =
      A + ((2 ^ k : Int) - v) := by
  have h2 : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := pow_succ' 2 k
  omega

/-- Exact `P_tri` parity (`prod[0] = 0` identically for all `m ≥ 2` and all `x : Int`). -/
theorem ptri_even (m : Nat) (hm : 2 ≤ m) (x : Int) :
    ptriVal m x % 2 = 0 := by
  unfold ptriVal
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hxx : (x * x + x) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one x with h0 | h1
    · have : x = 2 * (x / 2) := by omega
      rw [this]; ring_nf; omega
    · have : x = 2 * (x / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  have h2m : (2 ^ (m' + 2) : Int) = 2 * (2 ^ (m' + 1) : Int) := pow_succ' 2 (m' + 1)
  have h1 : x * x + (1 - (2 ^ (m' + 2) : Int)) * x + ((2 ^ (m' + 2 - 1) : Int) - 1) * (2 ^ (m' + 2) : Int) - 2 =
      (x * x + x) + 2 * (-(2 ^ (m' + 1) : Int) * x + ((2 ^ (m' + 2 - 1) : Int) - 1) * (2 ^ (m' + 1) : Int) - 1) := by
    rw [h2m]; ring
  rw [h1]; omega

/-- Exact non-wrap bounds `0 ≤ P_tri(m, x) < 2^(2m - 1)` for all `m ≥ 3` and `0 ≤ x < 2^m`. -/
theorem ptri_bounds {m : Nat} (hm : 3 ≤ m) {x : Int} (hx0 : 0 ≤ x) (hxm : x < (2 ^ m : Int)) :
    0 ≤ ptriVal m x ∧ ptriVal m x < (2 ^ (2 * m - 1) : Int) := by
  unfold ptriVal
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  set H : Int := (2 ^ (k + 2) : Int)
  have hH_ge4 : 4 ≤ H := by
    have : (4 : Nat) ≤ 2 ^ (k + 2) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [Nat.pow_add]
      omega
    exact Int.ofNat_le.mpr this
  have h2m : (2 ^ (k + 3) : Int) = 2 * H := pow_succ' 2 (k + 2)
  have h2m1 : (2 ^ (2 * (k + 3) - 1) : Int) = 2 * H * H := by
    have he : 2 * (k + 3) - 1 = (k + 2) + (k + 2) + 1 := by omega
    rw [he, pow_succ, pow_add]; ring
  have hsub1 : (2 ^ (k + 3 - 1) : Int) = H := rfl
  rw [h2m, hsub1, h2m1]
  have hxm' : x < 2 * H := by rw [← h2m]; exact hxm
  constructor
  · have hsq_nn : 0 ≤ (x - H) * (x - H) := mul_self_nonneg (x - H)
    have hHH : 2 * H + 2 ≤ H * H := by nlinarith
    nlinarith
  · have hneg : x * (x + 1 - 2 * H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (by omega)
    nlinarith

/-- Recursive `K2^d` Karatsuba evaluation using pure `P_tri` leaves (stride `B`, leaf width `w`). -/
def k2PtriGen (B : Int) : Nat → Nat → List Int → Int
  | 0, w, [y] => ptriVal w y
  | 0, _, _   => 0
  | d + 1, w, ys =>
    let h := 2 ^ d
    let lo := ys.take h
    let hi := ys.drop h
    let mid := List.zipWith (· + ·) lo hi
    let Bh : Int := B ^ h
    (1 - Bh) * k2PtriGen B d w lo + (Bh * Bh - Bh) * k2PtriGen B d w hi + Bh * k2PtriGen B d (w + 1) mid

/-- Constant offset `C_ptri(B, d, w)` (independent of limb values). -/
def k2PtriGenConst (B : Int) : Nat → Nat → Int
  | 0, w => ((2 ^ (w - 1) : Int) - 1) * (2 ^ w : Int) - 2
  | d + 1, w =>
    let Bh : Int := B ^ (2 ^ d)
    (1 - Bh) * k2PtriGenConst B d w + (Bh * Bh - Bh) * k2PtriGenConst B d w + Bh * k2PtriGenConst B d (w + 1)

def evalLimbs (B : Int) : List Int → Int
  | [] => 0
  | y :: rest => y + B * evalLimbs B rest

def diagLimbs (B : Int) : List Int → Int
  | [] => 0
  | y :: rest => y + (B * B) * diagLimbs B rest

def geomSum0 (B : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + B * geomSum0 B n

theorem evalLimbs_append (B : Int) (xs ys : List Int) :
    evalLimbs B (xs ++ ys) = evalLimbs B xs + B ^ xs.length * evalLimbs B ys := by
  induction xs with
  | nil => simp [evalLimbs]
  | cons x rest ih => simp only [List.cons_append, evalLimbs, List.length_cons, ih, pow_succ']; ring

theorem diagLimbs_append (B : Int) (xs ys : List Int) :
    diagLimbs B (xs ++ ys) = diagLimbs B xs + (B * B) ^ xs.length * diagLimbs B ys := by
  induction xs with
  | nil => simp [diagLimbs]
  | cons x rest ih => simp only [List.cons_append, diagLimbs, List.length_cons, ih, pow_succ']; ring

theorem evalLimbs_zipWith_add (B : Int) (xs ys : List Int) (hlen : xs.length = ys.length) :
    evalLimbs B (List.zipWith (· + ·) xs ys) = evalLimbs B xs + evalLimbs B ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [evalLimbs]
  | cons x xr ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yr => simp only [List.zipWith_cons_cons, evalLimbs, ih yr (by simpa using hlen)]; ring

theorem diagLimbs_zipWith_add (B : Int) (xs ys : List Int) (hlen : xs.length = ys.length) :
    diagLimbs B (List.zipWith (· + ·) xs ys) = diagLimbs B xs + diagLimbs B ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [diagLimbs]
  | cons x xr ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yr => simp only [List.zipWith_cons_cons, diagLimbs, ih yr (by simpa using hlen)]; ring

theorem geomSum0_add (B : Int) (a b : Nat) :
    geomSum0 B (a + b) = geomSum0 B a + B ^ a * geomSum0 B b := by
  induction a with
  | zero => simp [geomSum0]
  | succ a' ih =>
    rw [show a' + 1 + b = (a' + b) + 1 by omega, geomSum0, geomSum0, ih, pow_succ']; ring

theorem geomSum0_double (B : Int) (h : Nat) :
    geomSum0 B (2 * h) = (1 + B ^ h) * geomSum0 B h := by
  rw [show 2 * h = h + h by omega, geomSum0_add]; ring

/-- Universal closed-form `P_tri` Karatsuba identity across all depths `d ≥ 0`. -/
theorem ptri_karatsuba_universal (B : Int) (d : Nat) :
    ∀ (w : Nat) (ys : List Int), ys.length = 2 ^ d →
      k2PtriGen B d w ys =
        evalLimbs B ys * evalLimbs B ys + diagLimbs B ys
        - (2 ^ w : Int) * geomSum0 B (2 ^ d) * evalLimbs B ys
        + k2PtriGenConst B d w := by
  induction d with
  | zero =>
    intro w ys hlen
    cases ys with
    | nil => simp at hlen
    | cons y rest =>
      cases rest with
      | nil => simp only [k2PtriGen, ptriVal, evalLimbs, diagLimbs, geomSum0, k2PtriGenConst]; ring
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro w ys hlen
    let h := 2 ^ d
    let lo := ys.take h
    let hi := ys.drop h
    let mid := List.zipWith (· + ·) lo hi
    let Bh : Int := B ^ h
    have hlo_len : lo.length = h := by simp [lo, h]; rw [pow_succ'] at hlen; omega
    have hhi_len : hi.length = h := by simp [hi, h]; rw [pow_succ'] at hlen; omega
    have hmid_len : mid.length = h := by simp [mid, hlo_len, hhi_len]
    have hys_eq : ys = lo ++ hi := (List.take_append_drop h ys).symm
    have hY : evalLimbs B ys = evalLimbs B lo + Bh * evalLimbs B hi := by
      calc evalLimbs B ys = evalLimbs B (lo ++ hi) := congrArg (evalLimbs B) hys_eq
        _ = evalLimbs B lo + B ^ lo.length * evalLimbs B hi := evalLimbs_append B lo hi
        _ = evalLimbs B lo + Bh * evalLimbs B hi := by rw [hlo_len]
    have hD : diagLimbs B ys = diagLimbs B lo + (Bh * Bh) * diagLimbs B hi := by
      calc diagLimbs B ys = diagLimbs B (lo ++ hi) := congrArg (diagLimbs B) hys_eq
        _ = diagLimbs B lo + (B * B) ^ lo.length * diagLimbs B hi := diagLimbs_append B lo hi
        _ = diagLimbs B lo + (Bh * Bh) * diagLimbs B hi := by rw [hlo_len, mul_pow]
    have hYm := evalLimbs_zipWith_add B lo hi (by omega)
    have hDm := diagLimbs_zipWith_add B lo hi (by omega)
    have hS : geomSum0 B (2 ^ (d + 1)) = (1 + Bh) * geomSum0 B h := by
      rw [show 2 ^ (d + 1) = 2 * h by dsimp [h]; rw [pow_succ'], geomSum0_double]
    have h2w1 : (2 ^ (w + 1) : Int) = 2 * (2 ^ w : Int) := pow_succ' 2 w
    change (1 - Bh) * k2PtriGen B d w lo + (Bh * Bh - Bh) * k2PtriGen B d w hi + Bh * k2PtriGen B d (w + 1) mid = _
    rw [ih w lo hlo_len, ih w hi hhi_len, ih (w + 1) mid hmid_len, hY, hD, hYm, hDm, hS, h2w1]
    simp only [k2PtriGenConst]
    ring

/-- Parametric Pseudo-Mersenne `REDC(s)` exactness for any `p + c = 2^n` and `(c * inv_c) % 2^s = 1`. -/
theorem redc_pseudo_mersenne_exact {n c p s inv_c : Nat}
    (hp : p + c = 2 ^ n) (hsn : s ≤ n) (hinv : (c * inv_c) % 2 ^ s = 1) (view : Nat) :
    let u := (inv_c * (view % 2 ^ s)) % 2 ^ s
    (view + u * p) % 2 ^ s = 0 ∧ (2 ^ s * ((view + u * p) / 2 ^ s)) % p = view % p := by
  dsimp only
  let B := 2 ^ s
  let u := (inv_c * (view % B)) % B
  have h2n_mod : 2 ^ n % B = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hsn)
  have hcu : (u * c) % B = view % B := by
    have h1 : (u * c) % B = ((inv_c * (view % B)) * c) % B := by
      dsimp [u]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : (inv_c * (view % B)) * c = (c * inv_c) * (view % B) := by ring
    rw [h1, h2, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
  have hdiv0 : (view + u * p) % B = 0 := by
    have hsum : (view + u * p) + u * c = view + u * 2 ^ n := by
      rw [Nat.add_assoc, ← Nat.mul_add, hp]
    have hrhs : (view + u * 2 ^ n) % B = view % B := by
      rw [Nat.add_mod, Nat.mul_mod, h2n_mod, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    have hlhs : ((view + u * p) + u * c) % B = ((view + u * p) % B + view % B) % B := by
      rw [Nat.add_mod, hcu]
    rw [hsum] at hlhs
    have hEq : ((view + u * p) % B + view % B) % B = view % B := hlhs.symm.trans hrhs
    have hBpos : 0 < B := Nat.two_pow_pos s
    have ha : (view + u * p) % B < B := Nat.mod_lt _ hBpos
    have hb : view % B < B := Nat.mod_lt _ hBpos
    by_cases hlt : (view + u * p) % B + view % B < B
    · rw [Nat.mod_eq_of_lt hlt] at hEq; omega
    · have hsub : ((view + u * p) % B + view % B) % B = (view + u * p) % B + view % B - B := by
        have h1 : ((view + u * p) % B + view % B) % B = (((view + u * p) % B + view % B - B) + B) % B :=
          congrArg (· % B) (by omega)
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hEq; omega
  have hcong : (B * ((view + u * p) / B)) % p = view % p := by
    have hdm := Nat.div_add_mod (view + u * p) B
    rw [hdiv0, Nat.add_zero] at hdm
    rw [hdm, Nat.add_mul_mod_self_right]
  exact ⟨hdiv0, hcong⟩

/-- Exact `secp256k1` parameters (`p = 2^256 - (2^32 + 977)`, `inv977_16 = 13617`). -/
def secpC : Nat := 2 ^ 32 + 977
def inv977_16 : Nat := 13617

theorem secp_p_add_c : ECDSAAdd.p + secpC = 2 ^ 256 := by
  norm_num [ECDSAAdd.p, secpC]

theorem secp_redc16_exact (view : Nat) :
    let u := (inv977_16 * (view % 2 ^ 16)) % 2 ^ 16
    (view + u * ECDSAAdd.p) % 2 ^ 16 = 0 ∧
    (2 ^ 16 * ((view + u * ECDSAAdd.p) / 2 ^ 16)) % ECDSAAdd.p = view % ECDSAAdd.p :=
  redc_pseudo_mersenne_exact secp_p_add_c (by decide) (by decide) view

/-- Exact `C_ptri mod p` constant for `secp256k1` (`B = 2^32`, `d = 3`, `w = 32`). -/
def secpCPtri : Nat :=
  (k2PtriGenConst (2 ^ 32) 3 32 % (ECDSAAdd.p : Int)).toNat

theorem secpCPtri_lt : secpCPtri < ECDSAAdd.p := by
  unfold secpCPtri
  have hp : (0 : Int) < (ECDSAAdd.p : Int) := by norm_num [ECDSAAdd.p]
  have hlt := Int.emod_lt_of_pos (k2PtriGenConst (2 ^ 32) 3 32) hp
  have hnn := Int.emod_nonneg (k2PtriGenConst (2 ^ 32) 3 32) (ne_of_gt hp)
  omega

theorem secpCPtri_cast : ((secpCPtri : Nat) : ECDSAAdd.Fp) = ((k2PtriGenConst (2 ^ 32) 3 32 : Int) : ECDSAAdd.Fp) := by
  unfold secpCPtri
  have hp : (0 : Int) < (ECDSAAdd.p : Int) := by norm_num [ECDSAAdd.p]
  have hnn := Int.emod_nonneg (k2PtriGenConst (2 ^ 32) 3 32) (ne_of_gt hp)
  have heq : (((k2PtriGenConst (2 ^ 32) 3 32 % (ECDSAAdd.p : Int)).toNat : Nat) : Int) =
      k2PtriGenConst (2 ^ 32) 3 32 % (ECDSAAdd.p : Int) := Int.toNat_of_nonneg hnn
  rw [← Int.cast_natCast, heq]
  have hdiv := Int.mul_ediv_add_emod (k2PtriGenConst (2 ^ 32) 3 32) (ECDSAAdd.p : Int)
  have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hdiv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add] at hcast
  exact hcast

-- ============================================================================
-- SECTION 2: HELD-CARRY ADDER `addKeep` / `subKept` (`|y|-1` Tof FWD, `0` REV)
-- ============================================================================

/-- Held-carry ripple adder: `y ← (x + y + cin) mod 2^|y|`, keeping internal carries live in `carry`.
    Costs `|y| - 1` Toffolis, `0` measurements. -/
def addKeep : List Wire → List Wire → List Wire → Wire → Program
  | a :: (a' :: as), b :: (b' :: bs), c :: cs, cin =>
      majority a b cin c ++ addKeep (a' :: as) (b' :: bs) cs c ++ [CX a b, CX cin b]
  | [a], [b], _, cin => [CX a b, CX cin b]
  | _, _, _, _ => []

/-- Exact `0`-Toffoli inverse of `addKeep`: restores `y` and erases `carry` to `false` with `+1` phase.
    Costs `0` Toffolis, `|y| - 1` measurements. -/
def subKept : List Wire → List Wire → List Wire → Wire → Program
  | a :: (a' :: as), b :: (b' :: bs), c :: cs, cin =>
      [CX a b, CX cin b] ++ subKept (a' :: as) (b' :: bs) cs c ++ eraseCarry a b cin c
  | [a], [b], _, cin => [CX a b, CX cin b]
  | _, _, _, _ => []

theorem addKeep_counts (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    toffoliCount (addKeep x y carry cin) = y.length - 1 ∧
    measurementCount (addKeep x y carry cin) = 0 := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this; simp [addKeep, toffoliCount, measurementCount]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have h := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc)
      have hdef : addKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs) cin =
          majority a b cin c ++ addKeep (a' :: as') (b' :: bs') cs c ++ [CX a b, CX cin b] := rfl
      have hm1 : toffoliCount (majority a b cin c) = 1 := rfl
      have hm2 : measurementCount (majority a b cin c) = 0 := rfl
      have hc1 : toffoliCount [CX a b, CX cin b] = 0 := rfl
      have hc2 : measurementCount [CX a b, CX cin b] = 0 := rfl
      rw [hdef, toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append,
        hm1, hm2, hc1, hc2, h.1, h.2]
      simp only [List.length_cons]
      exact ⟨by omega, trivial⟩

theorem subKept_counts (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    toffoliCount (subKept x y carry cin) = 0 ∧
    measurementCount (subKept x y carry cin) = y.length - 1 := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this; simp [subKept, toffoliCount, measurementCount]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have h := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc)
      have hdef : subKept (a :: a' :: as') (b :: b' :: bs') (c :: cs) cin =
          [CX a b, CX cin b] ++ subKept (a' :: as') (b' :: bs') cs c ++ eraseCarry a b cin c := rfl
      have he1 : toffoliCount (eraseCarry a b cin c) = 0 := rfl
      have he2 : measurementCount (eraseCarry a b cin c) = 1 := rfl
      have hc1 : toffoliCount [CX a b, CX cin b] = 0 := rfl
      have hc2 : measurementCount [CX a b, CX cin b] = 0 := rfl
      rw [hdef, toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append,
        he1, he2, hc1, hc2, h.1, h.2]
      simp only [List.length_cons]
      exact ⟨trivial, by omega⟩

theorem addKeep_gateSlots_le (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    gateSlots (addKeep x y carry cin) ≤ 8 * y.length := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this; simp [addKeep, gateSlots, instructionSlots]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have h := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc)
      have hcx : gateSlots ([CX a b, CX cin b] : Program) = 2 := rfl
      simp only [addKeep, gateSlots_append, majority_gateSlots, hcx, List.length_cons] at h ⊢
      omega

theorem subKept_gateSlots_le (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    gateSlots (subKept x y carry cin) ≤ 6 * y.length := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this; simp [subKept, gateSlots, instructionSlots]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have h := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc)
      have hcx : gateSlots ([CX a b, CX cin b] : Program) = 2 := rfl
      simp only [subKept, gateSlots_append, eraseCarry_gateSlots, hcx, List.length_cons] at h ⊢
      omega

theorem addKeep_wires (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    ECDSAAdd.wires (addKeep x y carry cin) ⊆ (cin :: (x ++ y ++ carry)).toFinset := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this
      intro w hw; simp [addKeep, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      intro w hw
      simp only [addKeep, wires_append, Finset.mem_union] at hw
      rcases hw with (hw | hw) | hw
      · simp [majority, ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
      · have h := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc) hw
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto
      · simp [ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto

theorem subKept_wires (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    ECDSAAdd.wires (subKept x y carry cin) ⊆ (cin :: (x ++ y ++ carry)).toFinset := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this
      intro w hw; simp [subKept, ECDSAAdd.wires, Instr.wires] at hw ⊢; tauto
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      intro w hw
      simp only [subKept, wires_append, Finset.mem_union] at hw
      rcases hw with (hw | hw) | hw
      · simp [ECDSAAdd.wires, Instr.wires] at hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
      · have h := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc) hw
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto
      · rw [eraseCarry_wires] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto

theorem addKeep_physical (x y carry : List Wire) (cin : Wire)
    (hnd : (cin :: (x ++ y ++ carry)).Nodup)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    GatePhysical (addKeep x y carry cin) := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this
      intro i hi; simp [addKeep] at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hab, hcb]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have hmaj_nd : [a, b, cin, c].Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hsub_nd : (c :: ((a' :: as') ++ (b' :: bs') ++ cs)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      simp only [addKeep, gatePhysical_append]
      refine ⟨⟨majority_physical a b cin c hmaj_nd, ih (a' :: as') cs c hsub_nd (by simpa using hx) (by simpa using hc)⟩, ?_⟩
      intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hab, hcb]

theorem subKept_physical (x y carry : List Wire) (cin : Wire)
    (hnd : (cin :: (x ++ y ++ carry)).Nodup)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    GatePhysical (subKept x y carry cin) := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst this
      intro i hi; simp [subKept] at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hab, hcb]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have hsub_nd : (c :: ((a' :: as') ++ (b' :: bs') ++ cs)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      simp only [subKept, gatePhysical_append]
      refine ⟨⟨?_, ih (a' :: as') cs c hsub_nd (by simpa using hx) (by simpa using hc)⟩, eraseCarry_physical a b cin c⟩
      intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hab, hcb]

/-- Exact functional specification of `addKeep`: sets `y ← (x + y + cin) mod 2^|y|`, preserves phase
    and all wires outside `y ++ carry`, and returns the exact state needed by `subKept_roundtrip`. -/
theorem addKeep_correct (x y carry : List Wire) (cin : Wire)
    (hnd : (cin :: (x ++ y ++ carry)).Nodup)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length)
    (s : State) (m : List Bool) (hclean : ∀ w ∈ carry, s.basis w = false) :
    (run (addKeep x y carry cin) m s).phase = s.phase ∧
    (∀ w, w ∉ y ++ carry → (run (addKeep x y carry cin) m s).basis w = s.basis w) ∧
    regValue y (run (addKeep x y carry cin) m s).basis =
      (regValue x s.basis + regValue y s.basis + (s.basis cin).toNat) % 2 ^ y.length := by
  induction y generalizing x carry cin s m with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hne : ∀ u v : Wire, u ∈ [cin, a, b] → v ∈ [cin, a, b] → u = v → True := fun _ _ _ _ _ => trivial
    have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      have hc0 : carry = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst this hc0
      simp only [addKeep, run, writeBit]
      refine ⟨trivial, fun w hw => ?_, ?_⟩
      · have hwb : w ≠ b := by simpa using hw
        simp [Function.update, hwb]
      · simp only [regValue, List.length_singleton, pow_one, Function.update_self, Function.update_of_ne hcb, Function.update_of_ne hab]
        cases ha : s.basis a <;> cases hb : s.basis b <;> cases hci : s.basis cin <;> simp [ha, hb, hci, Bool.toNat]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have hmaj_nd : [a, b, cin, c].Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hsub_nd : (c :: ((a' :: as') ++ (b' :: bs') ++ cs)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hca : c ≠ a := by intro e; subst e; have := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hcb' : c ≠ b := by intro e; subst e; have := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hccin : c ≠ cin := by intro e; subst e; have := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have ha_not : a ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt a; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hb_not : b ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt b; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hcin_not : cin ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt cin; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hc_not : c ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt c; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hb_not_a' : b ∉ a' :: as' := by intro hm; have := hcnt b; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hc_not_a' : c ∉ a' :: as' := by intro hm; have := hcnt c; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hc_not_b' : c ∉ b' :: bs' := by intro hm; have := hcnt c; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hdef : addKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs) cin =
          majority a b cin c ++ addKeep (a' :: as') (b' :: bs') cs c ++ [CX a b, CX cin b] := rfl
      rw [hdef, run_append, run_append]
      generalize ((m.take _).take _) = m1
      generalize ((m.take _).drop _) = m2
      generalize (m.drop _) = m3
      set s1 := run (majority a b cin c) m1 s
      have hs1 : s1 = ⟨s.phase, writeBit s.basis c (carryBit (s.basis a) (s.basis b) (s.basis cin))⟩ := by
        have hm := majority_correct a b cin c hmaj_nd s m1
        rw [hclean c List.mem_cons_self, Bool.false_xor] at hm
        exact hm
      have hcl1 : ∀ w ∈ cs, s1.basis w = false := by
        intro w hw
        have hwc : w ≠ c := by intro e; subst e; have := hcnt w; have hp := List.count_pos_iff.mpr hw; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
        rw [hs1]; simp [writeBit, Function.update, hwc, hclean w (List.mem_cons_of_mem _ hw)]
      set s2 := run (addKeep (a' :: as') (b' :: bs') cs c) m2 s1
      have hs2 := ih (a' :: as') cs c hsub_nd (by simpa using hx) (by simpa using hc) s1 m2 hcl1
      -- Finally `[CX a b, CX cin b]` only flips `b`!
      have hs2_a : s2.basis a = s.basis a := (hs2.2.1 a ha_not).trans (by rw [hs1]; simp [writeBit, Function.update, hca.symm])
      have hs2_b : s2.basis b = s.basis b := (hs2.2.1 b hb_not).trans (by rw [hs1]; simp [writeBit, Function.update, hcb'.symm])
      have hs2_cin : s2.basis cin = s.basis cin := (hs2.2.1 cin hcin_not).trans (by rw [hs1]; simp [writeBit, Function.update, hccin.symm])
      have hs1_c : s1.basis c = carryBit (s.basis a) (s.basis b) (s.basis cin) := by rw [hs1]; simp [writeBit]
      have hs1_a' : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis :=
        regValue_congr _ _ _ (fun w hw => by rw [hs1]; simp [writeBit, Function.update, show w ≠ c from fun e => hc_not_a' (e ▸ hw)])
      have hs1_b' : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis :=
        regValue_congr _ _ _ (fun w hw => by rw [hs1]; simp [writeBit, Function.update, show w ≠ c from fun e => hc_not_b' (e ▸ hw)])
      have hs3_phase : (run [CX a b, CX cin b] m3 s2).phase = s2.phase := rfl
      have hs3_basis : (run [CX a b, CX cin b] m3 s2).basis =
          writeBit s2.basis b (sumBit (s.basis a) (s.basis b) (s.basis cin)) := by
        simp only [run, writeBit, Function.update_of_ne hcb, hs2_a, hs2_b, hs2_cin]
        funext w; by_cases hw : w = b
        · subst w; simp only [Function.update_self, sumBit]; cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> rfl
        · simp [Function.update, hw]
      refine ⟨hs3_phase.trans (hs2.1.trans (by rw [hs1])), fun w hw => ?_, ?_⟩
      · have hwb : w ≠ b := fun e => hw (by simp [e])
        have hwc : w ≠ c := fun e => hw (by simp [e])
        have hw_sub : w ∉ (b' :: bs') ++ cs := fun hm => hw (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
        rw [hs3_basis]; dsimp only [writeBit]
        rw [Function.update_of_ne hwb, hs2.2.1 w hw_sub, hs1]
        simp [writeBit, Function.update, hwc]
      · have hrv_b' : regValue (b' :: bs') (writeBit s2.basis b (sumBit (s.basis a) (s.basis b) (s.basis cin))) = regValue (b' :: bs') s2.basis :=
          regValue_congr _ _ _ (fun w hw => by
            have hwb : w ≠ b := fun e => hb_not (List.mem_append_left _ (e ▸ hw))
            simp [writeBit, Function.update, hwb])
        have hcons_out : regValue (b :: b' :: bs') (writeBit s2.basis b (sumBit (s.basis a) (s.basis b) (s.basis cin))) =
            (sumBit (s.basis a) (s.basis b) (s.basis cin)).toNat + 2 * regValue (b' :: bs') (writeBit s2.basis b (sumBit (s.basis a) (s.basis b) (s.basis cin))) := by
          cases sumBit (s.basis a) (s.basis b) (s.basis cin) <;> simp [regValue, writeBit]
        rw [hs3_basis, hcons_out, hrv_b', hs2.2.2, hs1_a', hs1_b', hs1_c]
        have hfa := fullAdder_bit_value (s.basis a) (s.basis b) (s.basis cin)
        have hconsA : regValue (a :: a' :: as') s.basis = (s.basis a).toNat + 2 * regValue (a' :: as') s.basis := by
          cases ha : s.basis a <;> simp [regValue, ha]
        have hconsB : regValue (b :: b' :: bs') s.basis = (s.basis b).toNat + 2 * regValue (b' :: bs') s.basis := by
          cases hb : s.basis b <;> simp [regValue, hb]
        rw [hconsA, hconsB, List.length_cons, pow_succ']
        have hsum : (s.basis a).toNat + 2 * regValue (a' :: as') s.basis +
            ((s.basis b).toNat + 2 * regValue (b' :: bs') s.basis) + (s.basis cin).toNat =
            (sumBit (s.basis a) (s.basis b) (s.basis cin)).toNat +
            2 * (regValue (a' :: as') s.basis + regValue (b' :: bs') s.basis + (carryBit (s.basis a) (s.basis b) (s.basis cin)).toNat) := by omega
        rw [hsum]
        have hbit_lt : (sumBit (s.basis a) (s.basis b) (s.basis cin)).toNat < 2 := by cases sumBit (s.basis a) (s.basis b) (s.basis cin) <;> decide
        set R := regValue (a' :: as') s.basis + regValue (b' :: bs') s.basis + (carryBit (s.basis a) (s.basis b) (s.basis cin)).toNat
        set M := 2 ^ (b' :: bs').length
        have hM : 0 < M := Nat.two_pow_pos _
        have hdiv := Nat.div_add_mod R M
        have hmod_lt := Nat.mod_lt R hM
        have heq1 : (sumBit (s.basis a) (s.basis b) (s.basis cin)).toNat + 2 * R =
            ((sumBit (s.basis a) (s.basis b) (s.basis cin)).toNat + 2 * (R % M)) + (2 * M) * (R / M) := by
          have : 2 * R = 2 * (R % M) + (2 * M) * (R / M) := by linarith [hdiv]
          omega
        have hM_eq : 2 * 2 ^ bs'.length = M := by simp [M, pow_succ']
        have h2M : 2 ^ (b :: b' :: bs').length = 2 * M := by simp [M, pow_succ']
        have hlt_2M : (sumBit (s.basis a) (s.basis b) (s.basis cin)).toNat + 2 * (R % M) < 2 * M := by
          linarith [hbit_lt, hmod_lt]
        rw [hM_eq, h2M, heq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_2M]

/-- Exact `0`-Toffoli roundtrip of `subKept`: if `s1` agrees with `run (addKeep x y carry cin) [] s0`
    on `cin :: (x ++ y ++ carry)` (where `s0` had clean `carry`), then `subKept` restores `y` to `s0.basis`,
    clears `carry` to `false`, preserves phase, and preserves all wires outside `y ++ carry` for EVERY `m`! -/
theorem subKept_roundtrip (x y carry : List Wire) (cin : Wire)
    (hnd : (cin :: (x ++ y ++ carry)).Nodup)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length)
    (s0 s1 : State) (m : List Bool)
    (hclean : ∀ w ∈ carry, s0.basis w = false)
    (hagree : ∀ w ∈ cin :: (x ++ y ++ carry), s1.basis w = (run (addKeep x y carry cin) [] s0).basis w) :
    (run (subKept x y carry cin) m s1).phase = s1.phase ∧
    (∀ w ∈ y, (run (subKept x y carry cin) m s1).basis w = s0.basis w) ∧
    (∀ w ∈ carry, (run (subKept x y carry cin) m s1).basis w = false) ∧
    (∀ w, w ∉ y ++ carry → (run (subKept x y carry cin) m s1).basis w = s1.basis w) := by
  induction y generalizing x carry cin s0 s1 m with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hab : a ≠ b := by intro e; subst e; have := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    have hcb : cin ≠ b := by intro e; subst e; have := hcnt cin; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
    cases bs with
    | nil =>
      have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      have hc0 : carry = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst this hc0
      have ha1 := hagree a (by simp)
      have hb1 := hagree b (by simp)
      have hcin1 := hagree cin (by simp)
      simp only [addKeep, run, writeBit, Function.update_of_ne hab, Function.update_of_ne hcb, Function.update_self] at ha1 hb1 hcin1
      simp only [subKept, run, writeBit]
      refine ⟨trivial, fun w hw => ?_, fun _ hw => False.elim (by simpa using hw), fun w hw => ?_⟩
      · simp only [List.mem_singleton] at hw; subst w
        simp only [Function.update_self, Function.update_of_ne hcb, ha1, hb1, hcin1]
        cases s0.basis a <;> cases s0.basis b <;> cases s0.basis cin <;> rfl
      · have hwb : w ≠ b := by simpa using hw
        simp [Function.update, hwb]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have hmaj_nd : [a, b, cin, c].Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hsub_nd : (c :: ((a' :: as') ++ (b' :: bs') ++ cs)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hca : c ≠ a := by intro e; subst e; have := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hcb' : c ≠ b := by intro e; subst e; have := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hccin : c ≠ cin := by intro e; subst e; have := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have ha_not : a ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt a; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hb_not : b ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt b; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hcin_not : cin ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt cin; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hc_not : c ∉ (b' :: bs') ++ cs := by intro hm; have := hcnt c; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hb_not_sub : b ∉ c :: ((a' :: as') ++ (b' :: bs') ++ cs) := by
        intro hm; have := hcnt b; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      -- Analyze `run (addKeep ...) [] s0` cleanly:
      set s0_mid := run (majority a b cin c) [] s0
      have hs0_mid : s0_mid = ⟨s0.phase, writeBit s0.basis c (carryBit (s0.basis a) (s0.basis b) (s0.basis cin))⟩ := by
        have hm := majority_correct a b cin c hmaj_nd s0 []
        rw [hclean c List.mem_cons_self, Bool.false_xor] at hm; exact hm
      have hcl_mid : ∀ w ∈ cs, s0_mid.basis w = false := fun w hw => by
        have hwc : w ≠ c := by intro e; subst e; have := hcnt w; have hp := List.count_pos_iff.mpr hw; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
        rw [hs0_mid]; simp [writeBit, Function.update, hwc, hclean w (List.mem_cons_of_mem _ hw)]
      set s0_rec := run (addKeep (a' :: as') (b' :: bs') cs c) [] s0_mid
      have hrec0 := addKeep_correct (a' :: as') (b' :: bs') cs c hsub_nd (by simpa using hx) (by simpa using hc) s0_mid [] hcl_mid
      have hfwd_eq : run (addKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs) cin) [] s0 =
          run [CX a b, CX cin b] [] s0_rec := by
        simp only [addKeep, run_append, List.take_nil, List.drop_nil]; rfl
      -- Now run `[CX a b, CX cin b]` on `s1` to get `t1`:
      have hdef : subKept (a :: a' :: as') (b :: b' :: bs') (c :: cs) cin =
          [CX a b, CX cin b] ++ subKept (a' :: as') (b' :: bs') cs c ++ eraseCarry a b cin c := rfl
      rw [hdef, run_append, run_append]
      generalize ((m.take _).take _) = m1
      generalize ((m.take _).drop _) = m2
      generalize (m.drop _) = m3
      set t1 := run [CX a b, CX cin b] m1 s1
      have ht1_ph : t1.phase = s1.phase := rfl
      have hs1_a : s1.basis a = s0.basis a := by
        have := hagree a (by simp); rw [hfwd_eq] at this
        simp only [run, writeBit, Function.update_of_ne hab] at this
        exact this.trans ((hrec0.2.1 a ha_not).trans (by rw [hs0_mid]; simp [writeBit, Function.update, hca.symm]))
      have hs1_cin : s1.basis cin = s0.basis cin := by
        have := hagree cin (by simp); rw [hfwd_eq] at this
        simp only [run, writeBit, Function.update_of_ne hcb] at this
        exact this.trans ((hrec0.2.1 cin hcin_not).trans (by rw [hs0_mid]; simp [writeBit, Function.update, hccin.symm]))
      have ht1_b : t1.basis b = s0.basis b := by
        have := hagree b (by simp); rw [hfwd_eq] at this
        have hrb : s0_rec.basis b = s0.basis b := (hrec0.2.1 b hb_not).trans (by rw [hs0_mid]; simp [writeBit, Function.update, hcb'.symm])
        have hra : s0_rec.basis a = s0.basis a := (hrec0.2.1 a ha_not).trans (by rw [hs0_mid]; simp [writeBit, Function.update, hca.symm])
        have hrc : s0_rec.basis cin = s0.basis cin := (hrec0.2.1 cin hcin_not).trans (by rw [hs0_mid]; simp [writeBit, Function.update, hccin.symm])
        simp only [run, writeBit, Function.update_self, Function.update_of_ne hcb, hrb, hra, hrc] at this
        simp only [t1, run, writeBit, Function.update_self, Function.update_of_ne hcb, this, hs1_a, hs1_cin]
        cases s0.basis a <;> cases s0.basis b <;> cases s0.basis cin <;> rfl
      have ht1_other : ∀ w, w ≠ b → t1.basis w = s1.basis w := fun w hw => by
        simp [t1, run, writeBit, Function.update, hw]
      -- `t1` agrees with `s0_rec` on `c :: ((a' :: as') ++ (b' :: bs') ++ cs)`!
      have ht1_agree : ∀ w ∈ c :: ((a' :: as') ++ (b' :: bs') ++ cs), t1.basis w = s0_rec.basis w := by
        intro w hw
        have hwb : w ≠ b := fun e => hb_not_sub (e ▸ hw)
        rw [ht1_other w hwb]
        have ha_w := hagree w (by simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)
        rw [hfwd_eq] at ha_w
        simpa [run, writeBit, Function.update, hwb] using ha_w
      -- Apply IH on `subKept (a' :: as') (b' :: bs') cs c`!
      set t2 := run (subKept (a' :: as') (b' :: bs') cs c) m2 t1
      have ht2 := ih (a' :: as') cs c hsub_nd (by simpa using hx) (by simpa using hc) s0_mid t1 m2 hcl_mid ht1_agree
      -- Now `eraseCarry a b cin c` on `t2`!
      have ht2_a : t2.basis a = s0.basis a := (ht2.2.2.2 a ha_not).trans ((ht1_other a hab).trans hs1_a)
      have ht2_b : t2.basis b = s0.basis b := (ht2.2.2.2 b hb_not).trans ht1_b
      have ht2_cin : t2.basis cin = s0.basis cin := (ht2.2.2.2 cin hcin_not).trans ((ht1_other cin hcb).trans hs1_cin)
      have ht2_c : t2.basis c = carryBit (s0.basis a) (s0.basis b) (s0.basis cin) := by
        have h1 := ht2.2.2.2 c hc_not
        have h2 := ht1_agree c List.mem_cons_self
        have h3 := hrec0.2.1 c hc_not
        rw [h1, h2, h3, hs0_mid]; simp [writeBit]
      have ht3 := eraseCarry_correct a b cin c hca.symm hcb'.symm hccin.symm t2 (by rw [ht2_a, ht2_b, ht2_cin, ht2_c]) m3
      rw [ht3]
      refine ⟨ht2.1.trans ht1_ph, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hw'
        · simp [writeBit, Function.update, hcb'.symm, ht2_b]
        · have hwc : w ≠ c := fun e => hc_not (List.mem_append_left _ (e ▸ hw'))
          have h1 := ht2.2.1 w hw'
          dsimp only [writeBit]; rw [Function.update_of_ne hwc, h1, hs0_mid]
          simp [writeBit, Function.update, hwc]
      · rcases List.mem_cons.mp hw with rfl | hw'
        · simp [writeBit]
        · have hwc : w ≠ c := fun e => hc_not (List.mem_append_right _ (e ▸ hw'))
          dsimp only [writeBit]; rw [Function.update_of_ne hwc, ht2.2.2.1 w hw']
      · have hwb : w ≠ b := fun e => hw (by simp [e])
        have hwc : w ≠ c := fun e => hw (by simp [e])
        have hw_sub : w ∉ (b' :: bs') ++ cs := fun hm => hw (by simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
        dsimp only [writeBit]; rw [Function.update_of_ne hwc, ht2.2.2.2 w hw_sub, ht1_other w hwb]

attribute [local irreducible] addKeep subKept

-- ============================================================================
-- SECTION 3: FULLY-HELD `P_tri` LEAF (`(m-1)*(m-2)/2` Tof FWD, `0` Tof REV)
-- ============================================================================

/-- Row 0 (0-Toffoli Clifford): writes `prodAct[0..m-2] ← (if x[0] then x[1..m-1] else ~x[1..m-1])`. -/
def ptriRow0 (x0 : Wire) : List Wire → List Wire → Program
  | x :: xs, p :: ps => [CX x p, X p, CX x0 p] ++ ptriRow0 x0 xs ps
  | _, _ => []

/-- Controlled complement `acc[j] ← acc[j] ^ !xi` (`0` Toffolis). -/
def ctrlNotOnZero (xi : Wire) : List Wire → Program
  | [] => []
  | w :: ws => [X w, CX xi w] ++ ctrlNotOnZero xi ws

/-- Exact reverse of `ctrlNotOnZero`. -/
def ctrlNotOnZeroRev (xi : Wire) : List Wire → Program
  | [] => []
  | w :: ws => ctrlNotOnZeroRev xi ws ++ [CX xi w, X w]

/-- Forward held-carry triangular row: `acc` (`k+1` bits, top bit `0`), `op` (`k` bits), `cars` (`k` clean wires).
    Costs `k` Toffolis, `0` measurements. -/
def ptriRowKeep (xi zpad : Wire) (op acc cars : List Wire) : Program :=
  ctrlNotOnZero xi (acc.take op.length) ++
  addKeep (op ++ [zpad]) acc cars xi ++
  ctrlNotOnZero xi acc

/-- Exact `0`-Toffoli inverse of `ptriRowKeep`. Costs `0` Toffolis, `k` measurements. -/
def ptriRowUnkeep (xi zpad : Wire) (op acc cars : List Wire) : Program :=
  ctrlNotOnZeroRev xi acc ++
  subKept (op ++ [zpad]) acc cars xi ++
  ctrlNotOnZeroRev xi (acc.take op.length)

/-- Recursive held-carry rows `i, i+1, ..., m-2` for `ptriLeafFwd` (starting at `rowIdx = 1`).
    Consumes `∑_{r=i}^{m-2} (m - 1 - r)` wires from `hold`. -/
def ptriRowsFwd (zpad : Wire) (x prodAct : List Wire) : Nat → List Wire → Program
  | i, hold =>
    if h : i + 1 < x.length then
      let k := x.length - 1 - i
      let xi := x[i]'(by omega)
      let op := x.drop (i + 1)
      let acc := (prodAct.drop (2 * i)).take (k + 1)
      let cars := hold.take k
      ptriRowKeep xi zpad op acc cars ++ ptriRowsFwd zpad x prodAct (i + 1) (hold.drop k)
    else []
termination_by i => x.length - i

/-- Exact `0`-Toffoli reverse of `ptriRowsFwd`. -/
def ptriRowsRev (zpad : Wire) (x prodAct : List Wire) : Nat → List Wire → Program
  | i, hold =>
    if h : i + 1 < x.length then
      let k := x.length - 1 - i
      let xi := x[i]'(by omega)
      let op := x.drop (i + 1)
      let acc := (prodAct.drop (2 * i)).take (k + 1)
      let cars := hold.take k
      ptriRowsRev zpad x prodAct (i + 1) (hold.drop k) ++ ptriRowUnkeep xi zpad op acc cars
    else []
termination_by i => x.length - i

/-- Full `P_tri` held-carry leaf forward: `x` (`m ≥ 3`), `prodAct` (`2m-2`), `hold` (`(m-1)(m-2)/2`), `zpad`.
    Computes exact `2 * regValue prodAct = ptriVal m (regValue x)` in `(m-1)*(m-2)/2` Toffolis, `0` measurements. -/
def ptriLeafFwd (zpad : Wire) (x prodAct hold : List Wire) : Program :=
  match x with
  | [] => []
  | x0 :: xs => ptriRow0 x0 xs (prodAct.take xs.length) ++ ptriRowsFwd zpad (x0 :: xs) prodAct 1 hold

/-- Exact `0`-Toffoli inverse of `ptriLeafFwd`. -/
def ptriLeafRev (zpad : Wire) (x prodAct hold : List Wire) : Program :=
  match x with
  | [] => []
  | x0 :: xs => ptriRowsRev zpad (x0 :: xs) prodAct 1 hold ++ ptriRow0 x0 xs (prodAct.take xs.length)

-- Helper: `ctrlNotOnZero` properties
private theorem ctrlNotOnZero_counts (xi : Wire) (ws : List Wire) :
    toffoliCount (ctrlNotOnZero xi ws) = 0 ∧ measurementCount (ctrlNotOnZero xi ws) = 0 ∧
    gateSlots (ctrlNotOnZero xi ws) = 2 * ws.length := by
  induction ws with
  | nil => simp [ctrlNotOnZero, toffoliCount, measurementCount, gateSlots]
  | cons w ws ih =>
    have hdef : ctrlNotOnZero xi (w :: ws) = [X w, CX xi w] ++ ctrlNotOnZero xi ws := rfl
    have h1 : toffoliCount [X w, CX xi w] = 0 := rfl
    have h2 : measurementCount [X w, CX xi w] = 0 := rfl
    have h3 : gateSlots [X w, CX xi w] = 2 := rfl
    rw [hdef, toffoliCount_append, measurementCount_append, gateSlots_append, h1, h2, h3, ih.1, ih.2.1, ih.2.2]
    simp only [List.length_cons]
    exact ⟨trivial, trivial, by omega⟩

private theorem ctrlNotOnZeroRev_counts (xi : Wire) (ws : List Wire) :
    toffoliCount (ctrlNotOnZeroRev xi ws) = 0 ∧ measurementCount (ctrlNotOnZeroRev xi ws) = 0 ∧
    gateSlots (ctrlNotOnZeroRev xi ws) = 2 * ws.length := by
  induction ws with
  | nil => simp [ctrlNotOnZeroRev, toffoliCount, measurementCount, gateSlots]
  | cons w ws ih =>
    have hdef : ctrlNotOnZeroRev xi (w :: ws) = ctrlNotOnZeroRev xi ws ++ [CX xi w, X w] := rfl
    have h1 : toffoliCount [CX xi w, X w] = 0 := rfl
    have h2 : measurementCount [CX xi w, X w] = 0 := rfl
    have h3 : gateSlots [CX xi w, X w] = 2 := rfl
    rw [hdef, toffoliCount_append, measurementCount_append, gateSlots_append, h1, h2, h3, ih.1, ih.2.1, ih.2.2]
    simp only [List.length_cons]
    exact ⟨trivial, trivial, by omega⟩

private theorem ctrlNotOnZero_wires (xi : Wire) (ws : List Wire) :
    ECDSAAdd.wires (ctrlNotOnZero xi ws) ⊆ (xi :: ws).toFinset := by
  induction ws with
  | nil => intro w hw; simp [ctrlNotOnZero, ECDSAAdd.wires] at hw
  | cons a ws ih =>
    intro w hw
    have hdef : ctrlNotOnZero xi (a :: ws) = [X a, CX xi a] ++ ctrlNotOnZero xi ws := rfl
    rw [hdef, wires_append] at hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · simp [ECDSAAdd.wires, Instr.wires] at hw1
      simp only [List.mem_toFinset, List.mem_cons]; tauto
    · have h := ih hw2; simp only [List.mem_toFinset, List.mem_cons] at h ⊢; tauto

private theorem ctrlNotOnZeroRev_wires (xi : Wire) (ws : List Wire) :
    ECDSAAdd.wires (ctrlNotOnZeroRev xi ws) ⊆ (xi :: ws).toFinset := by
  induction ws with
  | nil => intro w hw; simp [ctrlNotOnZeroRev, ECDSAAdd.wires] at hw
  | cons a ws ih =>
    intro w hw
    have hdef : ctrlNotOnZeroRev xi (a :: ws) = ctrlNotOnZeroRev xi ws ++ [CX xi a, X a] := rfl
    rw [hdef, wires_append] at hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · have h := ih hw1; simp only [List.mem_toFinset, List.mem_cons] at h ⊢; tauto
    · simp [ECDSAAdd.wires, Instr.wires] at hw2
      simp only [List.mem_toFinset, List.mem_cons]; tauto

private theorem ctrlNotOnZero_physical (xi : Wire) (ws : List Wire) (h : xi ∉ ws) :
    GatePhysical (ctrlNotOnZero xi ws) := by
  induction ws with
  | nil => intro i hi; cases hi
  | cons a ws ih =>
    have hxa : xi ≠ a := fun e => h (by simp [e])
    have hws : xi ∉ ws := fun hm => h (List.mem_cons_of_mem _ hm)
    have hdef : ctrlNotOnZero xi (a :: ws) = [X a, CX xi a] ++ ctrlNotOnZero xi ws := rfl
    rw [hdef, gatePhysical_append]
    refine ⟨?_, ih hws⟩
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hxa]

private theorem ctrlNotOnZeroRev_physical (xi : Wire) (ws : List Wire) (h : xi ∉ ws) :
    GatePhysical (ctrlNotOnZeroRev xi ws) := by
  induction ws with
  | nil => intro i hi; cases hi
  | cons a ws ih =>
    have hxa : xi ≠ a := fun e => h (by simp [e])
    have hws : xi ∉ ws := fun hm => h (List.mem_cons_of_mem _ hm)
    have hdef : ctrlNotOnZeroRev xi (a :: ws) = ctrlNotOnZeroRev xi ws ++ [CX xi a, X a] := rfl
    rw [hdef, gatePhysical_append]
    refine ⟨ih hws, ?_⟩
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hxa]

private theorem ctrlNotOnZero_run (xi : Wire) (ws : List Wire) (hnd : (xi :: ws).Nodup) (s : State) (m : List Bool) :
    run (ctrlNotOnZero xi ws) m s =
      ⟨s.phase, fun w => if w ∈ ws then s.basis w ^^ (!s.basis xi) else s.basis w⟩ := by
  induction ws generalizing s m with
  | nil => simp [ctrlNotOnZero, run]
  | cons a ws ih =>
    have hxa : xi ≠ a := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    have hnd' : (xi :: ws).Nodup := by
      have := List.nodup_cons.mp hnd
      exact List.nodup_cons.mpr ⟨fun hm => this.1 (List.mem_cons_of_mem _ hm), (List.nodup_cons.mp this.2).2⟩
    have ha_not : a ∉ ws := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hdef : ctrlNotOnZero xi (a :: ws) = [X a, CX xi a] ++ ctrlNotOnZero xi ws := rfl
    rw [hdef, run_append]
    generalize m.take _ = m1; generalize m.drop _ = m2
    set s1 := run [X a, CX xi a] m1 s
    have hs1 : s1 = ⟨s.phase, writeBit s.basis a (s.basis a ^^ (!s.basis xi))⟩ := by
      simp only [s1, run, writeBit, Function.update_of_ne hxa]
      apply congrArg (State.mk s.phase); funext w
      by_cases hw : w = a
      · subst w; simp only [Function.update_self]; cases s.basis a <;> cases s.basis xi <;> rfl
      · simp [Function.update, hw]
    rw [ih hnd' s1 m2, hs1]
    apply congrArg (State.mk s.phase); funext w
    have hxi1 : writeBit s.basis a (s.basis a ^^ !s.basis xi) xi = s.basis xi := by simp [writeBit, Function.update, hxa]
    by_cases hw : w = a
    · subst w; simp [ha_not, writeBit]
    · by_cases hwm : w ∈ ws
      · simp only [hwm, ↓reduceIte, List.mem_cons, or_true]
        rw [hxi1]; simp [writeBit, Function.update_of_ne hw]
      · simp [hw, hwm, writeBit, Function.update_of_ne hw]

private theorem ctrlNotOnZeroRev_run (xi : Wire) (ws : List Wire) (hnd : (xi :: ws).Nodup) (s : State) (m : List Bool) :
    run (ctrlNotOnZeroRev xi ws) m s =
      ⟨s.phase, fun w => if w ∈ ws then s.basis w ^^ (!s.basis xi) else s.basis w⟩ := by
  induction ws generalizing s m with
  | nil => simp [ctrlNotOnZeroRev, run]
  | cons a ws ih =>
    have hxa : xi ≠ a := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    have hnd' : (xi :: ws).Nodup := by
      have := List.nodup_cons.mp hnd
      exact List.nodup_cons.mpr ⟨fun hm => this.1 (List.mem_cons_of_mem _ hm), (List.nodup_cons.mp this.2).2⟩
    have ha_not : a ∉ ws := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hxi_not : xi ∉ ws := fun hm => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hm)
    have hdef : ctrlNotOnZeroRev xi (a :: ws) = ctrlNotOnZeroRev xi ws ++ [CX xi a, X a] := rfl
    rw [hdef, run_append, ih hnd' s _]
    simp only [run, writeBit]
    apply congrArg (State.mk s.phase); funext w
    by_cases hw : w = a
    · subst w; simp only [Function.update_self, Function.update_of_ne hxa, hxi_not, ha_not, List.mem_cons, true_or, ↓reduceIte]
      cases s.basis a <;> cases s.basis xi <;> rfl
    · by_cases hwm : w ∈ ws <;> simp [hw, hwm, Function.update]

private theorem ptriRow0_counts (x0 : Wire) (xs ps : List Wire) (hl : xs.length = ps.length) :
    toffoliCount (ptriRow0 x0 xs ps) = 0 ∧ measurementCount (ptriRow0 x0 xs ps) = 0 ∧
    gateSlots (ptriRow0 x0 xs ps) = 3 * xs.length := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp [ptriRow0, toffoliCount, measurementCount, gateSlots] at hl ⊢
  | cons x xs ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have h := ih ps (by simpa using hl)
      have hdef : ptriRow0 x0 (x :: xs) (p :: ps) = [CX x p, X p, CX x0 p] ++ ptriRow0 x0 xs ps := rfl
      have h1 : toffoliCount [CX x p, X p, CX x0 p] = 0 := rfl
      have h2 : measurementCount [CX x p, X p, CX x0 p] = 0 := rfl
      have h3 : gateSlots [CX x p, X p, CX x0 p] = 3 := rfl
      rw [hdef, toffoliCount_append, measurementCount_append, gateSlots_append, h1, h2, h3, h.1, h.2.1, h.2.2]
      simp only [List.length_cons]
      exact ⟨trivial, trivial, by omega⟩

private theorem ptriRow0_wires (x0 : Wire) (xs ps : List Wire) :
    ECDSAAdd.wires (ptriRow0 x0 xs ps) ⊆ (x0 :: (xs ++ ps)).toFinset := by
  induction xs generalizing ps with
  | nil => intro w hw; simp [ptriRow0, ECDSAAdd.wires] at hw
  | cons x xs ih =>
    cases ps with
    | nil => intro w hw; simp [ptriRow0, ECDSAAdd.wires] at hw
    | cons p ps =>
      intro w hw
      have hdef : ptriRow0 x0 (x :: xs) (p :: ps) = [CX x p, X p, CX x0 p] ++ ptriRow0 x0 xs ps := rfl
      rw [hdef, wires_append] at hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · simp [ECDSAAdd.wires, Instr.wires] at hw1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
      · have h := ih ps hw2; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto

private theorem ptriRow0_physical (x0 : Wire) (xs ps : List Wire) (hnd : (x0 :: (xs ++ ps)).Nodup) :
    GatePhysical (ptriRow0 x0 xs ps) := by
  induction xs generalizing ps with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    cases ps with
    | nil => intro i hi; cases hi
    | cons p ps =>
      have hcnt := List.nodup_iff_count.mp hnd
      have hxp : x ≠ p := by intro e; subst e; have := hcnt x; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hx0p : x0 ≠ p := by intro e; subst e; have := hcnt x0; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hsub : (x0 :: (xs ++ ps)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hdef : ptriRow0 x0 (x :: xs) (p :: ps) = [CX x p, X p, CX x0 p] ++ ptriRow0 x0 xs ps := rfl
      rw [hdef, gatePhysical_append]
      refine ⟨?_, ih ps hsub⟩
      intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [RecordedQuantum.PhysicalInstr, ProperGate, hxp, hx0p]

private theorem ptriRow0_run (x0 : Wire) (xs ps : List Wire) (hl : xs.length = ps.length)
    (hnd : (x0 :: (xs ++ ps)).Nodup) (s : State) (m : List Bool) :
    (run (ptriRow0 x0 xs ps) m s).phase = s.phase ∧
    (∀ w, w ∉ ps → (run (ptriRow0 x0 xs ps) m s).basis w = s.basis w) ∧
    (∀ (j : Nat) (hj : j < ps.length),
      (run (ptriRow0 x0 xs ps) m s).basis ps[j] =
        (s.basis ps[j] ^^ (s.basis (xs[j]'(by omega)) ^^ (!s.basis x0)))) := by
  induction xs generalizing ps s m with
  | nil =>
    cases ps with
    | nil => exact ⟨rfl, fun _ _ => rfl, fun _ hj => by simp at hj⟩
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have hcnt := List.nodup_iff_count.mp hnd
      have hxp : x ≠ p := by intro e; subst e; have := hcnt x; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hx0p : x0 ≠ p := by intro e; subst e; have := hcnt x0; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hp_not_ps : p ∉ ps := by intro hm; have := hcnt p; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hp_not_xs : p ∉ xs := by intro hm; have := hcnt p; have hp := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
      have hsub : (x0 :: (xs ++ ps)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hdef : ptriRow0 x0 (x :: xs) (p :: ps) = [CX x p, X p, CX x0 p] ++ ptriRow0 x0 xs ps := rfl
      rw [hdef, run_append]
      generalize m.take _ = m1; generalize m.drop _ = m2
      set s1 := run [CX x p, X p, CX x0 p] m1 s
      have hs1 : s1 = ⟨s.phase, writeBit s.basis p (s.basis p ^^ (s.basis x ^^ !s.basis x0))⟩ := by
        simp only [s1, run, writeBit, Function.update_of_ne hxp, Function.update_of_ne hx0p]
        apply congrArg (State.mk s.phase); funext w
        by_cases hw : w = p
        · subst w; simp only [Function.update_self]; cases s.basis p <;> cases s.basis x <;> cases s.basis x0 <;> rfl
        · simp [Function.update, hw]
      have hlen' : xs.length = ps.length := by simpa using hl
      have hrec := ih ps hlen' hsub s1 m2
      refine ⟨hrec.1.trans (by rw [hs1]), fun w hw => ?_, fun j hj => ?_⟩
      · have hwp : w ≠ p := fun e => hw (by simp [e])
        have hwps : w ∉ ps := fun hm => hw (List.mem_cons_of_mem _ hm)
        rw [hrec.2.1 w hwps, hs1]; simp [writeBit, Function.update, hwp]
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [hrec.2.1 p hp_not_ps, hs1]; simp [writeBit]
        | succ j' =>
          simp only [List.getElem_cons_succ]
          have hj' : j' < ps.length := by simpa using hj
          have h1 := hrec.2.2 j' hj'
          have hne1 : ps[j'] ≠ p := fun e => hp_not_ps (e ▸ List.getElem_mem _)
          have hne2 : xs[j']'(by omega) ≠ p := fun e => hp_not_xs (e ▸ List.getElem_mem _)
          rw [h1, hs1]; simp [writeBit, Function.update, hne1, hne2, hx0p]

/-- Exact triangular row algebraic step: adding Row `i` (`1 ≤ i ≤ m - 2`) to `prod` updates the
    total value `2 * regValue prodAct` by the exact `P_tri` row increment! -/
def ptriRowDelta (m i x : Nat) : Int :=
  let k := m - 1 - i
  let xi := (x / 2 ^ i) % 2
  let v : Int := ((x / 2 ^ (i + 1) : Nat) : Int)
  (2 ^ (2 * i + 1) : Int) * (if xi = 1 then v + 1 else (2 ^ k : Int) - v)

/-- Cumulative value of `P_tri` after Row 0 + Rows `1 .. r` (`0 ≤ r ≤ m - 2`). -/
def ptriPrefix (m x : Nat) : Nat → Int
  | 0 =>
    let v0 : Int := ((x / 2 : Nat) : Int)
    2 * (if x % 2 = 1 then v0 else (2 ^ (m - 1) : Int) - 1 - v0)
  | r + 1 => ptriPrefix m x r + ptriRowDelta m (r + 1) x

/-- Exact identity: `ptriPrefix m x (m - 2) = ptriVal m x` for all `m ≥ 3` and `x < 2^m`! -/
theorem ptriPrefix_eq_ptriVal (m : Nat) (hm : 3 ≤ m) :
    ∀ x, x < 2 ^ m → ptriPrefix m x (m - 2) = ptriVal m (x : Int) := by
  -- Prove by induction on `m` (splitting `x = b0 + 2 * x'` with `x' < 2^(m-1)`)!
  induction m with
  | zero => omega
  | succ m' ih =>
    intro x hx
    by_cases hm3 : m' = 2
    · subst hm3
      -- Base case `m = 3`, `x < 8`: 8 cases checked instantly!
      have hx8 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
      rcases hx8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hm'_ge3 : 3 ≤ m' := by omega
      set b0 := x % 2
      set x' := x / 2
      have hx' : x' < 2 ^ m' := by rw [pow_succ'] at hx; omega
      have hxb : x = b0 + 2 * x' := by omega
      -- Key shift relation: for `r ≥ 1`, `ptriRowDelta (m'+1) r x = 4 * ptriRowDelta m' (r-1) x'` (for `r ≥ 2`)!
      have hdelta_shift (r : Nat) (hr : 1 ≤ r) :
          ptriRowDelta (m' + 1) (r + 1) x = 4 * ptriRowDelta m' r x' := by
        unfold ptriRowDelta
        have hk : m' + 1 - 1 - (r + 1) = m' - 1 - r := by omega
        have hd1 : x / 2 ^ (r + 1) = x' / 2 ^ r := by
          rw [pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm]
        have hd2 : x / 2 ^ (r + 1 + 1) = x' / 2 ^ (r + 1) := by
          rw [show r + 1 + 1 = (r + 1) + 1 by omega, pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm]
        have hp : (2 ^ (2 * (r + 1) + 1) : Int) = 4 * (2 ^ (2 * r + 1) : Int) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]; ring
        rw [hk, hd1, hd2, hp, Int.mul_assoc]
      -- By induction on `t`, `ptriPrefix (m'+1) x (t+1) - 4 * ptriPrefix m' x' t` is independent of `t`!
      have hpref_shift : ∀ t,
          ptriPrefix (m' + 1) x (t + 1) - 4 * ptriPrefix m' x' t =
          ptriPrefix (m' + 1) x 1 - 4 * ptriPrefix m' x' 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih_t =>
          change (ptriPrefix (m' + 1) x (t + 1) + ptriRowDelta (m' + 1) (t + 2) x) -
              4 * (ptriPrefix m' x' t + ptriRowDelta m' (t + 1) x') = _
          rw [hdelta_shift (t + 1) (by omega)]; linarith
      have hstep := hpref_shift (m' - 2)
      rw [show m' - 2 + 1 = m' + 1 - 2 by omega, ih hm'_ge3 x' hx'] at hstep
      -- Evaluate `ptriPrefix (m'+1) x 1 - 4 * ptriPrefix m' x' 0`:
      -- Notice `x' = b1 + 2 * x''`! Split on `(b0, b1) ∈ {0,1}²`!
      have hbase : ptriPrefix (m' + 1) x 1 - 4 * ptriPrefix m' x' 0 =
          ptriVal (m' + 1) (x : Int) - 4 * ptriVal m' (x' : Int) := by
        simp only [ptriPrefix, ptriRowDelta, ptriVal]
        have h2m' : (2 ^ (m' + 1) : Int) = 2 * (2 ^ m' : Int) := pow_succ' 2 m'
        have h2m'1 : (2 ^ m' : Int) = 2 * (2 ^ (m' - 1) : Int) := by
          conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ']
        have h2m'2 : (2 ^ (m' - 1) : Int) = 2 * (2 ^ (m' - 2) : Int) := by
          conv_lhs => rw [show m' - 1 = (m' - 2) + 1 by omega, pow_succ']
        have hx'_eq : x / 2 = x' := rfl
        have hdiv4 : x / 4 = x' / 2 := by rw [show (4 : Nat) = 2 * 2 by rfl, ← Nat.div_div_eq_div_mul]
        have hx'div : x' = x' % 2 + 2 * (x' / 2) := by omega
        have hb0_cases : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hb1_cases : x' % 2 = 0 ∨ x' % 2 = 1 := by omega
        have h21 : (2 : Nat) ^ 1 = 2 := rfl
        have h22 : (2 : Nat) ^ (1 + 1) = 4 := rfl
        have h23 : (2 : Int) ^ (2 * 1 + 1) = 8 := rfl
        have hsub1 : m' + 1 - 1 = m' := by omega
        have hsub2 : m' + 1 - 1 - 1 = m' - 1 := by omega
        simp only [h21, h22, h23, Nat.reducePow, hsub1, hsub2, hx'_eq, hdiv4]
        rcases hb0_cases with hb0 | hb0 <;> rcases hb1_cases with hb1 | hb1
        all_goals
          simp only [hb0, hb1, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
          have hxi : (x : Int) = (b0 : Int) + 2 * (x' : Int) := by exact_mod_cast hxb
          have hx'i : (x' : Int) = (x' % 2 : Nat) + 2 * ((x' / 2 : Nat) : Int) := by exact_mod_cast hx'div
          have hb0_val : (b0 : Int) = (x % 2 : Nat) := rfl
          rw [hxi, hb0_val, hb0, hx'i, hb1, h2m', h2m'1]
          push_cast; ring
      linarith

/-- Non-negative bound for `ptriPrefix`: `0 ≤ ptriPrefix m x r < 2^(m + 1 + r)` for all `r ≤ m - 2`. -/
theorem ptriPrefix_bounds (m : Nat) (hm : 3 ≤ m) (x : Nat) (hx : x < 2 ^ m) :
    ∀ r ≤ m - 2, 0 ≤ ptriPrefix m x r ∧ ptriPrefix m x r < (2 ^ (m + 1 + r) : Int) ∧ ptriPrefix m x r % 2 = 0 := by
  intro r hr
  induction r with
  | zero =>
    unfold ptriPrefix
    have hv : x / 2 < 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      exact Nat.div_lt_of_lt_mul (by rw [← h2m]; exact hx)
    have hvi : ((x / 2 : Nat) : Int) < (2 ^ (m - 1) : Int) := by exact_mod_cast hv
    have h2pos0 : (1 : Int) ≤ (2 ^ (m - 1) : Int) := by exact_mod_cast Nat.one_le_pow (m - 1) 2 (by decide)
    have hpow : (2 ^ (m + 1 + 0) : Int) = 4 * (2 ^ (m - 1) : Int) := by
      rw [show m + 1 + 0 = (m - 1) + 2 by omega, pow_add]; ring
    rw [hpow]
    dsimp only
    split_ifs <;> exact ⟨by omega, by omega, by omega⟩
  | succ r ih =>
    have hprev := ih (by omega)
    unfold ptriPrefix ptriRowDelta
    set k := m - 1 - (r + 1)
    have hv : x / 2 ^ (r + 1 + 1) < 2 ^ k := by
      have h2m : 2 ^ m = 2 ^ (r + 1 + 1) * 2 ^ k := by rw [← pow_add]; congr 1; omega
      exact Nat.div_lt_of_lt_mul (by rw [← h2m]; exact hx)
    have hvi : ((x / 2 ^ (r + 1 + 1) : Nat) : Int) < (2 ^ k : Int) := by exact_mod_cast hv
    have h2k_pos : (1 : Int) ≤ (2 ^ k : Int) := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
    have hmul : (2 ^ (2 * (r + 1) + 1) : Int) * (2 ^ k : Int) = (2 ^ (m + 1 + r) : Int) := by
      rw [← pow_add]; congr 1; omega
    have hmul2 : (2 ^ (m + 1 + (r + 1)) : Int) = 2 * (2 ^ (m + 1 + r) : Int) := by
      rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega, pow_succ']
    have h2pos : (0 : Int) < (2 ^ (2 * (r + 1) + 1) : Int) := by positivity
    have h2even : (2 ^ (2 * (r + 1) + 1) : Int) % 2 = 0 := by
      rw [pow_succ']; omega
    have hstep_nn : 0 ≤ (2 ^ (2 * (r + 1) + 1) : Int) *
        (if (x / 2 ^ (r + 1)) % 2 = 1 then ((x / 2 ^ (r + 1 + 1) : Nat) : Int) + 1
         else (2 ^ k : Int) - ((x / 2 ^ (r + 1 + 1) : Nat) : Int)) := by
      apply mul_nonneg (le_of_lt h2pos)
      split_ifs <;> linarith [Int.natCast_nonneg (x / 2 ^ (r + 1 + 1))]
    have hstep_le : (2 ^ (2 * (r + 1) + 1) : Int) *
        (if (x / 2 ^ (r + 1)) % 2 = 1 then ((x / 2 ^ (r + 1 + 1) : Nat) : Int) + 1
         else (2 ^ k : Int) - ((x / 2 ^ (r + 1 + 1) : Nat) : Int)) ≤ (2 ^ (m + 1 + r) : Int) := by
      rw [← hmul]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt h2pos)
      split_ifs <;> linarith [Int.natCast_nonneg (x / 2 ^ (r + 1 + 1))]
    dsimp only
    refine ⟨by linarith [hprev.1, hstep_nn], by rw [hmul2]; linarith [hprev.2.1, hstep_le], ?_⟩
    have hm2 : ((2 ^ (2 * (r + 1) + 1) : Int) *
        (if (x / 2 ^ (r + 1)) % 2 = 1 then ((x / 2 ^ (r + 1 + 1) : Nat) : Int) + 1
         else (2 ^ k : Int) - ((x / 2 ^ (r + 1 + 1) : Nat) : Int))) % 2 = 0 := by
      rw [Int.mul_emod, h2even, zero_mul, Int.zero_emod]
    rw [Int.add_emod, hprev.2.2, hm2]; rfl

-- Exact Toffoli / measurement / gateSlots / wires / physical counts for `ptriLeafFwd` & `ptriLeafRev`:
private def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => n + triSum n

private theorem triSum_eq (n : Nat) : 2 * triSum n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [triSum, Nat.mul_add, Nat.add_sub_cancel]
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [Nat.add_sub_cancel] at ih
      nlinarith

private theorem ptriRowsFwd_counts (zpad : Wire) (x prodAct : List Wire) :
    ∀ i hold, x.length ≤ prodAct.length / 2 + 1 →
      triSum (x.length - i) ≤ hold.length →
      toffoliCount (ptriRowsFwd zpad x prodAct i hold) = triSum (x.length - i) ∧
      measurementCount (ptriRowsFwd zpad x prodAct i hold) = 0 := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero =>
    intro hold _ _
    unfold ptriRowsFwd; rw [dif_neg (by omega)]; exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro hold hpa hho
    unfold ptriRowsFwd
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hlen_op : (x.drop (i + 1) ++ [zpad]).length = k + 1 := by simp [k]; omega
      have hlen_acc : ((prodAct.drop (2 * i)).take (k + 1)).length = k + 1 := by simp [k]; omega
      have hlen_car : (hold.take k).length + 1 = k + 1 := by
        have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
        simp; omega
      have hrow := addKeep_counts (x.drop (i + 1) ++ [zpad]) ((prodAct.drop (2 * i)).take (k + 1)) (hold.take k) (x[i]'(by omega))
        (by omega) (by omega)
      have hc1 := ctrlNotOnZero_counts (x[i]'(by omega)) (((prodAct.drop (2 * i)).take (k + 1)).take (x.drop (i + 1)).length)
      have hc2 := ctrlNotOnZero_counts (x[i]'(by omega)) ((prodAct.drop (2 * i)).take (k + 1))
      have hrec := ih (i + 1) (by omega) (hold.drop k) hpa (by
        have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
        rw [hd]; simp; omega)
      simp only [ptriRowKeep, toffoliCount_append, measurementCount_append, hc1.1, hc1.2.1, hc2.1, hc2.2.1,
        hrow.1, hrow.2, hrec.1, hrec.2, hlen_acc]
      have htri : triSum (d + 1) = k + triSum d := by rw [hd]; rfl
      rw [htri]; exact ⟨by omega, trivial⟩
    · rw [dif_neg h]
      have hd0 : d = 0 := by omega
      subst hd0; exact ⟨rfl, rfl⟩

private theorem ptriRowsRev_counts (zpad : Wire) (x prodAct : List Wire) :
    ∀ i hold, x.length ≤ prodAct.length / 2 + 1 →
      triSum (x.length - i) ≤ hold.length →
      toffoliCount (ptriRowsRev zpad x prodAct i hold) = 0 ∧
      measurementCount (ptriRowsRev zpad x prodAct i hold) = triSum (x.length - i) := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero =>
    intro hold _ _
    unfold ptriRowsRev; rw [dif_neg (by omega)]; exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro hold hpa hho
    unfold ptriRowsRev
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hlen_op : (x.drop (i + 1) ++ [zpad]).length = k + 1 := by simp [k]; omega
      have hlen_acc : ((prodAct.drop (2 * i)).take (k + 1)).length = k + 1 := by simp [k]; omega
      have hlen_car : (hold.take k).length + 1 = k + 1 := by
        have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
        simp; omega
      have hrow := subKept_counts (x.drop (i + 1) ++ [zpad]) ((prodAct.drop (2 * i)).take (k + 1)) (hold.take k) (x[i]'(by omega))
        (by omega) (by omega)
      have hc1 := ctrlNotOnZeroRev_counts (x[i]'(by omega)) (((prodAct.drop (2 * i)).take (k + 1)).take (x.drop (i + 1)).length)
      have hc2 := ctrlNotOnZeroRev_counts (x[i]'(by omega)) ((prodAct.drop (2 * i)).take (k + 1))
      have hrec := ih (i + 1) (by omega) (hold.drop k) hpa (by
        have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
        rw [hd]; simp; omega)
      simp only [ptriRowUnkeep, toffoliCount_append, measurementCount_append, hc1.1, hc1.2.1, hc2.1, hc2.2.1,
        hrow.1, hrow.2, hrec.1, hrec.2, hlen_acc]
      have htri : triSum (d + 1) = k + triSum d := by rw [hd]; rfl
      rw [htri]; exact ⟨trivial, by omega⟩
    · rw [dif_neg h]
      have hd0 : d = 0 := by omega
      subst hd0; exact ⟨rfl, rfl⟩

theorem ptriLeafFwd_counts (zpad : Wire) (x prodAct hold : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ hold.length) :
    toffoliCount (ptriLeafFwd zpad x prodAct hold) = (x.length - 1) * (x.length - 2) / 2 ∧
    measurementCount (ptriLeafFwd zpad x prodAct hold) = 0 := by
  cases x with
  | nil => simp at hm
  | cons x0 xs =>
    have ht := triSum_eq xs.length
    have htri_eq : triSum xs.length = xs.length * (xs.length - 1) / 2 := by omega
    have hr0 := ptriRow0_counts x0 xs (prodAct.take xs.length) (by simp [hpa]; omega)
    have hrf := ptriRowsFwd_counts zpad (x0 :: xs) prodAct 1 hold (by simp [hpa]; omega) (by
      simp only [List.length_cons, Nat.add_sub_cancel, htri_eq]
      simp only [List.length_cons, Nat.add_sub_cancel] at hho
      have : xs.length + 1 - 2 = xs.length - 1 := by omega
      rw [this] at hho; exact hho)
    have hsub2 : xs.length + 1 - 2 = xs.length - 1 := by omega
    simp only [ptriLeafFwd, toffoliCount_append, measurementCount_append, hr0.1, hr0.2.1, hrf.1, hrf.2,
      List.length_cons, Nat.add_sub_cancel, htri_eq, hsub2]
    exact ⟨by omega, trivial⟩

theorem ptriLeafRev_counts (zpad : Wire) (x prodAct hold : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ hold.length) :
    toffoliCount (ptriLeafRev zpad x prodAct hold) = 0 ∧
    measurementCount (ptriLeafRev zpad x prodAct hold) = (x.length - 1) * (x.length - 2) / 2 := by
  cases x with
  | nil => simp at hm
  | cons x0 xs =>
    have ht := triSum_eq xs.length
    have htri_eq : triSum xs.length = xs.length * (xs.length - 1) / 2 := by omega
    have hr0 := ptriRow0_counts x0 xs (prodAct.take xs.length) (by simp [hpa]; omega)
    have hrr := ptriRowsRev_counts zpad (x0 :: xs) prodAct 1 hold (by simp [hpa]; omega) (by
      simp only [List.length_cons, Nat.add_sub_cancel, htri_eq]
      simp only [List.length_cons, Nat.add_sub_cancel] at hho
      have : xs.length + 1 - 2 = xs.length - 1 := by omega
      rw [this] at hho; exact hho)
    have hsub2 : xs.length + 1 - 2 = xs.length - 1 := by omega
    simp only [ptriLeafRev, toffoliCount_append, measurementCount_append, hr0.1, hr0.2.1, hrr.1, hrr.2,
      List.length_cons, Nat.add_sub_cancel, htri_eq, hsub2]
    exact ⟨trivial, by omega⟩

-- ============================================================================
-- SECTION 4: `secp256k1` `REDC(16)` FORWARD & INVERSE (STRICT LIFO)
-- ============================================================================

/-- Truncated constant multiply mod `2^16`: `dst ← (13617 * src) mod 2^16` into clean `dst`.
    Factored 2-stage disjoint form: `13617 ≡ (1 - 2^4 + 2^6 + 2^10) * (1 + 2^8) (mod 2^16)`
    (`11 + 9 + 5 + 7 = 32` Toffolis; `dst.take 8` and `dst.drop 8` are disjoint!). -/
def truncMulInv977 (src dst car : List Wire) (cin0 : Wire) : Program :=
  copyRegister none src dst ++
  subInPlace (src.take 12) (dst.drop 4) (car.take 11) cin0 ++
  addInPlace (src.take 10) (dst.drop 6) (car.take 9) cin0 ++
  addInPlace (src.take 6)  (dst.drop 10) (car.take 5) cin0 ++
  addInPlace (dst.take 8)  (dst.drop 8) (car.take 7) cin0

/-- Exact inverse of `truncMulInv977`: uncomputes `dst = (13617 * src) mod 2^16` back to `0` (`32` Tof). -/
def truncMulInv977Inv (src dst car : List Wire) (cin0 : Wire) : Program :=
  subInPlace (dst.take 8)  (dst.drop 8) (car.take 7) cin0 ++
  subInPlace (src.take 6)  (dst.drop 10) (car.take 5) cin0 ++
  subInPlace (src.take 10) (dst.drop 6) (car.take 9) cin0 ++
  addInPlace (src.take 12) (dst.drop 4) (car.take 11) cin0 ++
  copyRegister none src dst

/-- Held-carry multiply by `977 = 1 + 16 + 1024 - 64` into clean 28-bit `t28`:
    `t28[0..25] ← 977 * u`, `t28[26] = t28[27] = 0`, using `53` Toffolis (`53` held carries), `0` Tof rev! -/
def mul977Keep (u t28 hold z6 : List Wire) (cin0 : Wire) : Program :=
  copyRegister none u (t28.take 16) ++
  addKeep (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 ++
  addKeep (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 ++
  notRegister ((t28.drop 6).take 21) ++
  addKeep (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 ++
  notRegister ((t28.drop 6).take 21)

/-- Exact `0`-Toffoli inverse of `mul977Keep`. -/
def mul977Unkeep (u t28 hold z6 : List Wire) (cin0 : Wire) : Program :=
  notRegister ((t28.drop 6).take 21) ++
  subKept (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 ++
  notRegister ((t28.drop 6).take 21) ++
  subKept (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 ++
  subKept (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 ++
  copyRegister none u (t28.take 16)

/-- Strictly-LIFO zero-lo fused `REDC(16)` forward step (`g` guard bits):
    consumes `u = pool.take 16`, zeroes `view.take 16` via `0`-Tof `copyRegister` (since `(977*u) % 2^16 = view[0..15]`),
    subtracts `q = (977*u)/2^16 + 2^16*u` in a single `(32 + g)`-bit `subInPlace`, and returns rotated registers
    `view' = view.drop 16 ++ pool.take 16`, `pool' = pool.drop 16 ++ view.take 16`.
    Costs `32 + 53 + (31 + g) = 116 + g` Toffolis (`143` at `g = 27`, down from `183`) and `badMult = 1`! -/
def redc16Fwd (g : Nat) (view pool : List Wire) : Program :=
  let u := pool.take 16
  let t28 := (pool.drop 16).take 28
  let hold := (pool.drop 44).take 53
  let zpad := (pool.drop 97).take (6 + g)
  let car := (pool.drop (103 + g)).take (31 + g)
  let cin0 := pool.getD (134 + 2 * g) 0
  truncMulInv977 (view.take 16) u (car.take 11) cin0 ++
  mul977Keep u t28 hold (zpad.take 6) cin0 ++
  copyRegister none (t28.take 16) (view.take 16) ++
  subInPlace ((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6) ((view.drop 16).take (32 + g)) car cin0 ++
  mul977Unkeep u t28 hold (zpad.take 6) cin0

/-- Strictly-LIFO zero-lo fused `REDC_INV(16)` step (exact inverse of `redc16Fwd`):
    recovers `u = view.drop 240`, `lo = pool.drop (pool.length - 16)`, restores
    `oldView = lo ++ view.take 240` and `oldPool = u ++ pool.take (pool.length - 16)`. -/
def redc16Inv (g : Nat) (view pool : List Wire) : Program :=
  let u := view.drop 240
  let lo := pool.drop (pool.length - 16)
  let oldView := lo ++ view.take 240
  let t28 := pool.take 28
  let hold := (pool.drop 28).take 53
  let zpad := (pool.drop 81).take (6 + g)
  let car := (pool.drop (87 + g)).take (31 + g)
  let cin0 := pool.getD (118 + 2 * g) 0
  mul977Keep u t28 hold (zpad.take 6) cin0 ++
  addInPlace ((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6) ((oldView.drop 16).take (32 + g)) car cin0 ++
  copyRegister none (t28.take 16) lo ++
  mul977Unkeep u t28 hold (zpad.take 6) cin0 ++
  truncMulInv977Inv (oldView.take 16) u (car.take 11) cin0

/-- LIFO wire-state advance (`step + 1`) and retreat (`step - 1`): exact involutions! -/
def lifoFwdState (vp : List Wire × List Wire) : List Wire × List Wire :=
  (vp.1.drop 16 ++ vp.2.take 16, vp.2.drop 16 ++ vp.1.take 16)

def lifoInvState (vp : List Wire × List Wire) : List Wire × List Wire :=
  (vp.2.drop (vp.2.length - 16) ++ vp.1.take 240, vp.1.drop 240 ++ vp.2.take (vp.2.length - 16))

theorem lifoInv_lifoFwd (v p : List Wire) (hv : v.length = 256) (hp : 16 ≤ p.length) :
    lifoInvState (lifoFwdState (v, p)) = (v, p) := by
  unfold lifoInvState lifoFwdState
  have h1 : (v.drop 16 ++ p.take 16).take 240 = v.drop 16 := by
    rw [List.take_append_of_le_length (by simp [hv]), List.take_of_length_le (by simp [hv])]
  have h2 : (v.drop 16 ++ p.take 16).drop 240 = p.take 16 := by
    rw [List.drop_append_of_le_length (by simp [hv])]; simp [hv]
  have hlenp : (p.drop 16 ++ v.take 16).length = p.length := by simp [hv]; omega
  have h3 : (p.drop 16 ++ v.take 16).drop ((p.drop 16 ++ v.take 16).length - 16) = v.take 16 := by
    rw [hlenp, List.drop_append]; simp [hp]
  have h4 : (p.drop 16 ++ v.take 16).take ((p.drop 16 ++ v.take 16).length - 16) = p.drop 16 := by
    have hle1 : p.length - 16 ≤ (p.drop 16).length := by simp
    have hle2 : (p.drop 16).length ≤ p.length - 16 := by simp
    rw [hlenp, List.take_append_of_le_length hle1, List.take_of_length_le hle2]
  rw [h1, h2, h3, h4, List.take_append_drop, List.take_append_drop]

theorem lifoFwd_lengths (v p : List Wire) (hv : v.length = 256) (hp : 16 ≤ p.length) :
    (lifoFwdState (v, p)).1.length = 256 ∧ (lifoFwdState (v, p)).2.length = p.length := by
  simp [lifoFwdState, hv]; omega

theorem lifoFwd_nodup (v p : List Wire) (hv : v.length = 256) (hp : 16 ≤ p.length)
    (hnd : (v ++ p).Nodup) : ((lifoFwdState (v, p)).1 ++ (lifoFwdState (v, p)).2).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  apply List.nodup_iff_count.mpr; intro w
  have hv_sp : v = v.take 16 ++ v.drop 16 := (List.take_append_drop 16 v).symm
  have hp_sp : p = p.take 16 ++ p.drop 16 := (List.take_append_drop 16 p).symm
  have hw := hcnt w
  conv at hw => lhs; rw [hv_sp, hp_sp]
  simp only [lifoFwdState, List.count_append] at hw ⊢
  omega

theorem truncMulInv977_counts (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : 11 ≤ car.length) :
    toffoliCount (truncMulInv977 src dst car cin0) = 32 ∧
    measurementCount (truncMulInv977 src dst car cin0) = 32 := by
  have h0 := copyRegister_counts none src dst (by omega)
  have h1 := subInPlace_counts (src.take 12) (dst.drop 4) (car.take 11) cin0 (by simp [hs, hd]) (by simp [hd]; omega)
  have h2 := addInPlace_counts (src.take 10) (dst.drop 6) (car.take 9) cin0 (by simp [hs, hd]) (by simp [hd]; omega)
  have h3 := addInPlace_counts (src.take 6) (dst.drop 10) (car.take 5) cin0 (by simp [hs, hd]) (by simp [hd]; omega)
  have h4 := addInPlace_counts (dst.take 8) (dst.drop 8) (car.take 7) cin0 (by simp [hd]) (by simp [hd]; omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold truncMulInv977
  simp only [toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
    h3.1, h3.2, h4.1, h4.2, hnone, Bool.false_eq_true, ↓reduceIte,
    List.length_drop, hd]
  exact ⟨by decide, by decide⟩

theorem truncMulInv977Inv_counts (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : 11 ≤ car.length) :
    toffoliCount (truncMulInv977Inv src dst car cin0) = 32 ∧
    measurementCount (truncMulInv977Inv src dst car cin0) = 32 := by
  have h0 := copyRegister_counts none src dst (by omega)
  have h1 := subInPlace_counts (dst.take 8) (dst.drop 8) (car.take 7) cin0 (by simp [hd]) (by simp [hd]; omega)
  have h2 := subInPlace_counts (src.take 6) (dst.drop 10) (car.take 5) cin0 (by simp [hs, hd]) (by simp [hd]; omega)
  have h3 := subInPlace_counts (src.take 10) (dst.drop 6) (car.take 9) cin0 (by simp [hs, hd]) (by simp [hd]; omega)
  have h4 := addInPlace_counts (src.take 12) (dst.drop 4) (car.take 11) cin0 (by simp [hs, hd]) (by simp [hd]; omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold truncMulInv977Inv
  simp only [toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
    h3.1, h3.2, h4.1, h4.2, hnone, Bool.false_eq_true, ↓reduceIte,
    List.length_drop, hd]
  exact ⟨by decide, by decide⟩

theorem mul977Keep_counts (u t28 hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = 16) (ht : t28.length = 28) (hh : hold.length = 53) (hz : z6.length = 6) :
    toffoliCount (mul977Keep u t28 hold z6 cin0) = 53 ∧
    measurementCount (mul977Keep u t28 hold z6 cin0) = 0 := by
  have h0 := copyRegister_counts none u (t28.take 16) (by simp [hu, ht])
  have h1 := addKeep_counts (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh])
  have h2 := addKeep_counts (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh])
  have h3 := addKeep_counts (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh])
  have hnr := notRegister_counts ((t28.drop 6).take 21)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold mul977Keep
  simp only [toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
    h3.1, h3.2, hnr.1, hnr.2, hnone, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop, ht]
  exact ⟨by decide, by decide⟩

theorem mul977Unkeep_counts (u t28 hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = 16) (ht : t28.length = 28) (hh : hold.length = 53) (hz : z6.length = 6) :
    toffoliCount (mul977Unkeep u t28 hold z6 cin0) = 0 ∧
    measurementCount (mul977Unkeep u t28 hold z6 cin0) = 53 := by
  have h0 := copyRegister_counts none u (t28.take 16) (by simp [hu, ht])
  have h1 := subKept_counts (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh])
  have h2 := subKept_counts (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh])
  have h3 := subKept_counts (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh])
  have hnr := notRegister_counts ((t28.drop 6).take 21)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold mul977Unkeep
  simp only [toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
    h3.1, h3.2, hnr.1, hnr.2, hnone, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop, ht]
  exact ⟨by decide, by decide⟩

theorem redc16Fwd_counts (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 135 + 2 * g ≤ pool.length) (hvg : 48 + g ≤ 256) :
    toffoliCount (redc16Fwd g view pool) = 116 + g ∧
    measurementCount (redc16Fwd g view pool) = 116 + g := by
  have ht := truncMulInv977_counts (view.take 16) (pool.take 16) (((pool.drop (103 + g)).take (31 + g)).take 11) (pool.getD (134 + 2 * g) 0)
    (by simp [hv]) (by simp; omega) (by simp; omega)
  have hm := mul977Keep_counts (pool.take 16) ((pool.drop 16).take 28) ((pool.drop 44).take 53) (((pool.drop 97).take (6 + g)).take 6) (pool.getD (134 + 2 * g) 0)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  have hcp := copyRegister_counts none (((pool.drop 16).take 28).take 16) (view.take 16) (by simp [hv]; omega)
  have hs := subInPlace_counts ((((pool.drop 16).take 28).drop 16).take 10 ++ ((pool.drop 97).take (6 + g)).take 6 ++ pool.take 16 ++ ((pool.drop 97).take (6 + g)).drop 6)
    ((view.drop 16).take (32 + g)) ((pool.drop (103 + g)).take (31 + g)) (pool.getD (134 + 2 * g) 0)
    (by simp [hv]; omega) (by simp [hv]; omega)
  have hu := mul977Unkeep_counts (pool.take 16) ((pool.drop 16).take 28) ((pool.drop 44).take 53) (((pool.drop 97).take (6 + g)).take 6) (pool.getD (134 + 2 * g) 0)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold redc16Fwd
  simp only [toffoliCount_append, measurementCount_append, ht.1, ht.2, hm.1, hm.2, hcp.1, hcp.2, hu.1, hu.2,
    hs.1, hs.2, hnone, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop, hv]
  exact ⟨by omega, by omega⟩

theorem redc16Inv_counts (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 135 + 2 * g ≤ pool.length) (hvg : 48 + g ≤ 256) :
    toffoliCount (redc16Inv g view pool) = 116 + g ∧
    measurementCount (redc16Inv g view pool) = 116 + g := by
  let oldView := pool.drop (pool.length - 16) ++ view.take 240
  have hov : oldView.length = 256 := by simp [oldView, hv]; omega
  have ht := truncMulInv977Inv_counts (oldView.take 16) (view.drop 240) (((pool.drop (87 + g)).take (31 + g)).take 11) (pool.getD (118 + 2 * g) 0)
    (by simp [hov]) (by simp [hv]) (by simp; omega)
  have hm := mul977Keep_counts (view.drop 240) (pool.take 28) ((pool.drop 28).take 53) (((pool.drop 81).take (6 + g)).take 6) (pool.getD (118 + 2 * g) 0)
    (by simp [hv]) (by simp; omega) (by simp; omega) (by simp; omega)
  have hcp := copyRegister_counts none ((pool.take 28).take 16) (pool.drop (pool.length - 16)) (by simp; omega)
  have ha := addInPlace_counts (((pool.take 28).drop 16).take 10 ++ ((pool.drop 81).take (6 + g)).take 6 ++ view.drop 240 ++ ((pool.drop 81).take (6 + g)).drop 6)
    ((oldView.drop 16).take (32 + g)) ((pool.drop (87 + g)).take (31 + g)) (pool.getD (118 + 2 * g) 0)
    (by simp [hov, hv]; omega) (by simp [hov]; omega)
  have hu := mul977Unkeep_counts (view.drop 240) (pool.take 28) ((pool.drop 28).take 53) (((pool.drop 81).take (6 + g)).take 6) (pool.getD (118 + 2 * g) 0)
    (by simp [hv]) (by simp; omega) (by simp; omega) (by simp; omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold redc16Inv
  dsimp only [oldView] at ht hm hcp ha hu hov ⊢
  simp only [toffoliCount_append, measurementCount_append, ht.1, ht.2, hm.1, hm.2, hcp.1, hcp.2, hu.1, hu.2,
    ha.1, ha.2, hnone, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop, List.length_append, hv]
  exact ⟨by omega, by omega⟩

-- ============================================================================
-- SECTION 3B: `regValue` SLICE HELPERS & `ptriLeafFwd`/`ptriLeafRev` SEMANTICS
-- ============================================================================

theorem regValue_take_eq (r : List Wire) (n : Nat) (hn : n ≤ r.length) (f : BasisState) :
    regValue (r.take n) f = regValue r f % 2 ^ n := by
  have hsp : r = r.take n ++ r.drop n := (List.take_append_drop n r).symm
  have hlen : (r.take n).length = n := by simp [hn]
  have hlt : regValue (r.take n) f < 2 ^ n :=
    lt_of_lt_of_eq (regValue_lt (r.take n) f) (by rw [hlen])
  conv_rhs => rw [hsp, regValue_append, hlen]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem regValue_drop_eq (r : List Wire) (n : Nat) (hn : n ≤ r.length) (f : BasisState) :
    regValue (r.drop n) f = regValue r f / 2 ^ n := by
  have hsp : r = r.take n ++ r.drop n := (List.take_append_drop n r).symm
  have hlen : (r.take n).length = n := by simp [hn]
  have hlt : regValue (r.take n) f < 2 ^ n :=
    lt_of_lt_of_eq (regValue_lt (r.take n) f) (by rw [hlen])
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  conv_rhs => rw [hsp, regValue_append, hlen]
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem regValue_slice_eq (r : List Wire) (off len : Nat) (h : off + len ≤ r.length) (f : BasisState) :
    regValue ((r.drop off).take len) f = (regValue r f / 2 ^ off) % 2 ^ len := by
  rw [regValue_take_eq (r.drop off) len (by simp; omega), regValue_drop_eq r off (by omega)]

theorem regValue_getElem_bit (r : List Wire) (i : Nat) (hi : i < r.length) (f : BasisState) :
    (f r[i]).toNat = (regValue r f / 2 ^ i) % 2 := by
  have hsl := regValue_slice_eq r i 1 (by omega) f
  have heq : (r.drop i).take 1 = [r[i]] := by
    cases h : r.drop i with
    | nil => have := congrArg List.length h; simp at this; omega
    | cons a as =>
      have h0 : (r.drop i)[0]'(by rw [h]; simp) = a := by simp [h]
      have h1 : (r.drop i)[0]'(by rw [h]; simp) = r[i] := by simp
      simp [h1.symm.trans h0]
  rw [heq, pow_one] at hsl
  rw [← hsl]
  cases hf : f r[i] <;> simp [regValue, hf]

/-- Universal slice-update value identity: if `f'` agrees with `f` on every wire of `r` outside
    `sl = (r.drop off).take len`, then updating `sl` shifts `regValue r` by `2^off * (regValue sl f' - regValue sl f)`. -/
theorem regValue_slice_delta (r : List Wire) (off len : Nat) (h : off + len ≤ r.length)
    (hnd : r.Nodup) (f f' : BasisState)
    (hframe : ∀ w ∈ r, w ∉ (r.drop off).take len → f' w = f w) :
    (regValue r f' : Int) - (regValue r f : Int) =
      (2 ^ off : Int) * ((regValue ((r.drop off).take len) f' : Int) - (regValue ((r.drop off).take len) f : Int)) := by
  set sl := (r.drop off).take len
  have hsp : r = r.take off ++ sl ++ r.drop (off + len) := by
    have h1 : r.drop off = sl ++ r.drop (off + len) := by
      simpa [sl, List.drop_drop, Nat.add_comm] using (List.take_append_drop len (r.drop off)).symm
    rw [List.append_assoc, ← h1, List.take_append_drop]
  have hnd' : (r.take off ++ sl ++ r.drop (off + len)).Nodup := hsp ▸ hnd
  have hcnt := List.nodup_iff_count.mp hnd'
  have hpre : regValue (r.take off) f' = regValue (r.take off) f :=
    regValue_congr _ _ _ (fun w hw => hframe w (List.mem_of_mem_take hw) (fun hs => by
      have h1 := hcnt w; have h2 := List.count_pos_iff.mpr hw; have h3 := List.count_pos_iff.mpr hs
      simp only [List.count_append] at h1; omega))
  have hsuf : regValue (r.drop (off + len)) f' = regValue (r.drop (off + len)) f :=
    regValue_congr _ _ _ (fun w hw => hframe w (List.mem_of_mem_drop hw) (fun hs => by
      have h1 := hcnt w; have h2 := List.count_pos_iff.mpr hw; have h3 := List.count_pos_iff.mpr hs
      simp only [List.count_append] at h1; omega))
  have hlen1 : (r.take off).length = off := by simp; omega
  have hlen2 : (r.take off ++ sl).length = off + len := by simp [sl]; omega
  have hf_eq : regValue r f = regValue (r.take off) f + 2 ^ off * regValue sl f + 2 ^ (off + len) * regValue (r.drop (off + len)) f := by
    conv_lhs => rw [hsp]
    rw [regValue_append, regValue_append, hlen1, hlen2]
  have hf'_eq : regValue r f' = regValue (r.take off) f' + 2 ^ off * regValue sl f' + 2 ^ (off + len) * regValue (r.drop (off + len)) f' := by
    conv_lhs => rw [hsp]
    rw [regValue_append, regValue_append, hlen1, hlen2]
  rw [hf'_eq, hf_eq, hpre, hsuf]
  push_cast; ring

theorem regValue_eq_take_of_drop_zero (r : List Wire) (n : Nat) (f : BasisState)
    (hzero : ∀ w ∈ r.drop n, f w = false) :
    regValue r f = regValue (r.take n) f := by
  have hsp : r = r.take n ++ r.drop n := (List.take_append_drop n r).symm
  conv_lhs => rw [hsp]
  rw [regValue_append, (regValue_zero (r.drop n) f).mpr hzero, Nat.mul_zero, Nat.add_zero]

private theorem ptriRowKeep_correct (xi zpad : Wire) (op acc cars : List Wire)
    (hnd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup)
    (hop : op.length + 1 = acc.length) (hcar : cars.length + 1 = acc.length)
    (s : State) (m : List Bool)
    (hz : s.basis zpad = false)
    (hcl : ∀ w ∈ cars, s.basis w = false)
    (htop : s.basis (acc[op.length]'(by omega)) = false) :
    (run (ptriRowKeep xi zpad op acc cars) m s).phase = s.phase ∧
    (∀ w, w ∉ acc ++ cars → (run (ptriRowKeep xi zpad op acc cars) m s).basis w = s.basis w) ∧
    (regValue acc (run (ptriRowKeep xi zpad op acc cars) m s).basis : Int) - (regValue acc s.basis : Int) =
      if s.basis xi then ((regValue op s.basis : Nat) : Int) + 1
      else (2 ^ op.length : Int) - ((regValue op s.basis : Nat) : Int) := by
  set k := op.length
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_acc : (xi :: acc).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_tak : (xi :: acc.take k).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    have hsp : acc = acc.take k ++ acc.drop k := (List.take_append_drop k acc).symm
    conv at this => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons] at this ⊢; omega
  have hnd_add : (xi :: ((op ++ [zpad]) ++ acc ++ cars)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_acc_only : acc.Nodup := (List.nodup_cons.mp hnd_acc).2
  have hxi_not_acc : xi ∉ acc := (List.nodup_cons.mp hnd_acc).1
  have hz_not_acc : zpad ∉ acc := by
    intro hm; have := hcnt zpad; have hp := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
  have htop_not_tak : acc[k]'(by omega) ∉ acc.take k := by
    intro hm
    have hsp : acc = acc.take k ++ [acc[k]'(by omega)] := by
      have h1 := (List.take_append_drop k acc).symm
      have h2 : acc.drop k = [acc[k]'(by omega)] := by
        cases hd : acc.drop k with
        | nil => have := congrArg List.length hd; simp at this; omega
        | cons a as =>
          have hlen1 : as.length = 0 := by have := congrArg List.length hd; simp at this; omega
          have has : as = [] := List.eq_nil_of_length_eq_zero hlen1
          subst has
          have ha : a = acc[k]'(by omega) := by
            have := congrArg (fun l => l[0]?) hd; simp [List.getElem?_drop, show k < acc.length by omega] at this; exact this.symm
          rw [ha]
      rwa [h2] at h1
    have hnd_sp : (acc.take k ++ [acc[k]'(by omega)]).Nodup := hsp ▸ hnd_acc_only
    have := List.nodup_iff_count.mp hnd_sp (acc[k]'(by omega))
    have hp := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
  have hacc_sp : acc = acc.take k ++ [acc[k]'(by omega)] := by
    have h1 := (List.take_append_drop k acc).symm
    have h2 : acc.drop k = [acc[k]'(by omega)] := by
      cases hd : acc.drop k with
      | nil => have := congrArg List.length hd; simp at this; omega
      | cons a as =>
        have hlen1 : as.length = 0 := by have := congrArg List.length hd; simp at this; omega
        have has : as = [] := List.eq_nil_of_length_eq_zero hlen1
        subst has
        have ha : a = acc[k]'(by omega) := by
          have := congrArg (fun l => l[0]?) hd; simp [List.getElem?_drop, show k < acc.length by omega] at this; exact this.symm
        rw [ha]
    rwa [h2] at h1
  have htak_len : (acc.take k).length = k := by simp; omega
  set A := regValue (acc.take k) s.basis
  set v := regValue op s.basis
  have htop_k : s.basis (acc[k]'(by omega)) = false := htop
  have hA_lt : A < 2 ^ k := lt_of_lt_of_eq (regValue_lt (acc.take k) s.basis) (by rw [htak_len])
  have hv_lt : v < 2 ^ k := regValue_lt op s.basis
  have hacc_s : regValue acc s.basis = A := by
    conv_lhs => rw [hacc_sp]
    rw [regValue_append, show regValue [acc[k]'(by omega)] s.basis = 0 by simp [regValue, htop_k], Nat.mul_zero, Nat.add_zero]
  -- Unfold `ptriRowKeep` and step through all 3 stages:
  unfold ptriRowKeep
  rw [run_append, run_append]
  generalize ((m.take _).take _) = m1
  generalize ((m.take _).drop _) = m2
  generalize (m.drop _) = m3
  set s1 := run (ctrlNotOnZero xi (acc.take k)) m1 s
  have hs1 : s1 = ⟨s.phase, fun w => if w ∈ acc.take k then s.basis w ^^ !s.basis xi else s.basis w⟩ :=
    ctrlNotOnZero_run xi (acc.take k) hnd_tak s m1
  have hs1_xi : s1.basis xi = s.basis xi := by
    rw [hs1]; simp [show xi ∉ acc.take k from fun hm => hxi_not_acc (List.mem_of_mem_take hm)]
  have hs1_z : s1.basis zpad = false := by
    rw [hs1]; simp [show zpad ∉ acc.take k from fun hm => hz_not_acc (List.mem_of_mem_take hm), hz]
  have hs1_cl : ∀ w ∈ cars, s1.basis w = false := fun w hw => by
    have hwn : w ∉ acc.take k := fun hm => by
      have ha := List.mem_of_mem_take hm; have := hcnt w
      have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_cons, List.count_append] at this; omega
    rw [hs1]; simp [hwn, hcl w hw]
  have hs1_op : regValue (op ++ [zpad]) s1.basis = v := by
    have hop1 : regValue op s1.basis = v := regValue_congr _ _ _ (fun w hw => by
      have hwn : w ∉ acc.take k := fun hm => by
        have ha := List.mem_of_mem_take hm; have := hcnt w
        have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_cons, List.count_append] at this; omega
      rw [hs1]; simp [hwn])
    rw [regValue_append, hop1, show regValue [zpad] s1.basis = 0 by simp [regValue, hs1_z], Nat.mul_zero, Nat.add_zero]
  have hs1_acc : regValue acc s1.basis = if s.basis xi then A else 2 ^ k - 1 - A := by
    have htop1 : s1.basis (acc[k]'(by omega)) = false := by rw [hs1]; simp [htop_not_tak, htop_k]
    conv_lhs => rw [hacc_sp]
    rw [regValue_append, show regValue [acc[k]'(by omega)] s1.basis = 0 by simp [regValue, htop1], Nat.mul_zero, Nat.add_zero]
    cases hxi : s.basis xi
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc : regValue (acc.take k) s1.basis = regValue (acc.take k) (fun w => !s.basis w) :=
        regValue_congr _ _ _ (fun w hw => by rw [hs1]; simp [hw, hxi])
      rw [hc, regValue_complement, htak_len]
    · simp only [↓reduceIte]
      have hc : regValue (acc.take k) s1.basis = regValue (acc.take k) s.basis :=
        regValue_congr _ _ _ (fun w hw => by rw [hs1]; simp [hw, hxi])
      exact hc
  set s2 := run (addKeep (op ++ [zpad]) acc cars xi) m2 s1
  have hs2 := addKeep_correct (op ++ [zpad]) acc cars xi hnd_add (by simp; omega) hcar s1 m2 hs1_cl
  have hs2_xi : s2.basis xi = s.basis xi := by
    have hxi_out : xi ∉ acc ++ cars := fun hm => by
      have := hcnt xi; have hp := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
    exact (hs2.2.1 xi hxi_out).trans hs1_xi
  have hs2_acc : regValue acc s2.basis = if s.basis xi then A + v + 1 else (2 ^ k - 1 - A) + v := by
    rw [hs2.2.2, hs1_op, hs1_acc, hs1_xi, show acc.length = k + 1 by omega]
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    cases hxi : s.basis xi
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [↓reduceIte, Bool.toNat_true]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hs3 := ctrlNotOnZero_run xi acc hnd_acc s2 m3
  rw [hs3]
  refine ⟨hs2.1.trans (by rw [hs1]), fun w hw => ?_, ?_⟩
  · have hw_acc : w ∉ acc := fun hm => hw (List.mem_append_left _ hm)
    have hw_tak : w ∉ acc.take k := fun hm => hw_acc (List.mem_of_mem_take hm)
    simp only [hw_acc, ↓reduceIte]
    rw [hs2.2.1 w hw, hs1]; simp [hw_tak]
  · rw [hacc_s]
    cases hxi : s.basis xi
    · have hxi2 : s2.basis xi = false := hs2_xi.trans hxi
      have hc : regValue acc (fun w => if w ∈ acc then s2.basis w ^^ !s2.basis xi else s2.basis w) =
          regValue acc (fun w => !s2.basis w) :=
        regValue_congr _ _ _ (fun w hw => by simp [hw, hxi2])
      rw [hc, regValue_complement, hs2_acc, hxi, show acc.length = k + 1 by omega]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hsub_le : (2 ^ k - 1 - A) + v ≤ 2 ^ (k + 1) - 1 := by omega
      have h1 : (2 ^ (k + 1) - 1 - ((2 ^ k - 1 - A) + v) : Nat) + v = A + 2 ^ k := by omega
      have h1i : ((2 ^ (k + 1) - 1 - ((2 ^ k - 1 - A) + v) : Nat) : Int) + (v : Int) = (A : Int) + (2 ^ k : Int) := by
        exact_mod_cast h1
      omega
    · have hxi2 : s2.basis xi = true := hs2_xi.trans hxi
      have hc : regValue acc (fun w => if w ∈ acc then s2.basis w ^^ !s2.basis xi else s2.basis w) =
          regValue acc s2.basis :=
        regValue_congr _ _ _ (fun w hw => by simp [hw, hxi2])
      rw [hc, hs2_acc, hxi]; simp only [↓reduceIte]; push_cast; omega

private theorem ptriRowUnkeep_roundtrip (xi zpad : Wire) (op acc cars : List Wire)
    (hnd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup)
    (hop : op.length + 1 = acc.length) (hcar : cars.length + 1 = acc.length)
    (s0 s1 : State) (m : List Bool)
    (hcl : ∀ w ∈ cars, s0.basis w = false)
    (hagree : ∀ w ∈ xi :: zpad :: (op ++ acc ++ cars),
      s1.basis w = (run (ptriRowKeep xi zpad op acc cars) [] s0).basis w) :
    (run (ptriRowUnkeep xi zpad op acc cars) m s1).phase = s1.phase ∧
    (∀ w ∈ acc, (run (ptriRowUnkeep xi zpad op acc cars) m s1).basis w = s0.basis w) ∧
    (∀ w ∈ cars, (run (ptriRowUnkeep xi zpad op acc cars) m s1).basis w = false) ∧
    (∀ w, w ∉ acc ++ cars → (run (ptriRowUnkeep xi zpad op acc cars) m s1).basis w = s1.basis w) := by
  set k := op.length
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_acc : (xi :: acc).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_tak : (xi :: acc.take k).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    have hsp : acc = acc.take k ++ acc.drop k := (List.take_append_drop k acc).symm
    conv at this => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons] at this ⊢; omega
  have hnd_add : (xi :: ((op ++ [zpad]) ++ acc ++ cars)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hxi_not_ac : xi ∉ acc ++ cars := fun hm => by
    have := hcnt xi; have hp := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this hp; omega
  have hxi_not_acc : xi ∉ acc := fun hm => hxi_not_ac (List.mem_append_left _ hm)
  -- Trace forward states on `s0`:
  set f1 := run (ctrlNotOnZero xi (acc.take k)) [] s0
  have hf1 : f1 = ⟨s0.phase, fun w => if w ∈ acc.take k then s0.basis w ^^ !s0.basis xi else s0.basis w⟩ :=
    ctrlNotOnZero_run xi (acc.take k) hnd_tak s0 []
  have hf1_cl : ∀ w ∈ cars, f1.basis w = false := fun w hw => by
    have hwn : w ∉ acc.take k := fun hm => by
      have ha := List.mem_of_mem_take hm; have := hcnt w
      have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_cons, List.count_append] at this; omega
    rw [hf1]; simp [hwn, hcl w hw]
  set f2 := run (addKeep (op ++ [zpad]) acc cars xi) [] f1
  have hf2_prop := addKeep_correct (op ++ [zpad]) acc cars xi hnd_add (by simp; omega) hcar f1 [] hf1_cl
  have hf2_xi : f2.basis xi = s0.basis xi := by
    rw [hf2_prop.2.1 xi hxi_not_ac, hf1]; simp [show xi ∉ acc.take k from fun hm => hxi_not_acc (List.mem_of_mem_take hm)]
  have hfwd_eq : run (ptriRowKeep xi zpad op acc cars) [] s0 = run (ctrlNotOnZero xi acc) [] f2 := by
    simp only [ptriRowKeep, run_append, List.take_nil, List.drop_nil]; rfl
  have hf3 : run (ptriRowKeep xi zpad op acc cars) [] s0 =
      ⟨f2.phase, fun w => if w ∈ acc then f2.basis w ^^ !s0.basis xi else f2.basis w⟩ := by
    rw [hfwd_eq, ctrlNotOnZero_run xi acc hnd_acc f2 [], hf2_xi]
  have hs1_xi : s1.basis xi = s0.basis xi := by
    rw [hagree xi (by simp), hf3]; simp [hxi_not_acc, hf2_xi]
  -- Now run `ptriRowUnkeep` on `s1`:
  unfold ptriRowUnkeep
  rw [run_append, run_append]
  generalize ((m.take _).take _) = m1
  generalize ((m.take _).drop _) = m2
  generalize (m.drop _) = m3
  set t1 := run (ctrlNotOnZeroRev xi acc) m1 s1
  have ht1 : t1 = ⟨s1.phase, fun w => if w ∈ acc then s1.basis w ^^ !s0.basis xi else s1.basis w⟩ := by
    dsimp only [t1]; rw [ctrlNotOnZeroRev_run xi acc hnd_acc s1 m1, hs1_xi]
  have ht1_agree : ∀ w ∈ xi :: ((op ++ [zpad]) ++ acc ++ cars), t1.basis w = f2.basis w := by
    intro w hw
    have hw_all : w ∈ xi :: zpad :: (op ++ acc ++ cars) := by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hw ⊢; tauto
    have ha := hagree w hw_all
    rw [hf3] at ha
    rw [ht1]; dsimp only
    by_cases hwa : w ∈ acc
    · simp only [hwa, ↓reduceIte] at ha ⊢
      rw [ha]; cases f2.basis w <;> cases s0.basis xi <;> rfl
    · simp only [hwa, ↓reduceIte] at ha ⊢; exact ha
  set t2 := run (subKept (op ++ [zpad]) acc cars xi) m2 t1
  have ht2 := subKept_roundtrip (op ++ [zpad]) acc cars xi hnd_add (by simp; omega) hcar f1 t1 m2 hf1_cl ht1_agree
  have ht2_xi : t2.basis xi = s0.basis xi := by
    rw [ht2.2.2.2 xi hxi_not_ac, ht1]; simp [hxi_not_acc, hs1_xi]
  rw [ctrlNotOnZeroRev_run xi (acc.take k) hnd_tak t2 m3, ht2_xi]
  refine ⟨ht2.1.trans (by rw [ht1]), fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 := ht2.2.1 w hw
    rw [hf1] at h1
    by_cases hwt : w ∈ acc.take k
    · simp only [hwt, ↓reduceIte] at h1 ⊢
      rw [h1]; cases s0.basis w <;> cases s0.basis xi <;> rfl
    · simp only [hwt, ↓reduceIte] at h1 ⊢; exact h1
  · have hwn : w ∉ acc.take k := fun hm => by
      have ha := List.mem_of_mem_take hm; have := hcnt w
      have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_cons, List.count_append] at this; omega
    simp only [hwn, ↓reduceIte]; exact ht2.2.2.1 w hw
  · have hwa : w ∉ acc := fun hm => hw (List.mem_append_left _ hm)
    have hwt : w ∉ acc.take k := fun hm => hwa (List.mem_of_mem_take hm)
    simp only [hwt, ↓reduceIte]
    rw [ht2.2.2.2 w hw, ht1]; simp [hwa]

private theorem ptriRowsFwd_correct (zpad : Wire) (x prodAct : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2) :
    ∀ i hold, 1 ≤ i → i ≤ x.length - 1 →
      (zpad :: (x ++ prodAct ++ hold)).Nodup →
      triSum (x.length - i) ≤ hold.length →
      ∀ (s : State) (m : List Bool),
        s.basis zpad = false →
        (∀ w ∈ hold, s.basis w = false) →
        (∀ j, x.length - 1 + i ≤ j → (hj : j < prodAct.length) → s.basis prodAct[j] = false) →
        2 * (regValue prodAct s.basis : Int) = ptriPrefix x.length (regValue x s.basis) (i - 1) →
        (run (ptriRowsFwd zpad x prodAct i hold) m s).phase = s.phase ∧
        (∀ w, w ∉ prodAct ++ hold → (run (ptriRowsFwd zpad x prodAct i hold) m s).basis w = s.basis w) ∧
        2 * (regValue prodAct (run (ptriRowsFwd zpad x prodAct i hold) m s).basis : Int) =
          ptriVal x.length (regValue x s.basis : Int) := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero => intro _ _ _ _ _; omega
  | succ d ih =>
    intro hold hi1 hile hnd hho s m hz hcl hzero hpref
    unfold ptriRowsFwd
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hcnt := List.nodup_iff_count.mp hnd
      set xi := x[i]'(by omega)
      set op := x.drop (i + 1)
      set acc := (prodAct.drop (2 * i)).take (k + 1)
      set cars := hold.take k
      have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
      have hop_len : op.length = k := by simp [op, k]; omega
      have hacc_len : acc.length = k + 1 := by simp [acc, k, hpa]; omega
      have hcar_len : cars.length = k := by simp [cars]; omega
      have hsub_nd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hw := hcnt w
        have hxi_sp : x = x.take i ++ [xi] ++ op := by
          have h1 := (List.take_append_drop i x).symm
          have h2 : x.drop i = xi :: op := List.drop_eq_getElem_cons (by omega)
          rw [List.append_assoc, show [xi] ++ op = xi :: op from rfl, ← h2, ← h1]
        have hpa_sp : prodAct = prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1)) := by
          have h1 : prodAct.drop (2 * i) = acc ++ prodAct.drop (2 * i + (k + 1)) := by
            simpa [acc, List.drop_drop, Nat.add_comm] using (List.take_append_drop (k + 1) (prodAct.drop (2 * i))).symm
          rw [List.append_assoc, ← h1, List.take_append_drop]
        have hho_sp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hxi_sp, hpa_sp, hho_sp]
        simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
      have htop_idx : acc[op.length]'(by omega) = prodAct[2 * i + k]'(by omega) := by
        simp [acc, hop_len, List.getElem_take, List.getElem_drop]
      have htop0 : s.basis (acc[op.length]'(by omega)) = false := by
        rw [htop_idx]; exact hzero (2 * i + k) (by omega) (by omega)
      rw [run_append]
      generalize m.take _ = m1; generalize m.drop _ = m2
      set s1 := run (ptriRowKeep xi zpad op acc cars) m1 s
      have hs1 := ptriRowKeep_correct xi zpad op acc cars hsub_nd (by omega) (by omega) s m1 hz
        (fun w hw => hcl w (List.mem_of_mem_take hw)) htop0
      have hnd_pa : prodAct.Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hframe_pa : ∀ w ∈ prodAct, w ∉ acc → s1.basis w = s.basis w := fun w hwp hwa => by
        have hwc : w ∉ cars := fun hm => by
          have := hcnt w; have p1 := List.count_pos_iff.mpr hwp
          have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
          simp only [List.count_cons, List.count_append] at this; omega
        exact hs1.2.1 w (by simp [hwa, hwc])
      have hdelta := regValue_slice_delta prodAct (2 * i) (k + 1) (by omega) hnd_pa s.basis s1.basis hframe_pa
      have hxi_bit : (s.basis xi).toNat = (regValue x s.basis / 2 ^ i) % 2 := regValue_getElem_bit x i (by omega) s.basis
      have hop_val : regValue op s.basis = regValue x s.basis / 2 ^ (i + 1) := regValue_drop_eq x (i + 1) (by omega) s.basis
      have hrow_eq : 2 * ((2 ^ (2 * i) : Int) * ((regValue acc s1.basis : Int) - (regValue acc s.basis : Int))) =
          ptriRowDelta x.length i (regValue x s.basis) := by
        rw [hs1.2.2, hop_val, hop_len]
        unfold ptriRowDelta; dsimp only
        have h2p : 2 * (2 ^ (2 * i) : Int) = (2 ^ (2 * i + 1) : Int) := (pow_succ' 2 (2 * i)).symm
        have hcond : (s.basis xi = true) ↔ ((regValue x s.basis / 2 ^ i) % 2 = 1) := by
          rw [← hxi_bit]; cases s.basis xi <;> decide
        rw [← mul_assoc, h2p]
        congr 1
        by_cases hxi_t : s.basis xi = true
        · have h1 : (regValue x s.basis / 2 ^ i) % 2 = 1 := hcond.mp hxi_t
          simp [hxi_t, h1, k]
        · have h0 : (regValue x s.basis / 2 ^ i) % 2 ≠ 1 := fun e => hxi_t (hcond.mpr e)
          simp [hxi_t, h0, k]
      have hx_eq : regValue x s1.basis = regValue x s.basis :=
        regValue_congr _ _ _ (fun w hw => hs1.2.1 w (fun hm => by
          have := hcnt w; have p1 := List.count_pos_iff.mpr hw
          have hm' : w ∈ prodAct ++ hold := by
            rcases List.mem_append.mp hm with ha | hc
            · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
            · exact List.mem_append_right _ (List.mem_of_mem_take hc)
          have p2 := List.count_pos_iff.mpr hm'
          simp only [List.count_cons, List.count_append] at this p2; omega))
      have hpref1 : 2 * (regValue prodAct s1.basis : Int) = ptriPrefix x.length (regValue x s1.basis) i := by
        rw [hx_eq]
        conv_rhs => rw [show i = (i - 1) + 1 by omega]; unfold ptriPrefix
        have hsub : (i - 1) + 1 = i := by omega
        rw [hsub, ← hpref, ← hrow_eq]; linarith [hdelta]
      have hz1 : s1.basis zpad = false := by
        have hzn : zpad ∉ acc ++ cars := fun hm => by
          have := hcnt zpad
          have hm' : zpad ∈ prodAct ++ hold := by
            rcases List.mem_append.mp hm with ha | hc
            · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
            · exact List.mem_append_right _ (List.mem_of_mem_take hc)
          have p2 := List.count_pos_iff.mpr hm'
          simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p2; omega
        exact (hs1.2.1 zpad hzn).trans hz
      have hcl1 : ∀ w ∈ hold.drop k, s1.basis w = false := fun w hw => by
        have hwn : w ∉ acc ++ cars := fun hm => by
          have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
          have h_all := hcnt w
          conv at h_all => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
          rcases List.mem_append.mp hm with ha | hc
          · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
            have p2 := List.count_pos_iff.mpr hw; omega
          · have p1 := List.count_pos_iff.mpr hc; have p2 := List.count_pos_iff.mpr hw; omega
        exact (hs1.2.1 w hwn).trans (hcl w (List.mem_of_mem_drop hw))
      have hzero1 : ∀ j, x.length - 1 + (i + 1) ≤ j → (hj : j < prodAct.length) → s1.basis prodAct[j] = false := fun j hj1 hj => by
        have hwn : prodAct[j] ∉ acc := fun ha => by
          have hsp : prodAct = prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1)) := by
            have h1 : prodAct.drop (2 * i) = acc ++ prodAct.drop (2 * i + (k + 1)) := by
              simpa [acc, List.drop_drop, Nat.add_comm] using (List.take_append_drop (k + 1) (prodAct.drop (2 * i))).symm
            rw [List.append_assoc, ← h1, List.take_append_drop]
          have hmem_suf : prodAct[j] ∈ prodAct.drop (2 * i + (k + 1)) := by
            have hj2 : 2 * i + (k + 1) ≤ j := by omega
            have heq : prodAct[j] = (prodAct.drop (2 * i + (k + 1)))[j - (2 * i + (k + 1))]'(by simp; omega) := by
              simp [List.getElem_drop, Nat.add_sub_cancel' hj2]
            rw [heq]; exact List.getElem_mem _
          have hnd_sp : (prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1))).Nodup := hsp ▸ hnd_pa
          have hc := List.nodup_iff_count.mp hnd_sp prodAct[j]
          have p1 := List.count_pos_iff.mpr ha; have p2 := List.count_pos_iff.mpr hmem_suf
          simp only [List.count_append] at hc; omega
        exact (hframe_pa prodAct[j] (List.getElem_mem hj) hwn).trans (hzero j (by omega) hj)
      have hnd_rec : (zpad :: (x ++ prodAct ++ hold.drop k)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        have hw := hcnt w
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
        simp only [List.count_cons, List.count_append] at hw ⊢; omega
      have hrec := ih (i + 1) (by omega) (hold.drop k) (by omega) (by omega) hnd_rec (by rw [hd]; simp; omega)
        s1 m2 hz1 hcl1 hzero1 (by simpa only [Nat.add_sub_cancel] using hpref1)
      refine ⟨hrec.1.trans hs1.1, fun w hw => ?_, by rw [hrec.2.2, hx_eq]⟩
      have hw1 : w ∉ prodAct ++ hold.drop k := fun hm => hw (by
        rcases List.mem_append.mp hm with ha | hh
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ (List.mem_of_mem_drop hh))
      have hw2 : w ∉ acc ++ cars := fun hm => hw (by
        rcases List.mem_append.mp hm with ha | hc
        · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        · exact List.mem_append_right _ (List.mem_of_mem_take hc))
      exact (hrec.2.1 w hw1).trans (hs1.2.1 w hw2)
    · rw [dif_neg h]
      have hi_end : i = x.length - 1 := by omega
      have hval := ptriPrefix_eq_ptriVal x.length hm (regValue x s.basis) (regValue_lt x s.basis)
      rw [hi_end, show x.length - 1 - 1 = x.length - 2 by omega] at hpref
      exact ⟨rfl, fun _ _ => rfl, hpref.trans hval⟩

private theorem ptriRowKeep_frame (xi zpad : Wire) (op acc cars : List Wire)
    (hnd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup)
    (hop : op.length + 1 = acc.length) (hcar : cars.length + 1 = acc.length)
    (s : State) (m : List Bool) (hcl : ∀ w ∈ cars, s.basis w = false) :
    ∀ w, w ∉ acc ++ cars → (run (ptriRowKeep xi zpad op acc cars) m s).basis w = s.basis w := by
  set k := op.length
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_acc : (xi :: acc).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_tak : (xi :: acc.take k).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have hsp : acc = acc.take k ++ acc.drop k := (List.take_append_drop k acc).symm
    conv at this => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons] at this ⊢; omega
  have hnd_add : (xi :: ((op ++ [zpad]) ++ acc ++ cars)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  intro w hw
  have hwa : w ∉ acc := fun hm => hw (List.mem_append_left _ hm)
  have hwt : w ∉ acc.take k := fun hm => hwa (List.mem_of_mem_take hm)
  unfold ptriRowKeep; rw [run_append, run_append]
  generalize ((m.take _).take _) = m1
  generalize ((m.take _).drop _) = m2
  generalize (m.drop _) = m3
  rw [ctrlNotOnZero_run xi acc hnd_acc _ m3]; simp only [hwa, ↓reduceIte]
  have hcl_s1 : ∀ u ∈ cars, (run (ctrlNotOnZero xi (acc.take k)) m1 s).basis u = false := fun u hu => by
    rw [ctrlNotOnZero_run xi (acc.take k) hnd_tak s m1]
    have hun : u ∉ acc.take k := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hu
      simp only [List.count_cons, List.count_append] at this; omega
    simp [hun, hcl u hu]
  have hadd := addKeep_correct (op ++ [zpad]) acc cars xi hnd_add (by simp; omega) hcar
    (run (ctrlNotOnZero xi (acc.take k)) m1 s) m2 hcl_s1
  rw [hadd.2.1 w hw, ctrlNotOnZero_run xi (acc.take k) hnd_tak s m1]; simp [hwt]

private theorem ptriRowsFwd_frame (zpad : Wire) (x prodAct : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2) :
    ∀ i hold, 1 ≤ i → i ≤ x.length - 1 →
      (zpad :: (x ++ prodAct ++ hold)).Nodup →
      triSum (x.length - i) ≤ hold.length →
      ∀ (s : State) (m : List Bool), (∀ w ∈ hold, s.basis w = false) →
        ∀ w, w ∉ prodAct ++ hold → (run (ptriRowsFwd zpad x prodAct i hold) m s).basis w = s.basis w := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero => intro _ _ _ _ _; omega
  | succ d ih =>
    intro hold hi1 hile hnd hho s m hcl w hw
    unfold ptriRowsFwd
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hcnt := List.nodup_iff_count.mp hnd
      set xi := x[i]'(by omega)
      set op := x.drop (i + 1)
      set acc := (prodAct.drop (2 * i)).take (k + 1)
      set cars := hold.take k
      have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
      have hop_len : op.length = k := by simp [op, k]; omega
      have hacc_len : acc.length = k + 1 := by simp [acc, k, hpa]; omega
      have hcar_len : cars.length = k := by simp [cars]; omega
      have hsub_nd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u
        have hu := hcnt u
        have hxi_sp : x = x.take i ++ [xi] ++ op := by
          have h1 := (List.take_append_drop i x).symm
          have h2 : x.drop i = xi :: op := List.drop_eq_getElem_cons (by omega)
          rw [List.append_assoc, show [xi] ++ op = xi :: op from rfl, ← h2, ← h1]
        have hpa_sp : prodAct = prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1)) := by
          have h1 : prodAct.drop (2 * i) = acc ++ prodAct.drop (2 * i + (k + 1)) := by
            simpa [acc, List.drop_drop, Nat.add_comm] using (List.take_append_drop (k + 1) (prodAct.drop (2 * i))).symm
          rw [List.append_assoc, ← h1, List.take_append_drop]
        have hho_sp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        conv at hu => lhs; simp only [List.count_cons, List.count_append]; rw [hxi_sp, hpa_sp, hho_sp]
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hnd_rec : (zpad :: (x ++ prodAct ++ hold.drop k)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u
        have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        have hu := hcnt u
        conv at hu => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
        simp only [List.count_cons, List.count_append] at hu ⊢; omega
      rw [run_append]
      generalize m.take _ = m1; generalize m.drop _ = m2
      set s1 := run (ptriRowKeep xi zpad op acc cars) m1 s
      have hs1_f := ptriRowKeep_frame xi zpad op acc cars hsub_nd (by omega) (by omega) s m1
        (fun u hu => hcl u (List.mem_of_mem_take hu))
      have hcl1 : ∀ u ∈ hold.drop k, s1.basis u = false := fun u hu => by
        have hun : u ∉ acc ++ cars := fun hm => by
          have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
          have h_all := hcnt u
          conv at h_all => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
          rcases List.mem_append.mp hm with ha | hc
          · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
            have p2 := List.count_pos_iff.mpr hu; omega
          · have p1 := List.count_pos_iff.mpr hc; have p2 := List.count_pos_iff.mpr hu; omega
        exact (hs1_f u hun).trans (hcl u (List.mem_of_mem_drop hu))
      have hw1 : w ∉ prodAct ++ hold.drop k := fun hm => hw (by
        rcases List.mem_append.mp hm with ha | hh
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ (List.mem_of_mem_drop hh))
      have hw2 : w ∉ acc ++ cars := fun hm => hw (by
        rcases List.mem_append.mp hm with ha | hc
        · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        · exact List.mem_append_right _ (List.mem_of_mem_take hc))
      exact (ih (i + 1) (by omega) (hold.drop k) (by omega) (by omega) hnd_rec (by rw [hd]; simp; omega) s1 m2 hcl1 w hw1).trans (hs1_f w hw2)
    · rw [dif_neg h]; rfl

private theorem ptriRowsRev_roundtrip (zpad : Wire) (x prodAct : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2) :
    ∀ i hold, 1 ≤ i → i ≤ x.length - 1 →
      (zpad :: (x ++ prodAct ++ hold)).Nodup →
      triSum (x.length - i) ≤ hold.length →
      ∀ (s0 s1 : State) (m : List Bool),
        (∀ w ∈ hold, s0.basis w = false) →
        (∀ w ∈ zpad :: (x ++ prodAct ++ hold),
          s1.basis w = (run (ptriRowsFwd zpad x prodAct i hold) [] s0).basis w) →
        (run (ptriRowsRev zpad x prodAct i hold) m s1).phase = s1.phase ∧
        (∀ w ∈ prodAct, (run (ptriRowsRev zpad x prodAct i hold) m s1).basis w = s0.basis w) ∧
        (∀ w ∈ hold, (run (ptriRowsRev zpad x prodAct i hold) m s1).basis w = false) ∧
        (∀ w, w ∉ prodAct ++ hold → (run (ptriRowsRev zpad x prodAct i hold) m s1).basis w = s1.basis w) := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero => intro _ _ _ _ _; omega
  | succ d ih =>
    intro hold hi1 hile hnd hho s0 s1 m hcl hagree
    unfold ptriRowsRev
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hcnt := List.nodup_iff_count.mp hnd
      set xi := x[i]'(by omega)
      set op := x.drop (i + 1)
      set acc := (prodAct.drop (2 * i)).take (k + 1)
      set cars := hold.take k
      have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
      have hop_len : op.length = k := by simp [op, k]; omega
      have hacc_len : acc.length = k + 1 := by simp [acc, k, hpa]; omega
      have hcar_len : cars.length = k := by simp [cars]; omega
      have hsub_nd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hw := hcnt w
        have hxi_sp : x = x.take i ++ [xi] ++ op := by
          have h1 := (List.take_append_drop i x).symm
          have h2 : x.drop i = xi :: op := List.drop_eq_getElem_cons (by omega)
          rw [List.append_assoc, show [xi] ++ op = xi :: op from rfl, ← h2, ← h1]
        have hpa_sp : prodAct = prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1)) := by
          have h1 : prodAct.drop (2 * i) = acc ++ prodAct.drop (2 * i + (k + 1)) := by
            simpa [acc, List.drop_drop, Nat.add_comm] using (List.take_append_drop (k + 1) (prodAct.drop (2 * i))).symm
          rw [List.append_assoc, ← h1, List.take_append_drop]
        have hho_sp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hxi_sp, hpa_sp, hho_sp]
        simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
      have hnd_rec : (zpad :: (x ++ prodAct ++ hold.drop k)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        have hw := hcnt w
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
        simp only [List.count_cons, List.count_append] at hw ⊢; omega
      set f1 := run (ptriRowKeep xi zpad op acc cars) [] s0
      have hfwd_eq : run (ptriRowsFwd zpad x prodAct i hold) [] s0 =
          run (ptriRowsFwd zpad x prodAct (i + 1) (hold.drop k)) [] f1 := by
        conv_lhs => unfold ptriRowsFwd; rw [dif_pos h]
        simp only [run_append, List.take_nil, List.drop_nil]; rfl
      have hf1_frame := ptriRowKeep_frame xi zpad op acc cars hsub_nd (by omega) (by omega) s0 []
        (fun w hw => hcl w (List.mem_of_mem_take hw))
      have hf1_cl : ∀ w ∈ hold.drop k, f1.basis w = false := fun w hw => by
        have hwn : w ∉ acc ++ cars := fun hm => by
          have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
          have h_all := hcnt w
          conv at h_all => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
          rcases List.mem_append.mp hm with ha | hc
          · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
            have p2 := List.count_pos_iff.mpr hw; omega
          · have p1 := List.count_pos_iff.mpr hc; have p2 := List.count_pos_iff.mpr hw; omega
        exact (hf1_frame w hwn).trans (hcl w (List.mem_of_mem_drop hw))
      have hf_rec_frame := ptriRowsFwd_frame zpad x prodAct hm hpa (i + 1) (hold.drop k) (by omega) (by omega)
        hnd_rec (by rw [show x.length - (i + 1) = k by omega]; simp; omega) f1 [] hf1_cl
      rw [run_append]
      generalize m.take _ = m1; generalize m.drop _ = m2
      set t1 := run (ptriRowsRev zpad x prodAct (i + 1) (hold.drop k)) m1 s1
      have ht1 := ih (i + 1) (by omega) (hold.drop k) (by omega) (by omega) hnd_rec (by rw [hd]; simp; omega)
        f1 s1 m1 hf1_cl (fun w hw => by
          rw [← hfwd_eq]; apply hagree w
          simp only [List.mem_cons, List.mem_append] at hw ⊢
          rcases hw with rfl | ((h1 | h2) | h3)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr (List.mem_of_mem_drop h3)))
      have ht1_agree : ∀ w ∈ xi :: zpad :: (op ++ acc ++ cars), t1.basis w = f1.basis w := by
        intro w hw
        by_cases hwa : w ∈ prodAct
        · exact ht1.2.1 w hwa
        · have hwn_rec : w ∉ prodAct ++ hold.drop k := fun hm => by
            rcases List.mem_append.mp hm with ha | hh
            · exact hwa ha
            · have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
              have h_all := hcnt w
              conv at h_all => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
              have p_hh := List.count_pos_iff.mpr hh
              simp only [List.mem_cons, List.mem_append] at hw
              rcases hw with rfl | rfl | ((hop | ha) | hc)
              · have p1 := List.count_pos_iff.mpr (show xi ∈ x from List.getElem_mem (show i < x.length by omega)); omega
              · simp only [beq_self_eq_true, ↓reduceIte] at h_all; omega
              · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hop); omega
              · exact hwa (List.mem_of_mem_drop (List.mem_of_mem_take ha))
              · have p1 := List.count_pos_iff.mpr hc; omega
          have hw_all : w ∈ zpad :: (x ++ prodAct ++ hold) := by
            simp only [List.mem_cons, List.mem_append] at hw ⊢
            rcases hw with rfl | rfl | ((hop | ha) | hc)
            · exact Or.inr (Or.inl (Or.inl (List.getElem_mem _)))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop hop)))
            · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ha))))
            · exact Or.inr (Or.inr (List.mem_of_mem_take hc))
          rw [ht1.2.2.2 w hwn_rec, hagree w hw_all, hfwd_eq, hf_rec_frame w hwn_rec]
      have ht2 := ptriRowUnkeep_roundtrip xi zpad op acc cars hsub_nd (by omega) (by omega) s0 t1 m2
        (fun w hw => hcl w (List.mem_of_mem_take hw)) ht1_agree
      refine ⟨ht2.1.trans ht1.1, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · by_cases hwa : w ∈ acc
        · exact ht2.2.1 w hwa
        · have hwc : w ∉ cars := fun hc => by
            have := hcnt w; have p1 := List.count_pos_iff.mpr hw
            have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hc)
            simp only [List.count_cons, List.count_append] at this; omega
          have hwn : w ∉ acc ++ cars := by simp [hwa, hwc]
          rw [ht2.2.2.2 w hwn, ht1.2.1 w hw, hf1_frame w hwn]
      · have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        rw [hsp] at hw
        rcases List.mem_append.mp hw with hc | hd_mem
        · exact ht2.2.2.1 w hc
        · have hwn : w ∉ acc ++ cars := fun hm => by
            have h_all := hcnt w
            conv at h_all => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
            have p2 := List.count_pos_iff.mpr hd_mem
            rcases List.mem_append.mp hm with ha | hc
            · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha)); omega
            · have p1 := List.count_pos_iff.mpr hc; omega
          rw [ht2.2.2.2 w hwn, ht1.2.2.1 w hd_mem]
      · have hwn1 : w ∉ acc ++ cars := fun hm => hw (by
          rcases List.mem_append.mp hm with ha | hc
          · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
          · exact List.mem_append_right _ (List.mem_of_mem_take hc))
        have hwn2 : w ∉ prodAct ++ hold.drop k := fun hm => hw (by
          rcases List.mem_append.mp hm with ha | hh
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_of_mem_drop hh))
        rw [ht2.2.2.2 w hwn1, ht1.2.2.2 w hwn2]
    · rw [dif_neg h]
      have hfwd_nil : ptriRowsFwd zpad x prodAct i hold = [] := by unfold ptriRowsFwd; rw [dif_neg h]
      refine ⟨rfl, fun w hw => ?_, fun w hw => ?_, fun _ _ => rfl⟩
      · have ha := hagree w (by simp [hw]); rwa [hfwd_nil] at ha
      · have ha := hagree w (by simp [hw]); rw [hfwd_nil] at ha; exact ha.trans (hcl w hw)

/-- Exact correctness of `ptriLeafFwd`: computes `2 * regValue prodAct = ptriVal |x| (regValue x)`
    with `+1` phase, modifying only `prodAct ++ hold`. -/
theorem ptriLeafFwd_correct (zpad : Wire) (x prodAct hold : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ hold.length)
    (hnd : (zpad :: (x ++ prodAct ++ hold)).Nodup)
    (s : State) (m : List Bool)
    (hz : s.basis zpad = false)
    (hpa0 : ∀ w ∈ prodAct, s.basis w = false)
    (hho0 : ∀ w ∈ hold, s.basis w = false) :
    (run (ptriLeafFwd zpad x prodAct hold) m s).phase = s.phase ∧
    (∀ w, w ∉ prodAct ++ hold → (run (ptriLeafFwd zpad x prodAct hold) m s).basis w = s.basis w) ∧
    2 * (regValue prodAct (run (ptriLeafFwd zpad x prodAct hold) m s).basis : Int) =
      ptriVal x.length (regValue x s.basis : Int) := by
  cases x with
  | nil => simp at hm
  | cons x0 xs =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_r0 : (x0 :: (xs ++ prodAct.take xs.length)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w
      have hw := hcnt w
      have hsp : prodAct = prodAct.take xs.length ++ prodAct.drop xs.length := (List.take_append_drop xs.length prodAct).symm
      conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
      simp only [List.count_cons, List.count_append] at hw ⊢; omega
    unfold ptriLeafFwd; rw [run_append]
    generalize m.take _ = m1; generalize m.drop _ = m2
    set s1 := run (ptriRow0 x0 xs (prodAct.take xs.length)) m1 s
    have hr0 := ptriRow0_run x0 xs (prodAct.take xs.length) (by simp [hpa]; omega) hnd_r0 s m1
    have hs1_z : s1.basis zpad = false := by
      have hzn : zpad ∉ prodAct.take xs.length := fun hm => by
        have := hcnt zpad; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
        simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      exact (hr0.2.1 zpad hzn).trans hz
    have hs1_ho : ∀ w ∈ hold, s1.basis w = false := fun w hw => by
      have hwn : w ∉ prodAct.take xs.length := fun hm => by
        have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_cons, List.count_append] at this; omega
      exact (hr0.2.1 w hwn).trans (hho0 w hw)
    have hs1_zero_all : ∀ j, xs.length ≤ j → (hj : j < prodAct.length) → s1.basis prodAct[j] = false := fun j hj1 hj => by
      have hnd_pa : prodAct.Nodup := by
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hwn : prodAct[j] ∉ prodAct.take xs.length := fun hm => by
        have hsp : prodAct = prodAct.take xs.length ++ prodAct.drop xs.length := (List.take_append_drop xs.length prodAct).symm
        have hmem_d : prodAct[j] ∈ prodAct.drop xs.length := by
          have heq : prodAct[j] = (prodAct.drop xs.length)[j - xs.length]'(by simp; omega) := by
            simp [List.getElem_drop, Nat.add_sub_cancel' hj1]
          rw [heq]; exact List.getElem_mem _
        have hnd_sp : (prodAct.take xs.length ++ prodAct.drop xs.length).Nodup := hsp ▸ hnd_pa
        have hc := List.nodup_iff_count.mp hnd_sp prodAct[j]
        have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hmem_d
        simp only [List.count_append] at hc; omega
      exact (hr0.2.1 prodAct[j] hwn).trans (hpa0 prodAct[j] (List.getElem_mem hj))
    have hs1_zero : ∀ j, (x0 :: xs).length - 1 + 1 ≤ j → (hj : j < prodAct.length) → s1.basis prodAct[j] = false :=
      fun j hj1 hj => hs1_zero_all j (by simp at hj1; omega) hj
    have hs1_x : regValue (x0 :: xs) s1.basis = regValue (x0 :: xs) s.basis :=
      regValue_congr _ _ _ (fun w hw => hr0.2.1 w (fun hm => by
        have := hcnt w; have p1 := List.count_pos_iff.mpr hw
        have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
        simp only [List.count_cons, List.count_append] at this p1; omega))
    have hs1_pref : 2 * (regValue prodAct s1.basis : Int) = ptriPrefix (x0 :: xs).length (regValue (x0 :: xs) s1.basis) 0 := by
      have hdrop0 : ∀ w ∈ prodAct.drop xs.length, s1.basis w = false := fun w hw => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hj : xs.length + k < prodAct.length := by simp at hk; omega
        have heq : (prodAct.drop xs.length)[k]'hk = prodAct[xs.length + k]'hj := by simp [List.getElem_drop]
        rw [heq]; exact hs1_zero_all (xs.length + k) (by omega) hj
      rw [regValue_eq_take_of_drop_zero prodAct xs.length s1.basis hdrop0, hs1_x]
      have htak_len : (prodAct.take xs.length).length = xs.length := by simp [hpa]; omega
      have hx_div : regValue (x0 :: xs) s.basis / 2 = regValue xs s.basis := by
        simpa [pow_one] using (regValue_drop_eq (x0 :: xs) 1 (by simp) s.basis).symm
      have hx_mod : (s.basis x0).toNat = regValue (x0 :: xs) s.basis % 2 := by
        simpa [pow_zero, Nat.div_one] using regValue_getElem_bit (x0 :: xs) 0 (by simp) s.basis
      have hrv_tak : regValue (prodAct.take xs.length) s1.basis =
          if s.basis x0 then regValue xs s.basis else 2 ^ xs.length - 1 - regValue xs s.basis := by
        have hbits : ∀ (j : Nat) (hj : j < xs.length),
            s1.basis ((prodAct.take xs.length)[j]'(by omega)) = (s.basis xs[j] ^^ !s.basis x0) := fun j hj => by
          have h1 := hr0.2.2 j (by omega)
          have h0 : s.basis ((prodAct.take xs.length)[j]'(by omega)) = false :=
            hpa0 _ (List.mem_of_mem_take (List.getElem_mem _))
          rw [h1, h0, Bool.false_xor]
        have hidx : ∀ (l1 l2 : List Wire) (f1 f2 : BasisState) (hl : l1.length = l2.length),
            (∀ (j : Nat) (hj : j < l1.length), f1 l1[j] = f2 (l2[j]'(by omega))) →
            regValue l1 f1 = regValue l2 f2 := by
          intro l1; induction l1 with
          | nil =>
            intro l2 _ _ hl _
            cases l2 with
            | nil => rfl
            | cons _ _ => simp at hl
          | cons a as ih =>
            intro l2 f1 f2 hl hjb
            cases l2 with
            | nil => simp at hl
            | cons b bs =>
              have h0 := hjb 0 (by simp); simp only [List.getElem_cons_zero] at h0
              have htail := ih bs f1 f2 (by simpa using hl) (fun j hj => by
                simpa only [List.getElem_cons_succ] using hjb (j + 1) (by simp; omega))
              dsimp only [regValue] at htail ⊢
              simp only [List.foldr_cons, h0, htail]
        cases hx0 : s.basis x0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 := hidx (prodAct.take xs.length) xs s1.basis (fun w => !s.basis w) htak_len (fun j hj => by
            have hb := hbits j (by omega); rw [hb, hx0]; simp [Bool.xor_true])
          rw [h1, regValue_complement]
        · simp only [↓reduceIte]
          exact hidx (prodAct.take xs.length) xs s1.basis s.basis htak_len (fun j hj => by
            have hb := hbits j (by omega); rw [hb, hx0]; simp [Bool.xor_false])
      unfold ptriPrefix; dsimp only
      rw [hx_div, hrv_tak, List.length_cons, Nat.add_sub_cancel]
      have hxs_lt : regValue xs s.basis < 2 ^ xs.length := regValue_lt xs s.basis
      cases hx0 : s.basis x0
      · have hm0 : regValue (x0 :: xs) s.basis % 2 = 0 := by rw [← hx_mod, hx0]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hm0, show (0 : Nat) ≠ 1 by decide]
        have hsub_i : ((2 ^ xs.length - 1 - regValue xs s.basis : Nat) : Int) = (2 ^ xs.length : Int) - 1 - ((regValue xs s.basis : Nat) : Int) := by
          have : (2 ^ xs.length - 1 - regValue xs s.basis : Nat) + regValue xs s.basis + 1 = 2 ^ xs.length := by omega
          have hi : ((2 ^ xs.length - 1 - regValue xs s.basis : Nat) : Int) + ((regValue xs s.basis : Nat) : Int) + 1 = (2 ^ xs.length : Int) := by exact_mod_cast this
          omega
        rw [hsub_i]
      · have hm1 : regValue (x0 :: xs) s.basis % 2 = 1 := by rw [← hx_mod, hx0]; rfl
        simp only [↓reduceIte, hm1]
    have htri_ho : triSum ((x0 :: xs).length - 1) ≤ hold.length := by
      have ht := triSum_eq xs.length
      simp only [List.length_cons, Nat.add_sub_cancel] at hho ⊢
      have : xs.length + 1 - 2 = xs.length - 1 := by omega
      rw [this] at hho; omega
    have hrf := ptriRowsFwd_correct zpad (x0 :: xs) prodAct hm hpa 1 hold (by omega) (by omega) hnd htri_ho
      s1 m2 hs1_z hs1_ho hs1_zero hs1_pref
    refine ⟨hrf.1.trans hr0.1, fun w hw => ?_, by rw [hrf.2.2, hs1_x]⟩
    have hwt : w ∉ prodAct.take xs.length := fun hm => hw (List.mem_append_left _ (List.mem_of_mem_take hm))
    exact (hrf.2.1 w hw).trans (hr0.2.1 w hwt)

/-- Exact `0`-Toffoli roundtrip of `ptriLeafRev`: clears `prodAct` and `hold` back to `false`
    with `+1` phase and preserves all wires outside `prodAct ++ hold` for EVERY `m`. -/
theorem ptriLeafRev_roundtrip (zpad : Wire) (x prodAct hold : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ hold.length)
    (hnd : (zpad :: (x ++ prodAct ++ hold)).Nodup)
    (s0 s1 : State) (m : List Bool)
    (hpa0 : ∀ w ∈ prodAct, s0.basis w = false)
    (hho0 : ∀ w ∈ hold, s0.basis w = false)
    (hagree : ∀ w ∈ zpad :: (x ++ prodAct ++ hold),
      s1.basis w = (run (ptriLeafFwd zpad x prodAct hold) [] s0).basis w) :
    (run (ptriLeafRev zpad x prodAct hold) m s1).phase = s1.phase ∧
    (∀ w ∈ prodAct, (run (ptriLeafRev zpad x prodAct hold) m s1).basis w = false) ∧
    (∀ w ∈ hold, (run (ptriLeafRev zpad x prodAct hold) m s1).basis w = false) ∧
    (∀ w, w ∉ prodAct ++ hold → (run (ptriLeafRev zpad x prodAct hold) m s1).basis w = s1.basis w) := by
  cases x with
  | nil => simp at hm
  | cons x0 xs =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_r0 : (x0 :: (xs ++ prodAct.take xs.length)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w
      have hw := hcnt w
      have hsp : prodAct = prodAct.take xs.length ++ prodAct.drop xs.length := (List.take_append_drop xs.length prodAct).symm
      conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
      simp only [List.count_cons, List.count_append] at hw ⊢; omega
    set f1 := run (ptriRow0 x0 xs (prodAct.take xs.length)) [] s0
    have hf1 := ptriRow0_run x0 xs (prodAct.take xs.length) (by simp [hpa]; omega) hnd_r0 s0 []
    have hf1_ho : ∀ w ∈ hold, f1.basis w = false := fun w hw => by
      have hwn : w ∉ prodAct.take xs.length := fun hm => by
        have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_cons, List.count_append] at this; omega
      exact (hf1.2.1 w hwn).trans (hho0 w hw)
    have hfwd_eq : run (ptriLeafFwd zpad (x0 :: xs) prodAct hold) [] s0 =
        run (ptriRowsFwd zpad (x0 :: xs) prodAct 1 hold) [] f1 := by
      simp only [ptriLeafFwd, run_append, List.take_nil, List.drop_nil]; rfl
    have htri_ho : triSum ((x0 :: xs).length - 1) ≤ hold.length := by
      have ht := triSum_eq xs.length
      simp only [List.length_cons, Nat.add_sub_cancel] at hho ⊢
      have : xs.length + 1 - 2 = xs.length - 1 := by omega
      rw [this] at hho; omega
    unfold ptriLeafRev; rw [run_append]
    generalize m.take _ = m1; generalize m.drop _ = m2
    set t1 := run (ptriRowsRev zpad (x0 :: xs) prodAct 1 hold) m1 s1
    have ht1 := ptriRowsRev_roundtrip zpad (x0 :: xs) prodAct hm hpa 1 hold (by omega) (by omega)
      hnd htri_ho f1 s1 m1 hf1_ho (fun w hw => by rw [← hfwd_eq]; exact hagree w hw)
    have ht2 := ptriRow0_run x0 xs (prodAct.take xs.length) (by simp [hpa]; omega) hnd_r0 t1 m2
    have hfwd_frame := ptriRowsFwd_frame zpad (x0 :: xs) prodAct hm hpa 1 hold (by omega) (by omega)
      hnd htri_ho f1 [] hf1_ho
    have ht1_x : ∀ w ∈ x0 :: xs, t1.basis w = s0.basis w := fun w hw => by
      have hwn : w ∉ prodAct ++ hold := fun hm => by
        have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_cons, List.count_append] at this p1 p2; omega
      have hwt : w ∉ prodAct.take xs.length := fun hm => hwn (List.mem_append_left _ (List.mem_of_mem_take hm))
      have hw_mem : w ∈ zpad :: ((x0 :: xs) ++ prodAct ++ hold) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hw))
      rw [ht1.2.2.2 w hwn, hagree w hw_mem, hfwd_eq, hfwd_frame w hwn, hf1.2.1 w hwt]
    refine ⟨ht2.1.trans ht1.1, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · by_cases hwt : w ∈ prodAct.take xs.length
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwt
        have hlen_t : (prodAct.take xs.length).length = xs.length := by simp [hpa]; omega
        rw [ht2.2.2 j hj, ht1.2.1 _ hw, hf1.2.2 j hj]
        have hx0_eq : t1.basis x0 = s0.basis x0 := ht1_x x0 List.mem_cons_self
        have hxj_eq : t1.basis (xs[j]'(by omega)) = s0.basis (xs[j]'(by omega)) :=
          ht1_x _ (List.mem_cons_of_mem _ (List.getElem_mem _))
        rw [hx0_eq, hxj_eq, hpa0 _ hw]
        cases s0.basis (xs[j]'(by omega)) <;> cases s0.basis x0 <;> rfl
      · rw [ht2.2.1 w hwt, ht1.2.1 w hw, hf1.2.1 w hwt, hpa0 w hw]
    · have hwt : w ∉ prodAct.take xs.length := fun hm => by
        have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_cons, List.count_append] at this; omega
      rw [ht2.2.1 w hwt, ht1.2.2.1 w hw]
    · have hwt : w ∉ prodAct.take xs.length := fun hm => hw (List.mem_append_left _ (List.mem_of_mem_take hm))
      rw [ht2.2.1 w hwt, ht1.2.2.2 w hw]

-- `ptriLeafFwd` / `ptriLeafRev` wires, physical, and gateSlots bounds:
private theorem ptriRowsFwd_wires_phys_slots (zpad : Wire) (x prodAct : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2) :
    ∀ i hold, 1 ≤ i → i ≤ x.length - 1 →
      (zpad :: (x ++ prodAct ++ hold)).Nodup →
      triSum (x.length - i) ≤ hold.length →
      ECDSAAdd.wires (ptriRowsFwd zpad x prodAct i hold) ⊆ (zpad :: (x ++ prodAct ++ hold)).toFinset ∧
      GatePhysical (ptriRowsFwd zpad x prodAct i hold) ∧
      gateSlots (ptriRowsFwd zpad x prodAct i hold) ≤ 16 * (x.length - i) * x.length := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero => intro _ _ _ _ _; omega
  | succ d ih =>
    intro hold hi1 hile hnd hho
    unfold ptriRowsFwd
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hcnt := List.nodup_iff_count.mp hnd
      set xi := x[i]'(by omega)
      set op := x.drop (i + 1)
      set acc := (prodAct.drop (2 * i)).take (k + 1)
      set cars := hold.take k
      have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
      have hop_len : op.length = k := by simp [op, k]; omega
      have hacc_len : acc.length = k + 1 := by simp [acc, k, hpa]; omega
      have hcar_len : cars.length = k := by simp [cars]; omega
      have hsub_nd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hw := hcnt w
        have hxi_sp : x = x.take i ++ [xi] ++ op := by
          have h1 := (List.take_append_drop i x).symm
          have h2 : x.drop i = xi :: op := List.drop_eq_getElem_cons (by omega)
          rw [List.append_assoc, show [xi] ++ op = xi :: op from rfl, ← h2, ← h1]
        have hpa_sp : prodAct = prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1)) := by
          have h1 : prodAct.drop (2 * i) = acc ++ prodAct.drop (2 * i + (k + 1)) := by
            simpa [acc, List.drop_drop, Nat.add_comm] using (List.take_append_drop (k + 1) (prodAct.drop (2 * i))).symm
          rw [List.append_assoc, ← h1, List.take_append_drop]
        have hho_sp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hxi_sp, hpa_sp, hho_sp]
        simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
      have hnd_add : (xi :: ((op ++ [zpad]) ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp hsub_nd u
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hnd_rec : (zpad :: (x ++ prodAct ++ hold.drop k)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        have hw := hcnt w
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
        simp only [List.count_cons, List.count_append] at hw ⊢; omega
      have hrec := ih (i + 1) (by omega) (hold.drop k) (by omega) (by omega) hnd_rec (by rw [hd]; simp; omega)
      have hxi_not_acc : xi ∉ acc := fun hm => by
        have := List.nodup_iff_count.mp hsub_nd xi; have p1 := List.count_pos_iff.mpr hm
        simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hxi_not_tak : xi ∉ acc.take k := fun hm => hxi_not_acc (List.mem_of_mem_take hm)
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [wires_append, Finset.mem_union] at hw
        rcases hw with hw1 | hw2
        · unfold ptriRowKeep at hw1
          rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hw1
          have hmem : w ∈ xi :: zpad :: (op ++ acc ++ cars) := by
            rcases hw1 with (ha | hb) | hc
            · have h1 := List.mem_toFinset.mp (ctrlNotOnZero_wires xi (acc.take op.length) ha)
              simp only [List.mem_cons] at h1
              rcases h1 with rfl | h1
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take h1))))
            · have h1 := List.mem_toFinset.mp (addKeep_wires (op ++ [zpad]) acc cars xi (by simp [hop_len, hacc_len]) (by omega) hb)
              simp only [List.mem_cons, List.mem_append, List.mem_singleton] at h1 ⊢; tauto
            · have h1 := List.mem_toFinset.mp (ctrlNotOnZero_wires xi acc hc)
              simp only [List.mem_cons, List.mem_append] at h1 ⊢; tauto
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hmem ⊢
          rcases hmem with rfl | rfl | ((hop_m | ha_m) | hc_m)
          · exact Or.inr (Or.inl (Or.inl (List.getElem_mem _)))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop hop_m)))
          · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ha_m))))
          · exact Or.inr (Or.inr (List.mem_of_mem_take hc_m))
        · have h1 := List.mem_toFinset.mp (hrec.1 hw2)
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
          rcases h1 with rfl | ((h1 | h2) | h3)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr (List.mem_of_mem_drop h3))
      · rw [gatePhysical_append]
        refine ⟨?_, hrec.2.1⟩
        unfold ptriRowKeep; rw [gatePhysical_append, gatePhysical_append]
        exact ⟨⟨ctrlNotOnZero_physical xi (acc.take op.length) (by simpa [hop_len] using hxi_not_tak),
          addKeep_physical (op ++ [zpad]) acc cars xi hnd_add (by simp [hop_len, hacc_len]) (by omega)⟩,
          ctrlNotOnZero_physical xi acc hxi_not_acc⟩
      · rw [gateSlots_append]; unfold ptriRowKeep; rw [gateSlots_append, gateSlots_append]
        have hc1 := (ctrlNotOnZero_counts xi (acc.take op.length)).2.2
        have hc2 := (ctrlNotOnZero_counts xi acc).2.2
        have ha := addKeep_gateSlots_le (op ++ [zpad]) acc cars xi (by simp [hop_len, hacc_len]) (by omega)
        have hs_row : gateSlots (ctrlNotOnZero xi (acc.take op.length)) +
            gateSlots (addKeep (op ++ [zpad]) acc cars xi) + gateSlots (ctrlNotOnZero xi acc) ≤ 16 * x.length := by
          rw [hc1, hc2]; simp only [List.length_take, hop_len, hacc_len] at ha ⊢; omega
        have hmul : 16 * (d + 1) * x.length = 16 * x.length + 16 * d * x.length := by ring
        rw [hmul]; linarith [hrec.2.2, hs_row]
    · rw [dif_neg h]
      exact ⟨fun _ hw => by simp [ECDSAAdd.wires] at hw, by simp [GatePhysical], by simp [gateSlots]⟩

private theorem ptriRowsRev_wires_phys_slots (zpad : Wire) (x prodAct : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2) :
    ∀ i hold, 1 ≤ i → i ≤ x.length - 1 →
      (zpad :: (x ++ prodAct ++ hold)).Nodup →
      triSum (x.length - i) ≤ hold.length →
      ECDSAAdd.wires (ptriRowsRev zpad x prodAct i hold) ⊆ (zpad :: (x ++ prodAct ++ hold)).toFinset ∧
      GatePhysical (ptriRowsRev zpad x prodAct i hold) ∧
      gateSlots (ptriRowsRev zpad x prodAct i hold) ≤ 16 * (x.length - i) * x.length := by
  intro i
  induction hfuel : x.length - i generalizing i with
  | zero => intro _ _ _ _ _; omega
  | succ d ih =>
    intro hold hi1 hile hnd hho
    unfold ptriRowsRev
    by_cases h : i + 1 < x.length
    · rw [dif_pos h]
      set k := x.length - 1 - i
      have hd : d = k := by omega
      have hcnt := List.nodup_iff_count.mp hnd
      set xi := x[i]'(by omega)
      set op := x.drop (i + 1)
      set acc := (prodAct.drop (2 * i)).take (k + 1)
      set cars := hold.take k
      have hho' : k + triSum k ≤ hold.length := by rw [hd] at hho; simpa [triSum] using hho
      have hop_len : op.length = k := by simp [op, k]; omega
      have hacc_len : acc.length = k + 1 := by simp [acc, k, hpa]; omega
      have hcar_len : cars.length = k := by simp [cars]; omega
      have hsub_nd : (xi :: zpad :: (op ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hw := hcnt w
        have hxi_sp : x = x.take i ++ [xi] ++ op := by
          have h1 := (List.take_append_drop i x).symm
          have h2 : x.drop i = xi :: op := List.drop_eq_getElem_cons (by omega)
          rw [List.append_assoc, show [xi] ++ op = xi :: op from rfl, ← h2, ← h1]
        have hpa_sp : prodAct = prodAct.take (2 * i) ++ acc ++ prodAct.drop (2 * i + (k + 1)) := by
          have h1 : prodAct.drop (2 * i) = acc ++ prodAct.drop (2 * i + (k + 1)) := by
            simpa [acc, List.drop_drop, Nat.add_comm] using (List.take_append_drop (k + 1) (prodAct.drop (2 * i))).symm
          rw [List.append_assoc, ← h1, List.take_append_drop]
        have hho_sp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hxi_sp, hpa_sp, hho_sp]
        simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
      have hnd_add : (xi :: ((op ++ [zpad]) ++ acc ++ cars)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp hsub_nd u
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hnd_rec : (zpad :: (x ++ prodAct ++ hold.drop k)).Nodup := by
        apply List.nodup_iff_count.mpr; intro w
        have hsp : hold = cars ++ hold.drop k := (List.take_append_drop k hold).symm
        have hw := hcnt w
        conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
        simp only [List.count_cons, List.count_append] at hw ⊢; omega
      have hrec := ih (i + 1) (by omega) (hold.drop k) (by omega) (by omega) hnd_rec (by rw [hd]; simp; omega)
      have hxi_not_acc : xi ∉ acc := fun hm => by
        have := List.nodup_iff_count.mp hsub_nd xi; have p1 := List.count_pos_iff.mpr hm
        simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
      have hxi_not_tak : xi ∉ acc.take k := fun hm => hxi_not_acc (List.mem_of_mem_take hm)
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        rw [wires_append, Finset.mem_union] at hw
        rcases hw with hw2 | hw1
        · have h1 := List.mem_toFinset.mp (hrec.1 hw2)
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
          rcases h1 with rfl | ((h1 | h2) | h3)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr (List.mem_of_mem_drop h3))
        · unfold ptriRowUnkeep at hw1
          rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hw1
          have hmem : w ∈ xi :: zpad :: (op ++ acc ++ cars) := by
            rcases hw1 with (hc | hb) | ha
            · have h1 := List.mem_toFinset.mp (ctrlNotOnZeroRev_wires xi acc hc)
              simp only [List.mem_cons, List.mem_append] at h1 ⊢; tauto
            · have h1 := List.mem_toFinset.mp (subKept_wires (op ++ [zpad]) acc cars xi (by simp [hop_len, hacc_len]) (by omega) hb)
              simp only [List.mem_cons, List.mem_append, List.mem_singleton] at h1 ⊢; tauto
            · have h1 := List.mem_toFinset.mp (ctrlNotOnZeroRev_wires xi (acc.take op.length) ha)
              simp only [List.mem_cons] at h1
              rcases h1 with rfl | h1
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take h1))))
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hmem ⊢
          rcases hmem with rfl | rfl | ((hop_m | ha_m) | hc_m)
          · exact Or.inr (Or.inl (Or.inl (List.getElem_mem _)))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop hop_m)))
          · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ha_m))))
          · exact Or.inr (Or.inr (List.mem_of_mem_take hc_m))
      · rw [gatePhysical_append]
        refine ⟨hrec.2.1, ?_⟩
        unfold ptriRowUnkeep; rw [gatePhysical_append, gatePhysical_append]
        exact ⟨⟨ctrlNotOnZeroRev_physical xi acc hxi_not_acc,
          subKept_physical (op ++ [zpad]) acc cars xi hnd_add (by simp [hop_len, hacc_len]) (by omega)⟩,
          ctrlNotOnZeroRev_physical xi (acc.take op.length) (by simpa [hop_len] using hxi_not_tak)⟩
      · rw [gateSlots_append]; unfold ptriRowUnkeep; rw [gateSlots_append, gateSlots_append]
        have hc1 := (ctrlNotOnZeroRev_counts xi (acc.take op.length)).2.2
        have hc2 := (ctrlNotOnZeroRev_counts xi acc).2.2
        have ha := subKept_gateSlots_le (op ++ [zpad]) acc cars xi (by simp [hop_len, hacc_len]) (by omega)
        have hs_row : gateSlots (ctrlNotOnZeroRev xi acc) +
            gateSlots (subKept (op ++ [zpad]) acc cars xi) + gateSlots (ctrlNotOnZeroRev xi (acc.take op.length)) ≤ 16 * x.length := by
          rw [hc1, hc2]; simp only [List.length_take, hop_len, hacc_len] at ha ⊢; omega
        have hmul : 16 * (d + 1) * x.length = 16 * x.length + 16 * d * x.length := by ring
        rw [hmul]; linarith [hrec.2.2, hs_row]
    · rw [dif_neg h]
      exact ⟨fun _ hw => by simp [ECDSAAdd.wires] at hw, by simp [GatePhysical], by simp [gateSlots]⟩

theorem ptriLeafFwd_props (zpad : Wire) (x prodAct hold : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ hold.length)
    (hnd : (zpad :: (x ++ prodAct ++ hold)).Nodup) :
    ECDSAAdd.wires (ptriLeafFwd zpad x prodAct hold) ⊆ (zpad :: (x ++ prodAct ++ hold)).toFinset ∧
    GatePhysical (ptriLeafFwd zpad x prodAct hold) ∧
    gateSlots (ptriLeafFwd zpad x prodAct hold) ≤ 16 * x.length * x.length := by
  cases x with
  | nil => simp at hm
  | cons x0 xs =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_r0 : (x0 :: (xs ++ prodAct.take xs.length)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w
      have hw := hcnt w
      have hsp : prodAct = prodAct.take xs.length ++ prodAct.drop xs.length := (List.take_append_drop xs.length prodAct).symm
      conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
      simp only [List.count_cons, List.count_append] at hw ⊢; omega
    have htri_ho : triSum ((x0 :: xs).length - 1) ≤ hold.length := by
      have ht := triSum_eq xs.length
      simp only [List.length_cons, Nat.add_sub_cancel] at hho ⊢
      have : xs.length + 1 - 2 = xs.length - 1 := by omega
      rw [this] at hho; omega
    have hr0_w := ptriRow0_wires x0 xs (prodAct.take xs.length)
    have hr0_p := ptriRow0_physical x0 xs (prodAct.take xs.length) hnd_r0
    have hr0_s := (ptriRow0_counts x0 xs (prodAct.take xs.length) (by simp [hpa]; omega)).2.2
    have hrf := ptriRowsFwd_wires_phys_slots zpad (x0 :: xs) prodAct hm hpa 1 hold (by omega) (by omega) hnd htri_ho
    unfold ptriLeafFwd
    refine ⟨?_, ?_, ?_⟩
    · intro w hw; rw [wires_append, Finset.mem_union] at hw
      rcases hw with hw1 | hw2
      · have h1 := List.mem_toFinset.mp (hr0_w hw1)
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
        rcases h1 with rfl | h1 | h2
        · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h1)))
        · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h2)))
      · exact hrf.1 hw2
    · rw [gatePhysical_append]; exact ⟨hr0_p, hrf.2.1⟩
    · rw [gateSlots_append, hr0_s]
      have hle := hrf.2.2
      simp only [List.length_cons, Nat.add_sub_cancel] at hle ⊢
      nlinarith

theorem ptriLeafRev_props (zpad : Wire) (x prodAct hold : List Wire)
    (hm : 3 ≤ x.length) (hpa : prodAct.length = 2 * x.length - 2)
    (hho : (x.length - 1) * (x.length - 2) / 2 ≤ hold.length)
    (hnd : (zpad :: (x ++ prodAct ++ hold)).Nodup) :
    ECDSAAdd.wires (ptriLeafRev zpad x prodAct hold) ⊆ (zpad :: (x ++ prodAct ++ hold)).toFinset ∧
    GatePhysical (ptriLeafRev zpad x prodAct hold) ∧
    gateSlots (ptriLeafRev zpad x prodAct hold) ≤ 16 * x.length * x.length := by
  cases x with
  | nil => simp at hm
  | cons x0 xs =>
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd_r0 : (x0 :: (xs ++ prodAct.take xs.length)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w
      have hw := hcnt w
      have hsp : prodAct = prodAct.take xs.length ++ prodAct.drop xs.length := (List.take_append_drop xs.length prodAct).symm
      conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
      simp only [List.count_cons, List.count_append] at hw ⊢; omega
    have htri_ho : triSum ((x0 :: xs).length - 1) ≤ hold.length := by
      have ht := triSum_eq xs.length
      simp only [List.length_cons, Nat.add_sub_cancel] at hho ⊢
      have : xs.length + 1 - 2 = xs.length - 1 := by omega
      rw [this] at hho; omega
    have hr0_w := ptriRow0_wires x0 xs (prodAct.take xs.length)
    have hr0_p := ptriRow0_physical x0 xs (prodAct.take xs.length) hnd_r0
    have hr0_s := (ptriRow0_counts x0 xs (prodAct.take xs.length) (by simp [hpa]; omega)).2.2
    have hrr := ptriRowsRev_wires_phys_slots zpad (x0 :: xs) prodAct hm hpa 1 hold (by omega) (by omega) hnd htri_ho
    unfold ptriLeafRev
    refine ⟨?_, ?_, ?_⟩
    · intro w hw; rw [wires_append, Finset.mem_union] at hw
      rcases hw with hw2 | hw1
      · exact hrr.1 hw2
      · have h1 := List.mem_toFinset.mp (hr0_w hw1)
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
        rcases h1 with rfl | h1 | h2
        · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr h1)))
        · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h2)))
    · rw [gatePhysical_append]; exact ⟨hrr.2.1, hr0_p⟩
    · rw [gateSlots_append, hr0_s]
      have hle := hrr.2.2
      simp only [List.length_cons, Nat.add_sub_cancel] at hle ⊢
      nlinarith

attribute [local irreducible] ptriLeafFwd ptriLeafRev

-- ============================================================================
-- SECTION 4B: `REDC(16)` FORWARD & INVERSE CORRECTNESS, GUARDS & CARDINALITY
-- ============================================================================

private theorem zmod_pow2_mul_mod (k m a : Nat) (hkm : k + m = 16) :
    ((2 ^ k * (a % 2 ^ m) : Nat) : ZMod (2 ^ 16)) = (2 ^ k : ZMod (2 ^ 16)) * (a : ZMod (2 ^ 16)) := by
  have h1 : 2 ^ k * a = 2 ^ k * (a % 2 ^ m) + 2 ^ 16 * (a / 2 ^ m) := by
    have hd := Nat.div_add_mod a (2 ^ m)
    have hp : 2 ^ k * 2 ^ m = 2 ^ 16 := by rw [← pow_add, hkm]
    calc 2 ^ k * a = 2 ^ k * (2 ^ m * (a / 2 ^ m) + a % 2 ^ m) := by rw [hd]
      _ = (2 ^ k * 2 ^ m) * (a / 2 ^ m) + 2 ^ k * (a % 2 ^ m) := by ring
      _ = 2 ^ k * (a % 2 ^ m) + 2 ^ 16 * (a / 2 ^ m) := by rw [hp]; ring
  have hc := congrArg (fun n : Nat => (n : ZMod (2 ^ 16))) h1
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hc
  have h1' : ((2 ^ k * (a % 2 ^ m) : Nat) : ZMod (2 ^ 16)) = ((2 ^ k : Nat) : ZMod (2 ^ 16)) * (a : ZMod (2 ^ 16)) := by
    rw [Nat.cast_mul]; exact hc.symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1'

private theorem addShift16_zmod (k : Nat) (hk : k < 16) (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : car.length + 1 = 16 - k)
    (hnd : (cin0 :: (src ++ dst ++ car)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false) (hcl : ∀ w ∈ car, s.basis w = false) :
    let out := run (addInPlace (src.take (16 - k)) (dst.drop k) car cin0) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) ∧
    ((regValue dst out.basis : Nat) : ZMod (2 ^ 16)) =
      ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) + (2 ^ k : ZMod (2 ^ 16)) * ((regValue src s.basis : Nat) : ZMod (2 ^ 16)) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (cin0 :: (src.take (16 - k) ++ dst.drop k ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hs_sp : src = src.take (16 - k) ++ src.drop (16 - k) := (List.take_append_drop (16 - k) src).symm
    have hd_sp : dst = dst.take k ++ dst.drop k := (List.take_append_drop k dst).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hs_sp, hd_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hadd := addInPlace_correct (src.take (16 - k)) (dst.drop k) car cin0 hnd_sub
    (by simp [hs, hd]) (by simp [hd]; omega) s m hcl
  refine ⟨hadd.1, fun w hw => hadd.2.1 w (fun hm => hw (List.mem_of_mem_drop hm)), ?_⟩
  have hdst_sp : dst = dst.take k ++ dst.drop k := (List.take_append_drop k dst).symm
  have htak_len : (dst.take k).length = k := by simp [hd]; omega
  have hdrop_len : (dst.drop k).length = 16 - k := by simp [hd]
  have htak_eq : regValue (dst.take k) (run (addInPlace (src.take (16 - k)) (dst.drop k) car cin0) m s).basis =
      regValue (dst.take k) s.basis :=
    regValue_congr _ _ _ (fun w hw => hadd.2.1 w (fun hm => by
      have hw1 := hcnt w
      conv at hw1 => lhs; simp only [List.count_cons, List.count_append]; rw [hdst_sp]
      have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at hw1; omega))
  have hsrc_tak : regValue (src.take (16 - k)) s.basis = regValue src s.basis % 2 ^ (16 - k) :=
    regValue_take_eq src (16 - k) (by omega) s.basis
  have hval_out : regValue dst (run (addInPlace (src.take (16 - k)) (dst.drop k) car cin0) m s).basis =
      regValue (dst.take k) s.basis +
      2 ^ k * ((regValue src s.basis % 2 ^ (16 - k) + regValue (dst.drop k) s.basis) % 2 ^ (16 - k)) := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len, htak_eq, hadd.2.2, hcin, Bool.toNat_false, Nat.add_zero, hsrc_tak, hdrop_len]
  have hval_in : regValue dst s.basis = regValue (dst.take k) s.basis + 2 ^ k * regValue (dst.drop k) s.basis := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len]
  have hsrc_mod : (2 ^ k : ZMod (2 ^ 16)) * ((regValue src s.basis % 2 ^ (16 - k) : Nat) : ZMod (2 ^ 16)) =
      (2 ^ k : ZMod (2 ^ 16)) * ((regValue src s.basis : Nat) : ZMod (2 ^ 16)) := by
    have h := zmod_pow2_mul_mod k (16 - k) (regValue src s.basis) (by omega)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [hval_out, hval_in, Nat.cast_add, Nat.cast_add,
      zmod_pow2_mul_mod k (16 - k) _ (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, mul_add, hsrc_mod]
  ring

private theorem subShift16_zmod (k : Nat) (hk : k < 16) (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : car.length + 1 = 16 - k)
    (hnd : (cin0 :: (src ++ dst ++ car)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false) (hcl : ∀ w ∈ car, s.basis w = false) :
    let out := run (subInPlace (src.take (16 - k)) (dst.drop k) car cin0) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) ∧
    ((regValue dst out.basis : Nat) : ZMod (2 ^ 16)) =
      ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) - (2 ^ k : ZMod (2 ^ 16)) * ((regValue src s.basis : Nat) : ZMod (2 ^ 16)) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (cin0 :: (src.take (16 - k) ++ dst.drop k ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hs_sp : src = src.take (16 - k) ++ src.drop (16 - k) := (List.take_append_drop (16 - k) src).symm
    have hd_sp : dst = dst.take k ++ dst.drop k := (List.take_append_drop k dst).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hs_sp, hd_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hsub := subInPlace_any_correct (src.take (16 - k)) (dst.drop k) car cin0 hnd_sub
    (by simp [hs, hd]) (by simp [hd]; omega) s m hcl
  refine ⟨hsub.1, fun w hw => hsub.2.1 w (fun hm => hw (List.mem_of_mem_drop hm)), ?_⟩
  have hdst_sp : dst = dst.take k ++ dst.drop k := (List.take_append_drop k dst).symm
  have htak_len : (dst.take k).length = k := by simp [hd]; omega
  have hdrop_len : (dst.drop k).length = 16 - k := by simp [hd]
  have htak_eq : regValue (dst.take k) (run (subInPlace (src.take (16 - k)) (dst.drop k) car cin0) m s).basis =
      regValue (dst.take k) s.basis :=
    regValue_congr _ _ _ (fun w hw => hsub.2.1 w (fun hm => by
      have hw1 := hcnt w
      conv at hw1 => lhs; simp only [List.count_cons, List.count_append]; rw [hdst_sp]
      have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at hw1; omega))
  have hsrc_tak : regValue (src.take (16 - k)) s.basis = regValue src s.basis % 2 ^ (16 - k) :=
    regValue_take_eq src (16 - k) (by omega) s.basis
  have hsrc_lt : regValue src s.basis % 2 ^ (16 - k) < 2 ^ (16 - k) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hval_out : regValue dst (run (subInPlace (src.take (16 - k)) (dst.drop k) car cin0) m s).basis =
      regValue (dst.take k) s.basis +
      2 ^ k * ((regValue (dst.drop k) s.basis + 2 ^ (16 - k) - regValue src s.basis % 2 ^ (16 - k)) % 2 ^ (16 - k)) := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len, htak_eq, hsub.2.2, hcin, Bool.toNat_false, Nat.sub_zero, hsrc_tak, hdrop_len]
  have hval_in : regValue dst s.basis = regValue (dst.take k) s.basis + 2 ^ k * regValue (dst.drop k) s.basis := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len]
  have hcast_sub : ((regValue (dst.drop k) s.basis + 2 ^ (16 - k) - regValue src s.basis % 2 ^ (16 - k) : Nat) : ZMod (2 ^ 16)) =
      (regValue (dst.drop k) s.basis : ZMod (2 ^ 16)) + (2 ^ (16 - k) : ZMod (2 ^ 16)) - ((regValue src s.basis % 2 ^ (16 - k) : Nat) : ZMod (2 ^ 16)) := by
    have hle : regValue src s.basis % 2 ^ (16 - k) ≤ regValue (dst.drop k) s.basis + 2 ^ (16 - k) := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have h2pow : (2 ^ k : ZMod (2 ^ 16)) * (2 ^ (16 - k) : ZMod (2 ^ 16)) = 0 := by
    rw [← pow_add, show k + (16 - k) = 16 by omega]; decide
  have hsrc_mod : (2 ^ k : ZMod (2 ^ 16)) * ((regValue src s.basis % 2 ^ (16 - k) : Nat) : ZMod (2 ^ 16)) =
      (2 ^ k : ZMod (2 ^ 16)) * ((regValue src s.basis : Nat) : ZMod (2 ^ 16)) := by
    have h := zmod_pow2_mul_mod k (16 - k) (regValue src s.basis) (by omega)
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [hval_out, hval_in, Nat.cast_add, Nat.cast_add,
      zmod_pow2_mul_mod k (16 - k) _ (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcast_sub, mul_sub, mul_add, h2pow, hsrc_mod]
  ring

private theorem addSelfShift8_zmod (dst car : List Wire) (cin0 : Wire)
    (hd : dst.length = 16) (hc : car.length + 1 = 8)
    (hnd : (cin0 :: (dst ++ car)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false) (hcl : ∀ w ∈ car, s.basis w = false) :
    let out := run (addInPlace (dst.take 8) (dst.drop 8) car cin0) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) ∧
    ((regValue dst out.basis : Nat) : ZMod (2 ^ 16)) =
      (257 : ZMod (2 ^ 16)) * ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) := by
  have hdst_sp : dst = dst.take 8 ++ dst.drop 8 := (List.take_append_drop 8 dst).symm
  have hnd_sub : (cin0 :: (dst.take 8 ++ dst.drop 8 ++ car)).Nodup := by simpa [← hdst_sp] using hnd
  have hadd := addInPlace_correct (dst.take 8) (dst.drop 8) car cin0 hnd_sub (by simp [hd]) (by simp [hd]; omega) s m hcl
  refine ⟨hadd.1, fun w hw => hadd.2.1 w (fun hm => hw (List.mem_of_mem_drop hm)), ?_⟩
  have hcnt := List.nodup_iff_count.mp hnd_sub
  have htak_eq : regValue (dst.take 8) (run (addInPlace (dst.take 8) (dst.drop 8) car cin0) m s).basis =
      regValue (dst.take 8) s.basis :=
    regValue_congr _ _ _ (fun w hw => hadd.2.1 w (fun hm => by
      have hw1 := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at hw1; omega))
  have htak_len : (dst.take 8).length = 8 := by simp [hd]
  have hdrop_len : (dst.drop 8).length = 8 := by simp [hd]
  have htak_mod : regValue (dst.take 8) s.basis = regValue dst s.basis % 2 ^ 8 := regValue_take_eq dst 8 (by omega) s.basis
  have hval_out : regValue dst (run (addInPlace (dst.take 8) (dst.drop 8) car cin0) m s).basis =
      regValue (dst.take 8) s.basis + 2 ^ 8 * ((regValue (dst.take 8) s.basis + regValue (dst.drop 8) s.basis) % 2 ^ 8) := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len, htak_eq, hadd.2.2, hcin, Bool.toNat_false, Nat.add_zero, hdrop_len]
  have hval_in : regValue dst s.basis = regValue (dst.take 8) s.basis + 2 ^ 8 * regValue (dst.drop 8) s.basis := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len]
  have hlo_mod : (2 ^ 8 : ZMod (2 ^ 16)) * ((regValue (dst.take 8) s.basis : Nat) : ZMod (2 ^ 16)) =
      (2 ^ 8 : ZMod (2 ^ 16)) * ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) := by
    rw [htak_mod]
    have h := zmod_pow2_mul_mod 8 8 (regValue dst s.basis) rfl
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [hval_out, Nat.cast_add, zmod_pow2_mul_mod 8 8 _ rfl, Nat.cast_add, mul_add, hlo_mod]
  have hvin_z : ((regValue (dst.take 8) s.basis : Nat) : ZMod (2 ^ 16)) +
      (2 ^ 8 : ZMod (2 ^ 16)) * ((regValue (dst.drop 8) s.basis : Nat) : ZMod (2 ^ 16)) =
      ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) := by
    rw [hval_in]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h257 : (257 : ZMod (2 ^ 16)) = 1 + 2 ^ 8 := by decide
  rw [h257]; linear_combination hvin_z

private theorem subSelfShift8_zmod (dst car : List Wire) (cin0 : Wire)
    (hd : dst.length = 16) (hc : car.length + 1 = 8)
    (hnd : (cin0 :: (dst ++ car)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false) (hcl : ∀ w ∈ car, s.basis w = false) :
    let out := run (subInPlace (dst.take 8) (dst.drop 8) car cin0) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) ∧
    ((regValue dst out.basis : Nat) : ZMod (2 ^ 16)) =
      (1 - 2 ^ 8 : ZMod (2 ^ 16)) * ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) := by
  have hdst_sp : dst = dst.take 8 ++ dst.drop 8 := (List.take_append_drop 8 dst).symm
  have hnd_sub : (cin0 :: (dst.take 8 ++ dst.drop 8 ++ car)).Nodup := by simpa [← hdst_sp] using hnd
  have hsub := subInPlace_any_correct (dst.take 8) (dst.drop 8) car cin0 hnd_sub (by simp [hd]) (by simp [hd]; omega) s m hcl
  refine ⟨hsub.1, fun w hw => hsub.2.1 w (fun hm => hw (List.mem_of_mem_drop hm)), ?_⟩
  have hcnt := List.nodup_iff_count.mp hnd_sub
  have htak_eq : regValue (dst.take 8) (run (subInPlace (dst.take 8) (dst.drop 8) car cin0) m s).basis =
      regValue (dst.take 8) s.basis :=
    regValue_congr _ _ _ (fun w hw => hsub.2.1 w (fun hm => by
      have hw1 := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at hw1; omega))
  have htak_len : (dst.take 8).length = 8 := by simp [hd]
  have hdrop_len : (dst.drop 8).length = 8 := by simp [hd]
  have htak_mod : regValue (dst.take 8) s.basis = regValue dst s.basis % 2 ^ 8 := regValue_take_eq dst 8 (by omega) s.basis
  have htak_lt : regValue (dst.take 8) s.basis < 2 ^ 8 := by
    simpa [htak_len] using regValue_lt (dst.take 8) s.basis
  have hval_out : regValue dst (run (subInPlace (dst.take 8) (dst.drop 8) car cin0) m s).basis =
      regValue (dst.take 8) s.basis + 2 ^ 8 * ((regValue (dst.drop 8) s.basis + 2 ^ 8 - regValue (dst.take 8) s.basis) % 2 ^ 8) := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len, htak_eq, hsub.2.2, hcin, Bool.toNat_false, Nat.sub_zero, hdrop_len]
  have hval_in : regValue dst s.basis = regValue (dst.take 8) s.basis + 2 ^ 8 * regValue (dst.drop 8) s.basis := by
    conv_lhs => arg 1; rw [hdst_sp]
    rw [regValue_append, htak_len]
  have hcast_sub : ((regValue (dst.drop 8) s.basis + 2 ^ 8 - regValue (dst.take 8) s.basis : Nat) : ZMod (2 ^ 16)) =
      (regValue (dst.drop 8) s.basis : ZMod (2 ^ 16)) + (2 ^ 8 : ZMod (2 ^ 16)) - (regValue (dst.take 8) s.basis : ZMod (2 ^ 16)) := by
    have hle : regValue (dst.take 8) s.basis ≤ regValue (dst.drop 8) s.basis + 2 ^ 8 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have h2pow : (2 ^ 8 : ZMod (2 ^ 16)) * (2 ^ 8 : ZMod (2 ^ 16)) = 0 := by decide
  have hlo_mod : (2 ^ 8 : ZMod (2 ^ 16)) * ((regValue (dst.take 8) s.basis : Nat) : ZMod (2 ^ 16)) =
      (2 ^ 8 : ZMod (2 ^ 16)) * ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) := by
    rw [htak_mod]
    have h := zmod_pow2_mul_mod 8 8 (regValue dst s.basis) rfl
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hvin_z : ((regValue (dst.take 8) s.basis : Nat) : ZMod (2 ^ 16)) +
      (2 ^ 8 : ZMod (2 ^ 16)) * ((regValue (dst.drop 8) s.basis : Nat) : ZMod (2 ^ 16)) =
      ((regValue dst s.basis : Nat) : ZMod (2 ^ 16)) := by
    rw [hval_in]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hval_out, Nat.cast_add, zmod_pow2_mul_mod 8 8 _ rfl, hcast_sub, mul_sub, mul_add, h2pow, hlo_mod]
  linear_combination hvin_z

theorem truncMulInv977_correct (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : 11 ≤ car.length)
    (hnd : (cin0 :: (src ++ dst ++ car)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false)
    (hdst0 : ∀ w ∈ dst, s.basis w = false) (hcl : ∀ w ∈ car, s.basis w = false) :
    (run (truncMulInv977 src dst car cin0) m s).phase = s.phase ∧
    (∀ w, w ∉ dst → (run (truncMulInv977 src dst car cin0) m s).basis w = s.basis w) ∧
    regValue dst (run (truncMulInv977 src dst car cin0) m s).basis =
      (inv977_16 * regValue src s.basis) % 2 ^ 16 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hsub_nd : ∀ n, (cin0 :: (src ++ dst ++ car.take n)).Nodup := fun n => by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hsp : car = car.take n ++ car.drop n := (List.take_append_drop n car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hself_nd : (cin0 :: (dst ++ car.take 7)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hsp : car = car.take 7 ++ car.drop 7 := (List.take_append_drop 7 car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_sd : (src ++ dst).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcin_not : cin0 ∉ dst := fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcar_not : ∀ w ∈ car, w ∉ dst := fun w hw hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega
  have hsrc_not : ∀ w ∈ src, w ∉ dst := fun w hw hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega
  unfold truncMulInv977
  rw [run_append, run_append, run_append, run_append]
  generalize ((((m.take _).take _).take _).take _) = m0
  generalize ((((m.take _).take _).take _).drop _) = m1
  generalize (((m.take _).take _).drop _) = m2
  generalize ((m.take _).drop _) = m3
  generalize (m.drop _) = m4
  set s0 := run (copyRegister none src dst) m0 s
  have h0 := copyRegister_correct none src dst (by omega) hnd_sd (by simp) s m0
  have hs0_dst : regValue dst s0.basis = regValue src s.basis := by
    rw [h0.2.2, (regValue_zero dst s.basis).mpr hdst0, copyValue, Nat.zero_xor]
  have step_inv : ∀ (st : State), (∀ w, w ∉ dst → st.basis w = s.basis w) →
      st.basis cin0 = false ∧ (∀ n, ∀ w ∈ car.take n, st.basis w = false) ∧ regValue src st.basis = regValue src s.basis :=
    fun st hf => ⟨(hf cin0 hcin_not).trans hcin,
      fun n w hw => (hf w (hcar_not w (List.mem_of_mem_take hw))).trans (hcl w (List.mem_of_mem_take hw)),
      regValue_congr _ _ _ (fun w hw => hf w (hsrc_not w hw))⟩
  have hi0 := step_inv s0 h0.2.1
  set s1 := run (subInPlace (src.take 12) (dst.drop 4) (car.take 11) cin0) m1 s0
  have h1 := subShift16_zmod 4 (by decide) src dst (car.take 11) cin0 hs hd (by simp; omega) (hsub_nd 11) s0 m1 hi0.1 (hi0.2.1 11)
  have hf1 : ∀ w, w ∉ dst → s1.basis w = s.basis w := fun w hw => (h1.2.1 w hw).trans (h0.2.1 w hw)
  have hi1 := step_inv s1 hf1
  set s2 := run (addInPlace (src.take 10) (dst.drop 6) (car.take 9) cin0) m2 s1
  have h2 := addShift16_zmod 6 (by decide) src dst (car.take 9) cin0 hs hd (by simp; omega) (hsub_nd 9) s1 m2 hi1.1 (hi1.2.1 9)
  have hf2 : ∀ w, w ∉ dst → s2.basis w = s.basis w := fun w hw => (h2.2.1 w hw).trans (hf1 w hw)
  have hi2 := step_inv s2 hf2
  set s3 := run (addInPlace (src.take 6) (dst.drop 10) (car.take 5) cin0) m3 s2
  have h3 := addShift16_zmod 10 (by decide) src dst (car.take 5) cin0 hs hd (by simp; omega) (hsub_nd 5) s2 m3 hi2.1 (hi2.2.1 5)
  have hf3 : ∀ w, w ∉ dst → s3.basis w = s.basis w := fun w hw => (h3.2.1 w hw).trans (hf2 w hw)
  have hi3 := step_inv s3 hf3
  set s4 := run (addInPlace (dst.take 8) (dst.drop 8) (car.take 7) cin0) m4 s3
  have h4 := addSelfShift8_zmod dst (car.take 7) cin0 hd (by simp; omega) hself_nd s3 m4 hi3.1 (hi3.2.1 7)
  refine ⟨h4.1.trans (h3.1.trans (h2.1.trans (h1.1.trans h0.1))),
    fun w hw => (h4.2.1 w hw).trans (hf3 w hw), ?_⟩
  have hz : ((regValue dst s4.basis : Nat) : ZMod (2 ^ 16)) = ((inv977_16 * regValue src s.basis : Nat) : ZMod (2 ^ 16)) := by
    rw [h4.2.2, h3.2.2, h2.2.2, h1.2.2, hs0_dst, hi2.2.2, hi1.2.2, hi0.2.2]
    have hcoeff : ((257 : ZMod (2 ^ 16)) * (1 - 2 ^ 4 + 2 ^ 6 + 2 ^ 10) : ZMod (2 ^ 16)) = (inv977_16 : ZMod (2 ^ 16)) := by decide
    rw [Nat.cast_mul, ← hcoeff]; ring
  have hv := congrArg ZMod.val hz
  have hlt : regValue dst s4.basis < 2 ^ 16 := hd ▸ regValue_lt dst s4.basis
  rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] at hv

theorem truncMulInv977Inv_correct (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : 11 ≤ car.length)
    (hnd : (cin0 :: (src ++ dst ++ car)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false) (hcl : ∀ w ∈ car, s.basis w = false)
    (hdst : regValue dst s.basis = (inv977_16 * regValue src s.basis) % 2 ^ 16) :
    (run (truncMulInv977Inv src dst car cin0) m s).phase = s.phase ∧
    (∀ w, w ∉ dst → (run (truncMulInv977Inv src dst car cin0) m s).basis w = s.basis w) ∧
    (∀ w ∈ dst, (run (truncMulInv977Inv src dst car cin0) m s).basis w = false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hsub_nd : ∀ n, (cin0 :: (src ++ dst ++ car.take n)).Nodup := fun n => by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hsp : car = car.take n ++ car.drop n := (List.take_append_drop n car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hself_nd : (cin0 :: (dst ++ car.take 7)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hsp : car = car.take 7 ++ car.drop 7 := (List.take_append_drop 7 car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_sd : (src ++ dst).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcin_not : cin0 ∉ dst := fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcar_not : ∀ w ∈ car, w ∉ dst := fun w hw hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega
  have hsrc_not : ∀ w ∈ src, w ∉ dst := fun w hw hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega
  have step_inv : ∀ (st : State), (∀ w, w ∉ dst → st.basis w = s.basis w) →
      st.basis cin0 = false ∧ (∀ n, ∀ w ∈ car.take n, st.basis w = false) ∧ regValue src st.basis = regValue src s.basis :=
    fun st hf => ⟨(hf cin0 hcin_not).trans hcin,
      fun n w hw => (hf w (hcar_not w (List.mem_of_mem_take hw))).trans (hcl w (List.mem_of_mem_take hw)),
      regValue_congr _ _ _ (fun w hw => hf w (hsrc_not w hw))⟩
  unfold truncMulInv977Inv
  rw [run_append, run_append, run_append, run_append]
  generalize ((((m.take _).take _).take _).take _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  set s1 := run (subInPlace (dst.take 8) (dst.drop 8) (car.take 7) cin0) m1 s
  have h1 := subSelfShift8_zmod dst (car.take 7) cin0 hd (by simp; omega) hself_nd s m1 hcin (fun w hw => hcl w (List.mem_of_mem_take hw))
  have hi1 := step_inv s1 h1.2.1
  set s2 := run (subInPlace (src.take 6) (dst.drop 10) (car.take 5) cin0) m2 s1
  have h2 := subShift16_zmod 10 (by decide) src dst (car.take 5) cin0 hs hd (by simp; omega) (hsub_nd 5) s1 m2 hi1.1 (hi1.2.1 5)
  have hf2 : ∀ w, w ∉ dst → s2.basis w = s.basis w := fun w hw => (h2.2.1 w hw).trans (h1.2.1 w hw)
  have hi2 := step_inv s2 hf2
  set s3 := run (subInPlace (src.take 10) (dst.drop 6) (car.take 9) cin0) m3 s2
  have h3 := subShift16_zmod 6 (by decide) src dst (car.take 9) cin0 hs hd (by simp; omega) (hsub_nd 9) s2 m3 hi2.1 (hi2.2.1 9)
  have hf3 : ∀ w, w ∉ dst → s3.basis w = s.basis w := fun w hw => (h3.2.1 w hw).trans (hf2 w hw)
  have hi3 := step_inv s3 hf3
  set s4 := run (addInPlace (src.take 12) (dst.drop 4) (car.take 11) cin0) m4 s3
  have h4 := addShift16_zmod 4 (by decide) src dst (car.take 11) cin0 hs hd (by simp; omega) (hsub_nd 11) s3 m4 hi3.1 (hi3.2.1 11)
  have hf4 : ∀ w, w ∉ dst → s4.basis w = s.basis w := fun w hw => (h4.2.1 w hw).trans (hf3 w hw)
  have hi4 := step_inv s4 hf4
  have hs4_eq : regValue dst s4.basis = regValue src s.basis := by
    have hz : ((regValue dst s4.basis : Nat) : ZMod (2 ^ 16)) = ((regValue src s.basis : Nat) : ZMod (2 ^ 16)) := by
      have hmod : (((inv977_16 * regValue src s.basis) % 2 ^ 16 : Nat) : ZMod (2 ^ 16)) =
          (inv977_16 : ZMod (2 ^ 16)) * (regValue src s.basis : ZMod (2 ^ 16)) := by
        have h := zmod_pow2_mul_mod 0 16 (inv977_16 * regValue src s.basis) rfl
        simpa only [pow_zero, one_mul, Nat.cast_mul] using h
      rw [h4.2.2, h3.2.2, h2.2.2, h1.2.2, hdst, hi3.2.2, hi2.2.2, hi1.2.2, hmod]
      have hcoeff : ((1 - 2 ^ 8 : ZMod (2 ^ 16)) * (inv977_16 : ZMod (2 ^ 16)) - 2 ^ 10 - 2 ^ 6 + 2 ^ 4 : ZMod (2 ^ 16)) = 1 := by decide
      linear_combination (regValue src s.basis : ZMod (2 ^ 16)) * hcoeff
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt (hd ▸ regValue_lt dst s4.basis), ZMod.val_natCast_of_lt (hs ▸ regValue_lt src s.basis)] at hv
  have h5 := copyRegister_correct none src dst (by omega) hnd_sd (by simp) s4 m5
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))),
    fun w hw => (h5.2.1 w hw).trans (hf4 w hw), ?_⟩
  apply (regValue_zero dst _).mp
  rw [h5.2.2, hs4_eq, copyValue, hi4.2.2, Nat.xor_self]

theorem mul977Keep_correct (u t28 hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = 16) (ht : t28.length = 28) (hh : hold.length = 53) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t28 ++ hold ++ z6)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false)
    (ht0 : ∀ w ∈ t28, s.basis w = false) (hh0 : ∀ w ∈ hold, s.basis w = false)
    (hz0 : ∀ w ∈ z6, s.basis w = false) :
    (run (mul977Keep u t28 hold z6 cin0) m s).phase = s.phase ∧
    (∀ w, w ∉ t28 ++ hold → (run (mul977Keep u t28 hold z6 cin0) m s).basis w = s.basis w) ∧
    regValue t28 (run (mul977Keep u t28 hold z6 cin0) m s).basis = 977 * regValue u s.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_t28 : t28.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_not : ((t28.drop 6).take 21).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hsp : t28 = t28.take 6 ++ (t28.drop 6).take 21 ++ t28.drop 27 := by
      have h1 : t28.drop 6 = (t28.drop 6).take 21 ++ t28.drop 27 := by
        simpa [List.drop_drop] using (List.take_append_drop 21 (t28.drop 6)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hw := List.nodup_iff_count.mp hnd_t28 w
    conv at hw => lhs; rw [hsp]
    simp only [List.count_append] at hw; omega
  have hnd_cp : (u ++ t28.take 16).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hsp : t28 = t28.take 16 ++ t28.drop 16 := (List.take_append_drop 16 t28).symm
    have hw := hcnt w
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a1 : (cin0 :: ((u ++ z6.take 1) ++ (t28.drop 4).take 17 ++ hold.take 16)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hz_sp : z6 = z6.take 1 ++ z6.drop 1 := (List.take_append_drop 1 z6).symm
    have ht_sp : t28 = t28.take 4 ++ (t28.drop 4).take 17 ++ t28.drop 21 := by
      have h1 : t28.drop 4 = (t28.drop 4).take 17 ++ t28.drop 21 := by
        simpa [List.drop_drop] using (List.take_append_drop 17 (t28.drop 4)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hh_sp : hold = hold.take 16 ++ hold.drop 16 := (List.take_append_drop 16 hold).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hz_sp, ht_sp, hh_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a2 : (cin0 :: ((u ++ z6.take 1) ++ (t28.drop 10).take 17 ++ (hold.drop 16).take 16)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hz_sp : z6 = z6.take 1 ++ z6.drop 1 := (List.take_append_drop 1 z6).symm
    have ht_sp : t28 = t28.take 10 ++ (t28.drop 10).take 17 ++ t28.drop 27 := by
      have h1 : t28.drop 10 = (t28.drop 10).take 17 ++ t28.drop 27 := by
        simpa [List.drop_drop] using (List.take_append_drop 17 (t28.drop 10)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hh_sp : hold = hold.take 16 ++ (hold.drop 16).take 16 ++ hold.drop 32 := by
      have h1 : hold.drop 16 = (hold.drop 16).take 16 ++ hold.drop 32 := by
        simpa [List.drop_drop] using (List.take_append_drop 16 (hold.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hz_sp, ht_sp, hh_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t28.drop 6 ++ (hold.drop 32).take 21)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have ht_sp : t28 = t28.take 6 ++ t28.drop 6 := (List.take_append_drop 6 t28).symm
    have hh_sp : hold = hold.take 32 ++ (hold.drop 32).take 21 ++ hold.drop 53 := by
      have h1 : hold.drop 32 = (hold.drop 32).take 21 ++ hold.drop 53 := by
        simpa [List.drop_drop] using (List.take_append_drop 21 (hold.drop 32)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [ht_sp, hh_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hcin_out : cin0 ∉ t28 ++ hold := fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
  have hu_out : ∀ w ∈ u, w ∉ t28 ++ hold := fun w hw hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this p2; omega
  have hz_out : ∀ w ∈ z6, w ∉ t28 ++ hold := fun w hw hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this p2; omega
  set U := regValue u s.basis
  have hU_lt : U < 2 ^ 16 := hu ▸ regValue_lt u s.basis
  unfold mul977Keep
  rw [run_append, run_append, run_append, run_append, run_append]
  generalize (((((m.take _).take _).take _).take _).take _) = m0
  generalize (((((m.take _).take _).take _).take _).drop _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  -- Step 0: copy `u` into `t28.take 16` => `regValue t28 = U`.
  set s0 := run (copyRegister none u (t28.take 16)) m0 s
  have h0 := copyRegister_correct none u (t28.take 16) (by simp [hu, ht]) hnd_cp (by simp) s m0
  have hf0 : ∀ w, w ∉ t28 ++ hold → s0.basis w = s.basis w := fun w hw =>
    h0.2.1 w (fun hm => hw (List.mem_append_left _ (List.mem_of_mem_take hm)))
  have ht28_0 : regValue t28 s0.basis = U := by
    have hdrop0 : ∀ w ∈ t28.drop 16, s0.basis w = false := fun w hw => by
      have hwn : w ∉ t28.take 16 := fun hm => by
        have hsp : t28 = t28.take 16 ++ t28.drop 16 := (List.take_append_drop 16 t28).symm
        have hc := List.nodup_iff_count.mp (hsp ▸ hnd_t28) w
        have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_append] at hc; omega
      exact (h0.2.1 w hwn).trans (ht0 w (List.mem_of_mem_drop hw))
    rw [regValue_eq_take_of_drop_zero t28 16 s0.basis hdrop0, h0.2.2,
      (regValue_zero (t28.take 16) s.basis).mpr (fun w hw => ht0 w (List.mem_of_mem_take hw)), copyValue, Nat.zero_xor]
  -- Helper: frame outside `t28 ++ hold` keeps `cin0`, `u`, `z6` fixed
  have hinv : ∀ (st : State), (∀ w, w ∉ t28 ++ hold → st.basis w = s.basis w) →
      st.basis cin0 = false ∧ regValue (u ++ z6.take 1) st.basis = U ∧ regValue (u ++ z6) st.basis = U := fun st hf => by
    have hu_eq : regValue u st.basis = U := regValue_congr _ _ _ (fun w hw => hf w (hu_out w hw))
    have hz1 : regValue (z6.take 1) st.basis = 0 := (regValue_zero _ _).mpr (fun w hw =>
      (hf w (hz_out w (List.mem_of_mem_take hw))).trans (hz0 w (List.mem_of_mem_take hw)))
    have hz6 : regValue z6 st.basis = 0 := (regValue_zero _ _).mpr (fun w hw => (hf w (hz_out w hw)).trans (hz0 w hw))
    exact ⟨(hf cin0 hcin_out).trans hcin, by rw [regValue_append, hu_eq, hz1, Nat.mul_zero, Nat.add_zero],
      by rw [regValue_append, hu_eq, hz6, Nat.mul_zero, Nat.add_zero]⟩
  have hi0 := hinv s0 hf0
  have hcl0_h : ∀ w ∈ hold, s0.basis w = false := fun w hw => by
    have hwn : w ∉ t28.take 16 := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_cons, List.count_append] at this; omega
    exact (h0.2.1 w hwn).trans (hh0 w hw)
  -- Step 1: `addKeep` at drop 4, take 17 => `regValue t28 = 17 * U`.
  set s1 := run (addKeep (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0) m1 s0
  have h1 := addKeep_correct (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 hnd_a1
    (by simp [hu, ht, hz]) (by simp [ht, hh]) s0 m1 (fun w hw => hcl0_h w (List.mem_of_mem_take hw))
  have hf1 : ∀ w, w ∉ t28 ++ hold → s1.basis w = s.basis w := fun w hw =>
    (h1.2.1 w (fun hm => hw (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · exact List.mem_append_right _ (List.mem_of_mem_take hh')))).trans (hf0 w hw)
  have ht28_1 : regValue t28 s1.basis = 17 * U := by
    have hfr : ∀ w ∈ t28, w ∉ (t28.drop 4).take 17 → s1.basis w = s0.basis w := fun w hwt hwn =>
      h1.2.1 w (fun hm => by
        rcases List.mem_append.mp hm with ha | hh'
        · exact hwn ha
        · have := hcnt w; have p1 := List.count_pos_iff.mpr hwt; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hh')
          simp only [List.count_cons, List.count_append] at this; omega)
    have hdel := regValue_slice_delta t28 4 17 (by omega) hnd_t28 s0.basis s1.basis hfr
    have hsl0 : regValue ((t28.drop 4).take 17) s0.basis = U / 16 := by
      rw [regValue_slice_eq t28 4 17 (by omega) s0.basis, ht28_0, show (2 : Nat) ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsl1 : regValue ((t28.drop 4).take 17) s1.basis = U + U / 16 := by
      rw [h1.2.2, hi0.2.1, hsl0, hi0.1, Bool.toNat_false, Nat.add_zero, show ((t28.drop 4).take 17).length = 17 by simp [ht]]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [ht28_0, hsl0, hsl1] at hdel; omega
  -- Step 2: `addKeep` at drop 10, take 17 => `regValue t28 = 1041 * U`.
  have hi1 := hinv s1 hf1
  have hcl1_h : ∀ w ∈ hold.drop 16, s1.basis w = false := fun w hw => by
    have hwn : w ∉ (t28.drop 4).take 17 ++ hold.take 16 := fun hm => by
      have hsp : hold = hold.take 16 ++ hold.drop 16 := (List.take_append_drop 16 hold).symm
      have hc := hcnt w
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
      have p2 := List.count_pos_iff.mpr hw
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha)); omega
      · have p1 := List.count_pos_iff.mpr hh'; omega
    exact (h1.2.1 w hwn).trans (hcl0_h w (List.mem_of_mem_drop hw))
  set s2 := run (addKeep (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0) m2 s1
  have h2 := addKeep_correct (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 hnd_a2
    (by simp [hu, ht, hz]) (by simp [ht, hh]) s1 m2 (fun w hw => hcl1_h w (List.mem_of_mem_take hw))
  have hf2 : ∀ w, w ∉ t28 ++ hold → s2.basis w = s.basis w := fun w hw =>
    (h2.2.1 w (fun hm => hw (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))).trans (hf1 w hw)
  have ht28_2 : regValue t28 s2.basis = 1041 * U := by
    have hfr : ∀ w ∈ t28, w ∉ (t28.drop 10).take 17 → s2.basis w = s1.basis w := fun w hwt hwn =>
      h2.2.1 w (fun hm => by
        rcases List.mem_append.mp hm with ha | hh'
        · exact hwn ha
        · have := hcnt w; have p1 := List.count_pos_iff.mpr hwt
          have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
          simp only [List.count_cons, List.count_append] at this; omega)
    have hdel := regValue_slice_delta t28 10 17 (by omega) hnd_t28 s1.basis s2.basis hfr
    have hsl1 : regValue ((t28.drop 10).take 17) s1.basis = (17 * U) / 1024 := by
      rw [regValue_slice_eq t28 10 17 (by omega) s1.basis, ht28_1, show (2 : Nat) ^ 10 = 1024 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsl2 : regValue ((t28.drop 10).take 17) s2.basis = U + (17 * U) / 1024 := by
      rw [h2.2.2, hi1.2.1, hsl1, hi1.1, Bool.toNat_false, Nat.add_zero, show ((t28.drop 10).take 17).length = 17 by simp [ht]]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [ht28_1, hsl1, hsl2] at hdel; omega
  -- Step 3-5: `notRegister ((t28.drop 6).take 21)`, `addKeep (u ++ z6) (t28.drop 6)`, `notRegister ((t28.drop 6).take 21)` => `977 * U`!
  set s3 := run (notRegister ((t28.drop 6).take 21)) m3 s2
  have h3 : s3 = ⟨s2.phase, fun w => if w ∈ (t28.drop 6).take 21 then !s2.basis w else s2.basis w⟩ :=
    notRegister_correct ((t28.drop 6).take 21) hnd_not s2 m3
  have hf3 : ∀ w, w ∉ t28 ++ hold → s3.basis w = s.basis w := fun w hw => by
    have hwn : w ∉ (t28.drop 6).take 21 := fun hm => hw (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    rw [h3]; simp [hwn, hf2 w hw]
  have hi3 := hinv s3 hf3
  have hcl3_h : ∀ w ∈ (hold.drop 32).take 21, s3.basis w = false := fun w hw => by
    have hwn1 : w ∉ (t28.drop 6).take 21 := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      simp only [List.count_cons, List.count_append] at this; omega
    have hwn2 : w ∉ (t28.drop 10).take 17 ++ (hold.drop 16).take 16 := fun hm => by
      have hsp : hold = hold.take 16 ++ (hold.drop 16).take 16 ++ hold.drop 32 := by
        have h1 : hold.drop 16 = (hold.drop 16).take 16 ++ hold.drop 32 := by
          simpa [List.drop_drop] using (List.take_append_drop 16 (hold.drop 16)).symm
        rw [List.append_assoc, ← h1, List.take_append_drop]
      have hc := hcnt w
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hw)
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        simp only [List.count_cons, List.count_append] at hc; omega
      · have p1 := List.count_pos_iff.mpr hh'
        simp only [List.count_cons, List.count_append] at hc; omega
    have hw_d16 : w ∈ hold.drop 16 := by
      have h1 : w ∈ hold.drop 32 := List.mem_of_mem_take hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
      have hj2 : 16 + j < (hold.drop 16).length := by simp at hj ⊢; omega
      have heq : (hold.drop 32)[j]'hj = (hold.drop 16)[16 + j]'hj2 := by
        simp only [List.getElem_drop, show 16 + (16 + j) = 32 + j by omega]
      rw [heq]; exact List.getElem_mem _
    rw [h3]; simp only [hwn1, ↓reduceIte]
    exact (h2.2.1 w hwn2).trans (hcl1_h w hw_d16)
  have hbit27 : s2.basis (t28[27]'(by omega)) = false := by
    have hb := regValue_getElem_bit t28 27 (by omega) s2.basis
    rw [ht28_2] at hb
    have hq : (1041 * U) / 2 ^ 27 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at hb; cases hs27 : s2.basis (t28[27]'(by omega)) <;> simp [hs27] at hb ⊢
  have hdrop6_sp : t28.drop 6 = (t28.drop 6).take 21 ++ [t28[27]'(by omega)] := by
    have h1 := (List.take_append_drop 21 (t28.drop 6)).symm
    have h2 : (t28.drop 6).drop 21 = [t28[27]'(by omega)] := by
      rw [List.drop_drop, show 6 + 21 = 27 from rfl]
      cases hd27 : t28.drop 27 with
      | nil => have := congrArg List.length hd27; simp [ht] at this
      | cons a as =>
        have hlen := congrArg List.length hd27
        simp only [List.length_drop, List.length_cons, ht] at hlen
        have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst has
        have ha : a = t28[27]'(by omega) := by
          have := congrArg (fun l => l[0]?) hd27; simp [List.getElem?_drop, ht] at this; exact this.symm
        rw [ha]
    rwa [h2] at h1
  have h27_not : t28[27]'(by omega) ∉ (t28.drop 6).take 21 := fun hm => by
    have hsp : t28 = t28.take 6 ++ (t28.drop 6).take 21 ++ [t28[27]'(by omega)] := by
      rw [List.append_assoc, ← hdrop6_sp, List.take_append_drop]
    have hc := List.nodup_iff_count.mp (hsp ▸ hnd_t28) (t28[27]'(by omega))
    have p1 := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc; omega
  set B := (1041 * U) / 64
  have hB_eq : regValue ((t28.drop 6).take 21) s2.basis = B := by
    rw [regValue_slice_eq t28 6 21 (by omega) s2.basis, ht28_2, show (2 : Nat) ^ 6 = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hB_ge : U ≤ B := by omega
  have hB_lt : B < 2 ^ 21 := by omega
  have hs3_d6 : regValue (t28.drop 6) s3.basis = 2 ^ 21 - 1 - B := by
    have hb27_3 : s3.basis (t28[27]'(by omega)) = false := by rw [h3]; simp [h27_not, hbit27]
    have hcomp : regValue ((t28.drop 6).take 21) s3.basis = regValue ((t28.drop 6).take 21) (fun w => !s2.basis w) :=
      regValue_congr _ _ _ (fun w hw => by rw [h3]; simp [hw])
    conv_lhs => rw [hdrop6_sp]
    rw [regValue_append, hcomp, regValue_complement, hB_eq, show ((t28.drop 6).take 21).length = 21 by simp [ht],
      show regValue [t28[27]'(by omega)] s3.basis = 0 by simp [regValue, hb27_3], Nat.mul_zero, Nat.add_zero]
  set s4 := run (addKeep (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0) m4 s3
  have h4 := addKeep_correct (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 hnd_a3
    (by simp [hu, ht, hz]) (by simp [ht, hh]) s3 m4 hcl3_h
  have hs4_d6 : regValue (t28.drop 6) s4.basis = 2 ^ 21 - 1 - (B - U) := by
    rw [h4.2.2, hi3.2.2, hs3_d6, hi3.1, Bool.toNat_false, Nat.add_zero, show (t28.drop 6).length = 22 by simp [ht]]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hs4_b27 : s4.basis (t28[27]'(by omega)) = false := by
    have h1 : (t28.drop 6)[21]'(by simp [ht]) = t28[27]'(by omega) := by simp [List.getElem_drop]
    have hb := regValue_getElem_bit (t28.drop 6) 21 (by simp [ht]) s4.basis
    rw [h1, hs4_d6, Nat.div_eq_of_lt (by omega)] at hb
    cases hst : s4.basis (t28[27]'(by omega)) <;> simp [hst] at hb ⊢
  have hs4_tak21 : regValue ((t28.drop 6).take 21) s4.basis = 2 ^ 21 - 1 - (B - U) := by
    have h1 := hs4_d6
    conv at h1 => lhs; rw [hdrop6_sp]
    rw [regValue_append, show regValue [t28[27]'(by omega)] s4.basis = 0 by simp [regValue, hs4_b27],
      Nat.mul_zero, Nat.add_zero] at h1
    exact h1
  set s5 := run (notRegister ((t28.drop 6).take 21)) m5 s4
  have h5 : s5 = ⟨s4.phase, fun w => if w ∈ (t28.drop 6).take 21 then !s4.basis w else s4.basis w⟩ :=
    notRegister_correct ((t28.drop 6).take 21) hnd_not s4 m5
  refine ⟨(by rw [h5]; exact h4.1.trans (by rw [h3]; exact h2.1.trans (h1.1.trans h0.1))), fun w hw => ?_, ?_⟩
  · have hwn5 : w ∉ (t28.drop 6).take 21 := fun hm => hw (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    have hwn4 : w ∉ t28.drop 6 ++ (hold.drop 32).take 21 := fun hm => hw (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop ha)
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hh')))
    rw [h5]; simp only [hwn5, ↓reduceIte]; exact (h4.2.1 w hwn4).trans (hf3 w hw)
  · have hfr_d6 : ∀ w ∈ t28, w ∉ t28.drop 6 → s5.basis w = s2.basis w := fun w hwt hwn => by
      have hwn5 : w ∉ (t28.drop 6).take 21 := fun hm => hwn (List.mem_of_mem_take hm)
      have hwn4 : w ∉ t28.drop 6 ++ (hold.drop 32).take 21 := fun hm => by
        rcases List.mem_append.mp hm with ha | hh'
        · exact hwn ha
        · have := hcnt w; have p1 := List.count_pos_iff.mpr hwt
          have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
          simp only [List.count_cons, List.count_append] at this; omega
      rw [h5]; simp only [hwn5, ↓reduceIte]; rw [h4.2.1 w hwn4, h3]; simp [hwn5]
    have hdel := regValue_slice_delta t28 6 22 (by omega) hnd_t28 s2.basis s5.basis (by
      intro w hwt hwn; apply hfr_d6 w hwt; simpa [List.take_of_length_le (show (t28.drop 6).length ≤ 22 by simp [ht])] using hwn)
    have ht22 : (t28.drop 6).take 22 = t28.drop 6 := List.take_of_length_le (by simp [ht])
    rw [ht22] at hdel
    have hs2_d6 : regValue (t28.drop 6) s2.basis = B := by
      rw [regValue_drop_eq t28 6 (by omega) s2.basis, ht28_2]; rfl
    have hs5_d6 : regValue (t28.drop 6) s5.basis = B - U := by
      have hb27_5 : s5.basis (t28[27]'(by omega)) = false := by rw [h5]; simp [h27_not, hs4_b27]
      have hcomp : regValue ((t28.drop 6).take 21) s5.basis = regValue ((t28.drop 6).take 21) (fun w => !s4.basis w) :=
        regValue_congr _ _ _ (fun w hw => by rw [h5]; simp [hw])
      conv_lhs => rw [hdrop6_sp]
      rw [regValue_append, hcomp, regValue_complement, hs4_tak21, show ((t28.drop 6).take 21).length = 21 by simp [ht],
        show regValue [t28[27]'(by omega)] s5.basis = 0 by simp [regValue, hb27_5], Nat.mul_zero, Nat.add_zero]
      omega
    rw [ht28_2, hs2_d6, hs5_d6] at hdel; omega

theorem mul977Unkeep_roundtrip (u t28 hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = 16) (ht : t28.length = 28) (hh : hold.length = 53) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t28 ++ hold ++ z6)).Nodup)
    (s0 s1 : State) (m : List Bool)
    (ht0 : ∀ w ∈ t28, s0.basis w = false) (hh0 : ∀ w ∈ hold, s0.basis w = false)
    (hagree : ∀ w ∈ cin0 :: (u ++ t28 ++ hold ++ z6),
      s1.basis w = (run (mul977Keep u t28 hold z6 cin0) [] s0).basis w) :
    (run (mul977Unkeep u t28 hold z6 cin0) m s1).phase = s1.phase ∧
    (∀ w ∈ t28, (run (mul977Unkeep u t28 hold z6 cin0) m s1).basis w = false) ∧
    (∀ w ∈ hold, (run (mul977Unkeep u t28 hold z6 cin0) m s1).basis w = false) ∧
    (∀ w, w ∉ t28 ++ hold → (run (mul977Unkeep u t28 hold z6 cin0) m s1).basis w = s1.basis w) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_t28 : t28.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_not : ((t28.drop 6).take 21).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hsp : t28 = t28.take 6 ++ (t28.drop 6).take 21 ++ t28.drop 27 := by
      have h1 : t28.drop 6 = (t28.drop 6).take 21 ++ t28.drop 27 := by
        simpa [List.drop_drop] using (List.take_append_drop 21 (t28.drop 6)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hw := List.nodup_iff_count.mp hnd_t28 w
    conv at hw => lhs; rw [hsp]
    simp only [List.count_append] at hw; omega
  have hnd_cp : (u ++ t28.take 16).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hsp : t28 = t28.take 16 ++ t28.drop 16 := (List.take_append_drop 16 t28).symm
    have hw := hcnt w
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a1 : (cin0 :: ((u ++ z6.take 1) ++ (t28.drop 4).take 17 ++ hold.take 16)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hz_sp : z6 = z6.take 1 ++ z6.drop 1 := (List.take_append_drop 1 z6).symm
    have ht_sp : t28 = t28.take 4 ++ (t28.drop 4).take 17 ++ t28.drop 21 := by
      have h1 : t28.drop 4 = (t28.drop 4).take 17 ++ t28.drop 21 := by
        simpa [List.drop_drop] using (List.take_append_drop 17 (t28.drop 4)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hh_sp : hold = hold.take 16 ++ hold.drop 16 := (List.take_append_drop 16 hold).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hz_sp, ht_sp, hh_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a2 : (cin0 :: ((u ++ z6.take 1) ++ (t28.drop 10).take 17 ++ (hold.drop 16).take 16)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have hz_sp : z6 = z6.take 1 ++ z6.drop 1 := (List.take_append_drop 1 z6).symm
    have ht_sp : t28 = t28.take 10 ++ (t28.drop 10).take 17 ++ t28.drop 27 := by
      have h1 : t28.drop 10 = (t28.drop 10).take 17 ++ t28.drop 27 := by
        simpa [List.drop_drop] using (List.take_append_drop 17 (t28.drop 10)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hh_sp : hold = hold.take 16 ++ (hold.drop 16).take 16 ++ hold.drop 32 := by
      have h1 : hold.drop 16 = (hold.drop 16).take 16 ++ hold.drop 32 := by
        simpa [List.drop_drop] using (List.take_append_drop 16 (hold.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [hz_sp, ht_sp, hh_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t28.drop 6 ++ (hold.drop 32).take 21)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w
    have hw := hcnt w
    have ht_sp : t28 = t28.take 6 ++ t28.drop 6 := (List.take_append_drop 6 t28).symm
    have hh_sp : hold = hold.take 32 ++ (hold.drop 32).take 21 ++ hold.drop 53 := by
      have h1 : hold.drop 32 = (hold.drop 32).take 21 ++ hold.drop 53 := by
        simpa [List.drop_drop] using (List.take_append_drop 21 (hold.drop 32)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [ht_sp, hh_sp]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  -- Trace forward states f0..f5 on `s0`:
  set f0 := run (copyRegister none u (t28.take 16)) [] s0
  have hf0_c := copyRegister_correct none u (t28.take 16) (by simp [hu, ht]) hnd_cp (by simp) s0 []
  have hf0_h : ∀ w ∈ hold, f0.basis w = false := fun w hw => by
    have hwn : w ∉ t28.take 16 := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_cons, List.count_append] at this; omega
    exact (hf0_c.2.1 w hwn).trans (hh0 w hw)
  set f1 := run (addKeep (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0) [] f0
  have hf1_c := addKeep_correct (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 hnd_a1
    (by simp [hu, ht, hz]) (by simp [ht, hh]) f0 [] (fun w hw => hf0_h w (List.mem_of_mem_take hw))
  have hf1_h : ∀ w ∈ hold.drop 16, f1.basis w = false := fun w hw => by
    have hwn : w ∉ (t28.drop 4).take 17 ++ hold.take 16 := fun hm => by
      have hsp : hold = hold.take 16 ++ hold.drop 16 := (List.take_append_drop 16 hold).symm
      have hc := hcnt w
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [hsp, List.count_append]
      have p2 := List.count_pos_iff.mpr hw
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha)); omega
      · have p1 := List.count_pos_iff.mpr hh'; omega
    exact (hf1_c.2.1 w hwn).trans (hf0_h w (List.mem_of_mem_drop hw))
  set f2 := run (addKeep (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0) [] f1
  have hf2_c := addKeep_correct (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 hnd_a2
    (by simp [hu, ht, hz]) (by simp [ht, hh]) f1 [] (fun w hw => hf1_h w (List.mem_of_mem_take hw))
  set f3 := run (notRegister ((t28.drop 6).take 21)) [] f2
  have hf3_c : f3 = ⟨f2.phase, fun w => if w ∈ (t28.drop 6).take 21 then !f2.basis w else f2.basis w⟩ :=
    notRegister_correct ((t28.drop 6).take 21) hnd_not f2 []
  have hf3_h : ∀ w ∈ (hold.drop 32).take 21, f3.basis w = false := fun w hw => by
    have hwn1 : w ∉ (t28.drop 6).take 21 := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      simp only [List.count_cons, List.count_append] at this; omega
    have hwn2 : w ∉ (t28.drop 10).take 17 ++ (hold.drop 16).take 16 := fun hm => by
      have hsp : hold = hold.take 16 ++ (hold.drop 16).take 16 ++ hold.drop 32 := by
        have h1 : hold.drop 16 = (hold.drop 16).take 16 ++ hold.drop 32 := by
          simpa [List.drop_drop] using (List.take_append_drop 16 (hold.drop 16)).symm
        rw [List.append_assoc, ← h1, List.take_append_drop]
      have hc := hcnt w
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hw)
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        simp only [List.count_cons, List.count_append] at hc; omega
      · have p1 := List.count_pos_iff.mpr hh'
        simp only [List.count_cons, List.count_append] at hc; omega
    have hw_d16 : w ∈ hold.drop 16 := by
      have h1 : w ∈ hold.drop 32 := List.mem_of_mem_take hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1
      have hj2 : 16 + j < (hold.drop 16).length := by simp at hj ⊢; omega
      have heq : (hold.drop 32)[j]'hj = (hold.drop 16)[16 + j]'hj2 := by
        simp only [List.getElem_drop, show 16 + (16 + j) = 32 + j by omega]
      rw [heq]; exact List.getElem_mem _
    rw [hf3_c]; simp only [hwn1, ↓reduceIte]; exact (hf2_c.2.1 w hwn2).trans (hf1_h w hw_d16)
  set f4 := run (addKeep (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0) [] f3
  have hf4_c := addKeep_correct (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 hnd_a3
    (by simp [hu, ht, hz]) (by simp [ht, hh]) f3 [] hf3_h
  have hfwd_eq : run (mul977Keep u t28 hold z6 cin0) [] s0 = run (notRegister ((t28.drop 6).take 21)) [] f4 := by
    simp only [mul977Keep, run_append, List.take_nil, List.drop_nil]; rfl
  -- Now run `mul977Unkeep` on `s1` step by step, keeping full agreement on `allW = cin0 :: (u ++ t28 ++ hold ++ z6)`:
  unfold mul977Unkeep
  rw [run_append, run_append, run_append, run_append, run_append]
  generalize (((((m.take _).take _).take _).take _).take _) = m1
  generalize (((((m.take _).take _).take _).take _).drop _) = m2
  generalize ((((m.take _).take _).take _).drop _) = m3
  generalize (((m.take _).take _).drop _) = m4
  generalize ((m.take _).drop _) = m5
  generalize (m.drop _) = m6
  set t1 := run (notRegister ((t28.drop 6).take 21)) m1 s1
  have ht1 : t1 = ⟨s1.phase, fun w => if w ∈ (t28.drop 6).take 21 then !s1.basis w else s1.basis w⟩ :=
    notRegister_correct ((t28.drop 6).take 21) hnd_not s1 m1
  have ht1_ag : ∀ w ∈ cin0 :: (u ++ t28 ++ hold ++ z6), t1.basis w = f4.basis w := fun w hw => by
    have ha := hagree w hw; rw [hfwd_eq, notRegister_correct ((t28.drop 6).take 21) hnd_not f4 []] at ha
    rw [ht1]; dsimp only
    by_cases hwm : w ∈ (t28.drop 6).take 21
    · simp only [hwm, ↓reduceIte] at ha ⊢; rw [ha]; simp
    · simp only [hwm, ↓reduceIte] at ha ⊢; exact ha
  set t2 := run (subKept (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0) m2 t1
  have ht2 := subKept_roundtrip (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 hnd_a3
    (by simp [hu, ht, hz]) (by simp [ht, hh]) f3 t1 m2 hf3_h (fun w hw => ht1_ag w (by
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      rcases hw with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop ht'))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))))
  have ht2_ag : ∀ w ∈ cin0 :: (u ++ t28 ++ hold ++ z6), t2.basis w = f3.basis w := fun w hw => by
    by_cases hwd : w ∈ t28.drop 6
    · exact ht2.2.1 w hwd
    · by_cases hwh : w ∈ (hold.drop 32).take 21
      · exact (ht2.2.2.1 w hwh).trans (hf3_h w hwh).symm
      · have hwn : w ∉ t28.drop 6 ++ (hold.drop 32).take 21 := by simp [hwd, hwh]
        rw [ht2.2.2.2 w hwn, ht1_ag w hw, hf4_c.2.1 w hwn]
  set t3 := run (notRegister ((t28.drop 6).take 21)) m3 t2
  have ht3 : t3 = ⟨t2.phase, fun w => if w ∈ (t28.drop 6).take 21 then !t2.basis w else t2.basis w⟩ :=
    notRegister_correct ((t28.drop 6).take 21) hnd_not t2 m3
  have ht3_ag : ∀ w ∈ cin0 :: (u ++ t28 ++ hold ++ z6), t3.basis w = f2.basis w := fun w hw => by
    have ha := ht2_ag w hw; rw [hf3_c] at ha
    rw [ht3]; dsimp only
    by_cases hwm : w ∈ (t28.drop 6).take 21
    · simp only [hwm, ↓reduceIte] at ha ⊢; rw [ha]; simp
    · simp only [hwm, ↓reduceIte] at ha ⊢; exact ha
  set t4 := run (subKept (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0) m4 t3
  have ht4 := subKept_roundtrip (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 hnd_a2
    (by simp [hu, ht, hz]) (by simp [ht, hh]) f1 t3 m4 (fun w hw => hf1_h w (List.mem_of_mem_take hw)) (fun w hw => ht3_ag w (by
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      rcases hw with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))))
  have ht4_ag : ∀ w ∈ cin0 :: (u ++ t28 ++ hold ++ z6), t4.basis w = f1.basis w := fun w hw => by
    by_cases hwd : w ∈ (t28.drop 10).take 17
    · exact ht4.2.1 w hwd
    · by_cases hwh : w ∈ (hold.drop 16).take 16
      · exact (ht4.2.2.1 w hwh).trans (hf1_h w (List.mem_of_mem_take hwh)).symm
      · have hwn : w ∉ (t28.drop 10).take 17 ++ (hold.drop 16).take 16 := by simp [hwd, hwh]
        rw [ht4.2.2.2 w hwn, ht3_ag w hw, hf2_c.2.1 w hwn]
  set t5 := run (subKept (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0) m5 t4
  have ht5 := subKept_roundtrip (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 hnd_a1
    (by simp [hu, ht, hz]) (by simp [ht, hh]) f0 t4 m5 (fun w hw => hf0_h w (List.mem_of_mem_take hw)) (fun w hw => ht4_ag w (by
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      rcases hw with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take hh')))))
  have ht5_ag : ∀ w ∈ cin0 :: (u ++ t28 ++ hold ++ z6), t5.basis w = f0.basis w := fun w hw => by
    by_cases hwd : w ∈ (t28.drop 4).take 17
    · exact ht5.2.1 w hwd
    · by_cases hwh : w ∈ hold.take 16
      · exact (ht5.2.2.1 w hwh).trans (hf0_h w (List.mem_of_mem_take hwh)).symm
      · have hwn : w ∉ (t28.drop 4).take 17 ++ hold.take 16 := by simp [hwd, hwh]
        rw [ht5.2.2.2 w hwn, ht4_ag w hw, hf1_c.2.1 w hwn]
  have ht6 := copyRegister_correct none u (t28.take 16) (by simp [hu, ht]) hnd_cp (by simp) t5 m6
  have hph : (run (copyRegister none u (t28.take 16)) m6 t5).phase = s1.phase :=
    ht6.1.trans (ht5.1.trans (ht4.1.trans (by rw [ht3]; exact ht2.1.trans (by rw [ht1]))))
  refine ⟨hph, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have ht5_eq_f0 : regValue (t28.take 16) t5.basis = regValue u s0.basis := by
      have h1 : regValue (t28.take 16) t5.basis = regValue (t28.take 16) f0.basis :=
        regValue_congr _ _ _ (fun q hq => ht5_ag q (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take hq))))))
      rw [h1, hf0_c.2.2, (regValue_zero (t28.take 16) s0.basis).mpr (fun q hq => ht0 q (List.mem_of_mem_take hq)), copyValue, Nat.zero_xor]
    have ht5_u : regValue u t5.basis = regValue u s0.basis := by
      have h1 : regValue u t5.basis = regValue u f0.basis :=
        regValue_congr _ _ _ (fun q hq => ht5_ag q (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq)))))
      have h2 : regValue u f0.basis = regValue u s0.basis :=
        regValue_congr _ _ _ (fun q hq => hf0_c.2.1 q (fun hm => by
          have := hcnt q; have p1 := List.count_pos_iff.mpr hq; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
          simp only [List.count_cons, List.count_append] at this; omega))
      exact h1.trans h2
    by_cases hwt : w ∈ t28.take 16
    · have hz_tak : regValue (t28.take 16) (run (copyRegister none u (t28.take 16)) m6 t5).basis = 0 := by
        rw [ht6.2.2, ht5_eq_f0, copyValue, ht5_u, Nat.xor_self]
      exact (regValue_zero (t28.take 16) _).mp hz_tak w hwt
    · rw [ht6.2.1 w hwt, ht5_ag w (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw)))),
        hf0_c.2.1 w hwt, ht0 w hw]
  · have hwt : w ∉ t28.take 16 := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
      simp only [List.count_cons, List.count_append] at this; omega
    rw [ht6.2.1 w hwt, ht5_ag w (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hw))), hf0_h w hw]
  · have hwn6 : w ∉ t28.take 16 := fun hm => hw (List.mem_append_left _ (List.mem_of_mem_take hm))
    have hwn5 : w ∉ (t28.drop 4).take 17 ++ hold.take 16 := fun hm => hw (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · exact List.mem_append_right _ (List.mem_of_mem_take hh'))
    have hwn4 : w ∉ (t28.drop 10).take 17 ++ (hold.drop 16).take 16 := fun hm => hw (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hh')))
    have hwn3 : w ∉ (t28.drop 6).take 21 := fun hm => hw (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    have hwn2 : w ∉ t28.drop 6 ++ (hold.drop 32).take 21 := fun hm => hw (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop ha)
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hh')))
    rw [ht6.2.1 w hwn6, ht5.2.2.2 w hwn5, ht4.2.2.2 w hwn4, ht3]; simp only [hwn3, ↓reduceIte]
    rw [ht2.2.2.2 w hwn2, ht1]; simp [hwn3]

/-- Exact forward guard predicate for zero-lo fused `redc16Fwd g`: zero borrow out of
    `(view.drop 16).take (32 + g)` when subtracting `q = (977 * u) / 2^16 + 2^16 * u`. -/
def GoodRedc16Fwd (g v : Nat) : Prop :=
  let u := (inv977_16 * (v % 2 ^ 16)) % 2 ^ 16
  (977 * u) / 2 ^ 16 + 2 ^ 16 * u ≤ (v / 2 ^ 16) % 2 ^ (32 + g)

/-- Exact inverse guard predicate for `redc16Inv g`: equivalent to `GoodRedc16Fwd g` on the
    bijective preimage `(2^16 * v) % p`! -/
def GoodRedc16Inv (g v : Nat) : Prop :=
  GoodRedc16Fwd g ((2 ^ 16 * v) % ECDSAAdd.p)

private theorem mul977_inv_mod16 (V : Nat) :
    (977 * ((inv977_16 * (V % 2 ^ 16)) % 2 ^ 16)) % 2 ^ 16 = V % 2 ^ 16 := by
  have hinv : (977 * inv977_16) % 2 ^ 16 = 1 := by decide
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]

/-- Exact correctness of zero-lo fused `redc16Fwd`: under `GoodRedc16Fwd g (regValue view s.basis)`
    and clean `pool`, clears `view.take 16` via `0`-Tof `copyRegister`, subtracts `q` in one
    `(32 + g)`-bit `subInPlace`, and returns `view' = view.drop 16 ++ pool.take 16` with value
    `(v + u * p) / 2^16 < p` satisfying `(2^16 * v') % p = v`. -/
theorem redc16Fwd_correct (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 135 + 2 * g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodRedc16Fwd g (regValue view s.basis))
    (hp0 : ∀ w ∈ pool, s.basis w = false) :
    let vp' := lifoFwdState (view, pool)
    let out := run (redc16Fwd g view pool) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ view ++ pool → out.basis w = s.basis w) ∧
    (∀ w ∈ vp'.2, out.basis w = false) ∧
    regValue vp'.1 out.basis < ECDSAAdd.p ∧
    (2 ^ 16 * regValue vp'.1 out.basis) % ECDSAAdd.p = regValue view s.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_v : view.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this; omega
  have hnd_p : pool.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this; omega
  set u := pool.take 16
  set t28 := (pool.drop 16).take 28
  set hold := (pool.drop 44).take 53
  set zpad := (pool.drop 97).take (6 + g)
  set car := (pool.drop (103 + g)).take (31 + g)
  set cin0 := pool.getD (134 + 2 * g) 0
  have hcin_eq : cin0 = pool[134 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hpool_sp : pool = u ++ t28 ++ hold ++ zpad ++ car ++ [cin0] ++ pool.drop (135 + 2 * g) := by
    have h1 : pool = u ++ pool.drop 16 := (List.take_append_drop 16 pool).symm
    have h2 : pool.drop 16 = t28 ++ pool.drop 44 := by simpa [t28, List.drop_drop] using (List.take_append_drop 28 (pool.drop 16)).symm
    have h3 : pool.drop 44 = hold ++ pool.drop 97 := by simpa [hold, List.drop_drop] using (List.take_append_drop 53 (pool.drop 44)).symm
    have h4 : pool.drop 97 = zpad ++ pool.drop (103 + g) := by
      have he : 97 + (6 + g) = 103 + g := by omega
      simpa [zpad, List.drop_drop, he] using (List.take_append_drop (6 + g) (pool.drop 97)).symm
    have h5 : pool.drop (103 + g) = car ++ pool.drop (134 + 2 * g) := by
      have he : (103 + g) + (31 + g) = 134 + 2 * g := by omega
      simpa [car, List.drop_drop, he] using (List.take_append_drop (31 + g) (pool.drop (103 + g))).symm
    have h6 : pool.drop (134 + 2 * g) = [cin0] ++ pool.drop (135 + 2 * g) := by
      rw [hcin_eq, show [pool[134 + 2 * g]'(by omega)] ++ pool.drop (135 + 2 * g) =
        pool[134 + 2 * g]'(by omega) :: pool.drop ((134 + 2 * g) + 1) by
          rw [show 135 + 2 * g = (134 + 2 * g) + 1 by omega]; rfl]
      exact List.drop_eq_getElem_cons (by omega)
    conv_lhs => rw [h1, h2, h3, h4, h5, h6]
    simp only [List.append_assoc]
  have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
  have hnd_tm : (cin0 :: (view.take 16 ++ u ++ car.take 11)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hv_sp : view = view.take 16 ++ view.drop 16 := (List.take_append_drop 16 view).symm
    have hc_sp : car = car.take 11 ++ car.drop 11 := (List.take_append_drop 11 car).symm
    conv at hw => lhs; rw [hv_sp, hc_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_mul : (cin0 :: (u ++ t28 ++ hold ++ zpad.take 6)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hz_sp : zpad = zpad.take 6 ++ zpad.drop 6 := (List.take_append_drop 6 zpad).symm
    conv at hw => lhs; rw [hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_cp : (t28.take 16 ++ view.take 16).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp := (List.take_append_drop 16 t28).symm
    have hv_sp := (List.take_append_drop 16 view).symm
    conv at hw => lhs; rw [ht_sp, hv_sp]
    simp only [List.count_append] at hw ⊢; omega
  set src4 := (t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6
  have hnd_s4 : (cin0 :: (src4 ++ (view.drop 16).take (32 + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp : t28 = t28.take 16 ++ (t28.drop 16).take 10 ++ t28.drop 26 := by
      have h1 : t28.drop 16 = (t28.drop 16).take 10 ++ t28.drop 26 := by
        simpa [List.drop_drop] using (List.take_append_drop 10 (t28.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hz_sp : zpad = zpad.take 6 ++ zpad.drop 6 := (List.take_append_drop 6 zpad).symm
    have hv_sp : view = view.take 16 ++ (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
      have h1 : view.drop 16 = (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
        simpa [List.drop_drop, show 16 + (32 + g) = 48 + g by omega] using (List.take_append_drop (32 + g) (view.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; rw [ht_sp, hz_sp, hv_sp]
    simp only [src4, List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hcin_mem : cin0 ∈ pool := by rw [hcin_eq]; exact List.getElem_mem _
  have hpool_d16 : pool.drop 16 = t28 ++ hold ++ zpad ++ car ++ [cin0] ++ pool.drop (135 + 2 * g) := by
    have h1 : u ++ pool.drop 16 = u ++ (t28 ++ hold ++ zpad ++ car ++ [cin0] ++ pool.drop (135 + 2 * g)) := by
      conv_lhs => rw [List.take_append_drop, hpool_sp]
      simp only [List.append_assoc]
    exact List.append_cancel_left h1
  have hd16_mem : ∀ w, (w ∈ t28 ∨ w ∈ hold ∨ w ∈ zpad ∨ w ∈ car ∨ w = cin0) → w ∈ pool.drop 16 := fun w hw => by
    rw [hpool_d16]; simp only [List.mem_append, List.mem_singleton]; tauto
  set V := regValue view s.basis
  set uVal := (inv977_16 * (V % 2 ^ 16)) % 2 ^ 16
  set qVal := (977 * uVal) / 2 ^ 16 + 2 ^ 16 * uVal
  have huVal_lt : uVal < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have h977_mod : (977 * uVal) % 2 ^ 16 = V % 2 ^ 16 := mul977_inv_mod16 V
  have h2q_eq : 2 ^ 16 * qVal + V % 2 ^ 16 = uVal * secpC := by
    have hdm := Nat.div_add_mod (977 * uVal) (2 ^ 16)
    unfold secpC qVal; omega
  -- Unfold `redc16Fwd` and trace the 5 stages!
  unfold redc16Fwd
  rw [run_append, run_append, run_append, run_append]
  generalize ((((m.take _).take _).take _).take _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  -- Stage 1: `truncMulInv977 (view.take 16) u (car.take 11) cin0`
  set s1 := run (truncMulInv977 (view.take 16) u (car.take 11) cin0) m1 s
  have h1 := truncMulInv977_correct (view.take 16) u (car.take 11) cin0 (by simp [hv]) (by simp [u]; omega)
    (by simp [car]; omega) hnd_tm s m1 (hp0 cin0 hcin_mem) (fun w hw => hp0 w (List.mem_of_mem_take hw))
    (fun w hw => hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hw))))
  have hs1_u : regValue u s1.basis = uVal := by
    rw [h1.2.2, regValue_take_eq view 16 (by omega) s.basis]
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
  -- Stage 2: `mul977Keep u t28 hold (zpad.take 6) cin0`
  set s2 := run (mul977Keep u t28 hold (zpad.take 6) cin0) m2 s1
  have h2 := mul977Keep_correct u t28 hold (zpad.take 6) cin0 (by simp [u]; omega) (by simp [t28]; omega)
    (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul s1 m2
    (hs1_d16 cin0 (hd16_mem cin0 (by tauto)))
    (fun w hw => hs1_d16 w (hd16_mem w (by tauto)))
    (fun w hw => hs1_d16 w (hd16_mem w (by tauto)))
    (fun w hw => hs1_d16 w (hd16_mem w (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take hw))))))
  have hs2_t28 : regValue t28 s2.basis = 977 * uVal := by rw [h2.2.2, hs1_u]
  have hs2_v : regValue view s2.basis = V := by
    have h1' : regValue view s2.basis = regValue view s1.basis := regValue_congr _ _ _ (fun w hw => h2.2.1 w (fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr hw
      have hm_p : w ∈ pool := List.mem_of_mem_drop (by
        rcases List.mem_append.mp hm with h1 | h2
        · exact hd16_mem w (Or.inl h1)
        · exact hd16_mem w (Or.inr (Or.inl h2)))
      have p2 := List.count_pos_iff.mpr hm_p; simp only [List.count_append] at this; omega))
    exact h1'.trans hs1_v
  have hs2_car : ∀ w ∈ car, s2.basis w = false := fun w hw => by
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hc p2; omega
    exact (h2.2.1 w hwn).trans (hs1_d16 w (hd16_mem w (by tauto)))
  have hs2_zpad : ∀ w ∈ zpad, s2.basis w = false := fun w hw => by
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hc p2; omega
    exact (h2.2.1 w hwn).trans (hs1_d16 w (hd16_mem w (by tauto)))
  have hs2_cin : s2.basis cin0 = false := by
    have hwn : cin0 ∉ t28 ++ hold := fun hm => by
      have hc := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc p2; omega
    exact (h2.2.1 cin0 hwn).trans (hs1_d16 cin0 (hd16_mem cin0 (by tauto)))
  have hs2_u : regValue u s2.basis = uVal := by
    have heq : regValue u s2.basis = regValue u s1.basis := regValue_congr _ _ _ (fun w hw => h2.2.1 w (fun hm => by
      have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hc p2; omega))
    exact heq.trans hs1_u
  -- Stage 3: `copyRegister none (t28.take 16) (view.take 16)` zeroes `view.take 16` (`0` Tof)!
  set s3 := run (copyRegister none (t28.take 16) (view.take 16)) m3 s2
  have h3 := copyRegister_correct none (t28.take 16) (view.take 16) (by simp [t28, hv]; omega) hnd_cp (by simp) s2 m3
  have hs3_pool : ∀ w ∈ pool, s3.basis w = s2.basis w := fun w hw => h3.2.1 w (fun hm => by
    have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hw
    simp only [List.count_append] at this; omega)
  have hs3_lo0 : ∀ w ∈ view.take 16, s3.basis w = false := by
    apply (regValue_zero (view.take 16) s3.basis).mp
    rw [h3.2.2, copyValue, regValue_take_eq view 16 (by omega) s2.basis, hs2_v,
      regValue_take_eq t28 16 (by simp [t28]; omega) s2.basis, hs2_t28, h977_mod, Nat.xor_self]
  have hs3_v : regValue view s3.basis = 2 ^ 16 * (V / 2 ^ 16) := by
    have hsp : view = view.take 16 ++ view.drop 16 := (List.take_append_drop 16 view).symm
    have hd16_eq : regValue (view.drop 16) s3.basis = V / 2 ^ 16 := by
      have h1' : regValue (view.drop 16) s3.basis = regValue (view.drop 16) s2.basis := regValue_congr _ _ _ (fun w hw => h3.2.1 w (fun hm => by
        have hc := List.nodup_iff_count.mp (hsp ▸ hnd_v) w; have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hw
        simp only [List.count_append] at hc; omega))
      rw [h1', regValue_drop_eq view 16 (by omega) s2.basis, hs2_v]
    conv_lhs => rw [hsp]
    rw [regValue_append, show (view.take 16).length = 16 by simp [hv], (regValue_zero _ _).mpr hs3_lo0, zero_add, hd16_eq]
  -- Stage 4: `subInPlace src4 ((view.drop 16).take (32 + g)) car cin0`
  have hs3_src4 : regValue src4 s3.basis = qVal := by
    have ht10 : regValue ((t28.drop 16).take 10) s3.basis = (977 * uVal) / 2 ^ 16 := by
      have heq : regValue ((t28.drop 16).take 10) s3.basis = regValue ((t28.drop 16).take 10) s2.basis :=
        regValue_congr _ _ _ (fun w hw => hs3_pool w (List.mem_of_mem_drop (hd16_mem w (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take hw))))))
      rw [heq, regValue_slice_eq t28 16 10 (by simp [t28]; omega) s2.basis, hs2_t28, Nat.mod_eq_of_lt (by omega)]
    have hz6 : regValue (zpad.take 6) s3.basis = 0 := (regValue_zero _ _).mpr (fun w hw =>
      (hs3_pool w (List.mem_of_mem_drop (hd16_mem w (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take hw))))))).trans (hs2_zpad w (List.mem_of_mem_take hw)))
    have hzg : regValue (zpad.drop 6) s3.basis = 0 := (regValue_zero _ _).mpr (fun w hw =>
      (hs3_pool w (List.mem_of_mem_drop (hd16_mem w (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop hw))))))).trans (hs2_zpad w (List.mem_of_mem_drop hw)))
    have hu3 : regValue u s3.basis = uVal := (regValue_congr _ _ _ (fun w hw => hs3_pool w (List.mem_of_mem_take hw))).trans hs2_u
    dsimp only [src4]
    rw [regValue_append, regValue_append, regValue_append, ht10, hz6, hu3, hzg,
      List.length_append, List.length_append,
      show ((t28.drop 16).take 10).length = 10 by simp [t28]; omega,
      show (zpad.take 6).length = 6 by simp [zpad]; omega]
    dsimp only [qVal]; omega
  set s4 := run (subInPlace src4 ((view.drop 16).take (32 + g)) car cin0) m4 s3
  have h4 := subInPlace_any_correct src4 ((view.drop 16).take (32 + g)) car cin0 hnd_s4
    (by simp [src4, t28, zpad, u, hv]; omega) (by simp [car, hv]; omega) s3 m4
    (fun w hw => (hs3_pool w (List.mem_of_mem_drop (hd16_mem w (Or.inr (Or.inr (Or.inr (Or.inl hw))))))).trans (hs2_car w hw))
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
    have hs3_cin : s3.basis cin0 = false := (hs3_pool cin0 hcin_mem).trans hs2_cin
    have hgood' : qVal ≤ (V / 2 ^ 16) % 2 ^ (32 + g) := hgood
    have hsl4 : regValue ((view.drop 16).take (32 + g)) s4.basis = (V / 2 ^ 16) % 2 ^ (32 + g) - qVal := by
      rw [h4.2.2, hs3_src4, hsl3, hs3_cin, Bool.toNat_false, Nat.sub_zero,
        show ((view.drop 16).take (32 + g)).length = 32 + g by simp [hv]; omega]
      have hlt_m := Nat.mod_lt (V / 2 ^ 16) (Nat.two_pow_pos (32 + g))
      have hrew : (V / 2 ^ 16) % 2 ^ (32 + g) + 2 ^ (32 + g) - qVal = ((V / 2 ^ 16) % 2 ^ (32 + g) - qVal) + 2 ^ (32 + g) := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hge_q : qVal ≤ V / 2 ^ 16 := hgood'.trans (Nat.mod_le _ _)
    have hdmV := Nat.div_add_mod V (2 ^ 16)
    rw [hs3_v, hsl3, hsl4] at hdel
    have hsub_i : ((((V / 2 ^ 16) % 2 ^ (32 + g) - qVal : Nat) : Int) -
        (((V / 2 ^ 16) % 2 ^ (32 + g) : Nat) : Int)) = -(qVal : Int) := by omega
    rw [hsub_i] at hdel; omega
  -- Stage 5: `mul977Unkeep u t28 hold (zpad.take 6) cin0`!
  have hs4_pool : ∀ w ∈ pool, s4.basis w = s2.basis w := fun w hw => by
    have hwn : w ∉ (view.drop 16).take (32 + g) := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have p2 := List.count_pos_iff.mpr hw; simp only [List.count_append] at this; omega
    exact (h4.2.1 w hwn).trans (hs3_pool w hw)
  have hm2_eq : s2 = run (mul977Keep u t28 hold (zpad.take 6) cin0) [] s1 := by
    have hrun_eq : ∀ (p : Program) (st : State) (r1 r2 : List Bool), measurementCount p = 0 → run p r1 st = run p r2 st := by
      intro p; induction p with
      | nil => intros; rfl
      | cons g gs ih =>
        intro st r1 r2 hm0
        cases g <;> simp [measurementCount, run] at hm0 ⊢
        all_goals exact ih _ _ _ hm0
    exact hrun_eq _ s1 m2 [] (mul977Keep_counts u t28 hold (zpad.take 6) cin0 (by simp [u]; omega)
      (by simp [t28]; omega) (by simp [hold]; omega) (by simp [zpad]; omega)).2
  set s5 := run (mul977Unkeep u t28 hold (zpad.take 6) cin0) m5 s4
  have h5 := mul977Unkeep_roundtrip u t28 hold (zpad.take 6) cin0 (by simp [u]; omega) (by simp [t28]; omega)
    (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul s1 s4 m5
    (fun w hw => hs1_d16 w (hd16_mem w (by tauto)))
    (fun w hw => hs1_d16 w (hd16_mem w (by tauto)))
    (fun w hw => by
      rw [← hm2_eq]; apply hs4_pool w
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | (((hu' | ht') | hh') | hz')
      · exact hcin_mem
      · exact List.mem_of_mem_take hu'
      · exact List.mem_of_mem_drop (hd16_mem w (Or.inl ht'))
      · exact List.mem_of_mem_drop (hd16_mem w (Or.inr (Or.inl hh')))
      · exact List.mem_of_mem_drop (hd16_mem w (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take hz'))))))
  have hs5_v : regValue view s5.basis = V - uVal * secpC := by
    have heq : regValue view s5.basis = regValue view s4.basis := regValue_congr _ _ _ (fun w hw => h5.2.2.2 w (fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr hw
      have hm_p : w ∈ pool := List.mem_of_mem_drop (by
        rcases List.mem_append.mp hm with h' | h'
        · exact hd16_mem w (Or.inl h')
        · exact hd16_mem w (Or.inr (Or.inl h')))
      have p2 := List.count_pos_iff.mpr hm_p; simp only [List.count_append] at this; omega))
    exact heq.trans hs4_v
  have hs5_u : regValue u s5.basis = uVal := by
    have hwn : ∀ w ∈ u, w ∉ t28 ++ hold := fun w hw hm => by
      have hc := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at hc p2; omega
    have heq : regValue u s5.basis = regValue u s1.basis := regValue_congr _ _ _ (fun w hw =>
      ((h5.2.2.2 w (hwn w hw)).trans (hs4_pool w (List.mem_of_mem_take hw))).trans (h2.2.1 w (hwn w hw)))
    exact heq.trans hs1_u
  have hge_c : uVal * secpC ≤ V := by
    have hge_q : qVal ≤ V / 2 ^ 16 := hgood.trans (Nat.mod_le _ _)
    have hdmV := Nat.div_add_mod V (2 ^ 16)
    omega
  have hredc := secp_redc16_exact V
  have hlo0 : ∀ w ∈ view.take 16, s5.basis w = false := fun w hw => by
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have := hcnt w; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hw)
      have hm_p : w ∈ pool := List.mem_of_mem_drop (by
        rcases List.mem_append.mp hm with h' | h'
        · exact hd16_mem w (Or.inl h')
        · exact hd16_mem w (Or.inr (Or.inl h')))
      have p2 := List.count_pos_iff.mpr hm_p; simp only [List.count_append] at this; omega
    exact (h5.2.2.2 w hwn).trans (hs4_lo0 w hw)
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
    have hwn5 : w ∉ t28 ++ hold := fun hm => hwn_p (List.mem_of_mem_drop (by
      rcases List.mem_append.mp hm with h' | h'
      · exact hd16_mem w (Or.inl h')
      · exact hd16_mem w (Or.inr (Or.inl h'))))
    have hwn4 : w ∉ (view.drop 16).take (32 + g) := fun hm => hwn_v (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    have hwn3 : w ∉ view.take 16 := fun hm => hwn_v (List.mem_of_mem_take hm)
    have hwn1 : w ∉ u := fun hm => hwn_p (List.mem_of_mem_take hm)
    rw [h5.2.2.2 w hwn5, h4.2.1 w hwn4, h3.2.1 w hwn3, h2.2.1 w hwn5, h1.2.1 w hwn1]
  · simp only [lifoFwdState, List.mem_append] at hw
    rcases hw with hp16 | hv16
    · by_cases ht' : w ∈ t28
      · exact h5.2.1 w ht'
      · by_cases hh' : w ∈ hold
        · exact h5.2.2.1 w hh'
        · have hwn : w ∉ t28 ++ hold := by simp [ht', hh']
          rw [h5.2.2.2 w hwn, hs4_pool w (List.mem_of_mem_drop hp16), h2.2.1 w hwn, hs1_d16 w hp16]
    · exact hlo0 w hv16
  · simp only [lifoFwdState]; rw [hvp1_val]
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  · simp only [lifoFwdState]; rw [hvp1_val, hredc.2, Nat.mod_eq_of_lt hv_lt]

/-- Bad-value cardinality for zero-lo fused `GoodRedc16Fwd g` over `ECDSAAdd.Fp`:
    tightly bounded by `1 * 2^(256 - g)` (3× tighter than the 2-subtractor version)! -/
theorem goodRedc16Fwd_bad_card (g : Nat) (hg : 6 ≤ g) (hvg : 48 + g ≤ 256) :
    (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodRedc16Fwd g x.val)).card ≤ 1 * 2 ^ (256 - g) := by
  have hp_lt : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
  let B := Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodRedc16Fwd g x.val)
  let f : ECDSAAdd.Fp → Nat × Nat × Nat := fun x =>
    (x.val % 2 ^ 16, (x.val / 2 ^ 16) % 2 ^ (32 + g), x.val / 2 ^ (48 + g))
  let T : Finset (Nat × Nat × Nat) :=
    Finset.range (2 ^ 16) ×ˢ (Finset.range (2 ^ 32) ×ˢ Finset.range (2 ^ (256 - (48 + g))))
  have hmaps : Set.MapsTo f (B : Set ECDSAAdd.Fp) (T : Set (Nat × Nat × Nat)) := fun x hx => by
    simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and, GoodRedc16Fwd] at hx
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, f]
    have hu : (inv977_16 * (x.val % 2 ^ 16)) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have hq_lt : (977 * ((inv977_16 * (x.val % 2 ^ 16)) % 2 ^ 16)) / 2 ^ 16 +
        2 ^ 16 * ((inv977_16 * (x.val % 2 ^ 16)) % 2 ^ 16) < 2 ^ 32 := by omega
    refine ⟨Nat.mod_lt _ (by decide), by omega, Nat.div_lt_of_lt_mul (by
      have hmul : 2 ^ (48 + g) * 2 ^ (256 - (48 + g)) = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
      rw [hmul]; exact (ZMod.val_lt x).trans hp_lt)⟩
  have hinj : Set.InjOn f (B : Set ECDSAAdd.Fp) := fun a _ b _ heq => by
    have h1 := congrArg (fun p => p.1) heq
    have h2 := congrArg (fun p => p.2.1) heq
    have h3 := congrArg (fun p => p.2.2) heq
    dsimp only [f] at h1 h2 h3
    have hdiv_eq : a.val / 2 ^ 16 = b.val / 2 ^ 16 := by
      have hda : (a.val / 2 ^ 16) / 2 ^ (32 + g) = a.val / 2 ^ (48 + g) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 16 + (32 + g) = 48 + g by omega]
      have hdb : (b.val / 2 ^ 16) / 2 ^ (32 + g) = b.val / 2 ^ (48 + g) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 16 + (32 + g) = 48 + g by omega]
      rw [← Nat.div_add_mod (a.val / 2 ^ 16) (2 ^ (32 + g)), ← Nat.div_add_mod (b.val / 2 ^ 16) (2 ^ (32 + g)), hda, hdb, h3, h2]
    have hval : a.val = b.val := by
      rw [← Nat.div_add_mod a.val (2 ^ 16), ← Nat.div_add_mod b.val (2 ^ 16), hdiv_eq, h1]
    exact ZMod.val_injective ECDSAAdd.p hval
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [T, Finset.card_product, Finset.card_range] at hcard
  have hpow : 2 ^ 16 * (2 ^ 32 * 2 ^ (256 - (48 + g))) = 1 * 2 ^ (256 - g) := by
    rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega
  rwa [hpow] at hcard

def inv2Pow16Fp : ECDSAAdd.Fp := ((((ECDSAAdd.p + 1) / 2) ^ 16 : Nat) : ECDSAAdd.Fp)

theorem inv2Pow16Fp_mul : inv2Pow16Fp * (2 ^ 16 : ECDSAAdd.Fp) = 1 := by
  unfold inv2Pow16Fp
  have h1 : (2 : Nat) * ((ECDSAAdd.p + 1) / 2) = ECDSAAdd.p + 1 := by norm_num [ECDSAAdd.p]
  have h2 : ((2 : Nat) : ECDSAAdd.Fp) * (((ECDSAAdd.p + 1) / 2 : Nat) : ECDSAAdd.Fp) = 1 := by
    rw [← Nat.cast_mul, h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have h3 : ((((ECDSAAdd.p + 1) / 2 : Nat) : ECDSAAdd.Fp) * ((2 : Nat) : ECDSAAdd.Fp)) ^ 16 = 1 := by
    rw [mul_comm, h2, one_pow]
  rw [mul_pow, ← Nat.cast_pow, Nat.cast_ofNat] at h3
  exact h3

theorem mul_2Pow16_inj {a b : ECDSAAdd.Fp} (h : (2 ^ 16 : ECDSAAdd.Fp) * a = (2 ^ 16 : ECDSAAdd.Fp) * b) : a = b := by
  have h1 := congrArg (fun z => inv2Pow16Fp * z) h
  dsimp only at h1
  rw [← mul_assoc, ← mul_assoc, inv2Pow16Fp_mul, one_mul, one_mul] at h1
  exact h1

theorem goodRedc16Inv_bad_card (g : Nat) (hg : 6 ≤ g) (hvg : 48 + g ≤ 256) :
    (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodRedc16Inv g x.val)).card ≤ 1 * 2 ^ (256 - g) := by
  let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun x => (2 ^ 16 : ECDSAAdd.Fp) * x
  have hinj : Set.InjOn f (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodRedc16Inv g x.val) : Set ECDSAAdd.Fp) :=
    fun _ _ _ _ heq => mul_2Pow16_inj heq
  have hmaps : Set.MapsTo f
      (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodRedc16Inv g x.val) : Set ECDSAAdd.Fp)
      (Finset.univ.filter (fun y : ECDSAAdd.Fp => ¬ GoodRedc16Fwd g y.val) : Set ECDSAAdd.Fp) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, GoodRedc16Inv] at hx ⊢
    have hval : (f x).val = (2 ^ 16 * x.val) % ECDSAAdd.p := by
      dsimp only [f]
      rw [show (2 ^ 16 : ECDSAAdd.Fp) = ((2 ^ 16 : Nat) : ECDSAAdd.Fp) by norm_num,
        ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rwa [hval]
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (goodRedc16Fwd_bad_card g hg hvg)

/-- Exact correctness of zero-lo fused `redc16Inv`: under `GoodRedc16Inv g (regValue view s.basis)`,
    inverts `redc16Fwd` cleanly back to `lifoInvState (view, pool)` with `vp1.2` all `false`
    and `regValue vp1.1 = (2^16 * regValue view) % p`! -/
theorem redc16Inv_correct (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 135 + 2 * g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodRedc16Inv g (regValue view s.basis))
    (hp0 : ∀ w ∈ pool, s.basis w = false) :
    let out := run (redc16Inv g view pool) m s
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
  set t28 := pool.take 28
  set hold := (pool.drop 28).take 53
  set zpad := (pool.drop 81).take (6 + g)
  set car := (pool.drop (87 + g)).take (31 + g)
  set cin0 := pool.getD (118 + 2 * g) 0
  set mid := (pool.drop (119 + 2 * g)).take (pool.length - 16 - (119 + 2 * g))
  have hcin_eq : cin0 = pool[118 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hpool_sp : pool = t28 ++ hold ++ zpad ++ car ++ [cin0] ++ mid ++ lo := by
    have h1 : pool = t28 ++ pool.drop 28 := (List.take_append_drop 28 pool).symm
    have h2 : pool.drop 28 = hold ++ pool.drop 81 := by simpa [hold, List.drop_drop] using (List.take_append_drop 53 (pool.drop 28)).symm
    have h3 : pool.drop 81 = zpad ++ pool.drop (87 + g) := by
      have he : 81 + (6 + g) = 87 + g := by omega
      simpa [zpad, List.drop_drop, he] using (List.take_append_drop (6 + g) (pool.drop 81)).symm
    have h4 : pool.drop (87 + g) = car ++ pool.drop (118 + 2 * g) := by
      have he : (87 + g) + (31 + g) = 118 + 2 * g := by omega
      simpa [car, List.drop_drop, he] using (List.take_append_drop (31 + g) (pool.drop (87 + g))).symm
    have h5 : pool.drop (118 + 2 * g) = [cin0] ++ pool.drop (119 + 2 * g) := by
      rw [hcin_eq, show [pool[118 + 2 * g]'(by omega)] ++ pool.drop (119 + 2 * g) =
        pool[118 + 2 * g]'(by omega) :: pool.drop ((118 + 2 * g) + 1) by
          rw [show 119 + 2 * g = (118 + 2 * g) + 1 by omega]; rfl]
      exact List.drop_eq_getElem_cons (by omega)
    have h6 : pool.drop (119 + 2 * g) = mid ++ lo := by
      have he : (119 + 2 * g) + (pool.length - 16 - (119 + 2 * g)) = pool.length - 16 := by omega
      simpa [mid, lo, List.drop_drop, he] using (List.take_append_drop (pool.length - 16 - (119 + 2 * g)) (pool.drop (119 + 2 * g))).symm
    conv_lhs => rw [h1, h2, h3, h4, h5, h6]
    simp only [List.append_assoc]
  have hview_sp : view = view.take 240 ++ u := (List.take_append_drop 240 view).symm
  have hpool_pre_eq : pool.take (pool.length - 16) = t28 ++ hold ++ zpad ++ car ++ [cin0] ++ mid := by
    have hlen : (t28 ++ hold ++ zpad ++ car ++ [cin0] ++ mid).length = pool.length - 16 := by
      simp [t28, hold, zpad, car, mid]; omega
    have hsp2 : pool = (t28 ++ hold ++ zpad ++ car ++ [cin0] ++ mid) ++ lo := by
      simpa only [List.append_assoc] using hpool_sp
    conv_lhs => arg 2; rw [hsp2]
    rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  have hcnt_sp := List.nodup_iff_count.mp (hview_sp ▸ hpool_sp ▸ hnd)
  have hnd_ov : oldView.Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    simp only [oldView, List.count_append] at hw ⊢; omega
  have hov_len : oldView.length = 256 := by simp [oldView, lo, hv]; omega
  have hlo_eq : oldView.take 16 = lo := by
    simp only [oldView]
    rw [List.take_append_of_le_length (by simp [lo]; omega), List.take_of_length_le (by simp [lo]; omega)]
  have hnd_mul : (cin0 :: (u ++ t28 ++ hold ++ zpad.take 6)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hz_sp : zpad = zpad.take 6 ++ zpad.drop 6 := (List.take_append_drop 6 zpad).symm
    conv at hw => lhs; rw [hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  set src2 := (t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6
  have hnd_a2 : (cin0 :: (src2 ++ (oldView.drop 16).take (32 + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp : t28 = t28.take 16 ++ (t28.drop 16).take 10 ++ t28.drop 26 := by
      have h1 : t28.drop 16 = (t28.drop 16).take 10 ++ t28.drop 26 := by
        simpa [List.drop_drop] using (List.take_append_drop 10 (t28.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hz_sp : zpad = zpad.take 6 ++ zpad.drop 6 := (List.take_append_drop 6 zpad).symm
    have ho_sp : oldView = oldView.take 16 ++ (oldView.drop 16).take (32 + g) ++ oldView.drop (48 + g) := by
      have h1 : oldView.drop 16 = (oldView.drop 16).take (32 + g) ++ oldView.drop (48 + g) := by
        simpa [List.drop_drop, show 16 + (32 + g) = 48 + g by omega] using (List.take_append_drop (32 + g) (oldView.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hov_cnt : List.count w oldView = List.count w lo + List.count w (view.take 240) := by simp [oldView, List.count_append]
    have hsub_cnt : List.count w ((oldView.drop 16).take (32 + g)) ≤ List.count w oldView := by
      conv_rhs => rw [ho_sp]
      simp only [List.count_append]; omega
    conv at hw => lhs; rw [ht_sp, hz_sp]
    simp only [src2, List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_cp : (t28.take 16 ++ lo).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp := (List.take_append_drop 16 t28).symm
    conv at hw => lhs; rw [ht_sp]
    simp only [List.count_append] at hw ⊢; omega
  have hnd_tm : (cin0 :: (oldView.take 16 ++ u ++ car.take 11)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hc_sp : car = car.take 11 ++ car.drop 11 := (List.take_append_drop 11 car).symm
    conv at hw => lhs; rw [hc_sp]
    rw [hlo_eq]; simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hcin_mem : cin0 ∈ pool := by rw [hcin_eq]; exact List.getElem_mem _
  -- Number-theoretic decomposition of `V` into `uVal` and `(oldV - uVal * secpC) / 2^16 = oldV / 2^16 - qVal`:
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
    have hdm := Nat.div_add_mod (977 * uVal) (2 ^ 16)
    unfold secpC qVal; omega
  have hge_q : qVal ≤ oldV / 2 ^ 16 := hgood_fwd.trans (Nat.mod_le _ _)
  have hge_c : uVal * secpC ≤ oldV := by
    have hdm := Nat.div_add_mod oldV (2 ^ 16)
    omega
  have hredc := secp_redc16_exact oldV
  have hV_eq_redc : (oldV + uVal * ECDSAAdd.p) / 2 ^ 16 = V := by
    have hdiv_mul : 2 ^ 16 * ((oldV + uVal * ECDSAAdd.p) / 2 ^ 16) = oldV + uVal * ECDSAAdd.p := by
      have hd := Nat.div_add_mod (oldV + uVal * ECDSAAdd.p) (2 ^ 16)
      have hm : (oldV + uVal * ECDSAAdd.p) % 2 ^ 16 = 0 := hredc.1
      omega
    have hfp1 : (2 ^ 16 : ECDSAAdd.Fp) * (((oldV + uVal * ECDSAAdd.p) / 2 ^ 16 : Nat) : ECDSAAdd.Fp) = (oldV : ECDSAAdd.Fp) := by
      have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hdiv_mul
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, mul_zero, add_zero] at hc
      exact hc
    have hfp2 : (oldV : ECDSAAdd.Fp) = (2 ^ 16 : ECDSAAdd.Fp) * (V : ECDSAAdd.Fp) := by
      have hd := Nat.div_add_mod (2 ^ 16 * V) ECDSAAdd.p
      have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hd
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, zero_mul, zero_add] at hc
      exact hc
    have hinj := mul_2Pow16_inj (hfp1.trans hfp2)
    have hval := congrArg ZMod.val hinj
    have hq_lt' : (oldV + uVal * ECDSAAdd.p) / 2 ^ 16 < ECDSAAdd.p := Nat.div_lt_of_lt_mul (by nlinarith)
    rwa [ZMod.val_natCast_of_lt hq_lt', ZMod.val_natCast_of_lt hv_lt] at hval
  have hsub_eq_2q : oldV - uVal * secpC = 2 ^ 16 * (oldV / 2 ^ 16 - qVal) := by
    have hdm := Nat.div_add_mod oldV (2 ^ 16); omega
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
    rw [regValue_drop_eq view 240 (by omega)]
    change V / 2 ^ 240 = uVal
    rw [hV_decomp, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 240), Nat.div_eq_of_lt hlow_lt, zero_add]
  have hs0_ov : regValue oldView s.basis = 2 ^ 16 * (oldV / 2 ^ 16 - qVal) := by
    have hlo0 : regValue lo s.basis = 0 := (regValue_zero lo s.basis).mpr (fun w hw => hp0 w (List.mem_of_mem_drop hw))
    have htak : regValue (view.take 240) s.basis = oldV / 2 ^ 16 - qVal := by
      rw [regValue_take_eq view 240 (by omega)]
      change V % 2 ^ 240 = oldV / 2 ^ 16 - qVal
      rw [hV_decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
    rw [show oldView = lo ++ view.take 240 from rfl, regValue_append, show lo.length = 16 by simp [lo]; omega,
      hlo0, zero_add, htak]
  -- Split execution of the 5 stages:
  unfold redc16Inv
  dsimp only
  rw [run_append, run_append, run_append, run_append]
  generalize ((((m.take _).take _).take _).take _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  -- Stage 1: `mul977Keep u t28 hold (zpad.take 6) cin0`
  set s1 := run (mul977Keep u t28 hold (zpad.take 6) cin0) m1 s
  have h1 := mul977Keep_correct u t28 hold (zpad.take 6) cin0 (by simp [u, hv]) (by simp [t28]; omega)
    (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul s m1
    (hp0 cin0 hcin_mem)
    (fun w hw => hp0 w (List.mem_of_mem_take hw))
    (fun w hw => hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (fun w hw => hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hw))))
  have hs1_t28 : regValue t28 s1.basis = 977 * uVal := by rw [h1.2.2, hs0_u]
  have hs1_u : regValue u s1.basis = uVal := by
    have heq : regValue u s1.basis = regValue u s.basis := regValue_congr _ _ _ (fun w hw => h1.2.1 w (fun hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega))
    exact heq.trans hs0_u
  have hs1_zpad : ∀ w ∈ zpad, s1.basis w = false := fun w hw => by
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega
    exact (h1.2.1 w hwn).trans (hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hs1_src2 : regValue src2 s1.basis = qVal := by
    have ht10 : regValue ((t28.drop 16).take 10) s1.basis = (977 * uVal) / 2 ^ 16 := by
      rw [regValue_slice_eq t28 16 10 (by simp [t28]; omega) s1.basis, hs1_t28, Nat.mod_eq_of_lt (by omega)]
    have hz6 : regValue (zpad.take 6) s1.basis = 0 := (regValue_zero _ _).mpr (fun w hw => hs1_zpad w (List.mem_of_mem_take hw))
    have hzg : regValue (zpad.drop 6) s1.basis = 0 := (regValue_zero _ _).mpr (fun w hw => hs1_zpad w (List.mem_of_mem_drop hw))
    dsimp only [src2]
    rw [regValue_append, regValue_append, regValue_append, ht10, hz6, hs1_u, hzg,
      List.length_append, List.length_append,
      show ((t28.drop 16).take 10).length = 10 by simp [t28]; omega,
      show (zpad.take 6).length = 6 by simp [zpad]; omega]
    dsimp only [qVal]; omega
  have hs1_ov : regValue oldView s1.basis = 2 ^ 16 * (oldV / 2 ^ 16 - qVal) := by
    have heq : regValue oldView s1.basis = regValue oldView s.basis := regValue_congr _ _ _ (fun w hw => h1.2.1 w (fun hm => by
      have := hcnt_sp w; have p2 := List.count_pos_iff.mpr hm
      simp only [oldView, List.mem_append] at hw
      rcases hw with hlo_m | hv_m
      · have p1 := List.count_pos_iff.mpr hlo_m; simp only [List.count_append] at this p2; omega
      · have p1 := List.count_pos_iff.mpr hv_m; simp only [List.count_append] at this p2; omega))
    exact heq.trans hs0_ov
  have hs1_lo0 : ∀ w ∈ lo, s1.basis w = false := fun w hw => by
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega
    exact (h1.2.1 w hwn).trans (hp0 w (List.mem_of_mem_drop hw))
  have hs1_car : ∀ w ∈ car, s1.basis w = false := fun w hw => by
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega
    exact (h1.2.1 w hwn).trans (hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hs1_cin : s1.basis cin0 = false := by
    have hwn : cin0 ∉ t28 ++ hold := fun hm => by
      have := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p2; omega
    exact (h1.2.1 cin0 hwn).trans (hp0 cin0 hcin_mem)
  -- Stage 2: `addInPlace src2 ((oldView.drop 16).take (32 + g)) car cin0`
  set s2 := run (addInPlace src2 ((oldView.drop 16).take (32 + g)) car cin0) m2 s1
  have h2 := addInPlace_correct src2 ((oldView.drop 16).take (32 + g)) car cin0 hnd_a2
    (by simp [src2, t28, zpad, u, hv, hov_len]; omega) (by simp [car, hov_len]; omega) s1 m2 hs1_car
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
  have hnot_ov_pool_pre : ∀ w ∈ t28 ++ hold ++ zpad ++ car ++ [cin0] ++ mid, w ∉ oldView := fun w hw hm => by
    have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw
    simp only [oldView, List.mem_append] at hm
    rcases hm with hlo_m | hv_m
    · have p2 := List.count_pos_iff.mpr hlo_m; simp only [List.count_append] at this p1; omega
    · have p2 := List.count_pos_iff.mpr hv_m; simp only [List.count_append] at this p1; omega
  have hs2_lo0 : ∀ w ∈ lo, s2.basis w = false := fun w hw => by
    have hwn : w ∉ (oldView.drop 16).take (32 + g) := fun hm => by
      have hsp : oldView = lo ++ oldView.drop 16 := by rw [← hlo_eq]; exact (List.take_append_drop 16 oldView).symm
      have hc := List.nodup_iff_count.mp (hsp ▸ hnd_ov) w; have p1 := List.count_pos_iff.mpr hw
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); simp only [List.count_append] at hc; omega
    exact (h2.2.1 w hwn).trans (hs1_lo0 w hw)
  -- Stage 3: `copyRegister none (t28.take 16) lo` restores `lo = oldV % 2^16` (`0` Tof)!
  set s3 := run (copyRegister none (t28.take 16) lo) m3 s2
  have h3 := copyRegister_correct none (t28.take 16) lo (by simp [t28, lo]; omega) hnd_cp (by simp) s2 m3
  have hs3_ov : regValue oldView s3.basis = oldV := by
    have ht16 : regValue (t28.take 16) s2.basis = oldV % 2 ^ 16 := by
      have heq : regValue (t28.take 16) s2.basis = regValue (t28.take 16) s1.basis :=
        regValue_congr _ _ _ (fun w hw => hs2_not_ov w (hnot_ov_pool_pre w (by simp [List.mem_of_mem_take hw])))
      rw [heq, regValue_take_eq t28 16 (by simp [t28]; omega) s1.basis, hs1_t28, h977_mod]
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
  -- Stage 4: `mul977Unkeep u t28 hold (zpad.take 6) cin0`
  have hs3_not_ov : ∀ w, w ∉ oldView → s3.basis w = s1.basis w := fun w hw =>
    (h3.2.1 w (fun hm => hw (List.mem_append_left _ hm))).trans (hs2_not_ov w hw)
  have hm1_eq : s1 = run (mul977Keep u t28 hold (zpad.take 6) cin0) [] s := by
    have hrun_eq : ∀ (p : Program) (st : State) (r1 r2 : List Bool), measurementCount p = 0 → run p r1 st = run p r2 st := by
      intro p; induction p with
      | nil => intros; rfl
      | cons g gs ih => intro st r1 r2 hm0; cases g <;> simp [measurementCount, run] at hm0 ⊢; all_goals exact ih _ _ _ hm0
    exact hrun_eq _ s m1 [] (mul977Keep_counts u t28 hold (zpad.take 6) cin0 (by simp [u, hv])
      (by simp [t28]; omega) (by simp [hold]; omega) (by simp [zpad]; omega)).2
  have hnot_ov_u : ∀ w ∈ u, w ∉ oldView := fun w hw hm => by
    have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw
    simp only [oldView, List.mem_append] at hm
    rcases hm with hlo_m | hv_m
    · have p2 := List.count_pos_iff.mpr hlo_m; simp only [List.count_append] at this; omega
    · have p2 := List.count_pos_iff.mpr hv_m; simp only [List.count_append] at this; omega
  set s4 := run (mul977Unkeep u t28 hold (zpad.take 6) cin0) m4 s3
  have h4 := mul977Unkeep_roundtrip u t28 hold (zpad.take 6) cin0 (by simp [u, hv]) (by simp [t28]; omega)
    (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul s s3 m4
    (fun w hw => hp0 w (List.mem_of_mem_take hw))
    (fun w hw => hp0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (fun w hw => by
      rw [← hm1_eq]; apply hs3_not_ov w
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | (((hu' | ht') | hh') | hz')
      · exact hnot_ov_pool_pre cin0 (by simp)
      · exact hnot_ov_u w hu'
      · exact hnot_ov_pool_pre w (by simp [ht'])
      · exact hnot_ov_pool_pre w (by simp [hh'])
      · exact hnot_ov_pool_pre w (by simp [List.mem_of_mem_take hz']))
  -- Stage 5: `truncMulInv977Inv (oldView.take 16) u (car.take 11) cin0`
  have hs4_ov : regValue oldView s4.basis = oldV := by
    have heq : regValue oldView s4.basis = regValue oldView s3.basis := regValue_congr _ _ _ (fun w hw =>
      h4.2.2.2 w (fun hm => hnot_ov_pool_pre w (by
        rcases List.mem_append.mp hm with ht' | hh'
        · simp [ht']
        · simp [hh']) hw))
    exact heq.trans hs3_ov
  have hs4_u : regValue u s4.basis = uVal := by
    have heq : regValue u s4.basis = regValue u s.basis := regValue_congr _ _ _ (fun w hw => by
      have hwn : w ∉ t28 ++ hold := fun hm => by
        have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hw; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this p2; omega
      exact ((h4.2.2.2 w hwn).trans (hs3_not_ov w (hnot_ov_u w hw))).trans (h1.2.1 w hwn))
    exact heq.trans hs0_u
  have hs4_car : ∀ w ∈ car.take 11, s4.basis w = false := fun w hw => by
    have hcm := List.mem_of_mem_take hw
    have hwn : w ∉ t28 ++ hold := fun hm => by
      have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hcm; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append] at this p2; omega
    exact ((h4.2.2.2 w hwn).trans (hs3_not_ov w (hnot_ov_pool_pre w (by simp [hcm])))).trans (hs1_car w hcm)
  have hs4_cin : s4.basis cin0 = false := by
    have hwn : cin0 ∉ t28 ++ hold := fun hm => by
      have := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p2; omega
    exact ((h4.2.2.2 cin0 hwn).trans (hs3_not_ov cin0 (hnot_ov_pool_pre cin0 (by simp)))).trans hs1_cin
  have hs4_ov16 : regValue (oldView.take 16) s4.basis = oldV % 2 ^ 16 := by
    rw [regValue_take_eq oldView 16 (by omega), hs4_ov]
  set s5 := run (truncMulInv977Inv (oldView.take 16) u (car.take 11) cin0) m5 s4
  have h5 := truncMulInv977Inv_correct (oldView.take 16) u (car.take 11) cin0
    (by simp [hov_len]) (by simp [u, hv]) (by simp [car]; omega) hnd_tm s4 m5 hs4_cin hs4_car
    (by rw [hs4_u, hs4_ov16])
  have hs5_ov : regValue oldView s5.basis = oldV := by
    have heq : regValue oldView s5.basis = regValue oldView s4.basis := regValue_congr _ _ _ (fun w hw =>
      h5.2.1 w (fun hu_m => hnot_ov_u w hu_m hw))
    exact heq.trans hs4_ov
  -- Assemble all 5 postconditions!
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · have hwn_v : w ∉ view := fun hm => hw (List.mem_append_left _ hm)
    have hwn_p : w ∉ pool := fun hm => hw (List.mem_append_right _ hm)
    have hwn_u : w ∉ u := fun hm => hwn_v (List.mem_of_mem_drop hm)
    have hwn_ov : w ∉ oldView := fun hm => by
      simp only [oldView, List.mem_append] at hm
      rcases hm with hlo_m | hv_m
      · exact hwn_p (List.mem_of_mem_drop hlo_m)
      · exact hwn_v (List.mem_of_mem_take hv_m)
    have hwn_th : w ∉ t28 ++ hold := fun hm => by
      rcases List.mem_append.mp hm with ht' | hh'
      · exact hwn_p (List.mem_of_mem_take ht')
      · exact hwn_p (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
    rw [h5.2.1 w hwn_u, h4.2.2.2 w hwn_th, hs3_not_ov w hwn_ov, h1.2.1 w hwn_th]
  · simp only [lifoInvState, List.mem_append] at hw
    rcases hw with hu_m | hpre_m
    · exact h5.2.2 w hu_m
    · rw [hpool_pre_eq] at hpre_m
      have hwn_u : w ∉ u := fun hu_m => by
        have := hcnt_sp w; have p1 := List.count_pos_iff.mpr hu_m; have p2 := List.count_pos_iff.mpr hpre_m
        simp only [List.count_append] at this p2; omega
      rw [h5.2.1 w hwn_u]
      by_cases ht' : w ∈ t28
      · exact h4.2.1 w ht'
      · by_cases hh' : w ∈ hold
        · exact h4.2.2.1 w hh'
        · have hwn_th : w ∉ t28 ++ hold := by simp [ht', hh']
          rw [h4.2.2.2 w hwn_th, hs3_not_ov w (hnot_ov_pool_pre w hpre_m), h1.2.1 w hwn_th]
          exact hp0 w (List.mem_of_mem_take (hpool_pre_eq ▸ hpre_m))
  · simp only [lifoInvState]; exact hs5_ov.symm ▸ holdV_lt
  · simp only [lifoInvState]; exact hs5_ov

-- `redc16Fwd` / `redc16Inv` wires, physical, and gateSlots bounds:
private theorem truncMulInv977_props (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : 11 ≤ car.length)
    (hnd : (cin0 :: (src ++ dst ++ car)).Nodup) :
    ECDSAAdd.wires (truncMulInv977 src dst car cin0) ⊆ (cin0 :: (src ++ dst ++ car)).toFinset ∧
    GatePhysical (truncMulInv977 src dst car cin0) ∧
    gateSlots (truncMulInv977 src dst car cin0) ≤ 600 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sd : (src ++ dst).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_sub : ∀ k c, k < 16 → c ≤ car.length → (cin0 :: (src.take (16 - k) ++ dst.drop k ++ car.take c)).Nodup := by
    intro k c _ _
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h1 := (List.take_append_drop (16 - k) src).symm
    have h2 := (List.take_append_drop k dst).symm
    have h3 := (List.take_append_drop c car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h1, h2, h3]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_dd : (cin0 :: (dst.take 8 ++ dst.drop 8 ++ car.take 7)).Nodup := by
    rw [List.take_append_drop]
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h3 := (List.take_append_drop 7 car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h3]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  unfold truncMulInv977
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [wires_append, Finset.mem_union] at hw
    have hc0 : ECDSAAdd.wires (copyRegister none src dst) = (src ++ dst).toFinset := by
      have hne : src ≠ [] := fun he => by simp [he] at hs
      rw [copyRegister_wires none src dst (by omega)]
      simp [List.isEmpty_iff, hne]
    rw [hc0,
      subInPlace_wires _ _ _ _ (by simp [hs, hd]) (by simp [hd]; omega),
      addInPlace_wires _ _ _ _ (by simp [hs, hd]) (by simp [hd]; omega),
      addInPlace_wires _ _ _ _ (by simp [hs, hd]) (by simp [hd]; omega),
      addInPlace_wires _ _ _ _ (by simp [hd]) (by simp [hd]; omega)] at hw
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with (((h | h) | h) | h) | h
    · tauto
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨copyRegister_physical none src dst hnd_sd (by simp),
      subInPlace_physical _ _ _ _ (hnd_sub 4 11 (by decide) (by omega))⟩,
      addInPlace_physical _ _ _ _ (hnd_sub 6 9 (by decide) (by omega))⟩,
      addInPlace_physical _ _ _ _ (hnd_sub 10 5 (by decide) (by omega))⟩,
      addInPlace_physical _ _ _ _ hnd_dd⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, hs, hd]
    have h1 := subInPlace_gateSlots_le (src.take 12) (dst.drop 4) (car.take 11) cin0
    have h2 := addInPlace_gateSlots_le (src.take 10) (dst.drop 6) (car.take 9) cin0
    have h3 := addInPlace_gateSlots_le (src.take 6) (dst.drop 10) (car.take 5) cin0
    have h4 := addInPlace_gateSlots_le (dst.take 8) (dst.drop 8) (car.take 7) cin0
    simp only [List.length_take, List.length_drop, hs, hd] at h1 h2 h3 h4
    omega

private theorem truncMulInv977Inv_props (src dst car : List Wire) (cin0 : Wire)
    (hs : src.length = 16) (hd : dst.length = 16) (hc : 11 ≤ car.length)
    (hnd : (cin0 :: (src ++ dst ++ car)).Nodup) :
    ECDSAAdd.wires (truncMulInv977Inv src dst car cin0) ⊆ (cin0 :: (src ++ dst ++ car)).toFinset ∧
    GatePhysical (truncMulInv977Inv src dst car cin0) ∧
    gateSlots (truncMulInv977Inv src dst car cin0) ≤ 600 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sd : (src ++ dst).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_sub : ∀ k c, k < 16 → c ≤ car.length → (cin0 :: (src.take (16 - k) ++ dst.drop k ++ car.take c)).Nodup := by
    intro k c _ _
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h1 := (List.take_append_drop (16 - k) src).symm
    have h2 := (List.take_append_drop k dst).symm
    have h3 := (List.take_append_drop c car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h1, h2, h3]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_dd : (cin0 :: (dst.take 8 ++ dst.drop 8 ++ car.take 7)).Nodup := by
    rw [List.take_append_drop]
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h3 := (List.take_append_drop 7 car).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h3]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  unfold truncMulInv977Inv
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [wires_append, Finset.mem_union] at hw
    have hc0 : ECDSAAdd.wires (copyRegister none src dst) = (src ++ dst).toFinset := by
      have hne : src ≠ [] := fun he => by simp [he] at hs
      rw [copyRegister_wires none src dst (by omega)]
      simp [List.isEmpty_iff, hne]
    rw [hc0,
      subInPlace_wires _ _ _ _ (by simp [hd]) (by simp [hd]; omega),
      subInPlace_wires _ _ _ _ (by simp [hs, hd]) (by simp [hd]; omega),
      subInPlace_wires _ _ _ _ (by simp [hs, hd]) (by simp [hd]; omega),
      addInPlace_wires _ _ _ _ (by simp [hs, hd]) (by simp [hd]; omega)] at hw
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with (((h | h) | h) | h) | h
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · rcases h with rfl | ((h1 | h2) | h3)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h2)))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h3))
    · tauto
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨subInPlace_physical _ _ _ _ hnd_dd,
      subInPlace_physical _ _ _ _ (hnd_sub 10 5 (by decide) (by omega))⟩,
      subInPlace_physical _ _ _ _ (hnd_sub 6 9 (by decide) (by omega))⟩,
      addInPlace_physical _ _ _ _ (hnd_sub 4 11 (by decide) (by omega))⟩,
      copyRegister_physical none src dst hnd_sd (by simp)⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, hs, hd]
    have h1 := subInPlace_gateSlots_le (dst.take 8) (dst.drop 8) (car.take 7) cin0
    have h2 := subInPlace_gateSlots_le (src.take 6) (dst.drop 10) (car.take 5) cin0
    have h3 := subInPlace_gateSlots_le (src.take 10) (dst.drop 6) (car.take 9) cin0
    have h4 := addInPlace_gateSlots_le (src.take 12) (dst.drop 4) (car.take 11) cin0
    simp only [List.length_take, List.length_drop, hs, hd] at h1 h2 h3 h4
    omega

private theorem mul977Keep_props (u t28 hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = 16) (ht : t28.length = 28) (hh : hold.length = 53) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t28 ++ hold ++ z6)).Nodup) :
    ECDSAAdd.wires (mul977Keep u t28 hold z6 cin0) ⊆ (cin0 :: (u ++ t28 ++ hold ++ z6)).toFinset ∧
    GatePhysical (mul977Keep u t28 hold z6 cin0) ∧
    gateSlots (mul977Keep u t28 hold z6 cin0) ≤ 1000 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_ut : (u ++ t28.take 16).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h1 := (List.take_append_drop 16 t28).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h1]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a : ∀ (zk td tl hd hl : Nat),
      (cin0 :: ((u ++ z6.take zk) ++ (t28.drop td).take tl ++ (hold.drop hd).take hl)).Nodup := by
    intro zk td tl hd hl
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h1 := (List.take_append_drop zk z6).symm
    have h2 : List.count w ((t28.drop td).take tl) ≤ List.count w t28 := by
      have ha := (List.take_append_drop td t28).symm
      have hb := (List.take_append_drop tl (t28.drop td)).symm
      conv_rhs => rw [ha, hb]
      simp only [List.count_append]; omega
    have h3 : List.count w ((hold.drop hd).take hl) ≤ List.count w hold := by
      have ha := (List.take_append_drop hd hold).symm
      have hb := (List.take_append_drop hl (hold.drop hd)).symm
      conv_rhs => rw [ha, hb]
      simp only [List.count_append]; omega
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h1]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t28.drop 6 ++ (hold.drop 32).take 21)).Nodup := by
    simpa [show z6.take 6 = z6 by simp [hz], show (t28.drop 6).take 22 = t28.drop 6 by simp [ht]] using hnd_a 6 6 22 32 21
  unfold mul977Keep
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [wires_append, Finset.mem_union] at hw
    rcases hw with ((((h1 | h2) | h3) | h4) | h5) | h6
    · rw [copyRegister_wires none u (t28.take 16) (by simp [hu, ht])] at h1
      simp only [List.isEmpty_iff, List.mem_toFinset, List.mem_cons, List.mem_append, Option.toList_none, List.nil_append] at h1 ⊢
      have hne : u ≠ [] := fun he => by simp [he] at hu
      simp only [hne, ↓reduceIte, List.mem_toFinset, List.mem_append] at h1
      rcases h1 with hu' | ht'
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take ht'))))
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]) h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take hh')))
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]) h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · rw [notRegister_wires, List.mem_toFinset] at h4
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h4))))))
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]) h5)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop ht'))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · rw [notRegister_wires, List.mem_toFinset] at h6
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h6))))))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨copyRegister_physical none u (t28.take 16) hnd_ut (by simp),
      addKeep_physical _ _ _ _ (by simpa using hnd_a 1 4 17 0 16) (by simp [hu, hz, ht]) (by simp [hh, ht])⟩,
      addKeep_physical _ _ _ _ (hnd_a 1 10 17 16 16) (by simp [hu, hz, ht]) (by simp [hh, ht])⟩,
      notRegister_physical _⟩,
      addKeep_physical _ _ _ _ hnd_a3 (by simp [hu, hz, ht]) (by simp [hh, ht])⟩,
      notRegister_physical _⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, List.length_take, List.length_drop, hu, ht]
    have h1 := addKeep_gateSlots_le (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht])
    have h2 := addKeep_gateSlots_le (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht])
    have h3 := addKeep_gateSlots_le (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht])
    simp only [List.length_append, List.length_take, List.length_drop, hu, hz, ht] at h1 h2 h3
    omega

private theorem mul977Unkeep_props (u t28 hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = 16) (ht : t28.length = 28) (hh : hold.length = 53) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t28 ++ hold ++ z6)).Nodup) :
    ECDSAAdd.wires (mul977Unkeep u t28 hold z6 cin0) ⊆ (cin0 :: (u ++ t28 ++ hold ++ z6)).toFinset ∧
    GatePhysical (mul977Unkeep u t28 hold z6 cin0) ∧
    gateSlots (mul977Unkeep u t28 hold z6 cin0) ≤ 1000 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_ut : (u ++ t28.take 16).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h1 := (List.take_append_drop 16 t28).symm
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h1]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a : ∀ (zk td tl hd hl : Nat),
      (cin0 :: ((u ++ z6.take zk) ++ (t28.drop td).take tl ++ (hold.drop hd).take hl)).Nodup := by
    intro zk td tl hd hl
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt w
    have h1 := (List.take_append_drop zk z6).symm
    have h2 : List.count w ((t28.drop td).take tl) ≤ List.count w t28 := by
      have ha := (List.take_append_drop td t28).symm
      have hb := (List.take_append_drop tl (t28.drop td)).symm
      conv_rhs => rw [ha, hb]
      simp only [List.count_append]; omega
    have h3 : List.count w ((hold.drop hd).take hl) ≤ List.count w hold := by
      have ha := (List.take_append_drop hd hold).symm
      have hb := (List.take_append_drop hl (hold.drop hd)).symm
      conv_rhs => rw [ha, hb]
      simp only [List.count_append]; omega
    conv at hw => lhs; simp only [List.count_cons, List.count_append]; rw [h1]
    simp only [List.count_cons, List.count_append] at hw ⊢; omega
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t28.drop 6 ++ (hold.drop 32).take 21)).Nodup := by
    simpa [show z6.take 6 = z6 by simp [hz], show (t28.drop 6).take 22 = t28.drop 6 by simp [ht]] using hnd_a 6 6 22 32 21
  unfold mul977Unkeep
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [wires_append, Finset.mem_union] at hw
    rcases hw with ((((h6 | h5) | h4) | h3) | h2) | h1
    · rw [notRegister_wires, List.mem_toFinset] at h6
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h6))))))
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]) h5)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop ht'))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · rw [notRegister_wires, List.mem_toFinset] at h4
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h4))))))
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]) h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]) h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take hh')))
    · rw [copyRegister_wires none u (t28.take 16) (by simp [hu, ht])] at h1
      have hne : u ≠ [] := fun he => by simp [he] at hu
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with hu' | ht'
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take ht'))))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨notRegister_physical _,
      subKept_physical _ _ _ _ hnd_a3 (by simp [hu, hz, ht]) (by simp [hh, ht])⟩,
      notRegister_physical _⟩,
      subKept_physical _ _ _ _ (hnd_a 1 10 17 16 16) (by simp [hu, hz, ht]) (by simp [hh, ht])⟩,
      subKept_physical _ _ _ _ (by simpa using hnd_a 1 4 17 0 16) (by simp [hu, hz, ht]) (by simp [hh, ht])⟩,
      copyRegister_physical none u (t28.take 16) hnd_ut (by simp)⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, List.length_take, List.length_drop, hu, ht]
    have h1 := subKept_gateSlots_le (u ++ z6.take 1) ((t28.drop 4).take 17) (hold.take 16) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht])
    have h2 := subKept_gateSlots_le (u ++ z6.take 1) ((t28.drop 10).take 17) ((hold.drop 16).take 16) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht])
    have h3 := subKept_gateSlots_le (u ++ z6) (t28.drop 6) ((hold.drop 32).take 21) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht])
    simp only [List.length_append, List.length_take, List.length_drop, hu, hz, ht] at h1 h2 h3
    omega

theorem redc16Fwd_props (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 135 + 2 * g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup) :
    ECDSAAdd.wires (redc16Fwd g view pool) ⊆ (view ++ pool).toFinset ∧
    GatePhysical (redc16Fwd g view pool) ∧
    gateSlots (redc16Fwd g view pool) ≤ 3400 + 28 * g := by
  set u := pool.take 16
  set t28 := (pool.drop 16).take 28
  set hold := (pool.drop 44).take 53
  set zpad := (pool.drop 97).take (6 + g)
  set car := (pool.drop (103 + g)).take (31 + g)
  set cin0 := pool.getD (134 + 2 * g) 0
  have hcin_eq : cin0 = pool[134 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
  have hpool_sp : pool = u ++ t28 ++ hold ++ zpad ++ car ++ [cin0] ++ pool.drop (135 + 2 * g) := by
    have h1 : pool = u ++ pool.drop 16 := (List.take_append_drop 16 pool).symm
    have h2 : pool.drop 16 = t28 ++ pool.drop 44 := by simpa [t28, List.drop_drop] using (List.take_append_drop 28 (pool.drop 16)).symm
    have h3 : pool.drop 44 = hold ++ pool.drop 97 := by simpa [hold, List.drop_drop] using (List.take_append_drop 53 (pool.drop 44)).symm
    have h4 : pool.drop 97 = zpad ++ pool.drop (103 + g) := by
      have he : 97 + (6 + g) = 103 + g := by omega
      simpa [zpad, List.drop_drop, he] using (List.take_append_drop (6 + g) (pool.drop 97)).symm
    have h5 : pool.drop (103 + g) = car ++ pool.drop (134 + 2 * g) := by
      have he : (103 + g) + (31 + g) = 134 + 2 * g := by omega
      simpa [car, List.drop_drop, he] using (List.take_append_drop (31 + g) (pool.drop (103 + g))).symm
    have h6 : pool.drop (134 + 2 * g) = [cin0] ++ pool.drop (135 + 2 * g) := by
      rw [hcin_eq, show [pool[134 + 2 * g]'(by omega)] ++ pool.drop (135 + 2 * g) =
        pool[134 + 2 * g]'(by omega) :: pool.drop ((134 + 2 * g) + 1) by
          rw [show 135 + 2 * g = (134 + 2 * g) + 1 by omega]; rfl]
      exact List.drop_eq_getElem_cons (by omega)
    conv_lhs => rw [h1, h2, h3, h4, h5, h6]
    simp only [List.append_assoc]
  have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
  have hnd_tm : (cin0 :: (view.take 16 ++ u ++ car.take 11)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hv_sp := (List.take_append_drop 16 view).symm; have hc_sp := (List.take_append_drop 11 car).symm
    conv at hw => lhs; rw [hv_sp, hc_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_mul : (cin0 :: (u ++ t28 ++ hold ++ zpad.take 6)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hz_sp := (List.take_append_drop 6 zpad).symm
    conv at hw => lhs; rw [hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_cp : (t28.take 16 ++ view.take 16).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hv_sp := (List.take_append_drop 16 view).symm; have ht_sp := (List.take_append_drop 16 t28).symm
    conv at hw => lhs; rw [hv_sp, ht_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_s1 : (cin0 :: (((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6) ++ (view.drop 16).take (32 + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp : t28 = t28.take 16 ++ (t28.drop 16).take 10 ++ t28.drop 26 := by
      have h1 : t28.drop 16 = (t28.drop 16).take 10 ++ t28.drop 26 := by
        simpa [List.drop_drop] using (List.take_append_drop 10 (t28.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hz_sp := (List.take_append_drop 6 zpad).symm
    have hv_sp : view = view.take 16 ++ (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
      have h1 : view.drop 16 = (view.drop 16).take (32 + g) ++ view.drop (48 + g) := by
        simpa [List.drop_drop, show 16 + (32 + g) = 48 + g by omega] using (List.take_append_drop (32 + g) (view.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    conv at hw => lhs; rw [ht_sp, hz_sp, hv_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hp1 := truncMulInv977_props (view.take 16) u (car.take 11) cin0 (by simp [hv]) (by simp [u]; omega) (by simp [car]; omega) hnd_tm
  have hp2 := mul977Keep_props u t28 hold (zpad.take 6) cin0 (by simp [u]; omega) (by simp [t28]; omega) (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul
  have hp5 := mul977Unkeep_props u t28 hold (zpad.take 6) cin0 (by simp [u]; omega) (by simp [t28]; omega) (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul
  unfold redc16Fwd; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [wires_append, Finset.mem_union] at hw
    rcases hw with (((h1 | h2) | h3) | h4) | h5
    · have hm := List.mem_toFinset.mp (hp1.1 h1)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inl (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · have hm := List.mem_toFinset.mp (hp2.1 h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · rw [copyRegister_wires none (t28.take 16) (view.take 16) (by simp [t28, hv]; omega)] at h3
      have hne : t28.take 16 ≠ [] := fun he => by
        have hlen := congrArg List.length he; simp [t28] at hlen; omega
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h3
      simp only [List.mem_toFinset, List.mem_append]
      rcases h3 with h' | h'
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
      · exact Or.inl (List.mem_of_mem_take h')
    · rw [subInPlace_wires _ _ _ _ (by simp [t28, zpad, u, hv]; omega) (by simp [car, hv]; omega), List.mem_toFinset] at h4
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h4 ⊢
      rcases h4 with rfl | (((((h' | h') | h') | h') | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h'))))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h')))
      · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp5.1 h5)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨hp1.2.1, hp2.2.1⟩, copyRegister_physical none (t28.take 16) (view.take 16) hnd_cp (by simp)⟩,
      subInPlace_physical _ _ _ _ hnd_s1⟩, hp5.2.1⟩
  · simp only [gateSlots_append, copyRegister_gateSlots]
    have h4 := subInPlace_gateSlots_le ((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6) ((view.drop 16).take (32 + g)) car cin0
    have hl1 : ((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6).length = 32 + g := by simp [t28, zpad, u]; omega
    have hl2 : ((view.drop 16).take (32 + g)).length = 32 + g := by simp [hv]; omega
    have hl3 : (t28.take 16).length = 16 := by simp [t28]; omega
    have hl4 : (view.take 16).length = 16 := by simp [hv]
    rw [hl1, hl2] at h4; rw [hl3, hl4]; simp only [min_self]
    have h1' := hp1.2.2; have h2' := hp2.2.2; have h5' := hp5.2.2
    linarith [h1', h2', h4, h5']

theorem redc16Inv_props (g : Nat) (hg : 6 ≤ g) (view pool : List Wire)
    (hv : view.length = 256) (hp : 135 + 2 * g ≤ pool.length) (hvg : 48 + g ≤ 256)
    (hnd : (view ++ pool).Nodup) :
    ECDSAAdd.wires (redc16Inv g view pool) ⊆ (view ++ pool).toFinset ∧
    GatePhysical (redc16Inv g view pool) ∧
    gateSlots (redc16Inv g view pool) ≤ 3400 + 28 * g := by
  set u := view.drop 240
  set lo := pool.drop (pool.length - 16)
  set oldView := lo ++ view.take 240
  set t28 := pool.take 28
  set hold := (pool.drop 28).take 53
  set zpad := (pool.drop 81).take (6 + g)
  set car := (pool.drop (87 + g)).take (31 + g)
  set cin0 := pool.getD (118 + 2 * g) 0
  set mid := (pool.drop (119 + 2 * g)).take (pool.length - 16 - (119 + 2 * g))
  have hcin_eq : cin0 = pool[118 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
  have hov_len : oldView.length = 256 := by simp [oldView, lo, hv]; omega
  have hpool_sp : pool = t28 ++ hold ++ zpad ++ car ++ [cin0] ++ mid ++ lo := by
    have h1 : pool = t28 ++ pool.drop 28 := (List.take_append_drop 28 pool).symm
    have h2 : pool.drop 28 = hold ++ pool.drop 81 := by simpa [hold, List.drop_drop] using (List.take_append_drop 53 (pool.drop 28)).symm
    have h3 : pool.drop 81 = zpad ++ pool.drop (87 + g) := by
      have he : 81 + (6 + g) = 87 + g := by omega
      simpa [zpad, List.drop_drop, he] using (List.take_append_drop (6 + g) (pool.drop 81)).symm
    have h4 : pool.drop (87 + g) = car ++ pool.drop (118 + 2 * g) := by
      have he : (87 + g) + (31 + g) = 118 + 2 * g := by omega
      simpa [car, List.drop_drop, he] using (List.take_append_drop (31 + g) (pool.drop (87 + g))).symm
    have h5 : pool.drop (118 + 2 * g) = [cin0] ++ pool.drop (119 + 2 * g) := by
      rw [hcin_eq, show [pool[118 + 2 * g]'(by omega)] ++ pool.drop (119 + 2 * g) =
        pool[118 + 2 * g]'(by omega) :: pool.drop ((118 + 2 * g) + 1) by
          rw [show 119 + 2 * g = (118 + 2 * g) + 1 by omega]; rfl]
      exact List.drop_eq_getElem_cons (by omega)
    have h6 : pool.drop (119 + 2 * g) = mid ++ lo := by
      have he : (119 + 2 * g) + (pool.length - 16 - (119 + 2 * g)) = pool.length - 16 := by omega
      simpa [mid, lo, List.drop_drop, he] using (List.take_append_drop (pool.length - 16 - (119 + 2 * g)) (pool.drop (119 + 2 * g))).symm
    conv_lhs => rw [h1, h2, h3, h4, h5, h6]
    simp only [List.append_assoc]
  have hview_sp : view = view.take 240 ++ u := (List.take_append_drop 240 view).symm
  have hcnt_sp := List.nodup_iff_count.mp (hview_sp ▸ hpool_sp ▸ hnd)
  have hov_mem : ∀ w ∈ oldView, w ∈ view ++ pool := fun w hw => by
    simp only [oldView, List.mem_append] at hw ⊢
    rcases hw with hlo_m | hv_m
    · exact Or.inr (List.mem_of_mem_drop hlo_m)
    · exact Or.inl (List.mem_of_mem_take hv_m)
  have hnd_mul : (cin0 :: (u ++ t28 ++ hold ++ zpad.take 6)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hz_sp := (List.take_append_drop 6 zpad).symm
    conv at hw => lhs; rw [hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_a1 : (cin0 :: (((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6) ++ (oldView.drop 16).take (32 + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp : t28 = t28.take 16 ++ (t28.drop 16).take 10 ++ t28.drop 26 := by
      have h1 : t28.drop 16 = (t28.drop 16).take 10 ++ t28.drop 26 := by
        simpa [List.drop_drop] using (List.take_append_drop 10 (t28.drop 16)).symm
      rw [List.append_assoc, ← h1, List.take_append_drop]
    have hz_sp := (List.take_append_drop 6 zpad).symm
    have ho_sp : oldView.drop 16 = view.take 240 := by
      simp only [oldView]
      rw [List.drop_append_of_le_length (by simp [lo]; omega)]; simp [lo]; omega
    have hsub_cnt : List.count w ((oldView.drop 16).take (32 + g)) ≤ List.count w (view.take 240) := by
      rw [ho_sp]
      conv_rhs => rw [← List.take_append_drop (32 + g) (view.take 240)]
      rw [List.count_append]; omega
    conv at hw => lhs; rw [ht_sp, hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_cp : (t28.take 16 ++ lo).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have ht_sp := (List.take_append_drop 16 t28).symm
    conv at hw => lhs; rw [ht_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hnd_tm : (cin0 :: (oldView.take 16 ++ u ++ car.take 11)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have hw := hcnt_sp w
    have hc_sp := (List.take_append_drop 11 car).symm
    have hlo_eq : oldView.take 16 = lo := by
      simp only [oldView]
      rw [List.take_append_of_le_length (by simp [lo]; omega), List.take_of_length_le (by simp [lo]; omega)]
    conv at hw => lhs; rw [hc_sp]
    rw [hlo_eq]; simp only [List.count_cons, List.count_append, List.count_nil] at hw ⊢; omega
  have hp1 := mul977Keep_props u t28 hold (zpad.take 6) cin0 (by simp [u, hv]) (by simp [t28]; omega) (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul
  have hp4 := mul977Unkeep_props u t28 hold (zpad.take 6) cin0 (by simp [u, hv]) (by simp [t28]; omega) (by simp [hold]; omega) (by simp [zpad]; omega) hnd_mul
  have hp5 := truncMulInv977Inv_props (oldView.take 16) u (car.take 11) cin0 (by simp [hov_len]) (by simp [u, hv]) (by simp [car]; omega) hnd_tm
  unfold redc16Inv; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [wires_append, Finset.mem_union] at hw
    rcases hw with (((h1 | h2) | h3) | h4) | h5
    · have hm := List.mem_toFinset.mp (hp1.1 h1)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inl (List.mem_of_mem_drop h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · rw [addInPlace_wires _ _ _ _ (by simp [t28, zpad, u, hv, hov_len]; omega) (by simp [car, hov_len]; omega), List.mem_toFinset] at h2
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h2 ⊢
      rcases h2 with rfl | (((((h' | h') | h') | h') | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h')))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
      · exact Or.inl (List.mem_of_mem_drop h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h')))
      · exact List.mem_append.mp (hov_mem w (List.mem_of_mem_drop (List.mem_of_mem_take h')))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · rw [copyRegister_wires none (t28.take 16) lo (by simp [t28, lo]; omega)] at h3
      have hne : t28.take 16 ≠ [] := fun he => by
        have hlen := congrArg List.length he; simp only [t28, List.length_take, List.length_nil] at hlen; omega
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h3
      simp only [List.mem_toFinset, List.mem_append]
      rcases h3 with h' | h'
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop h')
    · have hm := List.mem_toFinset.mp (hp4.1 h4)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin_mem
      · exact Or.inl (List.mem_of_mem_drop h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · have hm := List.mem_toFinset.mp (hp5.1 h5)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hcin_mem
      · exact List.mem_append.mp (hov_mem w (List.mem_of_mem_take h'))
      · exact Or.inl (List.mem_of_mem_drop h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨hp1.2.1, addInPlace_physical _ _ _ _ hnd_a1⟩, copyRegister_physical none (t28.take 16) lo hnd_cp (by simp)⟩,
      hp4.2.1⟩, hp5.2.1⟩
  · simp only [gateSlots_append, copyRegister_gateSlots]
    have h2 := addInPlace_gateSlots_le ((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6) ((oldView.drop 16).take (32 + g)) car cin0
    have hl1 : ((t28.drop 16).take 10 ++ zpad.take 6 ++ u ++ zpad.drop 6).length = 32 + g := by simp [t28, zpad, u, hv]; omega
    have hl3 : (t28.take 16).length = 16 := by simp [t28]; omega
    have hl4 : lo.length = 16 := by simp [lo]; omega
    rw [hl1] at h2; rw [hl3, hl4]; simp only [min_self]
    have h1' := hp1.2.2; have h4' := hp4.2.2; have h5' := hp5.2.2
    linarith [h1', h2, h4', h5']

attribute [local irreducible] redc16Fwd redc16Inv

-- ============================================================================
-- SECTION 5A: WINDOWED FOLDS, CONSTANT XOR & LIMB-SUM PRIMITIVES
-- ============================================================================

theorem lifoInv_lengths (v p : List Wire) (hv : v.length = 256) (hp : 16 ≤ p.length) :
    (lifoInvState (v, p)).1.length = 256 ∧ (lifoInvState (v, p)).2.length = p.length := by
  simp [lifoInvState, hv]; omega

theorem lifoInv_nodup (v p : List Wire) (hv : v.length = 256) (hp : 16 ≤ p.length)
    (hnd : (v ++ p).Nodup) : ((lifoInvState (v, p)).1 ++ (lifoInvState (v, p)).2).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  apply List.nodup_iff_count.mpr; intro w
  have hv_sp : v = v.take 240 ++ v.drop 240 := (List.take_append_drop 240 v).symm
  have hp_sp : p = p.take (p.length - 16) ++ p.drop (p.length - 16) := (List.take_append_drop (p.length - 16) p).symm
  have hw := hcnt w
  conv at hw => lhs; rw [hv_sp, hp_sp]
  simp only [lifoInvState, List.count_append] at hw ⊢; omega

/-- Guarded windowed add/sub of a `w`-bit `src` register at bit offset `off` into 256-bit `view`
    using `g` guard bits (`w + g` slice width). -/
def foldWindowed (isAdd : Bool) (off w g : Nat) (src view zpad car : List Wire) (cin0 : Wire) : Program :=
  if isAdd then addInPlace (src ++ zpad) ((view.drop off).take (w + g)) car cin0
  else subInPlace (src ++ zpad) ((view.drop off).take (w + g)) car cin0

def GoodFold (isAdd : Bool) (off w g val V : Nat) : Prop :=
  if isAdd then (V / 2 ^ off) % 2 ^ (w + g) + val < 2 ^ (w + g) ∧ V + val * 2 ^ off < ECDSAAdd.p
  else val ≤ (V / 2 ^ off) % 2 ^ (w + g)

theorem foldWindowed_counts (isAdd : Bool) (off w g : Nat) (src view zpad car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hz : zpad.length = g) (hv : view.length = 256)
    (hof : off + w + g ≤ 256) (hc : car.length + 1 = w + g) (hpos : 1 ≤ w + g) :
    toffoliCount (foldWindowed isAdd off w g src view zpad car cin0) = w + g - 1 ∧
    measurementCount (foldWindowed isAdd off w g src view zpad car cin0) = w + g - 1 := by
  have hlen : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  cases isAdd
  · simp only [foldWindowed, Bool.false_eq_true, ↓reduceIte]
    have h := subInPlace_counts (src ++ zpad) ((view.drop off).take (w + g)) car cin0 (by simp [hs, hz, hlen]) (by omega)
    rw [hlen] at h; exact h
  · simp only [foldWindowed, ↓reduceIte]
    have h := addInPlace_counts (src ++ zpad) ((view.drop off).take (w + g)) car cin0 (by simp [hs, hz, hlen]) (by omega)
    rw [hlen] at h; exact h

theorem foldWindowed_props (isAdd : Bool) (off w g : Nat) (src view zpad car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hz : zpad.length = g) (hv : view.length = 256)
    (hof : off + w + g ≤ 256) (hc : car.length + 1 = w + g)
    (hnd : (cin0 :: (src ++ view ++ zpad ++ car)).Nodup) :
    ECDSAAdd.wires (foldWindowed isAdd off w g src view zpad car cin0) ⊆ (cin0 :: (src ++ view ++ zpad ++ car)).toFinset ∧
    GatePhysical (foldWindowed isAdd off w g src view zpad car cin0) ∧
    gateSlots (foldWindowed isAdd off w g src view zpad car cin0) ≤ 14 * (w + g) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hlen : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (cin0 :: ((src ++ zpad) ++ (view.drop off).take (w + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have h1 : List.count u ((view.drop off).take (w + g)) ≤ List.count u view := by
      have ha := (List.take_append_drop off view).symm
      have hb := (List.take_append_drop (w + g) (view.drop off)).symm
      conv_rhs => rw [ha, hb]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hmem : ∀ u ∈ (cin0 :: ((src ++ zpad) ++ (view.drop off).take (w + g) ++ car)).toFinset,
      u ∈ (cin0 :: (src ++ view ++ zpad ++ car)).toFinset := fun u hu => by
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | (((h1 | h2) | h3) | h4)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inr (Or.inl (Or.inr h2))
    · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3)))))
    · exact Or.inr (Or.inr h4)
  cases isAdd
  · simp only [foldWindowed, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun u hu => hmem u (by rwa [subInPlace_wires _ _ _ _ (by simp [hs, hz, hlen]) (by omega)] at hu),
      subInPlace_physical _ _ _ _ hnd_sub, ?_⟩
    have h := subInPlace_gateSlots_le (src ++ zpad) ((view.drop off).take (w + g)) car cin0
    simp only [List.length_append, hs, hz, hlen] at h; omega
  · simp only [foldWindowed, ↓reduceIte]
    refine ⟨fun u hu => hmem u (by rwa [addInPlace_wires _ _ _ _ (by simp [hs, hz, hlen]) (by omega)] at hu),
      addInPlace_physical _ _ _ _ hnd_sub, ?_⟩
    have h := addInPlace_gateSlots_le (src ++ zpad) ((view.drop off).take (w + g)) car cin0
    simp only [List.length_append, hs, hz] at h; omega

theorem foldWindowed_correct (isAdd : Bool) (off w g : Nat) (src view zpad car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hz : zpad.length = g) (hv : view.length = 256)
    (hof : off + w + g ≤ 256) (hc : car.length + 1 = w + g)
    (hnd : (cin0 :: (src ++ view ++ zpad ++ car)).Nodup)
    (s : State) (m : List Bool)
    (hcin : s.basis cin0 = false) (hz0 : ∀ u ∈ zpad, s.basis u = false) (hc0 : ∀ u ∈ car, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFold isAdd off w g (regValue src s.basis) (regValue view s.basis)) :
    let out := run (foldWindowed isAdd off w g src view zpad car cin0) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * ((regValue src s.basis : Nat) : ECDSAAdd.Fp) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_v : view.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this; omega
  have hlen : ((view.drop off).take (w + g)).length = w + g := by simp [hv]; omega
  have hnd_sub : (cin0 :: ((src ++ zpad) ++ (view.drop off).take (w + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have h1 : List.count u ((view.drop off).take (w + g)) ≤ List.count u view := by
      have ha := (List.take_append_drop off view).symm
      have hb := (List.take_append_drop (w + g) (view.drop off)).symm
      conv_rhs => rw [ha, hb]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hsz : regValue (src ++ zpad) s.basis = regValue src s.basis := by
    rw [regValue_append, (regValue_zero zpad s.basis).mpr hz0, Nat.mul_zero, Nat.add_zero]
  set V := regValue view s.basis
  set val := regValue src s.basis
  have hsl_in : regValue ((view.drop off).take (w + g)) s.basis = (V / 2 ^ off) % 2 ^ (w + g) :=
    regValue_slice_eq view off (w + g) (by omega) s.basis
  cases isAdd
  · simp only [foldWindowed, GoodFold, Bool.false_eq_true, ↓reduceIte] at hgood ⊢
    have hsub := subInPlace_any_correct (src ++ zpad) ((view.drop off).take (w + g)) car cin0 hnd_sub
      (by simp [hs, hz, hlen]) (by omega) s m hc0
    set out := run (subInPlace (src ++ zpad) ((view.drop off).take (w + g)) car cin0) m s
    have hfr : ∀ u ∈ view, u ∉ (view.drop off).take (w + g) → out.basis u = s.basis u := fun u _ hwn => hsub.2.1 u hwn
    have hdel := regValue_slice_delta view off (w + g) (by omega) hnd_v s.basis out.basis hfr
    have hsl_out : regValue ((view.drop off).take (w + g)) out.basis = (V / 2 ^ off) % 2 ^ (w + g) - val := by
      rw [hsub.2.2, hsz, hsl_in, hcin, Bool.toNat_false, Nat.sub_zero, hlen]
      have hlt := Nat.mod_lt (V / 2 ^ off) (Nat.two_pow_pos (w + g))
      have hrew : (V / 2 ^ off) % 2 ^ (w + g) + 2 ^ (w + g) - val = ((V / 2 ^ off) % 2 ^ (w + g) - val) + 2 ^ (w + g) := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hge_div : val ≤ V / 2 ^ off := hgood.trans (Nat.mod_le _ _)
    have hge_mul : 2 ^ off * val ≤ V := by
      have hdm := Nat.div_add_mod V (2 ^ off)
      exact (Nat.mul_le_mul_left (2 ^ off) hge_div).trans (by omega)
    have hout_nat : regValue view out.basis = V - 2 ^ off * val := by
      rw [hsl_in, hsl_out] at hdel
      have hsi : ((((V / 2 ^ off) % 2 ^ (w + g) - val : Nat) : Int) - (((V / 2 ^ off) % 2 ^ (w + g) : Nat) : Int)) = -(val : Int) := by omega
      have hmc : ((2 ^ off * val : Nat) : Int) = (2 ^ off : Int) * (val : Int) := by push_cast; rfl
      rw [hsi, mul_neg] at hdel
      have hsub_i : ((regValue view out.basis : Nat) : Int) = ((V - 2 ^ off * val : Nat) : Int) := by
        rw [Nat.cast_sub hge_mul, hmc]; dsimp only [V, val] at hdel ⊢; linarith
      exact Int.ofNat.inj hsub_i
    refine ⟨hsub.1, fun u hu => hsub.2.1 u (fun hm => hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))), by omega, ?_⟩
    have hsum : regValue view out.basis + 2 ^ off * val = V := by omega
    have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hsum
    simp only [Nat.cast_add, Nat.cast_mul] at hc
    linear_combination hc
  · simp only [foldWindowed, GoodFold, ↓reduceIte] at hgood ⊢
    have hadd := addInPlace_correct (src ++ zpad) ((view.drop off).take (w + g)) car cin0 hnd_sub
      (by simp [hs, hz, hlen]) (by omega) s m hc0
    set out := run (addInPlace (src ++ zpad) ((view.drop off).take (w + g)) car cin0) m s
    have hfr : ∀ u ∈ view, u ∉ (view.drop off).take (w + g) → out.basis u = s.basis u := fun u _ hwn => hadd.2.1 u hwn
    have hdel := regValue_slice_delta view off (w + g) (by omega) hnd_v s.basis out.basis hfr
    have hsl_out : regValue ((view.drop off).take (w + g)) out.basis = (V / 2 ^ off) % 2 ^ (w + g) + val := by
      rw [hadd.2.2, hsz, hsl_in, hcin, Bool.toNat_false, Nat.add_zero, hlen, Nat.add_comm val, Nat.mod_eq_of_lt hgood.1]
    have hout_nat : regValue view out.basis = V + 2 ^ off * val := by
      have hmc : ((2 ^ off * val : Nat) : Int) = (2 ^ off : Int) * (val : Int) := by push_cast; rfl
      rw [hsl_in, hsl_out] at hdel
      have hadd_i : ((regValue view out.basis : Nat) : Int) = ((V + 2 ^ off * val : Nat) : Int) := by
        rw [Nat.cast_add, hmc]; push_cast at hdel; dsimp only [V, val] at hdel ⊢; linarith
      exact Int.ofNat.inj hadd_i
    refine ⟨hadd.1, fun u hu => hadd.2.1 u (fun hm => hu (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
      by rw [hout_nat, Nat.mul_comm]; exact hgood.2, ?_⟩
    rw [hout_nat, Nat.cast_add, Nat.cast_mul, one_mul]

/-- Unit for bounding `p`-wrap `B2` bad sets (`2^(off+w) ≤ b2Unit (off+w) * 2^221`).
    Since `256 * 2^221 = 2^229 ≤ 2^(256 - g)` for every `g ≤ 27`, aggregating `≤ 256` units collapses
    all `B2` wrap terms across the entire schedule into a single `+1 * 2^(256 - g)` term! -/
def b2Unit (e : Nat) : Nat := if e ≤ 221 then 1 else 2 ^ (e - 221)

theorem two_pow_le_b2Unit (e : Nat) : 2 ^ e ≤ b2Unit e * 2 ^ 221 := by
  unfold b2Unit
  split_ifs with h
  · rw [one_mul]; exact Nat.pow_le_pow_right (by decide) h
  · rw [← pow_add, show e - 221 + 221 = e by omega]

/-- Exact bad-value cardinality for `GoodFold`: `≤ 2^(256-g) + 2^(off+w)` for `add`, `≤ 2^(256-g)` for `sub`! -/
theorem goodFold_bad_card (isAdd : Bool) (off w g val : Nat)
    (hval : val < 2 ^ w) (hof : off + w + g ≤ 256) :
    (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold isAdd off w g val x.val)).card ≤
      2 ^ (256 - g) + (if isAdd then 2 ^ (off + w) else 0) := by
  have hp_lt : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
  have hpow_tot : 2 ^ off * (2 ^ w * 2 ^ (256 - (off + w + g))) = 2 ^ (256 - g) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2wg : 2 ^ w ≤ 2 ^ (w + g) := Nat.pow_le_pow_right (by decide) (by omega)
  cases isAdd
  · simp only [GoodFold, Bool.false_eq_true, ↓reduceIte, add_zero]
    let B := Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ val ≤ (x.val / 2 ^ off) % 2 ^ (w + g))
    let f : ECDSAAdd.Fp → Nat × Nat × Nat := fun x =>
      (x.val % 2 ^ off, (x.val / 2 ^ off) % 2 ^ (w + g), x.val / 2 ^ (off + w + g))
    let T : Finset (Nat × Nat × Nat) :=
      Finset.range (2 ^ off) ×ˢ (Finset.range (2 ^ w) ×ˢ Finset.range (2 ^ (256 - (off + w + g))))
    have hmaps : Set.MapsTo f (B : Set ECDSAAdd.Fp) (T : Set (Nat × Nat × Nat)) := fun x hx => by
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, f]
      refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by omega, Nat.div_lt_of_lt_mul (by
        have hmul : 2 ^ (off + w + g) * 2 ^ (256 - (off + w + g)) = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
        rw [hmul]; exact (ZMod.val_lt x).trans hp_lt)⟩
    have hinj : Set.InjOn f (B : Set ECDSAAdd.Fp) := fun a _ b _ heq => by
      have h1 := congrArg (fun p => p.1) heq
      have h2 := congrArg (fun p => p.2.1) heq
      have h3 := congrArg (fun p => p.2.2) heq
      dsimp only [f] at h1 h2 h3
      have hda : (a.val / 2 ^ off) / 2 ^ (w + g) = a.val / 2 ^ (off + w + g) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show off + (w + g) = off + w + g by omega]
      have hdb : (b.val / 2 ^ off) / 2 ^ (w + g) = b.val / 2 ^ (off + w + g) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, show off + (w + g) = off + w + g by omega]
      have hdiv : a.val / 2 ^ off = b.val / 2 ^ off := by
        rw [← Nat.div_add_mod (a.val / 2 ^ off) (2 ^ (w + g)), ← Nat.div_add_mod (b.val / 2 ^ off) (2 ^ (w + g)), hda, hdb, h3, h2]
      exact ZMod.val_injective ECDSAAdd.p (by rw [← Nat.div_add_mod a.val (2 ^ off), ← Nat.div_add_mod b.val (2 ^ off), hdiv, h1])
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simp only [T, Finset.card_product, Finset.card_range] at hcard
    rwa [hpow_tot] at hcard
  · simp only [GoodFold, ↓reduceIte]
    let B1 := Finset.univ.filter (fun x : ECDSAAdd.Fp => 2 ^ (w + g) - 2 ^ w ≤ (x.val / 2 ^ off) % 2 ^ (w + g))
    let B2 := Finset.univ.filter (fun x : ECDSAAdd.Fp => ECDSAAdd.p ≤ x.val + val * 2 ^ off)
    have hsub : Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ ((x.val / 2 ^ off) % 2 ^ (w + g) + val < 2 ^ (w + g) ∧ x.val + val * 2 ^ off < ECDSAAdd.p)) ⊆ B1 ∪ B2 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2] at hx ⊢
      by_cases h1 : (x.val / 2 ^ off) % 2 ^ (w + g) + val < 2 ^ (w + g)
      · right; omega
      · left; omega
    have hB1 : B1.card ≤ 2 ^ (256 - g) := by
      let f : ECDSAAdd.Fp → Nat × Nat × Nat := fun x =>
        (x.val % 2 ^ off, (x.val / 2 ^ off) % 2 ^ (w + g) - (2 ^ (w + g) - 2 ^ w), x.val / 2 ^ (off + w + g))
      let T : Finset (Nat × Nat × Nat) :=
        Finset.range (2 ^ off) ×ˢ (Finset.range (2 ^ w) ×ˢ Finset.range (2 ^ (256 - (off + w + g))))
      have hmaps : Set.MapsTo f (B1 : Set ECDSAAdd.Fp) (T : Set (Nat × Nat × Nat)) := fun x hx => by
        simp only [Finset.mem_coe, B1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, f]
        have hrx := Nat.mod_lt (x.val / 2 ^ off) (Nat.two_pow_pos (w + g))
        refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), by omega, Nat.div_lt_of_lt_mul (by
          have hmul : 2 ^ (off + w + g) * 2 ^ (256 - (off + w + g)) = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
          rw [hmul]; exact (ZMod.val_lt x).trans hp_lt)⟩
      have hinj : Set.InjOn f (B1 : Set ECDSAAdd.Fp) := fun a ha b hb heq => by
        simp only [Finset.mem_coe, B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 := congrArg (fun p => p.1) heq
        have h2 := congrArg (fun p => p.2.1) heq
        have h3 := congrArg (fun p => p.2.2) heq
        dsimp only [f] at h1 h2 h3
        have hmod : (a.val / 2 ^ off) % 2 ^ (w + g) = (b.val / 2 ^ off) % 2 ^ (w + g) := by omega
        have hda : (a.val / 2 ^ off) / 2 ^ (w + g) = a.val / 2 ^ (off + w + g) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show off + (w + g) = off + w + g by omega]
        have hdb : (b.val / 2 ^ off) / 2 ^ (w + g) = b.val / 2 ^ (off + w + g) := by
          rw [Nat.div_div_eq_div_mul, ← pow_add, show off + (w + g) = off + w + g by omega]
        have hdiv : a.val / 2 ^ off = b.val / 2 ^ off := by
          rw [← Nat.div_add_mod (a.val / 2 ^ off) (2 ^ (w + g)), ← Nat.div_add_mod (b.val / 2 ^ off) (2 ^ (w + g)), hda, hdb, h3, hmod]
        exact ZMod.val_injective ECDSAAdd.p (by rw [← Nat.div_add_mod a.val (2 ^ off), ← Nat.div_add_mod b.val (2 ^ off), hdiv, h1])
      have hcard := Finset.card_le_card_of_injOn f hmaps hinj
      simp only [T, Finset.card_product, Finset.card_range] at hcard
      rwa [hpow_tot] at hcard
    have hB2 : B2.card ≤ 2 ^ (off + w) := by
      let f : ECDSAAdd.Fp → Fin (2 ^ (off + w)) := fun x =>
        ⟨(ECDSAAdd.p - 1 - x.val) % 2 ^ (off + w), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      have hvo : val * 2 ^ off < 2 ^ (off + w) := by
        have h1 : val * 2 ^ off < 2 ^ w * 2 ^ off := Nat.mul_lt_mul_of_pos_right hval (Nat.two_pow_pos off)
        have h2 : 2 ^ w * 2 ^ off = 2 ^ (off + w) := by rw [← pow_add, Nat.add_comm]
        exact h1.trans_eq h2
      have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun a ha b hb heq => by
        simp only [Finset.mem_coe, B2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 := congrArg Fin.val heq
        dsimp only [f] at h1
        have halt := ZMod.val_lt a; have hblt := ZMod.val_lt b
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact ZMod.val_injective ECDSAAdd.p (by omega)
      have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add hB1 hB2)

/-- Sequential multi-offset fold of a single `src` register across a list of `(off, isAdd)` targets. -/
def foldMany (w g : Nat) (src view zpad car : List Wire) (cin0 : Wire) : List (Nat × Bool) → Program
  | [] => []
  | (off, isAdd) :: rest =>
    foldWindowed isAdd off w g src view zpad car cin0 ++ foldMany w g src view zpad car cin0 rest

def foldManyDelta (val : Nat) : List (Nat × Bool) → ECDSAAdd.Fp
  | [] => 0
  | (off, isAdd) :: rest =>
    (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp) + foldManyDelta val rest

def foldManyGood (w g val : Nat) (v : ECDSAAdd.Fp) : List (Nat × Bool) → Prop
  | [] => True
  | (off, isAdd) :: rest =>
    GoodFold isAdd off w g val v.val ∧
    foldManyGood w g val (v + (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp)) rest

def foldManyBadMult : List (Nat × Bool) → Nat
  | [] => 0
  | _ :: rest => 1 + foldManyBadMult rest

def foldManyB2Units (w : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | (off, isAdd) :: rest => (if isAdd then b2Unit (off + w) else 0) + foldManyB2Units w rest

theorem foldMany_counts (w g : Nat) (src view zpad car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hz : zpad.length = g) (hv : view.length = 256)
    (hc : car.length + 1 = w + g) (hpos : 1 ≤ w + g) :
    ∀ folds : List (Nat × Bool), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
      toffoliCount (foldMany w g src view zpad car cin0 folds) = folds.length * (w + g - 1) ∧
      measurementCount (foldMany w g src view zpad car cin0 folds) = folds.length * (w + g - 1) := by
  intro folds
  induction folds with
  | nil => intro _; simp [foldMany, toffoliCount, measurementCount]
  | cons p rest ih =>
    rcases p with ⟨off, isAdd⟩
    intro hof
    have h1 := foldWindowed_counts isAdd off w g src view zpad car cin0 hs hz hv (hof _ List.mem_cons_self) hc hpos
    have h2 := ih (fun q hq => hof q (List.mem_cons_of_mem _ hq))
    simp only [foldMany, toffoliCount_append, measurementCount_append, List.length_cons, h1.1, h1.2, h2.1, h2.2]
    exact ⟨by ring, by ring⟩

theorem foldMany_props (w g : Nat) (src view zpad car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hz : zpad.length = g) (hv : view.length = 256)
    (hc : car.length + 1 = w + g) (hnd : (cin0 :: (src ++ view ++ zpad ++ car)).Nodup) :
    ∀ folds : List (Nat × Bool), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
      ECDSAAdd.wires (foldMany w g src view zpad car cin0 folds) ⊆ (cin0 :: (src ++ view ++ zpad ++ car)).toFinset ∧
      GatePhysical (foldMany w g src view zpad car cin0 folds) ∧
      gateSlots (foldMany w g src view zpad car cin0 folds) ≤ folds.length * (14 * (w + g)) := by
  intro folds
  induction folds with
  | nil => intro _; exact ⟨fun _ hw => by simp [foldMany, ECDSAAdd.wires] at hw, by simp [foldMany, GatePhysical], by simp [foldMany, gateSlots]⟩
  | cons p rest ih =>
    rcases p with ⟨off, isAdd⟩
    intro hof
    have h1 := foldWindowed_props isAdd off w g src view zpad car cin0 hs hz hv (hof _ List.mem_cons_self) hc hnd
    have h2 := ih (fun q hq => hof q (List.mem_cons_of_mem _ hq))
    simp only [foldMany, wires_append, gatePhysical_append, gateSlots_append, List.length_cons]
    refine ⟨Finset.union_subset h1.1 h2.1, ⟨h1.2.1, h2.2.1⟩, ?_⟩
    have hmul : (rest.length + 1) * (14 * (w + g)) = 14 * (w + g) + rest.length * (14 * (w + g)) := by ring
    omega

theorem foldMany_correct (w g : Nat) (src view zpad car : List Wire) (cin0 : Wire)
    (hs : src.length = w) (hz : zpad.length = g) (hv : view.length = 256)
    (hc : car.length + 1 = w + g) (hnd : (cin0 :: (src ++ view ++ zpad ++ car)).Nodup) :
    ∀ (folds : List (Nat × Bool)), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
      ∀ (s : State) (m : List Bool),
        s.basis cin0 = false → (∀ u ∈ zpad, s.basis u = false) → (∀ u ∈ car, s.basis u = false) →
        regValue view s.basis < ECDSAAdd.p →
        foldManyGood w g (regValue src s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) folds →
        let out := run (foldMany w g src view zpad car cin0 folds) m s
        out.phase = s.phase ∧
        (∀ u, u ∉ view → out.basis u = s.basis u) ∧
        regValue view out.basis < ECDSAAdd.p ∧
        ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
          ((regValue view s.basis : Nat) : ECDSAAdd.Fp) + foldManyDelta (regValue src s.basis) folds := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hdisj : ∀ u ∈ cin0 :: (src ++ zpad ++ car), u ∉ view := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this p1; omega
  intro folds
  induction folds with
  | nil =>
    intro _ s m _ _ _ hlt _
    exact ⟨rfl, fun _ _ => rfl, hlt, by simp [foldMany, run, foldManyDelta]⟩
  | cons p rest ih =>
    rcases p with ⟨off, isAdd⟩
    intro hof s m hcin hz0 hc0 hlt hgood
    simp only [foldMany, run_append]
    generalize m.take _ = m1; generalize m.drop _ = m2
    have h1_good : GoodFold isAdd off w g (regValue src s.basis) (regValue view s.basis) := by
      have hg := hgood.1
      rwa [ZMod.val_natCast_of_lt hlt] at hg
    set s1 := run (foldWindowed isAdd off w g src view zpad car cin0) m1 s
    have h1 := foldWindowed_correct isAdd off w g src view zpad car cin0 hs hz hv (hof _ List.mem_cons_self) hc hnd
      s m1 hcin hz0 hc0 hlt h1_good
    have hsrc1 : regValue src s1.basis = regValue src s.basis :=
      regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj u (by simp [hu])))
    have hcin1 : s1.basis cin0 = false := (h1.2.1 cin0 (hdisj cin0 (by simp))).trans hcin
    have hz1 : ∀ u ∈ zpad, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj u (by simp [hu]))).trans (hz0 u hu)
    have hc1 : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj u (by simp [hu]))).trans (hc0 u hu)
    have h2_good : foldManyGood w g (regValue src s1.basis) ((regValue view s1.basis : Nat) : ECDSAAdd.Fp) rest := by
      rw [hsrc1, h1.2.2.2]; exact hgood.2
    have h2 := ih (fun q hq => hof q (List.mem_cons_of_mem _ hq)) s1 m2 hcin1 hz1 hc1 h1.2.2.1 h2_good
    refine ⟨h2.1.trans h1.1, fun u hu => (h2.2.1 u hu).trans (h1.2.1 u hu), h2.2.2.1, ?_⟩
    rw [h2.2.2.2, h1.2.2.2, hsrc1]; simp only [foldManyDelta]; ring

theorem foldMany_bad_card (w g val : Nat) (hval : val < 2 ^ w) :
    ∀ folds : List (Nat × Bool), (∀ p ∈ folds, p.1 + w + g ≤ 256) →
      (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ foldManyGood w g val x folds)).card ≤
        foldManyBadMult folds * 2 ^ (256 - g) + foldManyB2Units w folds * 2 ^ 221 := by
  intro folds
  induction folds with
  | nil => intro _; simp [foldManyGood, foldManyBadMult, foldManyB2Units]
  | cons p rest ih =>
    rcases p with ⟨off, isAdd⟩
    intro hof
    set delta : ECDSAAdd.Fp := (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp)
    let B1 := Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold isAdd off w g val x.val)
    let B2 := Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ foldManyGood w g val (x + delta) rest)
    have hsub : Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ foldManyGood w g val x ((off, isAdd) :: rest)) ⊆ B1 ∪ B2 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, foldManyGood, not_and_or] at hx ⊢
      exact hx
    have hB1 : B1.card ≤ 2 ^ (256 - g) + (if isAdd then b2Unit (off + w) else 0) * 2 ^ 221 := by
      have h0 := goodFold_bad_card isAdd off w g val hval (hof _ List.mem_cons_self)
      have hb : (if isAdd then 2 ^ (off + w) else 0) ≤ (if isAdd then b2Unit (off + w) else 0) * 2 ^ 221 := by
        cases isAdd
        · simp
        · simpa using two_pow_le_b2Unit (off + w)
      exact h0.trans (Nat.add_le_add_left hb _)
    have hB2 : B2.card ≤ foldManyBadMult rest * 2 ^ (256 - g) + foldManyB2Units w rest * 2 ^ 221 := by
      let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun x => x + delta
      have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel heq
      have hmaps : Set.MapsTo f (B2 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun y : ECDSAAdd.Fp => ¬ foldManyGood w g val y rest) : Set ECDSAAdd.Fp) := fun x hx => by
        simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2, f] using hx
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (ih (fun q hq => hof q (List.mem_cons_of_mem _ hq)))
    have htot := ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add hB1 hB2)
    simp only [foldManyBadMult, foldManyB2Units, Nat.add_mul, one_mul]
    omega

/-- Pure-`X` constant loader/unloader (`0` Toffolis, `0` measurements, involution!). -/
def xorConstBits : List Wire → Nat → Program
  | [], _ => []
  | w :: ws, v => (if v % 2 = 1 then [Instr.X w] else []) ++ xorConstBits ws (v / 2)

theorem xorConstBits_counts : ∀ (r : List Wire) (v : Nat),
    toffoliCount (xorConstBits r v) = 0 ∧ measurementCount (xorConstBits r v) = 0 := by
  intro r; induction r with
  | nil => intro _; simp [xorConstBits, toffoliCount, measurementCount]
  | cons w ws ih =>
    intro v
    have h := ih (v / 2)
    by_cases hv : v % 2 = 1 <;> simp [xorConstBits, hv, toffoliCount_append, measurementCount_append, toffoliCount, measurementCount, h.1, h.2]

theorem xorConstBits_props : ∀ (r : List Wire) (v : Nat),
    ECDSAAdd.wires (xorConstBits r v) ⊆ r.toFinset ∧
    GatePhysical (xorConstBits r v) ∧
    gateSlots (xorConstBits r v) ≤ r.length := by
  intro r; induction r with
  | nil => intro _; exact ⟨fun _ hw => by simp [xorConstBits, ECDSAAdd.wires] at hw, by simp [xorConstBits, GatePhysical], by simp [xorConstBits, gateSlots]⟩
  | cons w ws ih =>
    intro v
    have h := ih (v / 2)
    by_cases hv : v % 2 = 1
    · simp only [xorConstBits, hv, ↓reduceIte, wires_append, gatePhysical_append, gateSlots_append, List.length_cons]
      refine ⟨?_, ⟨by simpa [notRegister] using notRegister_physical [w], h.2.1⟩, ?_⟩
      · intro u hu; rw [Finset.mem_union] at hu
        rcases hu with h1 | h2
        · simp [ECDSAAdd.wires, Instr.wires] at h1; subst h1; simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (h.1 h2)))
      · have hle := h.2.2
        have h1 : gateSlots [Instr.X w] = 1 := rfl
        omega
    · simp only [xorConstBits, hv, ↓reduceIte, List.nil_append, List.length_cons]
      have hle := h.2.2
      refine ⟨fun u hu => List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (h.1 hu))), h.2.1, by omega⟩

theorem xorConstBits_run : ∀ (r : List Wire) (v : Nat), r.Nodup → ∀ (s : State) (m : List Bool),
    let out := run (xorConstBits r v) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ r → out.basis u = s.basis u) ∧
    (∀ (i : Nat) (hi : i < r.length), out.basis (r[i]'hi) = (s.basis (r[i]'hi) ^^ decide ((v / 2 ^ i) % 2 = 1))) := by
  intro r; induction r with
  | nil => intro _ _ s m; exact ⟨rfl, fun _ _ => rfl, fun _ hi => by simp at hi⟩
  | cons w ws ih =>
    intro v hnd s m
    rcases List.nodup_cons.mp hnd with ⟨hwn, hws⟩
    simp only [xorConstBits, run_append]
    generalize m.take _ = m1; generalize m.drop _ = m2
    set p0 := if v % 2 = 1 then [Instr.X w] else []
    set s1 := run p0 m1 s
    have hs1 : s1.phase = s.phase ∧ (∀ u, u ≠ w → s1.basis u = s.basis u) ∧
        s1.basis w = (s.basis w ^^ decide (v % 2 = 1)) := by
      by_cases hv : v % 2 = 1
      · have hs1_eq : s1 = ⟨s.phase, writeBit s.basis w (!s.basis w)⟩ := by simp [s1, p0, hv, run]
        rw [hs1_eq, decide_eq_true hv, Bool.xor_true]
        exact ⟨rfl, fun u hu => by simp [writeBit, hu, Ne.symm hu], by simp [writeBit]⟩
      · have hs1_eq : s1 = s := by simp [s1, p0, hv, run]
        rw [hs1_eq, decide_eq_false hv, Bool.xor_false]
        exact ⟨rfl, fun _ _ => rfl, rfl⟩
    have h2 := ih (v / 2) hws s1 m2
    refine ⟨h2.1.trans hs1.1, fun u hu => ?_, fun i hi => ?_⟩
    · simp only [List.mem_cons, not_or] at hu
      exact (h2.2.1 u hu.2).trans (hs1.2.1 u hu.1)
    · cases i with
      | zero =>
        simp only [List.getElem_cons_zero, pow_zero, Nat.div_one]
        exact (h2.2.1 w hwn).trans hs1.2.2
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < ws.length := by simpa using hi
        have hne : ws[j]'hj ≠ w := fun he => hwn (he ▸ List.getElem_mem hj)
        rw [h2.2.2 j hj, hs1.2.1 _ hne, Nat.div_div_eq_div_mul, ← pow_succ']

theorem xorConstBits_set (r : List Wire) (v : Nat) (hnd : r.Nodup) (s : State) (m : List Bool)
    (h0 : ∀ u ∈ r, s.basis u = false) :
    regValue r (run (xorConstBits r v) m s).basis = v % 2 ^ r.length := by
  have hrun := xorConstBits_run r v hnd s m
  have hgen : ∀ (l : List Wire) (k : Nat) (b : BasisState),
      (∀ (i : Nat) (hi : i < l.length), b (l[i]'hi) = decide ((k / 2 ^ i) % 2 = 1)) →
      regValue l b = k % 2 ^ l.length := by
    intro l; induction l with
    | nil => intro k b _; simp [regValue, Nat.mod_one]
    | cons w ws ih =>
      intro k b hb
      simp only [regValue, List.foldr_cons, List.length_cons]
      have h0' := hb 0 (by simp)
      simp only [List.getElem_cons_zero, pow_zero, Nat.div_one] at h0'
      have ht := ih (k / 2) b (fun i hi => by
        have := hb (i + 1) (by simpa using hi)
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using this)
      simp only [regValue] at ht
      have h2p : 2 ^ (ws.length + 1) = 2 * 2 ^ ws.length := by rw [pow_succ, Nat.mul_comm]
      rw [h0', ht, h2p]
      have hdiv := Nat.div_add_mod k 2
      have hdiv2 := Nat.div_add_mod (k / 2) (2 ^ ws.length)
      have hm2 := Nat.mod_lt (k / 2) (Nat.two_pow_pos ws.length)
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
      have hk_eq : k = (k % 2 + 2 * ((k / 2) % 2 ^ ws.length)) + 2 * 2 ^ ws.length * ((k / 2) / 2 ^ ws.length) := by nlinarith
      conv_rhs => rw [hk_eq]
      have hlt : k % 2 + 2 * ((k / 2) % 2 ^ ws.length) < 2 * 2 ^ ws.length := by
        rcases hrem with h0m | h1m <;> omega
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rcases hrem with h0m | h1m
      · simp [h0m]
      · simp [h1m]
  exact hgen r v _ (fun i hi => by
    rw [hrun.2.2 i hi, h0 _ (List.getElem_mem hi), Bool.false_xor])

theorem xorConstBits_clear (r : List Wire) (v : Nat) (hnd : r.Nodup) (s0 s1 : State) (m : List Bool)
    (h0 : ∀ u ∈ r, s0.basis u = false)
    (hagree : ∀ u ∈ r, s1.basis u = (run (xorConstBits r v) [] s0).basis u) :
    ∀ u ∈ r, (run (xorConstBits r v) m s1).basis u = false := by
  have hr0 := xorConstBits_run r v hnd s0 []
  have hr1 := xorConstBits_run r v hnd s1 m
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [hr1.2.2 i hi, hagree _ (List.getElem_mem hi), hr0.2.2 i hi, h0 _ (List.getElem_mem hi), Bool.false_xor, Bool.xor_self]

/-- 32-bit limb extractor from 256-bit `yReg`. -/
def yLimb (yReg : List Wire) (k : Nat) : List Wire := (yReg.drop (32 * k)).take 32

theorem yLimb_len (yReg : List Wire) (hy : yReg.length = 256) (k : Nat) (hk : k < 8) :
    (yLimb yReg k).length = 32 := by simp [yLimb, hy]; omega

theorem yLimb_val (yReg : List Wire) (hy : yReg.length = 256) (k : Nat) (hk : k < 8) (b : BasisState) :
    regValue (yLimb yReg k) b = (regValue yReg b / 2 ^ (32 * k)) % 2 ^ 32 :=
  regValue_slice_eq yReg (32 * k) 32 (by omega) b

/-- Held-carry 2-limb sum (`32 + 32 -> 33` bits): `32` Toffolis forward, `0` reverse! -/
def limbSum2Fwd (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire) : Program :=
  copyRegister none ya (xBuf.take 32) ++ addKeep (yb ++ [z0]) xBuf sumHold cin0

def limbSum2Rev (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire) : Program :=
  subKept (yb ++ [z0]) xBuf sumHold cin0 ++ copyRegister none ya (xBuf.take 32)

theorem limbSum2Fwd_counts (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire)
    (ha : ya.length = 32) (hb : yb.length = 32) (hx : xBuf.length = 33) (hh : sumHold.length = 32) :
    toffoliCount (limbSum2Fwd ya yb xBuf sumHold z0 cin0) = 32 ∧
    measurementCount (limbSum2Fwd ya yb xBuf sumHold z0 cin0) = 0 := by
  have hc := copyRegister_counts none ya (xBuf.take 32) (by simp [ha, hx])
  have hk := addKeep_counts (yb ++ [z0]) xBuf sumHold cin0 (by simp [hb, hx]) (by omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold limbSum2Fwd
  simp only [toffoliCount_append, measurementCount_append, hc.1, hc.2, hk.1, hk.2, hnone, Bool.false_eq_true, ↓reduceIte, hx]
  exact ⟨by decide, by decide⟩

theorem limbSum2Rev_counts (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire)
    (ha : ya.length = 32) (hb : yb.length = 32) (hx : xBuf.length = 33) (hh : sumHold.length = 32) :
    toffoliCount (limbSum2Rev ya yb xBuf sumHold z0 cin0) = 0 ∧
    measurementCount (limbSum2Rev ya yb xBuf sumHold z0 cin0) = 32 := by
  have hc := copyRegister_counts none ya (xBuf.take 32) (by simp [ha, hx])
  have hk := subKept_counts (yb ++ [z0]) xBuf sumHold cin0 (by simp [hb, hx]) (by omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold limbSum2Rev
  simp only [toffoliCount_append, measurementCount_append, hc.1, hc.2, hk.1, hk.2, hnone, Bool.false_eq_true, ↓reduceIte, hx]
  exact ⟨by decide, by decide⟩

theorem limbSum2Fwd_props (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire)
    (ha : ya.length = 32) (hb : yb.length = 32) (hx : xBuf.length = 33) (hh : sumHold.length = 32)
    (hnd : (cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold)).Nodup) :
    ECDSAAdd.wires (limbSum2Fwd ya yb xBuf sumHold z0 cin0) ⊆ (cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold)).toFinset ∧
    GatePhysical (limbSum2Fwd ya yb xBuf sumHold z0 cin0) ∧
    gateSlots (limbSum2Fwd ya yb xBuf sumHold z0 cin0) ≤ 500 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_cp : (ya ++ xBuf.take 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 xBuf).symm
    conv at hu => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_ak : (cin0 :: ((yb ++ [z0]) ++ xBuf ++ sumHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  unfold limbSum2Fwd
  refine ⟨?_, ?_, ?_⟩
  · intro u hu; rw [wires_append, Finset.mem_union] at hu
    rcases hu with h1 | h2
    · rw [copyRegister_wires none ya (xBuf.take 32) (by simp [ha, hx])] at h1
      have hne : ya ≠ [] := fun he => by simp [he] at ha
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with h' | h'
      · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl h'))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h'))))
    · have hm := List.mem_toFinset.mp (addKeep_wires (yb ++ [z0]) xBuf sumHold cin0 (by simp [hb, hx]) (by omega) h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at hm ⊢; tauto
  · rw [gatePhysical_append]
    exact ⟨copyRegister_physical none ya (xBuf.take 32) hnd_cp (by simp),
      addKeep_physical (yb ++ [z0]) xBuf sumHold cin0 hnd_ak (by simp [hb, hx]) (by omega)⟩
  · rw [gateSlots_append, copyRegister_gateSlots]
    have h := addKeep_gateSlots_le (yb ++ [z0]) xBuf sumHold cin0 (by simp [hb, hx]) (by omega)
    simp only [List.length_take, ha, hx] at h ⊢; omega

theorem limbSum2Rev_props (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire)
    (ha : ya.length = 32) (hb : yb.length = 32) (hx : xBuf.length = 33) (hh : sumHold.length = 32)
    (hnd : (cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold)).Nodup) :
    ECDSAAdd.wires (limbSum2Rev ya yb xBuf sumHold z0 cin0) ⊆ (cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold)).toFinset ∧
    GatePhysical (limbSum2Rev ya yb xBuf sumHold z0 cin0) ∧
    gateSlots (limbSum2Rev ya yb xBuf sumHold z0 cin0) ≤ 500 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_cp : (ya ++ xBuf.take 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 xBuf).symm
    conv at hu => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_ak : (cin0 :: ((yb ++ [z0]) ++ xBuf ++ sumHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  unfold limbSum2Rev
  refine ⟨?_, ?_, ?_⟩
  · intro u hu; rw [wires_append, Finset.mem_union] at hu
    rcases hu with h2 | h1
    · have hm := List.mem_toFinset.mp (subKept_wires (yb ++ [z0]) xBuf sumHold cin0 (by simp [hb, hx]) (by omega) h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at hm ⊢; tauto
    · rw [copyRegister_wires none ya (xBuf.take 32) (by simp [ha, hx])] at h1
      have hne : ya ≠ [] := fun he => by simp [he] at ha
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with h' | h'
      · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl h'))))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h'))))
  · rw [gatePhysical_append]
    exact ⟨subKept_physical (yb ++ [z0]) xBuf sumHold cin0 hnd_ak (by simp [hb, hx]) (by omega),
      copyRegister_physical none ya (xBuf.take 32) hnd_cp (by simp)⟩
  · rw [gateSlots_append, copyRegister_gateSlots]
    have h := subKept_gateSlots_le (yb ++ [z0]) xBuf sumHold cin0 (by simp [hb, hx]) (by omega)
    simp only [List.length_take, ha, hx] at h ⊢; omega

theorem limbSum2Fwd_correct (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire)
    (ha : ya.length = 32) (hb : yb.length = 32) (hx : xBuf.length = 33) (hh : sumHold.length = 32)
    (hnd : (cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold)).Nodup)
    (s : State) (m : List Bool)
    (hx0 : ∀ u ∈ xBuf, s.basis u = false) (hh0 : ∀ u ∈ sumHold, s.basis u = false)
    (hz0 : s.basis z0 = false) (hcin : s.basis cin0 = false) :
    let out := run (limbSum2Fwd ya yb xBuf sumHold z0 cin0) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ xBuf ++ sumHold → out.basis u = s.basis u) ∧
    regValue xBuf out.basis = regValue ya s.basis + regValue yb s.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_cp : (ya ++ xBuf.take 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 xBuf).symm
    conv at hu => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_ak : (cin0 :: ((yb ++ [z0]) ++ xBuf ++ sumHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  unfold limbSum2Fwd; rw [run_append]
  generalize m.take _ = m1; generalize m.drop _ = m2
  set s1 := run (copyRegister none ya (xBuf.take 32)) m1 s
  have h1 := copyRegister_correct none ya (xBuf.take 32) (by simp [ha, hx]) hnd_cp (by simp) s m1
  have hnot_x32 : ∀ u, u ∉ xBuf → u ∉ xBuf.take 32 := fun u hu hm => hu (List.mem_of_mem_take hm)
  have hs1_x : regValue xBuf s1.basis = regValue ya s.basis := by
    have hsp : xBuf = xBuf.take 32 ++ xBuf.drop 32 := (List.take_append_drop 32 xBuf).symm
    have hdrop0 : ∀ u ∈ xBuf.drop 32, s1.basis u = false := fun u hu => by
      have hwn : u ∉ xBuf.take 32 := fun hm => by
        have h1' := hcnt u; conv at h1' => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
        have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu
        simp only [List.count_cons, List.count_append] at h1'; omega
      exact (h1.2.1 u hwn).trans (hx0 u (List.mem_of_mem_drop hu))
    rw [regValue_eq_take_of_drop_zero xBuf 32 s1.basis hdrop0, h1.2.2,
      (regValue_zero (xBuf.take 32) s.basis).mpr (fun u hu => hx0 u (List.mem_of_mem_take hu)), copyValue, Nat.zero_xor]
  have hs1_ybz : regValue (yb ++ [z0]) s1.basis = regValue yb s.basis := by
    have heq : regValue yb s1.basis = regValue yb s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_cons, List.count_append] at this; omega))
    have hz1 : s1.basis z0 = false := (h1.2.1 z0 (fun hm => by
      have := hcnt z0; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hz0
    have hz' : regValue [z0] s1.basis = 0 := by simp [regValue, hz1]
    rw [regValue_append, heq, hz', Nat.mul_zero, Nat.add_zero]
  have hs1_hh : ∀ u ∈ sumHold, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_cons, List.count_append] at this; omega)).trans (hh0 u hu)
  have hs1_cin : s1.basis cin0 = false := (h1.2.1 cin0 (fun hm => by
    have := hcnt cin0; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hcin
  have h2 := addKeep_correct (yb ++ [z0]) xBuf sumHold cin0 hnd_ak (by simp [hb, hx]) (by omega) s1 m2 hs1_hh
  refine ⟨h2.1.trans h1.1, fun u hu => ?_, ?_⟩
  · simp only [List.mem_append, not_or] at hu
    exact (h2.2.1 u (by simp [hu.1, hu.2])).trans (h1.2.1 u (hnot_x32 u hu.1))
  · rw [h2.2.2, hs1_ybz, hs1_x, hs1_cin, Bool.toNat_false, Nat.add_zero, hx]
    have ha_lt : regValue ya s.basis < 2 ^ 32 := ha ▸ regValue_lt ya s.basis
    have hb_lt : regValue yb s.basis < 2 ^ 32 := hb ▸ regValue_lt yb s.basis
    rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]

theorem limbSum2Rev_roundtrip (ya yb xBuf sumHold : List Wire) (z0 cin0 : Wire)
    (ha : ya.length = 32) (hb : yb.length = 32) (hx : xBuf.length = 33) (hh : sumHold.length = 32)
    (hnd : (cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold)).Nodup)
    (s0 s1 : State) (m : List Bool)
    (hx0 : ∀ u ∈ xBuf, s0.basis u = false) (hh0 : ∀ u ∈ sumHold, s0.basis u = false)
    (hagree : ∀ u ∈ cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold),
      s1.basis u = (run (limbSum2Fwd ya yb xBuf sumHold z0 cin0) [] s0).basis u) :
    let out := run (limbSum2Rev ya yb xBuf sumHold z0 cin0) m s1
    out.phase = s1.phase ∧
    (∀ u ∈ xBuf, out.basis u = false) ∧
    (∀ u ∈ sumHold, out.basis u = false) ∧
    (∀ u, u ∉ xBuf ++ sumHold → out.basis u = s1.basis u) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_cp : (ya ++ xBuf.take 32).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp := (List.take_append_drop 32 xBuf).symm
    conv at hu => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_ak : (cin0 :: ((yb ++ [z0]) ++ xBuf ++ sumHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  set f1 := run (copyRegister none ya (xBuf.take 32)) [] s0
  have hf1 := copyRegister_correct none ya (xBuf.take 32) (by simp [ha, hx]) hnd_cp (by simp) s0 []
  have hf1_hh : ∀ u ∈ sumHold, f1.basis u = false := fun u hu => (hf1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_cons, List.count_append] at this; omega)).trans (hh0 u hu)
  have hfwd_eq : run (limbSum2Fwd ya yb xBuf sumHold z0 cin0) [] s0 =
      run (addKeep (yb ++ [z0]) xBuf sumHold cin0) [] f1 := by
    simp only [limbSum2Fwd, run_append, List.take_nil, List.drop_nil]; rfl
  unfold limbSum2Rev; rw [run_append]
  generalize m.take _ = m1; generalize m.drop _ = m2
  set t1 := run (subKept (yb ++ [z0]) xBuf sumHold cin0) m1 s1
  have ht1 := subKept_roundtrip (yb ++ [z0]) xBuf sumHold cin0 hnd_ak (by simp [hb, hx]) (by omega) f1 s1 m1 hf1_hh
    (fun u hu => by
      rw [← hfwd_eq]; apply hagree u
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hu ⊢; tauto)
  have ht2 := copyRegister_correct none ya (xBuf.take 32) (by simp [ha, hx]) hnd_cp (by simp) t1 m2
  have hnot_x32 : ∀ u, u ∉ xBuf → u ∉ xBuf.take 32 := fun u hu hm => hu (List.mem_of_mem_take hm)
  refine ⟨ht2.1.trans ht1.1, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · by_cases h32 : u ∈ xBuf.take 32
    · -- `t1` restored `xBuf.take 32` to `f1.basis`, and `t1` has `ya = s0.basis ya`, so `copyRegister` XORs `ya ^ ya = 0`!
      have hya_eq : regValue ya t1.basis = regValue ya s0.basis := regValue_congr _ _ _ (fun v hv => by
        have hvn : v ∉ xBuf ++ sumHold := fun hm => by
          have := hcnt v; have p1 := List.count_pos_iff.mpr hv; have p2 := List.count_pos_iff.mpr hm
          simp only [List.count_cons, List.count_append] at this p2; omega
        have hv_mem : v ∈ cin0 :: z0 :: (ya ++ yb ++ xBuf ++ sumHold) := by simp [hv]
        have hf_ak := addKeep_correct (yb ++ [z0]) xBuf sumHold cin0 hnd_ak (by simp [hb, hx]) (by omega) f1 [] hf1_hh
        rw [ht1.2.2.2 v hvn, hagree v hv_mem, hfwd_eq, hf_ak.2.1 v hvn, hf1.2.1 v (hnot_x32 v (fun hm => hvn (List.mem_append_left _ hm)))])
      have hx32_eq : regValue (xBuf.take 32) t1.basis = regValue ya s0.basis := by
        have h1' : regValue (xBuf.take 32) t1.basis = regValue (xBuf.take 32) f1.basis :=
          regValue_congr _ _ _ (fun v hv => ht1.2.1 v (List.mem_of_mem_take hv))
        rw [h1', hf1.2.2, (regValue_zero (xBuf.take 32) s0.basis).mpr (fun v hv => hx0 v (List.mem_of_mem_take hv)), copyValue, Nat.zero_xor]
      have hzero : regValue (xBuf.take 32) (run (copyRegister none ya (xBuf.take 32)) m2 t1).basis = 0 := by
        rw [ht2.2.2, hx32_eq, hya_eq, copyValue, Nat.xor_self]
      exact (regValue_zero (xBuf.take 32) _).mp hzero u h32
    · rw [ht2.2.1 u h32, ht1.2.1 u hu, hf1.2.1 u h32, hx0 u hu]
  · have hwn : u ∉ xBuf.take 32 := fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_cons, List.count_append] at this; omega
    rw [ht2.2.1 u hwn, ht1.2.2.1 u hu]
  · simp only [List.mem_append, not_or] at hu
    rw [ht2.2.1 u (hnot_x32 u hu.1), ht1.2.2.2 u (by simp [hu.1, hu.2])]

/-- Sequential `addInPlace`/`subInPlace` limb adder for `k = 4, 8` (`m = 34, 35`). -/
def limbSumSeqAdd (yReg xBuf zpad car : List Wire) (cin0 : Wire) : List Nat → Program
  | [] => []
  | i :: rest => addInPlace (yLimb yReg i ++ zpad) xBuf car cin0 ++ limbSumSeqAdd yReg xBuf zpad car cin0 rest

def limbSumSeqSub (yReg xBuf zpad car : List Wire) (cin0 : Wire) : List Nat → Program
  | [] => []
  | i :: rest => limbSumSeqSub yReg xBuf zpad car cin0 rest ++ subInPlace (yLimb yReg i ++ zpad) xBuf car cin0

def limbSumVal (Yval : Nat) : List Nat → Nat
  | [] => 0
  | i :: rest => (Yval / 2 ^ (32 * i)) % 2 ^ 32 + limbSumVal Yval rest

theorem limbSumVal_lt (Yval : Nat) : ∀ idxs : List Nat, limbSumVal Yval idxs < idxs.length * 2 ^ 32 ∨ idxs = [] := by
  intro idxs; induction idxs with
  | nil => right; rfl
  | cons i rest ih =>
    left
    have hm := Nat.mod_lt (Yval / 2 ^ (32 * i)) (by decide : 0 < 2 ^ 32)
    rcases ih with h | rfl
    · simp only [limbSumVal, List.length_cons]; omega
    · simp only [limbSumVal, List.length_cons, List.length_nil]; omega

theorem limbSumSeqAdd_counts (yReg xBuf zpad car : List Wire) (cin0 : Wire) (m : Nat)
    (hy : yReg.length = 256) (hx : xBuf.length = m) (hz : zpad.length = m - 32)
    (hm : 33 ≤ m) (hc : car.length + 1 = m) :
    ∀ idxs : List Nat, (∀ i ∈ idxs, i < 8) →
      toffoliCount (limbSumSeqAdd yReg xBuf zpad car cin0 idxs) = idxs.length * (m - 1) ∧
      measurementCount (limbSumSeqAdd yReg xBuf zpad car cin0 idxs) = idxs.length * (m - 1) := by
  intro idxs; induction idxs with
  | nil => intro _; simp [limbSumSeqAdd, toffoliCount, measurementCount]
  | cons i rest ih =>
    intro hi
    have h1 := addInPlace_counts (yLimb yReg i ++ zpad) xBuf car cin0
      (by simp [yLimb_len yReg hy i (hi _ List.mem_cons_self), hz, hx]; omega) (by omega)
    have h2 := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    simp only [limbSumSeqAdd, toffoliCount_append, measurementCount_append, List.length_cons, h1.1, h1.2, h2.1, h2.2, hx]
    exact ⟨by ring, by ring⟩

theorem limbSumSeqSub_counts (yReg xBuf zpad car : List Wire) (cin0 : Wire) (m : Nat)
    (hy : yReg.length = 256) (hx : xBuf.length = m) (hz : zpad.length = m - 32)
    (hm : 33 ≤ m) (hc : car.length + 1 = m) :
    ∀ idxs : List Nat, (∀ i ∈ idxs, i < 8) →
      toffoliCount (limbSumSeqSub yReg xBuf zpad car cin0 idxs) = idxs.length * (m - 1) ∧
      measurementCount (limbSumSeqSub yReg xBuf zpad car cin0 idxs) = idxs.length * (m - 1) := by
  intro idxs; induction idxs with
  | nil => intro _; simp [limbSumSeqSub, toffoliCount, measurementCount]
  | cons i rest ih =>
    intro hi
    have h1 := subInPlace_counts (yLimb yReg i ++ zpad) xBuf car cin0
      (by simp [yLimb_len yReg hy i (hi _ List.mem_cons_self), hz, hx]; omega) (by omega)
    have h2 := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    simp only [limbSumSeqSub, toffoliCount_append, measurementCount_append, List.length_cons, h1.1, h1.2, h2.1, h2.2, hx]
    exact ⟨by ring, by ring⟩

theorem limbSumSeqAdd_props (yReg xBuf zpad car : List Wire) (cin0 : Wire) (m : Nat)
    (hy : yReg.length = 256) (hx : xBuf.length = m) (hz : zpad.length = m - 32)
    (hm : 33 ≤ m) (hc : car.length + 1 = m) (hnd : (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).Nodup) :
    ∀ idxs : List Nat, (∀ i ∈ idxs, i < 8) →
      ECDSAAdd.wires (limbSumSeqAdd yReg xBuf zpad car cin0 idxs) ⊆ (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).toFinset ∧
      GatePhysical (limbSumSeqAdd yReg xBuf zpad car cin0 idxs) ∧
      gateSlots (limbSumSeqAdd yReg xBuf zpad car cin0 idxs) ≤ idxs.length * (12 * m) := by
  have hcnt := List.nodup_iff_count.mp hnd
  intro idxs; induction idxs with
  | nil => intro _; exact ⟨fun _ hw => by simp [limbSumSeqAdd, ECDSAAdd.wires] at hw, by simp [limbSumSeqAdd, GatePhysical], by simp [limbSumSeqAdd, gateSlots]⟩
  | cons i rest ih =>
    intro hi
    have hi8 := hi i List.mem_cons_self
    have hnd_i : (cin0 :: ((yLimb yReg i ++ zpad) ++ xBuf ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      have h1 : List.count u (yLimb yReg i) ≤ List.count u yReg := by
        have ha := (List.take_append_drop (32 * i) yReg).symm
        have hb := (List.take_append_drop 32 (yReg.drop (32 * i))).symm
        conv_rhs => rw [ha, hb]
        simp only [yLimb, List.count_append]; omega
      simp only [List.count_cons, List.count_append] at hu ⊢; omega
    have h2 := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    simp only [limbSumSeqAdd, wires_append, gatePhysical_append, gateSlots_append, List.length_cons]
    refine ⟨Finset.union_subset (fun u hu => ?_) h2.1, ⟨addInPlace_physical _ _ _ _ hnd_i, h2.2.1⟩, ?_⟩
    · rw [addInPlace_wires _ _ _ _ (by simp [yLimb_len yReg hy i hi8, hz, hx]; omega) (by omega), List.mem_toFinset] at hu
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
      rcases hu with rfl | (((h1 | h2') | h3) | h4)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1)))))
      · exact Or.inr (Or.inl (Or.inr h2'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inr (Or.inr h4)
    · have hs := addInPlace_gateSlots_le (yLimb yReg i ++ zpad) xBuf car cin0
      simp only [List.length_append, yLimb_len yReg hy i hi8, hz] at hs
      have hmul : (rest.length + 1) * (12 * m) = 12 * m + rest.length * (12 * m) := by ring
      omega

theorem limbSumSeqSub_props (yReg xBuf zpad car : List Wire) (cin0 : Wire) (m : Nat)
    (hy : yReg.length = 256) (hx : xBuf.length = m) (hz : zpad.length = m - 32)
    (hm : 33 ≤ m) (hc : car.length + 1 = m) (hnd : (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).Nodup) :
    ∀ idxs : List Nat, (∀ i ∈ idxs, i < 8) →
      ECDSAAdd.wires (limbSumSeqSub yReg xBuf zpad car cin0 idxs) ⊆ (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).toFinset ∧
      GatePhysical (limbSumSeqSub yReg xBuf zpad car cin0 idxs) ∧
      gateSlots (limbSumSeqSub yReg xBuf zpad car cin0 idxs) ≤ idxs.length * (14 * m) := by
  have hcnt := List.nodup_iff_count.mp hnd
  intro idxs; induction idxs with
  | nil => intro _; exact ⟨fun _ hw => by simp [limbSumSeqSub, ECDSAAdd.wires] at hw, by simp [limbSumSeqSub, GatePhysical], by simp [limbSumSeqSub, gateSlots]⟩
  | cons i rest ih =>
    intro hi
    have hi8 := hi i List.mem_cons_self
    have hnd_i : (cin0 :: ((yLimb yReg i ++ zpad) ++ xBuf ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      have h1 : List.count u (yLimb yReg i) ≤ List.count u yReg := by
        have ha := (List.take_append_drop (32 * i) yReg).symm
        have hb := (List.take_append_drop 32 (yReg.drop (32 * i))).symm
        conv_rhs => rw [ha, hb]
        simp only [yLimb, List.count_append]; omega
      simp only [List.count_cons, List.count_append] at hu ⊢; omega
    have h2 := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    simp only [limbSumSeqSub, wires_append, gatePhysical_append, gateSlots_append, List.length_cons]
    refine ⟨Finset.union_subset h2.1 (fun u hu => ?_), ⟨h2.2.1, subInPlace_physical _ _ _ _ hnd_i⟩, ?_⟩
    · rw [subInPlace_wires _ _ _ _ (by simp [yLimb_len yReg hy i hi8, hz, hx]; omega) (by omega), List.mem_toFinset] at hu
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
      rcases hu with rfl | (((h1 | h2') | h3) | h4)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1)))))
      · exact Or.inr (Or.inl (Or.inr h2'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inr (Or.inr h4)
    · have hs := subInPlace_gateSlots_le (yLimb yReg i ++ zpad) xBuf car cin0
      simp only [List.length_append, yLimb_len yReg hy i hi8, hz, hx] at hs
      have hmul : (rest.length + 1) * (14 * m) = 14 * m + rest.length * (14 * m) := by ring
      omega

theorem limbSumSeqAdd_correct (yReg xBuf zpad car : List Wire) (cin0 : Wire) (m : Nat)
    (hy : yReg.length = 256) (hx : xBuf.length = m) (hz : zpad.length = m - 32)
    (hm : 33 ≤ m) (hc : car.length + 1 = m) (hnd : (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).Nodup) :
    ∀ (idxs : List Nat), (∀ i ∈ idxs, i < 8) →
      ∀ (s : State) (mBits : List Bool),
        s.basis cin0 = false → (∀ u ∈ zpad, s.basis u = false) → (∀ u ∈ car, s.basis u = false) →
        regValue xBuf s.basis + limbSumVal (regValue yReg s.basis) idxs < 2 ^ m →
        let out := run (limbSumSeqAdd yReg xBuf zpad car cin0 idxs) mBits s
        out.phase = s.phase ∧
        (∀ u, u ∉ xBuf → out.basis u = s.basis u) ∧
        regValue xBuf out.basis = regValue xBuf s.basis + limbSumVal (regValue yReg s.basis) idxs := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hdisj : ∀ u ∈ cin0 :: (yReg ++ zpad ++ car), u ∉ xBuf := fun u hu hm' => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_cons, List.count_append] at this p1; omega
  intro idxs; induction idxs with
  | nil => intro _ s _ _ _ _ _; simp [limbSumSeqAdd, run, limbSumVal]
  | cons i rest ih =>
    intro hi s mBits hcin hz0 hc0 hlt
    have hi8 := hi i List.mem_cons_self
    have hnd_i : (cin0 :: ((yLimb yReg i ++ zpad) ++ xBuf ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      have h1 : List.count u (yLimb yReg i) ≤ List.count u yReg := by
        have ha := (List.take_append_drop (32 * i) yReg).symm
        have hb := (List.take_append_drop 32 (yReg.drop (32 * i))).symm
        conv_rhs => rw [ha, hb]
        simp only [yLimb, List.count_append]; omega
      simp only [List.count_cons, List.count_append] at hu ⊢; omega
    simp only [limbSumSeqAdd, run_append]
    generalize mBits.take _ = m1; generalize mBits.drop _ = m2
    set s1 := run (addInPlace (yLimb yReg i ++ zpad) xBuf car cin0) m1 s
    have h1 := addInPlace_correct (yLimb yReg i ++ zpad) xBuf car cin0 hnd_i
      (by simp [yLimb_len yReg hy i hi8, hz, hx]; omega) (by omega) s m1 hc0
    have hy1 : regValue yReg s1.basis = regValue yReg s.basis :=
      regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj u (by simp [hu])))
    have hsz : regValue (yLimb yReg i ++ zpad) s.basis = (regValue yReg s.basis / 2 ^ (32 * i)) % 2 ^ 32 := by
      rw [regValue_append, (regValue_zero zpad s.basis).mpr hz0, Nat.mul_zero, Nat.add_zero, yLimb_val yReg hy i hi8]
    have hx1 : regValue xBuf s1.basis = regValue xBuf s.basis + (regValue yReg s.basis / 2 ^ (32 * i)) % 2 ^ 32 := by
      rw [h1.2.2, hsz, hcin, Bool.toNat_false, Nat.add_zero, hx, Nat.add_comm]
      simp only [limbSumVal] at hlt
      exact Nat.mod_eq_of_lt (by omega)
    have h2 := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) s1 m2
      ((h1.2.1 cin0 (hdisj cin0 (by simp))).trans hcin)
      (fun u hu => (h1.2.1 u (hdisj u (by simp [hu]))).trans (hz0 u hu))
      (fun u hu => (h1.2.1 u (hdisj u (by simp [hu]))).trans (hc0 u hu))
      (by rw [hx1, hy1]; simp only [limbSumVal] at hlt; omega)
    refine ⟨h2.1.trans h1.1, fun u hu => (h2.2.1 u hu).trans (h1.2.1 u hu), ?_⟩
    rw [h2.2.2, hx1, hy1]; simp only [limbSumVal]; omega

theorem limbSumSeqSub_correct (yReg xBuf zpad car : List Wire) (cin0 : Wire) (m : Nat)
    (hy : yReg.length = 256) (hx : xBuf.length = m) (hz : zpad.length = m - 32)
    (hm : 33 ≤ m) (hc : car.length + 1 = m) (hnd : (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).Nodup) :
    ∀ (idxs : List Nat), (∀ i ∈ idxs, i < 8) →
      ∀ (s : State) (mBits : List Bool),
        s.basis cin0 = false → (∀ u ∈ zpad, s.basis u = false) → (∀ u ∈ car, s.basis u = false) →
        limbSumVal (regValue yReg s.basis) idxs ≤ regValue xBuf s.basis →
        let out := run (limbSumSeqSub yReg xBuf zpad car cin0 idxs) mBits s
        out.phase = s.phase ∧
        (∀ u, u ∉ xBuf → out.basis u = s.basis u) ∧
        regValue xBuf out.basis = regValue xBuf s.basis - limbSumVal (regValue yReg s.basis) idxs := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hdisj : ∀ u ∈ cin0 :: (yReg ++ zpad ++ car), u ∉ xBuf := fun u hu hm' => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_cons, List.count_append] at this p1; omega
  intro idxs; induction idxs with
  | nil => intro _ s _ _ _ _ _; simp [limbSumSeqSub, run, limbSumVal]
  | cons i rest ih =>
    intro hi s mBits hcin hz0 hc0 hge
    have hi8 := hi i List.mem_cons_self
    have hnd_i : (cin0 :: ((yLimb yReg i ++ zpad) ++ xBuf ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      have h1 : List.count u (yLimb yReg i) ≤ List.count u yReg := by
        have ha := (List.take_append_drop (32 * i) yReg).symm
        have hb := (List.take_append_drop 32 (yReg.drop (32 * i))).symm
        conv_rhs => rw [ha, hb]
        simp only [yLimb, List.count_append]; omega
      simp only [List.count_cons, List.count_append] at hu ⊢; omega
    simp only [limbSumSeqSub, run_append]
    generalize mBits.take _ = m1; generalize mBits.drop _ = m2
    simp only [limbSumVal] at hge
    set s1 := run (limbSumSeqSub yReg xBuf zpad car cin0 rest) m1 s
    have h1 := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) s m1 hcin hz0 hc0 (by omega)
    have hy1 : regValue yReg s1.basis = regValue yReg s.basis :=
      regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj u (by simp [hu])))
    have hcin1 : s1.basis cin0 = false := (h1.2.1 cin0 (hdisj cin0 (by simp))).trans hcin
    have hz1 : ∀ u ∈ zpad, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj u (by simp [hu]))).trans (hz0 u hu)
    have hc1 : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj u (by simp [hu]))).trans (hc0 u hu)
    have h2 := subInPlace_any_correct (yLimb yReg i ++ zpad) xBuf car cin0 hnd_i
      (by simp [yLimb_len yReg hy i hi8, hz, hx]; omega) (by omega) s1 m2 hc1
    have hsz : regValue (yLimb yReg i ++ zpad) s1.basis = (regValue yReg s.basis / 2 ^ (32 * i)) % 2 ^ 32 := by
      rw [regValue_append, (regValue_zero zpad s1.basis).mpr hz1, Nat.mul_zero, Nat.add_zero, yLimb_val yReg hy i hi8, hy1]
    have hx0_lt : regValue xBuf s.basis < 2 ^ m := hx ▸ regValue_lt xBuf s.basis
    have hx_lt : regValue xBuf s1.basis < 2 ^ m := hx ▸ regValue_lt xBuf s1.basis
    refine ⟨h2.1.trans h1.1, fun u hu => (h2.2.1 u hu).trans (h1.2.1 u hu), ?_⟩
    rw [h2.2.2, hsz, h1.2.2, hcin1, Bool.toNat_false, Nat.sub_zero, hx]
    have hrew : regValue xBuf s.basis - limbSumVal (regValue yReg s.basis) rest + 2 ^ m - (regValue yReg s.basis / 2 ^ (32 * i)) % 2 ^ 32 =
        (regValue xBuf s.basis - limbSumVal (regValue yReg s.basis) rest - (regValue yReg s.basis / 2 ^ (32 * i)) % 2 ^ 32) + 2 ^ m := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [limbSumVal]; omega

attribute [local irreducible] foldWindowed foldMany xorConstBits limbSum2Fwd limbSum2Rev limbSumSeqAdd limbSumSeqSub

-- ============================================================================
-- SECTION 5A2: PARAMETRIC `mul977KeepN`, `subKeep2x` & 32-BIT `foldWrapped32`
-- ============================================================================

/-- Parametric held-carry multiply by `977 = 1 + 16 + 1024 - 64` for width `w` (`16 ≤ w ≤ 32`):
    `t` (`w + 12` clean bits) ← `977 * u` (`< 2^(w + 10)`), using `3 * w + 5` Toffolis fwd, `0` rev! -/
def mul977KeepN (w : Nat) (u t hold z6 : List Wire) (cin0 : Wire) : Program :=
  copyRegister none u (t.take w) ++
  addKeep (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 ++
  addKeep (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 ++
  notRegister ((t.drop 6).take (w + 5)) ++
  addKeep (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 ++
  notRegister ((t.drop 6).take (w + 5))

/-- Exact `0`-Toffoli inverse of `mul977KeepN`. -/
def mul977UnkeepN (w : Nat) (u t hold z6 : List Wire) (cin0 : Wire) : Program :=
  notRegister ((t.drop 6).take (w + 5)) ++
  subKept (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 ++
  notRegister ((t.drop 6).take (w + 5)) ++
  subKept (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 ++
  subKept (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 ++
  copyRegister none u (t.take w)

theorem mul977KeepN_counts (w : Nat) (u t hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = w) (ht : t.length = w + 12) (hh : hold.length = 3 * w + 5) (hz : z6.length = 6) :
    toffoliCount (mul977KeepN w u t hold z6 cin0) = 3 * w + 5 ∧
    measurementCount (mul977KeepN w u t hold z6 cin0) = 0 := by
  have h0 := copyRegister_counts none u (t.take w) (by simp [hu, ht])
  have h1 := addKeep_counts (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh]; omega)
  have h2 := addKeep_counts (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh]; omega)
  have h3 := addKeep_counts (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh]; omega)
  have hn := notRegister_counts ((t.drop 6).take (w + 5))
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold mul977KeepN
  simp only [toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
    h3.1, h3.2, hn.1, hn.2, hnone, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop, ht]
  exact ⟨by omega, trivial⟩

theorem mul977UnkeepN_counts (w : Nat) (u t hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = w) (ht : t.length = w + 12) (hh : hold.length = 3 * w + 5) (hz : z6.length = 6) :
    toffoliCount (mul977UnkeepN w u t hold z6 cin0) = 0 ∧
    measurementCount (mul977UnkeepN w u t hold z6 cin0) = 3 * w + 5 := by
  have h0 := copyRegister_counts none u (t.take w) (by simp [hu, ht])
  have h1 := subKept_counts (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh]; omega)
  have h2 := subKept_counts (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh]; omega)
  have h3 := subKept_counts (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 (by simp [hu, ht, hz]) (by simp [ht, hh]; omega)
  have hn := notRegister_counts ((t.drop 6).take (w + 5))
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold mul977UnkeepN
  simp only [toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2,
    h3.1, h3.2, hn.1, hn.2, hnone, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_drop, ht]
  exact ⟨trivial, by omega⟩

theorem mul977KeepN_props (w : Nat) (hw1 : 1 ≤ w) (u t hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = w) (ht : t.length = w + 12) (hh : hold.length = 3 * w + 5) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t ++ hold ++ z6)).Nodup) :
    ECDSAAdd.wires (mul977KeepN w u t hold z6 cin0) ⊆ (cin0 :: (u ++ t ++ hold ++ z6)).toFinset ∧
    GatePhysical (mul977KeepN w u t hold z6 cin0) ∧
    gateSlots (mul977KeepN w u t hold z6 cin0) ≤ 30 * w + 120 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_ut : (u ++ t.take w).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have ht_sp := (List.take_append_drop w t).symm
    conv at hx => lhs; simp only [List.count_cons, List.count_append]; rw [ht_sp, List.count_append]
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a : ∀ (zn td tl hd hl : Nat), (cin0 :: ((u ++ z6.take zn) ++ (t.drop td).take tl ++ (hold.drop hd).take hl)).Nodup := by
    intro zn td tl hd hl
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have hz1 : List.count x (z6.take zn) ≤ List.count x z6 := by
      conv_rhs => rw [← List.take_append_drop zn z6]
      rw [List.count_append]; omega
    have ht1 : List.count x ((t.drop td).take tl) ≤ List.count x t := by
      conv_rhs => rw [← List.take_append_drop td t, ← List.take_append_drop tl (t.drop td)]
      simp only [List.count_append]; omega
    have hh1 : List.count x ((hold.drop hd).take hl) ≤ List.count x hold := by
      conv_rhs => rw [← List.take_append_drop hd hold, ← List.take_append_drop hl (hold.drop hd)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5))).Nodup := by
    simpa [show z6.take 6 = z6 by simp [hz], show (t.drop 6).take (w + 6) = t.drop 6 by simp [ht]] using hnd_a 6 6 (w + 6) (2 * w) (w + 5)
  unfold mul977KeepN
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [wires_append, Finset.mem_union] at hx
    rcases hx with ((((h1 | h2) | h3) | h4) | h5) | h6
    · rw [copyRegister_wires none u (t.take w) (by simp [hu, ht])] at h1
      have hne : u ≠ [] := fun he => by simp [he] at hu; omega
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with hu' | ht'
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take ht'))))
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]; omega) h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take hh')))
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]; omega) h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · rw [notRegister_wires, List.mem_toFinset] at h4
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h4))))))
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]; omega) h5)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop ht'))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · rw [notRegister_wires, List.mem_toFinset] at h6
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h6))))))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨copyRegister_physical none u (t.take w) hnd_ut (by simp),
      addKeep_physical _ _ _ _ (by simpa using hnd_a 1 4 (w + 1) 0 w) (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)⟩,
      addKeep_physical _ _ _ _ (hnd_a 1 10 (w + 1) w w) (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)⟩,
      notRegister_physical _⟩,
      addKeep_physical _ _ _ _ hnd_a3 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)⟩,
      notRegister_physical _⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, List.length_take, List.length_drop, hu, ht]
    have h1 := addKeep_gateSlots_le (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)
    have h2 := addKeep_gateSlots_le (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)
    have h3 := addKeep_gateSlots_le (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)
    simp only [List.length_append, List.length_take, List.length_drop, hu, hz, ht] at h1 h2 h3
    omega

theorem mul977UnkeepN_props (w : Nat) (hw1 : 1 ≤ w) (u t hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = w) (ht : t.length = w + 12) (hh : hold.length = 3 * w + 5) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t ++ hold ++ z6)).Nodup) :
    ECDSAAdd.wires (mul977UnkeepN w u t hold z6 cin0) ⊆ (cin0 :: (u ++ t ++ hold ++ z6)).toFinset ∧
    GatePhysical (mul977UnkeepN w u t hold z6 cin0) ∧
    gateSlots (mul977UnkeepN w u t hold z6 cin0) ≤ 30 * w + 120 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_ut : (u ++ t.take w).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have ht_sp := (List.take_append_drop w t).symm
    conv at hx => lhs; simp only [List.count_cons, List.count_append]; rw [ht_sp, List.count_append]
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a : ∀ (zn td tl hd hl : Nat), (cin0 :: ((u ++ z6.take zn) ++ (t.drop td).take tl ++ (hold.drop hd).take hl)).Nodup := by
    intro zn td tl hd hl
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have hz1 : List.count x (z6.take zn) ≤ List.count x z6 := by
      conv_rhs => rw [← List.take_append_drop zn z6]
      rw [List.count_append]; omega
    have ht1 : List.count x ((t.drop td).take tl) ≤ List.count x t := by
      conv_rhs => rw [← List.take_append_drop td t, ← List.take_append_drop tl (t.drop td)]
      simp only [List.count_append]; omega
    have hh1 : List.count x ((hold.drop hd).take hl) ≤ List.count x hold := by
      conv_rhs => rw [← List.take_append_drop hd hold, ← List.take_append_drop hl (hold.drop hd)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5))).Nodup := by
    simpa [show z6.take 6 = z6 by simp [hz], show (t.drop 6).take (w + 6) = t.drop 6 by simp [ht]] using hnd_a 6 6 (w + 6) (2 * w) (w + 5)
  unfold mul977UnkeepN
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [wires_append, Finset.mem_union] at hx
    rcases hx with ((((h6 | h5) | h4) | h3) | h2) | h1
    · rw [notRegister_wires, List.mem_toFinset] at h6
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h6))))))
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]; omega) h5)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop ht'))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · rw [notRegister_wires, List.mem_toFinset] at h4
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take h4))))))
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]; omega) h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hu, hz, ht]) (by simp [hh, ht]; omega) h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((hu' | hz') | ht') | hh')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take hz'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take ht')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take hh')))
    · rw [copyRegister_wires none u (t.take w) (by simp [hu, ht])] at h1
      have hne : u ≠ [] := fun he => by simp [he] at hu; omega
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with hu' | ht'
      · exact Or.inr (Or.inl (Or.inl (Or.inl hu')))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_take ht'))))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨notRegister_physical _,
      subKept_physical _ _ _ _ hnd_a3 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)⟩,
      notRegister_physical _⟩,
      subKept_physical _ _ _ _ (hnd_a 1 10 (w + 1) w w) (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)⟩,
      subKept_physical _ _ _ _ (by simpa using hnd_a 1 4 (w + 1) 0 w) (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)⟩,
      copyRegister_physical none u (t.take w) hnd_ut (by simp)⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, List.length_take, List.length_drop, hu, ht]
    have h1 := subKept_gateSlots_le (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)
    have h2 := subKept_gateSlots_le (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)
    have h3 := subKept_gateSlots_le (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 (by simp [hu, hz, ht]) (by simp [hh, ht]; omega)
    simp only [List.length_append, List.length_take, List.length_drop, hu, hz, ht] at h1 h2 h3
    omega

theorem mul977KeepN_correct (w : Nat) (hw : 6 ≤ w) (u t hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = w) (ht : t.length = w + 12) (hh : hold.length = 3 * w + 5) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t ++ hold ++ z6)).Nodup)
    (s : State) (m : List Bool) (hcin : s.basis cin0 = false)
    (ht0 : ∀ x ∈ t, s.basis x = false) (hh0 : ∀ x ∈ hold, s.basis x = false)
    (hz0 : ∀ x ∈ z6, s.basis x = false) :
    (run (mul977KeepN w u t hold z6 cin0) m s).phase = s.phase ∧
    (∀ x, x ∉ t ++ hold → (run (mul977KeepN w u t hold z6 cin0) m s).basis x = s.basis x) ∧
    regValue t (run (mul977KeepN w u t hold z6 cin0) m s).basis = 977 * regValue u s.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_t : t.Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have := hcnt x
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_not : ((t.drop 6).take (w + 5)).Nodup := by
    apply List.nodup_iff_count.mpr; intro x
    have h1 : List.count x ((t.drop 6).take (w + 5)) ≤ List.count x t := by
      conv_rhs => rw [← List.take_append_drop 6 t, ← List.take_append_drop (w + 5) (t.drop 6)]
      simp only [List.count_append]; omega
    have := List.nodup_iff_count.mp hnd_t x; omega
  have hnd_cp : (u ++ t.take w).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    conv at hx => lhs; simp only [List.count_cons, List.count_append]; rw [← List.take_append_drop w t, List.count_append]
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a : ∀ (zn td tl hd hl : Nat), (cin0 :: ((u ++ z6.take zn) ++ (t.drop td).take tl ++ (hold.drop hd).take hl)).Nodup := by
    intro zn td tl hd hl
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have hz1 : List.count x (z6.take zn) ≤ List.count x z6 := by
      conv_rhs => rw [← List.take_append_drop zn z6]
      rw [List.count_append]; omega
    have ht1 : List.count x ((t.drop td).take tl) ≤ List.count x t := by
      conv_rhs => rw [← List.take_append_drop td t, ← List.take_append_drop tl (t.drop td)]
      simp only [List.count_append]; omega
    have hh1 : List.count x ((hold.drop hd).take hl) ≤ List.count x hold := by
      conv_rhs => rw [← List.take_append_drop hd hold, ← List.take_append_drop hl (hold.drop hd)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a1 : (cin0 :: ((u ++ z6.take 1) ++ (t.drop 4).take (w + 1) ++ hold.take w)).Nodup := by simpa using hnd_a 1 4 (w + 1) 0 w
  have hnd_a2 : (cin0 :: ((u ++ z6.take 1) ++ (t.drop 10).take (w + 1) ++ (hold.drop w).take w)).Nodup := hnd_a 1 10 (w + 1) w w
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5))).Nodup := by
    simpa [show z6.take 6 = z6 by simp [hz], show (t.drop 6).take (w + 6) = t.drop 6 by simp [ht]] using hnd_a 6 6 (w + 6) (2 * w) (w + 5)
  have hcin_out : cin0 ∉ t ++ hold := fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this p; omega
  have hu_out : ∀ x ∈ u, x ∉ t ++ hold := fun x hx hm => by
    have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this p2; omega
  have hz_out : ∀ x ∈ z6, x ∉ t ++ hold := fun x hx hm => by
    have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this p2; omega
  set U := regValue u s.basis
  set W := 2 ^ w
  have hU_lt : U < W := by simpa [U, W, hu] using regValue_lt u s.basis
  have hW1 : 2 ^ (w + 1) = 2 * W := pow_succ' 2 w
  have hW5 : 2 ^ (w + 5) = 32 * W := by rw [pow_add]; ring
  have hW6 : 2 ^ (w + 6) = 64 * W := by rw [pow_add]; ring
  have hW11 : 2 ^ (w + 11) = 2048 * W := by rw [pow_add]; ring
  unfold mul977KeepN
  rw [run_append, run_append, run_append, run_append, run_append]
  generalize (((((m.take _).take _).take _).take _).take _) = m0
  generalize (((((m.take _).take _).take _).take _).drop _) = m1
  generalize ((((m.take _).take _).take _).drop _) = m2
  generalize (((m.take _).take _).drop _) = m3
  generalize ((m.take _).drop _) = m4
  generalize (m.drop _) = m5
  set s0 := run (copyRegister none u (t.take w)) m0 s
  have h0 := copyRegister_correct none u (t.take w) (by simp [hu, ht]) hnd_cp (by simp) s m0
  have hf0 : ∀ x, x ∉ t ++ hold → s0.basis x = s.basis x := fun x hx =>
    h0.2.1 x (fun hm => hx (List.mem_append_left _ (List.mem_of_mem_take hm)))
  have ht_0 : regValue t s0.basis = U := by
    have hdrop0 : ∀ x ∈ t.drop w, s0.basis x = false := fun x hx => by
      have hwn : x ∉ t.take w := fun hm => by
        have hc := List.nodup_iff_count.mp ((List.take_append_drop w t).symm ▸ hnd_t) x
        have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hx
        simp only [List.count_append] at hc; omega
      exact (h0.2.1 x hwn).trans (ht0 x (List.mem_of_mem_drop hx))
    rw [regValue_eq_take_of_drop_zero t w s0.basis hdrop0, h0.2.2,
      (regValue_zero (t.take w) s.basis).mpr (fun x hx => ht0 x (List.mem_of_mem_take hx)), copyValue, Nat.zero_xor]
  have hinv : ∀ (st : State), (∀ x, x ∉ t ++ hold → st.basis x = s.basis x) →
      st.basis cin0 = false ∧ regValue (u ++ z6.take 1) st.basis = U ∧ regValue (u ++ z6) st.basis = U := fun st hf => by
    have hu_eq : regValue u st.basis = U := regValue_congr _ _ _ (fun x hx => hf x (hu_out x hx))
    have hz1 : regValue (z6.take 1) st.basis = 0 := (regValue_zero _ _).mpr (fun x hx =>
      (hf x (hz_out x (List.mem_of_mem_take hx))).trans (hz0 x (List.mem_of_mem_take hx)))
    have hz6 : regValue z6 st.basis = 0 := (regValue_zero _ _).mpr (fun x hx => (hf x (hz_out x hx)).trans (hz0 x hx))
    exact ⟨(hf cin0 hcin_out).trans hcin, by rw [regValue_append, hu_eq, hz1, Nat.mul_zero, Nat.add_zero],
      by rw [regValue_append, hu_eq, hz6, Nat.mul_zero, Nat.add_zero]⟩
  have hi0 := hinv s0 hf0
  have hcl0_h : ∀ x ∈ hold, s0.basis x = false := fun x hx => by
    have hwn : x ∉ t.take w := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hx
      simp only [List.count_cons, List.count_append] at this; omega
    exact (h0.2.1 x hwn).trans (hh0 x hx)
  set s1 := run (addKeep (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0) m1 s0
  have h1 := addKeep_correct (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 hnd_a1
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) s0 m1 (fun x hx => hcl0_h x (List.mem_of_mem_take hx))
  have hf1 : ∀ x, x ∉ t ++ hold → s1.basis x = s.basis x := fun x hx =>
    (h1.2.1 x (fun hm => hx (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · exact List.mem_append_right _ (List.mem_of_mem_take hh')))).trans (hf0 x hx)
  have ht_1 : regValue t s1.basis = 17 * U := by
    have hfr : ∀ x ∈ t, x ∉ (t.drop 4).take (w + 1) → s1.basis x = s0.basis x := fun x hxt hwn =>
      h1.2.1 x (fun hm => by
        rcases List.mem_append.mp hm with ha | hh'
        · exact hwn ha
        · have := hcnt x; have p1 := List.count_pos_iff.mpr hxt; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hh')
          simp only [List.count_cons, List.count_append] at this; omega)
    have hdel := regValue_slice_delta t 4 (w + 1) (by omega) hnd_t s0.basis s1.basis hfr
    have hsl0 : regValue ((t.drop 4).take (w + 1)) s0.basis = U / 16 := by
      rw [regValue_slice_eq t 4 (w + 1) (by omega) s0.basis, ht_0, show (2 : Nat) ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsl1 : regValue ((t.drop 4).take (w + 1)) s1.basis = U + U / 16 := by
      rw [h1.2.2, hi0.2.1, hsl0, hi0.1, Bool.toNat_false, Nat.add_zero, show ((t.drop 4).take (w + 1)).length = w + 1 by simp [ht]]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [ht_0, hsl0, hsl1] at hdel; omega
  have hi1 := hinv s1 hf1
  have hcl1_h : ∀ x ∈ hold.drop w, s1.basis x = false := fun x hx => by
    have hwn : x ∉ (t.drop 4).take (w + 1) ++ hold.take w := fun hm => by
      have hc := hcnt x
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [← List.take_append_drop w hold, List.count_append]
      have p2 := List.count_pos_iff.mpr hx
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha)); omega
      · have p1 := List.count_pos_iff.mpr hh'; omega
    exact (h1.2.1 x hwn).trans (hcl0_h x (List.mem_of_mem_drop hx))
  set s2 := run (addKeep (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0) m2 s1
  have h2 := addKeep_correct (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 hnd_a2
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) s1 m2 (fun x hx => hcl1_h x (List.mem_of_mem_take hx))
  have hf2 : ∀ x, x ∉ t ++ hold → s2.basis x = s.basis x := fun x hx =>
    (h2.2.1 x (fun hm => hx (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take ha))
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hh'))))).trans (hf1 x hx)
  have ht_2 : regValue t s2.basis = 1041 * U := by
    have hfr : ∀ x ∈ t, x ∉ (t.drop 10).take (w + 1) → s2.basis x = s1.basis x := fun x hxt hwn =>
      h2.2.1 x (fun hm => by
        rcases List.mem_append.mp hm with ha | hh'
        · exact hwn ha
        · have := hcnt x; have p1 := List.count_pos_iff.mpr hxt
          have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
          simp only [List.count_cons, List.count_append] at this; omega)
    have hdel := regValue_slice_delta t 10 (w + 1) (by omega) hnd_t s1.basis s2.basis hfr
    have hsl1 : regValue ((t.drop 10).take (w + 1)) s1.basis = (17 * U) / 1024 := by
      rw [regValue_slice_eq t 10 (w + 1) (by omega) s1.basis, ht_1, show (2 : Nat) ^ 10 = 1024 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsl2 : regValue ((t.drop 10).take (w + 1)) s2.basis = U + (17 * U) / 1024 := by
      rw [h2.2.2, hi1.2.1, hsl1, hi1.1, Bool.toNat_false, Nat.add_zero, show ((t.drop 10).take (w + 1)).length = w + 1 by simp [ht]]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [ht_1, hsl1, hsl2] at hdel; omega
  set s3 := run (notRegister ((t.drop 6).take (w + 5))) m3 s2
  have h3 : s3 = ⟨s2.phase, fun x => if x ∈ (t.drop 6).take (w + 5) then !s2.basis x else s2.basis x⟩ :=
    notRegister_correct ((t.drop 6).take (w + 5)) hnd_not s2 m3
  have hf3 : ∀ x, x ∉ t ++ hold → s3.basis x = s.basis x := fun x hx => by
    have hwn : x ∉ (t.drop 6).take (w + 5) := fun hm => hx (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    rw [h3]; simp [hwn, hf2 x hx]
  have hi3 := hinv s3 hf3
  have hcl3_h : ∀ x ∈ (hold.drop (2 * w)).take (w + 5), s3.basis x = false := fun x hx => by
    have hwn1 : x ∉ (t.drop 6).take (w + 5) := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      simp only [List.count_cons, List.count_append] at this; omega
    have hwn2 : x ∉ (t.drop 10).take (w + 1) ++ (hold.drop w).take w := fun hm => by
      have hsp : hold = hold.take w ++ (hold.drop w).take w ++ hold.drop (2 * w) := by
        have h1' : hold.drop w = (hold.drop w).take w ++ hold.drop (2 * w) := by
          simpa [List.drop_drop, show w + w = 2 * w by omega] using (List.take_append_drop w (hold.drop w)).symm
        rw [List.append_assoc, ← h1', List.take_append_drop]
      have hc := hcnt x
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hx)
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        simp only [List.count_cons, List.count_append] at hc; omega
      · have p1 := List.count_pos_iff.mpr hh'
        simp only [List.count_cons, List.count_append] at hc; omega
    have hx_dw : x ∈ hold.drop w := by
      have h1' : x ∈ hold.drop (2 * w) := List.mem_of_mem_take hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1'
      have hj2 : w + j < (hold.drop w).length := by simp at hj ⊢; omega
      have heq : (hold.drop (2 * w))[j]'hj = (hold.drop w)[w + j]'hj2 := by
        simp only [List.getElem_drop, show w + (w + j) = 2 * w + j by omega]
      rw [heq]; exact List.getElem_mem _
    rw [h3]; simp only [hwn1, ↓reduceIte]
    exact (h2.2.1 x hwn2).trans (hcl1_h x hx_dw)
  have htop_bit : s2.basis (t[w + 11]'(by omega)) = false := by
    have hb := regValue_getElem_bit t (w + 11) (by omega) s2.basis
    rw [ht_2] at hb
    have hq : (1041 * U) / 2 ^ (w + 11) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at hb; cases hs27 : s2.basis (t[w + 11]'(by omega)) <;> simp [hs27] at hb ⊢
  have hdrop6_sp : t.drop 6 = (t.drop 6).take (w + 5) ++ [t[w + 11]'(by omega)] := by
    have h1' := (List.take_append_drop (w + 5) (t.drop 6)).symm
    have h2' : (t.drop 6).drop (w + 5) = [t[w + 11]'(by omega)] := by
      rw [List.drop_drop, show 6 + (w + 5) = w + 11 by omega]
      have hcons := List.drop_eq_getElem_cons (l := t) (i := w + 11) (by omega)
      have hnil : t.drop (w + 11 + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simpa [hnil] using hcons
    rwa [h2'] at h1'
  have htop_not : t[w + 11]'(by omega) ∉ (t.drop 6).take (w + 5) := fun hm => by
    have hsp : t = t.take 6 ++ (t.drop 6).take (w + 5) ++ [t[w + 11]'(by omega)] := by
      rw [List.append_assoc, ← hdrop6_sp, List.take_append_drop]
    have hc := List.nodup_iff_count.mp (hsp ▸ hnd_t) (t[w + 11]'(by omega))
    have p1 := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc; omega
  set B := (1041 * U) / 64
  have hB_eq : regValue ((t.drop 6).take (w + 5)) s2.basis = B := by
    rw [regValue_slice_eq t 6 (w + 5) (by omega) s2.basis, ht_2, show (2 : Nat) ^ 6 = 64 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hB_ge : U ≤ B := by omega
  have hB_lt : B < 2 ^ (w + 5) := by omega
  have hs3_d6 : regValue (t.drop 6) s3.basis = 2 ^ (w + 5) - 1 - B := by
    have hb_3 : s3.basis (t[w + 11]'(by omega)) = false := by rw [h3]; simp [htop_not, htop_bit]
    have hcomp : regValue ((t.drop 6).take (w + 5)) s3.basis = regValue ((t.drop 6).take (w + 5)) (fun x => !s2.basis x) :=
      regValue_congr _ _ _ (fun x hx => by rw [h3]; simp [hx])
    conv_lhs => rw [hdrop6_sp]
    rw [regValue_append, hcomp, regValue_complement, hB_eq, show ((t.drop 6).take (w + 5)).length = w + 5 by simp [ht],
      show regValue [t[w + 11]'(by omega)] s3.basis = 0 by simp [regValue, hb_3], Nat.mul_zero, Nat.add_zero]
  set s4 := run (addKeep (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0) m4 s3
  have h4 := addKeep_correct (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 hnd_a3
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) s3 m4 hcl3_h
  have hs4_d6 : regValue (t.drop 6) s4.basis = 2 ^ (w + 5) - 1 - (B - U) := by
    rw [h4.2.2, hi3.2.2, hs3_d6, hi3.1, Bool.toNat_false, Nat.add_zero, show (t.drop 6).length = w + 6 by simp [ht]]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hs4_top : s4.basis (t[w + 11]'(by omega)) = false := by
    have h1' : (t.drop 6)[w + 5]'(by simp [ht]) = t[w + 11]'(by omega) := by
      simp [List.getElem_drop, show 6 + (w + 5) = w + 11 by omega]
    have hb := regValue_getElem_bit (t.drop 6) (w + 5) (by simp [ht]) s4.basis
    rw [h1', hs4_d6, Nat.div_eq_of_lt (by omega)] at hb
    cases hst : s4.basis (t[w + 11]'(by omega)) <;> simp [hst] at hb ⊢
  have hs4_tak : regValue ((t.drop 6).take (w + 5)) s4.basis = 2 ^ (w + 5) - 1 - (B - U) := by
    have h1' := hs4_d6
    conv at h1' => lhs; rw [hdrop6_sp]
    rw [regValue_append, show regValue [t[w + 11]'(by omega)] s4.basis = 0 by simp [regValue, hs4_top],
      Nat.mul_zero, Nat.add_zero] at h1'
    exact h1'
  set s5 := run (notRegister ((t.drop 6).take (w + 5))) m5 s4
  have h5 : s5 = ⟨s4.phase, fun x => if x ∈ (t.drop 6).take (w + 5) then !s4.basis x else s4.basis x⟩ :=
    notRegister_correct ((t.drop 6).take (w + 5)) hnd_not s4 m5
  refine ⟨(by rw [h5]; exact h4.1.trans (by rw [h3]; exact h2.1.trans (h1.1.trans h0.1))), fun x hx => ?_, ?_⟩
  · have hwn5 : x ∉ (t.drop 6).take (w + 5) := fun hm => hx (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    have hwn4 : x ∉ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5) := fun hm => hx (by
      rcases List.mem_append.mp hm with ha | hh'
      · exact List.mem_append_left _ (List.mem_of_mem_drop ha)
      · exact List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take hh')))
    rw [h5]; simp only [hwn5, ↓reduceIte]; exact (h4.2.1 x hwn4).trans (hf3 x hx)
  · have hfr_d6 : ∀ x ∈ t, x ∉ t.drop 6 → s5.basis x = s2.basis x := fun x hxt hwn => by
      have hwn5 : x ∉ (t.drop 6).take (w + 5) := fun hm => hwn (List.mem_of_mem_take hm)
      have hwn4 : x ∉ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5) := fun hm => by
        rcases List.mem_append.mp hm with ha | hh'
        · exact hwn ha
        · have := hcnt x; have p1 := List.count_pos_iff.mpr hxt
          have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
          simp only [List.count_cons, List.count_append] at this; omega
      rw [h5]; simp only [hwn5, ↓reduceIte]; rw [h4.2.1 x hwn4, h3]; simp [hwn5]
    have hdel := regValue_slice_delta t 6 (w + 6) (by omega) hnd_t s2.basis s5.basis (by
      intro x hxt hwn; apply hfr_d6 x hxt; simpa [List.take_of_length_le (show (t.drop 6).length ≤ w + 6 by simp [ht])] using hwn)
    have htd6 : (t.drop 6).take (w + 6) = t.drop 6 := List.take_of_length_le (by simp [ht])
    rw [htd6] at hdel
    have hs2_d6 : regValue (t.drop 6) s2.basis = B := by
      rw [regValue_drop_eq t 6 (by omega) s2.basis, ht_2]; rfl
    have hs5_d6 : regValue (t.drop 6) s5.basis = B - U := by
      have hb_5 : s5.basis (t[w + 11]'(by omega)) = false := by rw [h5]; simp [htop_not, hs4_top]
      have hcomp : regValue ((t.drop 6).take (w + 5)) s5.basis = regValue ((t.drop 6).take (w + 5)) (fun x => !s4.basis x) :=
        regValue_congr _ _ _ (fun x hx => by rw [h5]; simp [hx])
      conv_lhs => rw [hdrop6_sp]
      rw [regValue_append, hcomp, regValue_complement, hs4_tak, show ((t.drop 6).take (w + 5)).length = w + 5 by simp [ht],
        show regValue [t[w + 11]'(by omega)] s5.basis = 0 by simp [regValue, hb_5], Nat.mul_zero, Nat.add_zero]
      omega
    rw [ht_2, hs2_d6, hs5_d6] at hdel; omega

theorem mul977UnkeepN_roundtrip (w : Nat) (hw : 6 ≤ w) (u t hold z6 : List Wire) (cin0 : Wire)
    (hu : u.length = w) (ht : t.length = w + 12) (hh : hold.length = 3 * w + 5) (hz : z6.length = 6)
    (hnd : (cin0 :: (u ++ t ++ hold ++ z6)).Nodup)
    (s0 s1 : State) (m : List Bool)
    (ht0 : ∀ x ∈ t, s0.basis x = false) (hh0 : ∀ x ∈ hold, s0.basis x = false)
    (hagree : ∀ x ∈ cin0 :: (u ++ t ++ hold ++ z6),
      s1.basis x = (run (mul977KeepN w u t hold z6 cin0) [] s0).basis x) :
    (run (mul977UnkeepN w u t hold z6 cin0) m s1).phase = s1.phase ∧
    (∀ x ∈ t, (run (mul977UnkeepN w u t hold z6 cin0) m s1).basis x = false) ∧
    (∀ x ∈ hold, (run (mul977UnkeepN w u t hold z6 cin0) m s1).basis x = false) ∧
    (∀ x, x ∉ t ++ hold → (run (mul977UnkeepN w u t hold z6 cin0) m s1).basis x = s1.basis x) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_t : t.Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have := hcnt x
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_not : ((t.drop 6).take (w + 5)).Nodup := by
    apply List.nodup_iff_count.mpr; intro x
    have h1 : List.count x ((t.drop 6).take (w + 5)) ≤ List.count x t := by
      conv_rhs => rw [← List.take_append_drop 6 t, ← List.take_append_drop (w + 5) (t.drop 6)]
      simp only [List.count_append]; omega
    have := List.nodup_iff_count.mp hnd_t x; omega
  have hnd_cp : (u ++ t.take w).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    conv at hx => lhs; simp only [List.count_cons, List.count_append]; rw [← List.take_append_drop w t, List.count_append]
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a : ∀ (zn td tl hd hl : Nat), (cin0 :: ((u ++ z6.take zn) ++ (t.drop td).take tl ++ (hold.drop hd).take hl)).Nodup := by
    intro zn td tl hd hl
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have hz1 : List.count x (z6.take zn) ≤ List.count x z6 := by
      conv_rhs => rw [← List.take_append_drop zn z6]
      rw [List.count_append]; omega
    have ht1 : List.count x ((t.drop td).take tl) ≤ List.count x t := by
      conv_rhs => rw [← List.take_append_drop td t, ← List.take_append_drop tl (t.drop td)]
      simp only [List.count_append]; omega
    have hh1 : List.count x ((hold.drop hd).take hl) ≤ List.count x hold := by
      conv_rhs => rw [← List.take_append_drop hd hold, ← List.take_append_drop hl (hold.drop hd)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_a1 : (cin0 :: ((u ++ z6.take 1) ++ (t.drop 4).take (w + 1) ++ hold.take w)).Nodup := by simpa using hnd_a 1 4 (w + 1) 0 w
  have hnd_a2 : (cin0 :: ((u ++ z6.take 1) ++ (t.drop 10).take (w + 1) ++ (hold.drop w).take w)).Nodup := hnd_a 1 10 (w + 1) w w
  have hnd_a3 : (cin0 :: ((u ++ z6) ++ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5))).Nodup := by
    simpa [show z6.take 6 = z6 by simp [hz], show (t.drop 6).take (w + 6) = t.drop 6 by simp [ht]] using hnd_a 6 6 (w + 6) (2 * w) (w + 5)
  set f0 := run (copyRegister none u (t.take w)) [] s0
  have hf0_c := copyRegister_correct none u (t.take w) (by simp [hu, ht]) hnd_cp (by simp) s0 []
  have hf0_h : ∀ x ∈ hold, f0.basis x = false := fun x hx => by
    have hwn : x ∉ t.take w := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have p2 := List.count_pos_iff.mpr hx
      simp only [List.count_cons, List.count_append] at this; omega
    exact (hf0_c.2.1 x hwn).trans (hh0 x hx)
  set f1 := run (addKeep (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0) [] f0
  have hf1_c := addKeep_correct (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 hnd_a1
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) f0 [] (fun x hx => hf0_h x (List.mem_of_mem_take hx))
  have hf1_h : ∀ x ∈ hold.drop w, f1.basis x = false := fun x hx => by
    have hwn : x ∉ (t.drop 4).take (w + 1) ++ hold.take w := fun hm => by
      have hc := hcnt x
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [← List.take_append_drop w hold, List.count_append]
      have p2 := List.count_pos_iff.mpr hx
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha)); omega
      · have p1 := List.count_pos_iff.mpr hh'; omega
    exact (hf1_c.2.1 x hwn).trans (hf0_h x (List.mem_of_mem_drop hx))
  set f2 := run (addKeep (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0) [] f1
  have hf2_c := addKeep_correct (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 hnd_a2
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) f1 [] (fun x hx => hf1_h x (List.mem_of_mem_take hx))
  set f3 := run (notRegister ((t.drop 6).take (w + 5))) [] f2
  have hf3_c := notRegister_correct ((t.drop 6).take (w + 5)) hnd_not f2 []; change f3 = _ at hf3_c
  have hf3_h : ∀ x ∈ (hold.drop (2 * w)).take (w + 5), f3.basis x = false := fun x hx => by
    have hwn1 : x ∉ (t.drop 6).take (w + 5) := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      simp only [List.count_cons, List.count_append] at this; omega
    have hwn2 : x ∉ (t.drop 10).take (w + 1) ++ (hold.drop w).take w := fun hm => by
      have hsp : hold = hold.take w ++ (hold.drop w).take w ++ hold.drop (2 * w) := by
        have h1' : hold.drop w = (hold.drop w).take w ++ hold.drop (2 * w) := by
          simpa [List.drop_drop, show w + w = 2 * w by omega] using (List.take_append_drop w (hold.drop w)).symm
        rw [List.append_assoc, ← h1', List.take_append_drop]
      have hc := hcnt x
      conv at hc => lhs; simp only [List.count_cons, List.count_append]; rw [hsp]
      have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hx)
      rcases List.mem_append.mp hm with ha | hh'
      · have p1 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        simp only [List.count_cons, List.count_append] at hc; omega
      · have p1 := List.count_pos_iff.mpr hh'
        simp only [List.count_cons, List.count_append] at hc; omega
    have hx_dw : x ∈ hold.drop w := by
      have h1' : x ∈ hold.drop (2 * w) := List.mem_of_mem_take hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h1'
      have hj2 : w + j < (hold.drop w).length := by simp at hj ⊢; omega
      have heq : (hold.drop (2 * w))[j]'hj = (hold.drop w)[w + j]'hj2 := by
        simp only [List.getElem_drop, show w + (w + j) = 2 * w + j by omega]
      rw [heq]; exact List.getElem_mem _
    rw [hf3_c]; simp only [hwn1, ↓reduceIte]
    exact (hf2_c.2.1 x hwn2).trans (hf1_h x hx_dw)
  set f4 := run (addKeep (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0) [] f3
  have hf4_c := addKeep_correct (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 hnd_a3
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) f3 [] hf3_h
  have hfwd_eq : run (mul977KeepN w u t hold z6 cin0) [] s0 = run (notRegister ((t.drop 6).take (w + 5))) [] f4 := by
    simp only [mul977KeepN, run_append, List.take_nil, List.drop_nil]; rfl
  have hf5_c := notRegister_correct ((t.drop 6).take (w + 5)) hnd_not f4 []
  unfold mul977UnkeepN
  rw [run_append, run_append, run_append, run_append, run_append]
  generalize (((((m.take _).take _).take _).take _).take _) = m1
  generalize (((((m.take _).take _).take _).take _).drop _) = m2
  generalize ((((m.take _).take _).take _).drop _) = m3
  generalize (((m.take _).take _).drop _) = m4
  generalize ((m.take _).drop _) = m5
  generalize (m.drop _) = m6
  set t1 := run (notRegister ((t.drop 6).take (w + 5))) m1 s1
  have ht1_c := notRegister_correct ((t.drop 6).take (w + 5)) hnd_not s1 m1; change t1 = _ at ht1_c
  have ht1_ag : ∀ x ∈ cin0 :: (u ++ t ++ hold ++ z6), t1.basis x = f4.basis x := fun x hx => by
    have ha := hagree x hx; rw [hfwd_eq, hf5_c] at ha
    rw [ht1_c]; dsimp only
    by_cases hxm : x ∈ (t.drop 6).take (w + 5) <;> simp [hxm] at ha ⊢ <;> simp [ha]
  set t2 := run (subKept (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0) m2 t1
  have ht2_c := subKept_roundtrip (u ++ z6) (t.drop 6) ((hold.drop (2 * w)).take (w + 5)) cin0 hnd_a3
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) f3 t1 m2 hf3_h (fun x hx => ht1_ag x (by
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | (((h' | h') | h') | h')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl h')))
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop h'))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))))))
  have ht2_ag : ∀ x ∈ cin0 :: (u ++ t ++ hold ++ z6), t2.basis x = f3.basis x := fun x hx => by
    by_cases hxd : x ∈ t.drop 6
    · exact ht2_c.2.1 x hxd
    · by_cases hxh : x ∈ (hold.drop (2 * w)).take (w + 5)
      · rw [ht2_c.2.2.1 x hxh, hf3_h x hxh]
      · have hwn : x ∉ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5) := by simp [hxd, hxh]
        rw [ht2_c.2.2.2 x hwn, ht1_ag x hx, hf4_c.2.1 x hwn]
  set t3 := run (notRegister ((t.drop 6).take (w + 5))) m3 t2
  have ht3_c := notRegister_correct ((t.drop 6).take (w + 5)) hnd_not t2 m3; change t3 = _ at ht3_c
  have ht3_ag : ∀ x ∈ cin0 :: (u ++ t ++ hold ++ z6), t3.basis x = f2.basis x := fun x hx => by
    have ha := ht2_ag x hx; rw [hf3_c] at ha
    rw [ht3_c]; dsimp only
    by_cases hxm : x ∈ (t.drop 6).take (w + 5) <;> simp [hxm] at ha ⊢ <;> simp [ha]
  set t4 := run (subKept (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0) m4 t3
  have ht4_c := subKept_roundtrip (u ++ z6.take 1) ((t.drop 10).take (w + 1)) ((hold.drop w).take w) cin0 hnd_a2
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) f1 t3 m4 (fun x hx => hf1_h x (List.mem_of_mem_take hx))
    (fun x hx => ht3_ag x (by
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | (((h' | h') | h') | h')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl h')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))))))
  have ht4_ag : ∀ x ∈ cin0 :: (u ++ t ++ hold ++ z6), t4.basis x = f1.basis x := fun x hx => by
    by_cases hxd : x ∈ (t.drop 10).take (w + 1)
    · exact ht4_c.2.1 x hxd
    · by_cases hxh : x ∈ (hold.drop w).take w
      · rw [ht4_c.2.2.1 x hxh, hf1_h x (List.mem_of_mem_take hxh)]
      · have hwn : x ∉ (t.drop 10).take (w + 1) ++ (hold.drop w).take w := by simp [hxd, hxh]
        rw [ht4_c.2.2.2 x hwn, ht3_ag x hx, hf2_c.2.1 x hwn]
  set t5 := run (subKept (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0) m5 t4
  have ht5_c := subKept_roundtrip (u ++ z6.take 1) ((t.drop 4).take (w + 1)) (hold.take w) cin0 hnd_a1
    (by simp [hu, ht, hz]) (by simp [ht, hh]; omega) f0 t4 m5 (fun x hx => hf0_h x (List.mem_of_mem_take hx))
    (fun x hx => ht4_ag x (by
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | (((h' | h') | h') | h')
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (Or.inl h')))
      · exact Or.inr (Or.inr (List.mem_of_mem_take h'))
      · exact Or.inr (Or.inl (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h')))))
      · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h')))))
  have ht5_ag : ∀ x ∈ cin0 :: (u ++ t ++ hold ++ z6), t5.basis x = f0.basis x := fun x hx => by
    by_cases hxd : x ∈ (t.drop 4).take (w + 1)
    · exact ht5_c.2.1 x hxd
    · by_cases hxh : x ∈ hold.take w
      · rw [ht5_c.2.2.1 x hxh, hf0_h x (List.mem_of_mem_take hxh)]
      · have hwn : x ∉ (t.drop 4).take (w + 1) ++ hold.take w := by simp [hxd, hxh]
        rw [ht5_c.2.2.2 x hwn, ht4_ag x hx, hf1_c.2.1 x hwn]
  set t6 := run (copyRegister none u (t.take w)) m6 t5
  have ht6_c := copyRegister_correct none u (t.take w) (by simp [hu, ht]) hnd_cp (by simp) t5 m6
  have ht5_u : regValue u t5.basis = regValue u s0.basis := regValue_congr _ _ _ (fun x hx => by
    have hwn : x ∉ t.take w := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_cons, List.count_append] at this; omega
    rw [ht5_ag x (by simp [hx]), hf0_c.2.1 x hwn])
  have ht5_tw : regValue (t.take w) t5.basis = regValue u s0.basis := by
    have heq : regValue (t.take w) t5.basis = regValue (t.take w) f0.basis :=
      regValue_congr _ _ _ (fun x hx => ht5_ag x (by simp [List.mem_of_mem_take hx]))
    rw [heq, hf0_c.2.2, (regValue_zero (t.take w) s0.basis).mpr (fun x hx => ht0 x (List.mem_of_mem_take hx)), copyValue, Nat.zero_xor]
  refine ⟨ht6_c.1.trans (ht5_c.1.trans (ht4_c.1.trans (by rw [ht3_c]; exact ht2_c.1.trans (by rw [ht1_c])))),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxw : x ∈ t.take w
    · have hzero : regValue (t.take w) t6.basis = 0 := by
        rw [ht6_c.2.2, ht5_tw, ht5_u, copyValue, Nat.xor_self]
      exact (regValue_zero (t.take w) t6.basis).mp hzero x hxw
    · rw [ht6_c.2.1 x hxw, ht5_ag x (by simp [hx]), hf0_c.2.1 x hxw, ht0 x hx]
  · have hwn : x ∉ t.take w := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [List.count_cons, List.count_append] at this; omega
    rw [ht6_c.2.1 x hwn, ht5_ag x (by simp [hx]), hf0_h x hx]
  · have hwn_t : x ∉ t := fun hm => hx (List.mem_append_left _ hm)
    have hwn_h : x ∉ hold := fun hm => hx (List.mem_append_right _ hm)
    have hwn_tw : x ∉ t.take w := fun hm => hwn_t (List.mem_of_mem_take hm)
    have hwn_a1 : x ∉ (t.drop 4).take (w + 1) ++ hold.take w := fun hm => by
      rcases List.mem_append.mp hm with h' | h'
      · exact hwn_t (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact hwn_h (List.mem_of_mem_take h')
    have hwn_a2 : x ∉ (t.drop 10).take (w + 1) ++ (hold.drop w).take w := fun hm => by
      rcases List.mem_append.mp hm with h' | h'
      · exact hwn_t (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact hwn_h (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    have hwn_n : x ∉ (t.drop 6).take (w + 5) := fun hm => hwn_t (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    have hwn_a3 : x ∉ t.drop 6 ++ (hold.drop (2 * w)).take (w + 5) := fun hm => by
      rcases List.mem_append.mp hm with h' | h'
      · exact hwn_t (List.mem_of_mem_drop h')
      · exact hwn_h (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    rw [ht6_c.2.1 x hwn_tw, ht5_c.2.2.2 x hwn_a1, ht4_c.2.2.2 x hwn_a2, ht3_c]; simp only [hwn_n, ↓reduceIte]
    rw [ht2_c.2.2.2 x hwn_a3, ht1_c]; simp only [hwn_n, ↓reduceIte]

/-- Held-carry 33-bit computation of `(2 * lo31 - hi31) mod 2^33` into clean `out33`:
    `32` Toffolis forward, `0` reverse! `out33[0..31] = diff32`, `out33[32] = brw` with
    `diff32 - 2^32 * brw = 2 * lo31 - hi31`! -/
def subKeep2xFwd (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire) : Program :=
  copyRegister none lo31 ((out33.drop 1).take 31) ++
  notRegister out33 ++
  addKeep (hi31 ++ [z0, z1]) out33 hold32 cin0 ++
  notRegister out33

def subKeep2xRev (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire) : Program :=
  notRegister out33 ++
  subKept (hi31 ++ [z0, z1]) out33 hold32 cin0 ++
  notRegister out33 ++
  copyRegister none lo31 ((out33.drop 1).take 31)

theorem subKeep2xFwd_counts (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire)
    (hlo : lo31.length = 31) (hhi : hi31.length = 31) (ho : out33.length = 33) (hh : hold32.length = 32) :
    toffoliCount (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) = 32 ∧
    measurementCount (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) = 0 := by
  have hc := copyRegister_counts none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho])
  have hn := notRegister_counts out33
  have ha := addKeep_counts (hi31 ++ [z0, z1]) out33 hold32 cin0 (by simp [hhi, ho]) (by omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold subKeep2xFwd
  simp only [toffoliCount_append, measurementCount_append, hc.1, hc.2, hn.1, hn.2, ha.1, ha.2, hnone, Bool.false_eq_true, ↓reduceIte, ho]
  exact ⟨by decide, trivial⟩

theorem subKeep2xRev_counts (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire)
    (hlo : lo31.length = 31) (hhi : hi31.length = 31) (ho : out33.length = 33) (hh : hold32.length = 32) :
    toffoliCount (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) = 0 ∧
    measurementCount (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) = 32 := by
  have hc := copyRegister_counts none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho])
  have hn := notRegister_counts out33
  have hs := subKept_counts (hi31 ++ [z0, z1]) out33 hold32 cin0 (by simp [hhi, ho]) (by omega)
  have hnone : (none : Option Wire).isSome = false := rfl
  unfold subKeep2xRev
  simp only [toffoliCount_append, measurementCount_append, hc.1, hc.2, hn.1, hn.2, hs.1, hs.2, hnone, Bool.false_eq_true, ↓reduceIte, ho]
  exact ⟨trivial, by decide⟩

theorem subKeep2xFwd_props (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire)
    (hlo : lo31.length = 31) (hhi : hi31.length = 31) (ho : out33.length = 33) (hh : hold32.length = 32)
    (hnd : (cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32)).Nodup) :
    ECDSAAdd.wires (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) ⊆ (cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32)).toFinset ∧
    GatePhysical (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) ∧
    gateSlots (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) ≤ 400 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_cp : (lo31 ++ (out33.drop 1).take 31).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have h1 : List.count x ((out33.drop 1).take 31) ≤ List.count x out33 := by
      conv_rhs => rw [← List.take_append_drop 1 out33, ← List.take_append_drop 31 (out33.drop 1)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_ak : (cin0 :: ((hi31 ++ [z0, z1]) ++ out33 ++ hold32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    simp only [List.count_cons, List.count_append, List.count_nil] at hx ⊢; omega
  unfold subKeep2xFwd
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; simp only [wires_append, Finset.mem_union] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rw [copyRegister_wires none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho])] at h1
      have hne : lo31 ≠ [] := fun he => by simp [he] at hlo
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl h')))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))))))
    · rw [notRegister_wires, List.mem_toFinset] at h2; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
    · have hm := List.mem_toFinset.mp (addKeep_wires _ _ _ _ (by simp [hhi, ho]) (by omega) h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · rw [notRegister_wires, List.mem_toFinset] at h4; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨copyRegister_physical none _ _ hnd_cp (by simp), notRegister_physical _⟩,
      addKeep_physical _ _ _ _ hnd_ak (by simp [hhi, ho]) (by omega)⟩, notRegister_physical _⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, ho]
    have ha := addKeep_gateSlots_le (hi31 ++ [z0, z1]) out33 hold32 cin0 (by simp [hhi, ho]) (by omega)
    rw [ho] at ha; simp only [List.length_take, List.length_drop, hlo, ho]; omega

theorem subKeep2xRev_props (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire)
    (hlo : lo31.length = 31) (hhi : hi31.length = 31) (ho : out33.length = 33) (hh : hold32.length = 32)
    (hnd : (cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32)).Nodup) :
    ECDSAAdd.wires (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) ⊆ (cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32)).toFinset ∧
    GatePhysical (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) ∧
    gateSlots (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) ≤ 400 := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_cp : (lo31 ++ (out33.drop 1).take 31).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have h1 : List.count x ((out33.drop 1).take 31) ≤ List.count x out33 := by
      conv_rhs => rw [← List.take_append_drop 1 out33, ← List.take_append_drop 31 (out33.drop 1)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_ak : (cin0 :: ((hi31 ++ [z0, z1]) ++ out33 ++ hold32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    simp only [List.count_cons, List.count_append, List.count_nil] at hx ⊢; omega
  unfold subKeep2xRev
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; simp only [wires_append, Finset.mem_union] at hx
    rcases hx with ((h4 | h3) | h2) | h1
    · rw [notRegister_wires, List.mem_toFinset] at h4; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
    · have hm := List.mem_toFinset.mp (subKept_wires _ _ _ _ (by simp [hhi, ho]) (by omega) h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · rw [notRegister_wires, List.mem_toFinset] at h2; simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
    · rw [copyRegister_wires none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho])] at h1
      have hne : lo31 ≠ [] := fun he => by simp [he] at hlo
      simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h1 with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl h')))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))))))
  · simp only [gatePhysical_append]
    exact ⟨⟨⟨notRegister_physical _, subKept_physical _ _ _ _ hnd_ak (by simp [hhi, ho]) (by omega)⟩,
      notRegister_physical _⟩, copyRegister_physical none _ _ hnd_cp (by simp)⟩
  · simp only [gateSlots_append, copyRegister_gateSlots, notRegister_gateSlots, ho]
    have ha := subKept_gateSlots_le (hi31 ++ [z0, z1]) out33 hold32 cin0 (by simp [hhi, ho]) (by omega)
    rw [ho] at ha; simp only [List.length_take, List.length_drop, hlo, ho]; omega

theorem subKeep2xFwd_correct (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire)
    (hlo : lo31.length = 31) (hhi : hi31.length = 31) (ho : out33.length = 33) (hh : hold32.length = 32)
    (hnd : (cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32)).Nodup)
    (s : State) (m : List Bool)
    (ho0 : ∀ x ∈ out33, s.basis x = false) (hh0 : ∀ x ∈ hold32, s.basis x = false)
    (hz0 : s.basis z0 = false) (hz1 : s.basis z1 = false) (hcin : s.basis cin0 = false) :
    let out := run (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) m s
    out.phase = s.phase ∧
    (∀ x, x ∉ out33 ++ hold32 → out.basis x = s.basis x) ∧
    (regValue (out33.take 32) out.basis : Int) - (2 ^ 32 : Int) * ((out.basis (out33[32]'(by omega))).toNat : Int) =
      2 * (regValue lo31 s.basis : Int) - (regValue hi31 s.basis : Int) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_o : out33.Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have := hcnt x; simp only [List.count_cons, List.count_append] at this; omega
  have hnd_cp : (lo31 ++ (out33.drop 1).take 31).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have h1 : List.count x ((out33.drop 1).take 31) ≤ List.count x out33 := by
      conv_rhs => rw [← List.take_append_drop 1 out33, ← List.take_append_drop 31 (out33.drop 1)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_ak : (cin0 :: ((hi31 ++ [z0, z1]) ++ out33 ++ hold32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    simp only [List.count_cons, List.count_append, List.count_nil] at hx ⊢; omega
  have hlo_lt : regValue lo31 s.basis < 2 ^ 31 := hlo ▸ regValue_lt lo31 s.basis
  have hhi_lt : regValue hi31 s.basis < 2 ^ 31 := hhi ▸ regValue_lt hi31 s.basis
  unfold subKeep2xFwd; rw [run_append, run_append, run_append]
  generalize (((m.take _).take _).take _) = m0
  generalize (((m.take _).take _).drop _) = m1
  generalize ((m.take _).drop _) = m2
  generalize (m.drop _) = m3
  set s0 := run (copyRegister none lo31 ((out33.drop 1).take 31)) m0 s
  have h0 := copyRegister_correct none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho]) hnd_cp (by simp) s m0
  have hf0 : ∀ x, x ∉ out33 → s0.basis x = s.basis x := fun x hx =>
    h0.2.1 x (fun hm => hx (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
  have hs0_o : regValue out33 s0.basis = 2 * regValue lo31 s.basis := by
    have hsp : out33 = out33.take 1 ++ (out33.drop 1).take 31 ++ out33.drop 32 := by
      have h1' : out33.drop 1 = (out33.drop 1).take 31 ++ out33.drop 32 := by
        simpa [List.drop_drop] using (List.take_append_drop 31 (out33.drop 1)).symm
      rw [List.append_assoc, ← h1', List.take_append_drop]
    have hnd_sp := List.nodup_iff_count.mp (hsp ▸ hnd_o)
    have htk0 : regValue (out33.take 1) s0.basis = 0 := (regValue_zero _ _).mpr (fun x hx => by
      have hwn : x ∉ (out33.drop 1).take 31 := fun hm => by
        have hc := hnd_sp x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at hc; omega
      exact (h0.2.1 x hwn).trans (ho0 x (List.mem_of_mem_take hx)))
    have hdr0 : regValue (out33.drop 32) s0.basis = 0 := (regValue_zero _ _).mpr (fun x hx => by
      have hwn : x ∉ (out33.drop 1).take 31 := fun hm => by
        have hc := hnd_sp x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at hc; omega
      exact (h0.2.1 x hwn).trans (ho0 x (List.mem_of_mem_drop hx)))
    conv_lhs => rw [hsp]
    rw [regValue_append, regValue_append, htk0, hdr0, h0.2.2,
      (regValue_zero _ _).mpr (fun x hx => ho0 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))),
      copyValue, Nat.zero_xor, show (out33.take 1).length = 1 by simp [ho]]
    ring
  set s1 := run (notRegister out33) m1 s0
  have h1 := notRegister_correct out33 hnd_o s0 m1; change s1 = _ at h1
  have hs1_o : regValue out33 s1.basis = 2 ^ 33 - 1 - 2 * regValue lo31 s.basis := by
    have hcomp : regValue out33 s1.basis = regValue out33 (fun x => !s0.basis x) :=
      regValue_congr _ _ _ (fun x hx => by rw [h1]; simp [hx])
    rw [hcomp, regValue_complement, hs0_o, ho]
  have hs1_out : ∀ x, x ∉ out33 → s1.basis x = s.basis x := fun x hx => by
    rw [h1]; simp [hx, hf0 x hx]
  have hs1_hi : regValue (hi31 ++ [z0, z1]) s1.basis = regValue hi31 s.basis := by
    have hh_eq : regValue hi31 s1.basis = regValue hi31 s.basis := regValue_congr _ _ _ (fun x hx => hs1_out x (fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at this; omega))
    have hz0' : s1.basis z0 = false := (hs1_out z0 (fun hm => by
      have := hcnt z0; have p := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hz0
    have hz1' : s1.basis z1 = false := (hs1_out z1 (fun hm => by
      have := hcnt z1; have p := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hz1
    rw [regValue_append, hh_eq, show regValue [z0, z1] s1.basis = 0 by simp [regValue, hz0', hz1'], Nat.mul_zero, Nat.add_zero]
  have hs1_cin : s1.basis cin0 = false := (hs1_out cin0 (fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hcin
  have hs1_hh : ∀ x ∈ hold32, s1.basis x = false := fun x hx => (hs1_out x (fun hm => by
    have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega)).trans (hh0 x hx)
  set s2 := run (addKeep (hi31 ++ [z0, z1]) out33 hold32 cin0) m2 s1
  have h2 := addKeep_correct (hi31 ++ [z0, z1]) out33 hold32 cin0 hnd_ak (by simp [hhi, ho]) (by omega) s1 m2 hs1_hh
  set s3 := run (notRegister out33) m3 s2
  have h3 := notRegister_correct out33 hnd_o s2 m3; change s3 = _ at h3
  refine ⟨(by rw [h3]; exact h2.1.trans (by rw [h1]; exact h0.1)), fun x hx => ?_, ?_⟩
  · have hwn_o : x ∉ out33 := fun hm => hx (List.mem_append_left _ hm)
    rw [h3]; simp only [hwn_o, ↓reduceIte]; exact (h2.2.1 x hx).trans (hs1_out x hwn_o)
  · have hsp32 : out33 = out33.take 32 ++ [out33[32]'(by omega)] := by
      have h1' := (List.take_append_drop 32 out33).symm
      have h2' : out33.drop 32 = [out33[32]'(by omega)] := by
        have hcons := List.drop_eq_getElem_cons (l := out33) (i := 32) (by omega)
        have hnil : out33.drop 33 = [] := List.drop_eq_nil_of_le (by omega)
        simpa [hnil] using hcons
      rwa [h2'] at h1'
    have hcomp3 : regValue out33 s3.basis = 2 ^ 33 - 1 - regValue out33 s2.basis := by
      have hc : regValue out33 s3.basis = regValue out33 (fun x => !s2.basis x) :=
        regValue_congr _ _ _ (fun x hx => by rw [h3]; simp [hx])
      rw [hc, regValue_complement, ho]
    have hs3_val : regValue out33 s3.basis =
        regValue (out33.take 32) s3.basis + 2 ^ 32 * (s3.basis (out33[32]'(by omega))).toNat := by
      conv_lhs => rw [hsp32]
      rw [regValue_append, show (out33.take 32).length = 32 by simp [ho]]
      cases hb : s3.basis (out33[32]'(by omega)) <;> simp [regValue, hb]
    have h2v : regValue out33 s2.basis = (regValue hi31 s.basis + (2 ^ 33 - 1 - 2 * regValue lo31 s.basis)) % 2 ^ 33 := by
      rw [h2.2.2, hs1_hi, hs1_o, hs1_cin, Bool.toNat_false, Nat.add_zero, ho]
    have hlt32 : regValue (out33.take 32) s3.basis < 2 ^ 32 := by
      have := regValue_lt (out33.take 32) s3.basis; simpa [ho] using this
    by_cases hge : regValue hi31 s.basis ≤ 2 * regValue lo31 s.basis
    · have hmod : (regValue hi31 s.basis + (2 ^ 33 - 1 - 2 * regValue lo31 s.basis)) % 2 ^ 33 =
          2 ^ 33 - 1 - (2 * regValue lo31 s.basis - regValue hi31 s.basis) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod] at h2v; rw [h2v] at hcomp3
      have hb0 : (s3.basis (out33[32]'(by omega))).toNat = 0 := by omega
      omega
    · have hmod : (regValue hi31 s.basis + (2 ^ 33 - 1 - 2 * regValue lo31 s.basis)) % 2 ^ 33 =
          regValue hi31 s.basis - 2 * regValue lo31 s.basis - 1 := by
        have hrew : regValue hi31 s.basis + (2 ^ 33 - 1 - 2 * regValue lo31 s.basis) =
            (regValue hi31 s.basis - 2 * regValue lo31 s.basis - 1) + 2 ^ 33 := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h2v; rw [h2v] at hcomp3
      have hb1 : (s3.basis (out33[32]'(by omega))).toNat = 1 := by
        cases hbb : s3.basis (out33[32]'(by omega))
        · simp [hbb] at hs3_val; omega
        · rfl
      omega

theorem subKeep2xRev_roundtrip (lo31 hi31 out33 hold32 : List Wire) (z0 z1 cin0 : Wire)
    (hlo : lo31.length = 31) (hhi : hi31.length = 31) (ho : out33.length = 33) (hh : hold32.length = 32)
    (hnd : (cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32)).Nodup)
    (s0 s1 : State) (m : List Bool)
    (ho0 : ∀ x ∈ out33, s0.basis x = false) (hh0 : ∀ x ∈ hold32, s0.basis x = false)
    (hagree : ∀ x ∈ cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32),
      s1.basis x = (run (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) [] s0).basis x) :
    (run (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) m s1).phase = s1.phase ∧
    (∀ x ∈ out33, (run (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) m s1).basis x = false) ∧
    (∀ x ∈ hold32, (run (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) m s1).basis x = false) ∧
    (∀ x, x ∉ out33 ++ hold32 → (run (subKeep2xRev lo31 hi31 out33 hold32 z0 z1 cin0) m s1).basis x = s1.basis x) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_o : out33.Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have := hcnt x; simp only [List.count_cons, List.count_append] at this; omega
  have hnd_cp : (lo31 ++ (out33.drop 1).take 31).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    have h1 : List.count x ((out33.drop 1).take 31) ≤ List.count x out33 := by
      conv_rhs => rw [← List.take_append_drop 1 out33, ← List.take_append_drop 31 (out33.drop 1)]
      simp only [List.count_append]; omega
    simp only [List.count_cons, List.count_append] at hx ⊢; omega
  have hnd_ak : (cin0 :: ((hi31 ++ [z0, z1]) ++ out33 ++ hold32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro x; have hx := hcnt x
    simp only [List.count_cons, List.count_append, List.count_nil] at hx ⊢; omega
  set f0 := run (copyRegister none lo31 ((out33.drop 1).take 31)) [] s0
  have hf0_c := copyRegister_correct none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho]) hnd_cp (by simp) s0 []
  set f1 := run (notRegister out33) [] f0
  have hf1_c := notRegister_correct out33 hnd_o f0 []; change f1 = _ at hf1_c
  have hf1_h : ∀ x ∈ hold32, f1.basis x = false := fun x hx => by
    have hwn_o : x ∉ out33 := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_cons, List.count_append] at this; omega
    rw [hf1_c]; simp only [hwn_o, ↓reduceIte]
    exact (hf0_c.2.1 x (fun hm => hwn_o (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hh0 x hx)
  set f2 := run (addKeep (hi31 ++ [z0, z1]) out33 hold32 cin0) [] f1
  have hf2_c := addKeep_correct (hi31 ++ [z0, z1]) out33 hold32 cin0 hnd_ak (by simp [hhi, ho]) (by omega) f1 [] hf1_h
  have hfwd_eq : run (subKeep2xFwd lo31 hi31 out33 hold32 z0 z1 cin0) [] s0 = run (notRegister out33) [] f2 := by
    simp only [subKeep2xFwd, run_append, List.take_nil, List.drop_nil]; rfl
  have hf3_c := notRegister_correct out33 hnd_o f2 []
  unfold subKeep2xRev; rw [run_append, run_append, run_append]
  generalize (((m.take _).take _).take _) = m1
  generalize (((m.take _).take _).drop _) = m2
  generalize ((m.take _).drop _) = m3
  generalize (m.drop _) = m4
  set t1 := run (notRegister out33) m1 s1
  have ht1_c := notRegister_correct out33 hnd_o s1 m1; change t1 = _ at ht1_c
  have ht1_ag : ∀ x ∈ cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32), t1.basis x = f2.basis x := fun x hx => by
    have ha := hagree x hx; rw [hfwd_eq, hf3_c] at ha
    rw [ht1_c]; dsimp only; by_cases hxm : x ∈ out33 <;> simp [hxm] at ha ⊢ <;> simp [ha]
  set t2 := run (subKept (hi31 ++ [z0, z1]) out33 hold32 cin0) m2 t1
  have ht2_c := subKept_roundtrip (hi31 ++ [z0, z1]) out33 hold32 cin0 hnd_ak (by simp [hhi, ho]) (by omega) f1 t1 m2 hf1_h
    (fun x hx => ht1_ag x (by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto))
  have ht2_ag : ∀ x ∈ cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32), t2.basis x = f1.basis x := fun x hx => by
    by_cases hxo : x ∈ out33
    · exact ht2_c.2.1 x hxo
    · by_cases hxh : x ∈ hold32
      · rw [ht2_c.2.2.1 x hxh, hf1_h x hxh]
      · have hwn : x ∉ out33 ++ hold32 := by simp [hxo, hxh]
        rw [ht2_c.2.2.2 x hwn, ht1_ag x hx, hf2_c.2.1 x hwn]
  set t3 := run (notRegister out33) m3 t2
  have ht3_c := notRegister_correct out33 hnd_o t2 m3; change t3 = _ at ht3_c
  have ht3_ag : ∀ x ∈ cin0 :: z0 :: z1 :: (lo31 ++ hi31 ++ out33 ++ hold32), t3.basis x = f0.basis x := fun x hx => by
    have ha := ht2_ag x hx; rw [hf1_c] at ha
    rw [ht3_c]; dsimp only; by_cases hxm : x ∈ out33 <;> simp [hxm] at ha ⊢ <;> simp [ha]
  set t4 := run (copyRegister none lo31 ((out33.drop 1).take 31)) m4 t3
  have ht4_c := copyRegister_correct none lo31 ((out33.drop 1).take 31) (by simp [hlo, ho]) hnd_cp (by simp) t3 m4
  have ht3_lo : regValue lo31 t3.basis = regValue lo31 s0.basis := regValue_congr _ _ _ (fun x hx => by
    have hwn : x ∉ (out33.drop 1).take 31 := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      simp only [List.count_cons, List.count_append] at this; omega
    rw [ht3_ag x (by simp [hx]), hf0_c.2.1 x hwn])
  have ht3_sl : regValue ((out33.drop 1).take 31) t3.basis = regValue lo31 s0.basis := by
    have heq : regValue ((out33.drop 1).take 31) t3.basis = regValue ((out33.drop 1).take 31) f0.basis :=
      regValue_congr _ _ _ (fun x hx => ht3_ag x (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hx)]))
    rw [heq, hf0_c.2.2, (regValue_zero _ _).mpr (fun x hx => ho0 x (List.mem_of_mem_drop (List.mem_of_mem_take hx))), copyValue, Nat.zero_xor]
  refine ⟨ht4_c.1.trans (by rw [ht3_c]; exact ht2_c.1.trans (by rw [ht1_c])), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxs : x ∈ (out33.drop 1).take 31
    · have hzero : regValue ((out33.drop 1).take 31) t4.basis = 0 := by
        rw [ht4_c.2.2, ht3_sl, ht3_lo, copyValue, Nat.xor_self]
      exact (regValue_zero _ _).mp hzero x hxs
    · rw [ht4_c.2.1 x hxs, ht3_ag x (by simp [hx]), hf0_c.2.1 x hxs, ho0 x hx]
  · have hwn : x ∉ (out33.drop 1).take 31 := fun hm => by
      have := hcnt x; have p1 := List.count_pos_iff.mpr hx; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      simp only [List.count_cons, List.count_append] at this; omega
    rw [ht4_c.2.1 x hwn, ht3_ag x (by simp [hx]), hf0_c.2.1 x hwn, hh0 x hx]
  · have hwn_o : x ∉ out33 := fun hm => hx (List.mem_append_left _ hm)
    have hwn_s : x ∉ (out33.drop 1).take 31 := fun hm => hwn_o (List.mem_of_mem_drop (List.mem_of_mem_take hm))
    rw [ht4_c.2.1 x hwn_s, ht3_c]; simp only [hwn_o, ↓reduceIte]
    rw [ht2_c.2.2.2 x hx, ht1_c]; simp only [hwn_o, ↓reduceIte]

/-- Extra carry-bit mode for 32-bit wrapped fold at bit offset `224` (`2^256 ≡ secpC mod p`). -/
inductive WrapExtra where
  | none
  | same (ebit : Wire)
  | opp (ebit : Wire)

def WrapExtra.toList : WrapExtra → List Wire
  | .none => []
  | .same e => [e]
  | .opp e => [e]

def WrapExtra.wc : WrapExtra → Nat
  | .same _ => 34
  | _ => 33

def WrapExtra.andTof : WrapExtra → Nat
  | .same _ => 1
  | _ => 0

def WrapExtra.val (ex : WrapExtra) (b : BasisState) : Int :=
  match ex with
  | .none => 0
  | .same e => ((b e).toNat : Int)
  | .opp e => -((b e).toNat : Int)

/-- Unified 32-bit wrapped fold at `off = 224` using `2^256 ≡ secpC (mod p)`.
    Adds or subtracts `2^224 * src + 2^256 * ex.val` into `view` (mod `p`) cleanly,
    erasing `cout` via exact 32-bit `compareLt`!
    Requires `71 + 2 * g ≤ scratch.length` (`125` wires at `g = 27`).
    Costs `96 + g` Tof for `.none`/`.opp` and `98 + g` Tof for `.same` (`measurementCount = toffoliCount`). -/
def foldWrapped32 (isAdd : Bool) (ex : WrapExtra) (g : Nat) (src view scratch : List Wire) : Program :=
  let wc := ex.wc
  let cout := scratch.getD 0 0
  let z0 := scratch.getD 1 0
  let cin0 := scratch.getD 2 0
  let s1 := scratch.getD 3 0
  let tmp := (scratch.drop 4).take (wc + g)
  let car := (scratch.drop (4 + wc + g)).take (wc + g - 1)
  let car32 := car.take 32
  let step1 :=
    if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
    else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
  let step2 :=
    match ex with
    | .none =>
      if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
      else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC
    | .opp e =>
      [CX e cout] ++
      maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
      (if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
       else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC) ++
      maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
      [CX e cout]
    | .same e =>
      majority cout e z0 s1 ++
      [CX e cout] ++
      maskedConstant cout tmp secpC ++
      maskedConstant s1 tmp (2 * secpC) ++
      (if isAdd then addInPlace tmp (view.take (34 + g)) car cin0
       else subInPlace tmp (view.take (34 + g)) car cin0) ++
      maskedConstant s1 tmp (2 * secpC) ++
      maskedConstant cout tmp secpC ++
      [CX e cout] ++
      eraseCarry cout e z0 s1
  let step3 :=
    if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
    else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)
  step1 ++ step2 ++ step3

/-- Good-view predicate for `foldWrapped32`: guarantees no carry out of `view.take (wc + g)` and `V_out < p`. -/
def GoodFoldWrapped32 (isAdd : Bool) (wc g d : Nat) (eVal : Int) (V : Nat) : Prop :=
  let V_hi := V / 2 ^ 224
  let V_lo := V % 2 ^ 224
  let cout : Int := if isAdd then (if V_hi + d < 2 ^ 32 then 0 else 1) else (if d ≤ V_hi then 0 else 1)
  let V_hi' : Nat := if isAdd then (V_hi + d) % 2 ^ 32 else (V_hi + 2 ^ 32 - d) % 2 ^ 32
  let k : Int := (if isAdd then 1 else -1) * (cout + eVal)
  let delta : Int := k * (secpC : Int)
  let sl : Int := ((V_lo % 2 ^ (wc + g) : Nat) : Int)
  0 ≤ sl + delta ∧ sl + delta < (2 ^ (wc + g) : Int) ∧
  (V_lo : Int) + delta + (2 ^ 224 : Int) * (V_hi' : Int) < (ECDSAAdd.p : Int)

theorem foldWrapped32_counts (isAdd : Bool) (ex : WrapExtra) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (src view scratch : List Wire) (hs : src.length = 32) (hv : view.length = 256)
    (hsc : 71 + 2 * g ≤ scratch.length) :
    toffoliCount (foldWrapped32 isAdd ex g src view scratch) = 63 + ex.andTof + ex.wc + g ∧
    measurementCount (foldWrapped32 isAdd ex g src view scratch) = 63 + ex.andTof + ex.wc + g := by
  set wc := ex.wc
  set cout := scratch.getD 0 0
  set z0 := scratch.getD 1 0
  set cin0 := scratch.getD 2 0
  set s1 := scratch.getD 3 0
  set tmp := (scratch.drop 4).take (wc + g)
  set car := (scratch.drop (4 + wc + g)).take (wc + g - 1)
  set car32 := car.take 32
  have hwc : wc = 33 ∨ wc = 34 := by cases ex <;> simp [wc, WrapExtra.wc]
  have htmp : tmp.length = wc + g := by simp [tmp]; omega
  have hcar : car.length = wc + g - 1 := by simp [car]; omega
  have hcar32 : car32.length = 32 := by simp [car32, hcar]; omega
  have hs1a := addInPlace_counts (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0 (by simp [hs, hv]) (by simp [hv, hcar32])
  have hs1s := subInPlace_counts (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0 (by simp [hs, hv]) (by simp [hv, hcar32])
  have hcmp := compareLt_counts none (view.drop 224) src car32 cin0 cout (by simp [hs, hv]) (by simp [hs, hcar32])
  have hnot := notRegister_counts (view.drop 224)
  have hnone : (none : Option Wire).isSome = false := rfl
  have hstep1 : toffoliCount (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) = 32 ∧
      measurementCount (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) = 32 := by
    cases isAdd <;> simp [hs1a, hs1s, hv]
  have hstep3 : toffoliCount (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
      else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) = 32 ∧
      measurementCount (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
      else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) = 32 := by
    cases isAdd <;> simp [toffoliCount_append, measurementCount_append, hcmp.1, hcmp.2.1, hnot.1, hnot.2, hnone, hs]
  have hfw_prog : foldWrapped32 isAdd ex g src view scratch =
      (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
       else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) ++
      (match ex with
       | .none => if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
                  else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC
       | .opp e =>
         [CX e cout] ++
         maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
         (if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
          else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC) ++
         maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
         [CX e cout]
       | .same e =>
         majority cout e z0 s1 ++
         [CX e cout] ++
         maskedConstant cout tmp secpC ++
         maskedConstant s1 tmp (2 * secpC) ++
         (if isAdd then addInPlace tmp (view.take (34 + g)) car cin0
          else subInPlace tmp (view.take (34 + g)) car cin0) ++
         maskedConstant s1 tmp (2 * secpC) ++
         maskedConstant cout tmp secpC ++
         [CX e cout] ++
         eraseCarry cout e z0 s1) ++
      (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
       else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) := by cases ex <;> rfl
  rw [hfw_prog, toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append, hstep1.1, hstep1.2, hstep3.1, hstep3.2]
  cases ex with
  | none =>
    have hmc := maskedConstant_counts cout tmp secpC
    have ha := addInPlace_counts tmp (view.take (33 + g)) car cin0 (by simp [htmp, wc, WrapExtra.wc, hv]; omega) (by simp [hcar, wc, WrapExtra.wc, hv]; omega)
    have hsb := subInPlace_counts tmp (view.take (33 + g)) car cin0 (by simp [htmp, wc, WrapExtra.wc, hv]; omega) (by simp [hcar, wc, WrapExtra.wc, hv]; omega)
    cases isAdd <;> simp only [maskedAddConst, maskedSubConst, toffoliCount_append, measurementCount_append,
      hmc.1, hmc.2, ha.1, ha.2, hsb.1, hsb.2, htmp, wc, List.length_take, hv, WrapExtra.andTof, WrapExtra.wc, Bool.false_eq_true, ↓reduceIte] <;> omega
  | opp e =>
    have hmc1 := maskedConstant_counts e (view.take (33 + g)) (2 ^ (33 + g) - 1)
    have hmc2 := maskedConstant_counts cout tmp secpC
    have ha := addInPlace_counts tmp (view.take (33 + g)) car cin0 (by simp [htmp, wc, WrapExtra.wc, hv]; omega) (by simp [hcar, wc, WrapExtra.wc, hv]; omega)
    have hsb := subInPlace_counts tmp (view.take (33 + g)) car cin0 (by simp [htmp, wc, WrapExtra.wc, hv]; omega) (by simp [hcar, wc, WrapExtra.wc, hv]; omega)
    have hcx1 : toffoliCount [CX e cout] = 0 := rfl
    have hcx2 : measurementCount [CX e cout] = 0 := rfl
    cases isAdd <;> simp only [maskedAddConst, maskedSubConst, toffoliCount_append, measurementCount_append,
      hmc1.1, hmc1.2, hmc2.1, hmc2.2, ha.1, ha.2, hsb.1, hsb.2, hcx1, hcx2, htmp, wc, List.length_take, hv, WrapExtra.andTof, WrapExtra.wc, Bool.false_eq_true, ↓reduceIte] <;> omega
  | same e =>
    have hmc1 := maskedConstant_counts cout tmp secpC
    have hmc2 := maskedConstant_counts s1 tmp (2 * secpC)
    have ha := addInPlace_counts tmp (view.take (34 + g)) car cin0 (by simp [htmp, wc, WrapExtra.wc, hv]; omega) (by simp [hcar, wc, WrapExtra.wc, hv]; omega)
    have hsb := subInPlace_counts tmp (view.take (34 + g)) car cin0 (by simp [htmp, wc, WrapExtra.wc, hv]; omega) (by simp [hcar, wc, WrapExtra.wc, hv]; omega)
    have hm1 : toffoliCount (majority cout e z0 s1) = 1 := rfl
    have hm2 : measurementCount (majority cout e z0 s1) = 0 := rfl
    have he1 : toffoliCount (eraseCarry cout e z0 s1) = 0 := rfl
    have he2 : measurementCount (eraseCarry cout e z0 s1) = 1 := rfl
    have hcx1 : toffoliCount [CX e cout] = 0 := rfl
    have hcx2 : measurementCount [CX e cout] = 0 := rfl
    cases isAdd <;> simp only [toffoliCount_append, measurementCount_append, hmc1.1, hmc1.2, hmc2.1, hmc2.2,
      ha.1, ha.2, hsb.1, hsb.2, hm1, hm2, he1, he2, hcx1, hcx2, htmp, wc, List.length_take, hv, WrapExtra.andTof, WrapExtra.wc, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem foldWrapped32_props (isAdd : Bool) (ex : WrapExtra) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (src view scratch : List Wire) (hs : src.length = 32) (hv : view.length = 256)
    (hsc : 71 + 2 * g ≤ scratch.length) (hnd : (ex.toList ++ src ++ view ++ scratch).Nodup) :
    ECDSAAdd.wires (foldWrapped32 isAdd ex g src view scratch) ⊆ (ex.toList ++ src ++ view ++ scratch).toFinset ∧
    GatePhysical (foldWrapped32 isAdd ex g src view scratch) ∧
    gateSlots (foldWrapped32 isAdd ex g src view scratch) ≤ 2600 + 20 * g := by
  set wc := ex.wc
  set cout := scratch.getD 0 0
  set z0 := scratch.getD 1 0
  set cin0 := scratch.getD 2 0
  set s1 := scratch.getD 3 0
  set tmp := (scratch.drop 4).take (wc + g)
  set car := (scratch.drop (4 + wc + g)).take (wc + g - 1)
  set car32 := car.take 32
  have hwc : wc = 33 ∨ wc = 34 := by cases ex <;> simp [wc, WrapExtra.wc]
  have hcout_eq : cout = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_eq : z0 = scratch[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_eq : cin0 = scratch[2]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hs1_eq : s1 = scratch[3]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp : scratch = [cout, z0, cin0, s1] ++ tmp ++ car ++ scratch.drop (3 + 2 * (wc + g)) := by
    have h0 := List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := scratch) (i := 1) (by omega)
    have h2 := List.drop_eq_getElem_cons (l := scratch) (i := 2) (by omega)
    have h3 := List.drop_eq_getElem_cons (l := scratch) (i := 3) (by omega)
    have h4 : scratch.drop 4 = tmp ++ scratch.drop (4 + wc + g) := by
      simpa [tmp, List.drop_drop, show 4 + (wc + g) = 4 + wc + g by omega] using (List.take_append_drop (wc + g) (scratch.drop 4)).symm
    have h5 : scratch.drop (4 + wc + g) = car ++ scratch.drop (3 + 2 * (wc + g)) := by
      simpa [car, List.drop_drop, show 4 + wc + g + (wc + g - 1) = 3 + 2 * (wc + g) by omega] using
        (List.take_append_drop (wc + g - 1) (scratch.drop (4 + wc + g))).symm
    rw [← hcout_eq] at h0; rw [← hz0_eq] at h1; rw [← hcin_eq] at h2; rw [← hs1_eq] at h3
    simp only [List.drop_zero] at h0
    conv_lhs => rw [h0, h1, h2, h3, h4, h5]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hcnt := List.nodup_iff_count.mp (hsc_sp ▸ hnd)
  have hmem_sc : ∀ u ∈ [cout, z0, cin0, s1] ++ tmp ++ car, u ∈ scratch := fun u hu => by
    rw [hsc_sp]; simp only [List.mem_append] at hu ⊢; tauto
  have hnd_s1 : (cin0 :: ((src ++ [z0]) ++ (view.drop 224 ++ [cout]) ++ car32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hv1 : List.count u (view.drop 224) ≤ List.count u view := by
      conv_rhs => rw [← List.take_append_drop 224 view]
      rw [List.count_append]; omega
    have hc1 : List.count u car32 ≤ List.count u car := by
      conv_rhs => rw [← List.take_append_drop 32 car]
      rw [List.count_append]; dsimp only [car32]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_s2 : (cin0 :: (tmp ++ view.take (wc + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hv1 : List.count u (view.take (wc + g)) ≤ List.count u view := by
      conv_rhs => rw [← List.take_append_drop (wc + g) view]
      rw [List.count_append]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_cmp : (cout :: cin0 :: (view.drop 224 ++ src ++ car32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hv1 : List.count u (view.drop 224) ≤ List.count u view := by
      conv_rhs => rw [← List.take_append_drop 224 view]
      rw [List.count_append]; omega
    have hc1 : List.count u car32 ≤ List.count u car := by
      conv_rhs => rw [← List.take_append_drop 32 car]
      rw [List.count_append]; dsimp only [car32]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hcout_not_tmp : cout ∉ tmp := fun hm => by
    have := hcnt cout; have p := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
  have hs1_not_tmp : s1 ∉ tmp := fun hm => by
    have := hcnt s1; have p := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcar32_len : car32.length = 32 := by simp [car32, car]; omega
  have htmp_len : tmp.length = wc + g := by simp [tmp]; omega
  have hcar_len : car.length = wc + g - 1 := by simp [car]; omega
  have hstep1_w : ECDSAAdd.wires (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) ⊆ (ex.toList ++ src ++ view ++ scratch).toFinset := by
    intro u hu
    have hsub : u ∈ (cin0 :: ((src ++ [z0]) ++ (view.drop 224 ++ [cout]) ++ car32)).toFinset := by
      cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu
      · rwa [subInPlace_wires _ _ _ _ (by simp [hs, hv]) (by simp [hv, hcar32_len])] at hu
      · rwa [addInPlace_wires _ _ _ _ (by simp [hs, hv]) (by simp [hv, hcar32_len])] at hu
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hsub
    simp only [List.mem_toFinset, List.mem_append]
    rcases hsub with rfl | ((((h' | rfl) | (h' | rfl)) | h'))
    · exact Or.inr (hmem_sc _ (by simp))
    · exact Or.inl (Or.inl (Or.inr h'))
    · exact Or.inr (hmem_sc _ (by simp))
    · exact Or.inl (Or.inr (List.mem_of_mem_drop h'))
    · exact Or.inr (hmem_sc _ (by simp))
    · exact Or.inr (hmem_sc _ (by simp [List.mem_of_mem_take h']))
  have hstep1_p : GatePhysical (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) := by
    cases isAdd
    · exact subInPlace_physical _ _ _ _ hnd_s1
    · exact addInPlace_physical _ _ _ _ hnd_s1
  have hstep1_sl : gateSlots (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) ≤ 600 := by
    cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h := subInPlace_gateSlots_le (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      simp only [List.length_append, List.length_drop, List.length_singleton, hs, hv, hcar32_len] at h; omega
    · have h := addInPlace_gateSlots_le (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
      simp only [List.length_append, List.length_drop, List.length_singleton, hs, hv, hcar32_len] at h; omega
  have hstep3_w : ECDSAAdd.wires (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
      else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) ⊆
      (ex.toList ++ src ++ view ++ scratch).toFinset := by
    intro u hu
    have hcm : ∀ v ∈ ECDSAAdd.wires (compareLt none (view.drop 224) src car32 cin0 cout), v ∈ (ex.toList ++ src ++ view ++ scratch).toFinset := fun v hv' => by
      rw [(compareLt_wires none (view.drop 224) src car32 cin0 cout (by simp [hs, hv]) (by simp [hs, hcar32_len])).1,
        Option.toList_none, List.nil_append, List.mem_toFinset] at hv'
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hv' ⊢
      rcases hv' with rfl | rfl | ((h' | h') | h')
      · exact Or.inr (hmem_sc _ (by simp))
      · exact Or.inr (hmem_sc _ (by simp))
      · exact Or.inl (Or.inr (List.mem_of_mem_drop h'))
      · exact Or.inl (Or.inl (Or.inr h'))
      · exact Or.inr (hmem_sc _ (by simp [List.mem_of_mem_take h']))
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte, wires_append, Finset.mem_union] at hu
      rcases hu with (h1 | h2) | h3
      · rw [notRegister_wires, List.mem_toFinset] at h1
        exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop h1)))
      · exact hcm u h2
      · rw [notRegister_wires, List.mem_toFinset] at h3
        exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop h3)))
    · exact hcm u hu
  have hstep3_p : GatePhysical (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
      else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) := by
    have hp := compareLt_physical none (view.drop 224) src car32 cin0 cout hnd_cmp (by simp)
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte, gatePhysical_append]
      exact ⟨⟨notRegister_physical _, hp⟩, notRegister_physical _⟩
    · exact hp
  have hstep3_sl : gateSlots (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
      else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) ≤ 1100 := by
    have hc := compareLt_gateSlots_le none (view.drop 224) src car32 cin0 cout
    simp only [List.length_drop, hs, hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte, gateSlots_append, notRegister_gateSlots, List.length_drop, hv]; omega
    · simp only [↓reduceIte]; omega
  have haddsub_w : ECDSAAdd.wires (if isAdd then addInPlace tmp (view.take (wc + g)) car cin0
      else subInPlace tmp (view.take (wc + g)) car cin0) ⊆ (ex.toList ++ src ++ view ++ scratch).toFinset := by
    intro u hu
    have hsub : u ∈ (cin0 :: (tmp ++ view.take (wc + g) ++ car)).toFinset := by
      cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu
      · rwa [subInPlace_wires _ _ _ _ (by simp [htmp_len, hv]; omega) (by simp [hcar_len, hv]; omega)] at hu
      · rwa [addInPlace_wires _ _ _ _ (by simp [htmp_len, hv]; omega) (by simp [hcar_len, hv]; omega)] at hu
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hsub ⊢
    rcases hsub with rfl | ((h' | h') | h')
    · exact Or.inr (hmem_sc _ (by simp))
    · exact Or.inr (hmem_sc _ (by simp [h']))
    · exact Or.inl (Or.inr (List.mem_of_mem_take h'))
    · exact Or.inr (hmem_sc _ (by simp [h']))
  have haddsub_p : GatePhysical (if isAdd then addInPlace tmp (view.take (wc + g)) car cin0
      else subInPlace tmp (view.take (wc + g)) car cin0) := by
    cases isAdd
    · exact subInPlace_physical _ _ _ _ hnd_s2
    · exact addInPlace_physical _ _ _ _ hnd_s2
  have haddsub_sl : gateSlots (if isAdd then addInPlace tmp (view.take (wc + g)) car cin0
      else subInPlace tmp (view.take (wc + g)) car cin0) ≤ 16 * (wc + g) + 20 := by
    cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h := subInPlace_gateSlots_le tmp (view.take (wc + g)) car cin0
      simp only [htmp_len, hcar_len, List.length_take, hv] at h; omega
    · have h := addInPlace_gateSlots_le tmp (view.take (wc + g)) car cin0
      simp only [htmp_len, hcar_len, List.length_take, hv] at h; omega
  have hfw_prog : foldWrapped32 isAdd ex g src view scratch =
      (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
       else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) ++
      (match ex with
       | .none => if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
                  else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC
       | .opp e =>
         [CX e cout] ++
         maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
         (if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
          else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC) ++
         maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
         [CX e cout]
       | .same e =>
         majority cout e z0 s1 ++
         [CX e cout] ++
         maskedConstant cout tmp secpC ++
         maskedConstant s1 tmp (2 * secpC) ++
         (if isAdd then addInPlace tmp (view.take (34 + g)) car cin0
          else subInPlace tmp (view.take (34 + g)) car cin0) ++
         maskedConstant s1 tmp (2 * secpC) ++
         maskedConstant cout tmp secpC ++
         [CX e cout] ++
         eraseCarry cout e z0 s1) ++
      (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
       else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) := by cases ex <;> rfl
  rw [hfw_prog]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  cases ex with
  | none =>
    have hmc_w : ∀ K, ECDSAAdd.wires (maskedConstant cout tmp K) ⊆ (([] : List Wire) ++ src ++ view ++ scratch).toFinset := fun K u hu => by
      have hm := List.mem_toFinset.mp (maskedConstant_wires_subset cout tmp K hu)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | h'
      · exact Or.inr (hmem_sc _ (by simp))
      · exact Or.inr (hmem_sc _ (by simp [h']))
    have hmc_sl := maskedConstant_gateSlots_le cout tmp secpC
    rw [htmp_len] at hmc_sl
    have hwc33 : wc = 33 := rfl
    refine ⟨Finset.union_subset (Finset.union_subset hstep1_w ?_) hstep3_w, ⟨⟨hstep1_p, ?_⟩, hstep3_p⟩, ?_⟩
    · cases isAdd <;> simp only [maskedAddConst, maskedSubConst, wires_append, Bool.false_eq_true, ↓reduceIte]
      · exact Finset.union_subset (Finset.union_subset (hmc_w secpC) (by simpa [hwc33] using haddsub_w)) (hmc_w secpC)
      · exact Finset.union_subset (Finset.union_subset (hmc_w secpC) (by simpa [hwc33] using haddsub_w)) (hmc_w secpC)
    · cases isAdd <;> simp only [maskedAddConst, maskedSubConst, gatePhysical_append, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨⟨maskedConstant_physical _ _ _ hcout_not_tmp, by simpa [hwc33] using haddsub_p⟩, maskedConstant_physical _ _ _ hcout_not_tmp⟩
      · exact ⟨⟨maskedConstant_physical _ _ _ hcout_not_tmp, by simpa [hwc33] using haddsub_p⟩, maskedConstant_physical _ _ _ hcout_not_tmp⟩
    · cases isAdd <;> (
        have hs1 := hstep1_sl; have hs2 := haddsub_sl; have hs3 := hstep3_sl
        simp only [maskedAddConst, maskedSubConst, gateSlots_append, hwc33, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hmc_sl ⊢
        omega)
  | opp e =>
    have he_ne_cout : e ≠ cout := fun eq => by
      have := hcnt e; subst eq; simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
    have he_not_v : e ∉ view.take (33 + g) := fun hm => by
      have := hcnt e; have p := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
      simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
    have hcx_w : ECDSAAdd.wires [CX e cout] ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      simp [ECDSAAdd.wires, Instr.wires] at hu; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
      rcases hu with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (hmem_sc _ (by simp))
    have hcx_p : GatePhysical [CX e cout] := fun i hi => by
      simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, he_ne_cout]
    have hmc_v_w : ECDSAAdd.wires (maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1)) ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      have hm := List.mem_toFinset.mp (maskedConstant_wires_subset _ _ _ hu)
      simp only [List.mem_toFinset, List.mem_cons] at hm
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
      rcases hm with rfl | h'
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (List.mem_of_mem_take h'))
    have hmc_t_w : ECDSAAdd.wires (maskedConstant cout tmp secpC) ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      have hm := List.mem_toFinset.mp (maskedConstant_wires_subset _ _ _ hu)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | h'
      · exact Or.inr (hmem_sc _ (by simp))
      · exact Or.inr (hmem_sc _ (by simp [h']))
    have hmc_v_sl := maskedConstant_gateSlots_le e (view.take (33 + g)) (2 ^ (33 + g) - 1)
    have hmc_t_sl := maskedConstant_gateSlots_le cout tmp secpC
    have hcx_sl : gateSlots ([CX e cout] : Program) = 1 := rfl
    have hwc33 : wc = 33 := rfl
    simp only [List.length_take, hv] at hmc_v_sl; rw [htmp_len] at hmc_t_sl
    refine ⟨Finset.union_subset (Finset.union_subset hstep1_w ?_) hstep3_w, ⟨⟨hstep1_p, ?_⟩, hstep3_p⟩, ?_⟩
    · simp only [wires_append]
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hcx_w hmc_v_w) ?_) hmc_v_w) hcx_w
      cases isAdd <;> simp only [maskedAddConst, maskedSubConst, wires_append, Bool.false_eq_true, ↓reduceIte]
      · exact Finset.union_subset (Finset.union_subset hmc_t_w (by simpa [hwc33] using haddsub_w)) hmc_t_w
      · exact Finset.union_subset (Finset.union_subset hmc_t_w (by simpa [hwc33] using haddsub_w)) hmc_t_w
    · simp only [gatePhysical_append]
      refine ⟨⟨⟨⟨hcx_p, maskedConstant_physical _ _ _ he_not_v⟩, ?_⟩, maskedConstant_physical _ _ _ he_not_v⟩, hcx_p⟩
      cases isAdd <;> simp only [maskedAddConst, maskedSubConst, gatePhysical_append, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨⟨maskedConstant_physical _ _ _ hcout_not_tmp, by simpa [hwc33] using haddsub_p⟩, maskedConstant_physical _ _ _ hcout_not_tmp⟩
      · exact ⟨⟨maskedConstant_physical _ _ _ hcout_not_tmp, by simpa [hwc33] using haddsub_p⟩, maskedConstant_physical _ _ _ hcout_not_tmp⟩
    · cases isAdd <;> (
        have hs1 := hstep1_sl; have hs2 := haddsub_sl; have hs3 := hstep3_sl
        simp only [maskedAddConst, maskedSubConst, gateSlots_append, hcx_sl, hwc33, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hmc_v_sl hmc_t_sl ⊢
        omega)
  | same e =>
    have he_ne_cout : e ≠ cout := fun eq => by
      have := hcnt e; subst eq; simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
    have hnd_maj : [cout, e, z0, s1].Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil] at hu ⊢; omega
    have hmaj_w : ECDSAAdd.wires (majority cout e z0 s1) ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      simp [majority, ECDSAAdd.wires, Instr.wires] at hu
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
      rcases hu with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl (Or.inl (Or.inl rfl)) | exact Or.inr (hmem_sc _ (by simp))
    have her_w : ECDSAAdd.wires (eraseCarry cout e z0 s1) ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      rw [eraseCarry_wires] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
      rcases hu with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl (Or.inl (Or.inl rfl)) | exact Or.inr (hmem_sc _ (by simp))
    have hcx_w : ECDSAAdd.wires [CX e cout] ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      simp [ECDSAAdd.wires, Instr.wires] at hu; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
      rcases hu with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inr (hmem_sc _ (by simp))
    have hcx_p : GatePhysical [CX e cout] := fun i hi => by
      simp at hi; subst hi; simp [RecordedQuantum.PhysicalInstr, ProperGate, he_ne_cout]
    have hmc1_w : ECDSAAdd.wires (maskedConstant cout tmp secpC) ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      have hm := List.mem_toFinset.mp (maskedConstant_wires_subset _ _ _ hu)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | h'
      · exact Or.inr (hmem_sc _ (by simp))
      · exact Or.inr (hmem_sc _ (by simp [h']))
    have hmc2_w : ECDSAAdd.wires (maskedConstant s1 tmp (2 * secpC)) ⊆ ([e] ++ src ++ view ++ scratch).toFinset := fun u hu => by
      have hm := List.mem_toFinset.mp (maskedConstant_wires_subset _ _ _ hu)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | h'
      · exact Or.inr (hmem_sc _ (by simp))
      · exact Or.inr (hmem_sc _ (by simp [h']))
    have hmc1_sl := maskedConstant_gateSlots_le cout tmp secpC
    have hmc2_sl := maskedConstant_gateSlots_le s1 tmp (2 * secpC)
    have hcx_sl : gateSlots ([CX e cout] : Program) = 1 := rfl
    have hwc34 : wc = 34 := rfl
    rw [htmp_len] at hmc1_sl hmc2_sl
    refine ⟨Finset.union_subset (Finset.union_subset hstep1_w ?_) hstep3_w, ⟨⟨hstep1_p, ?_⟩, hstep3_p⟩, ?_⟩
    · simp only [wires_append]
      exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset hmaj_w hcx_w) hmc1_w) hmc2_w)
        (by simpa [hwc34] using haddsub_w)) hmc2_w) hmc1_w) hcx_w) her_w
    · simp only [gatePhysical_append]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨majority_physical _ _ _ _ hnd_maj, hcx_p⟩, maskedConstant_physical _ _ _ hcout_not_tmp⟩,
        maskedConstant_physical _ _ _ hs1_not_tmp⟩, by simpa [hwc34] using haddsub_p⟩,
        maskedConstant_physical _ _ _ hs1_not_tmp⟩, maskedConstant_physical _ _ _ hcout_not_tmp⟩, hcx_p⟩,
        eraseCarry_physical _ _ _ _⟩
    · cases isAdd <;> (
        have hs1 := hstep1_sl; have hs2 := haddsub_sl; have hs3 := hstep3_sl
        simp only [gateSlots_append, majority_gateSlots, eraseCarry_gateSlots, hcx_sl, hwc34, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 hs3 hmc1_sl hmc2_sl ⊢
        omega)

private theorem secpC_fp_eq : ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = (secpC : ECDSAAdd.Fp) := by
  have h := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) secp_p_add_c
  simp only [Nat.cast_add, ZMod.natCast_self, zero_add] at h
  exact h.symm


private theorem nat_xor_mask_eq (n a : Nat) (ha : a < 2 ^ n) : a ^^^ (2 ^ n - 1) = 2 ^ n - 1 - a := by
  have h2 := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat n a))
  simpa only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not,
    Nat.mod_eq_of_lt ha] using h2

private theorem maskedAddSubConst_correct (doAdd : Bool) (n K : Nat)
    (ctrl cin0 : Wire) (tmp vt car : List Wire)
    (ht : tmp.length = n) (hv : vt.length = n) (hc : car.length + 1 = n) (hK : K < 2 ^ n)
    (hnd_all : (ctrl :: cin0 :: (tmp ++ vt ++ car)).Nodup)
    (st : State) (m : List Bool)
    (ht0 : ∀ u ∈ tmp, st.basis u = false) (hc0 : ∀ u ∈ car, st.basis u = false) (hcin0 : st.basis cin0 = false) :
    let pr := if doAdd then maskedAddConst ctrl tmp vt car cin0 K else maskedSubConst ctrl tmp vt car cin0 K
    let out := run pr m st
    out.phase = st.phase ∧
    (∀ u, u ∉ vt → out.basis u = st.basis u) ∧
    regValue vt out.basis =
      if doAdd then (regValue vt st.basis + (if st.basis ctrl then K else 0)) % 2 ^ n
      else (regValue vt st.basis + 2 ^ n - (if st.basis ctrl then K else 0)) % 2 ^ n := by
  have hcnt := List.nodup_iff_count.mp hnd_all
  have hnd_t : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this; omega
  have hnd_s2 : (cin0 :: (tmp ++ vt ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hc_nt : ctrl ∉ tmp := fun hm => by
    have := hcnt ctrl; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hc_nv : ctrl ∉ vt := fun hm => by
    have := hcnt ctrl; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hdisj_tv : ∀ u ∈ tmp, u ∉ vt := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega
  have hcin_nt : cin0 ∉ tmp := fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcar_nt : ∀ u ∈ car, u ∉ tmp := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append] at this; omega
  cases doAdd
  · simp only [maskedSubConst, Bool.false_eq_true, ↓reduceIte, run_append]
    generalize ((m.take _).take _) = n1; generalize ((m.take _).drop _) = n2; generalize (m.drop _) = n3
    set r1 := run (maskedConstant ctrl tmp K) n1 st
    have hr1 := maskedConstant_correct ctrl tmp K hnd_t hc_nt (ht ▸ hK) st n1
    have hr1_t : regValue tmp r1.basis = if st.basis ctrl then K else 0 := by
      rw [hr1.2.2, (regValue_zero tmp st.basis).mpr ht0, Nat.zero_xor]
    have hr1_v : regValue vt r1.basis = regValue vt st.basis :=
      regValue_congr _ _ _ (fun u hu => hr1.2.1 u (fun hm => hdisj_tv u hm hu))
    have hr1_cin : r1.basis cin0 = false := (hr1.2.1 cin0 hcin_nt).trans hcin0
    have hr1_car : ∀ u ∈ car, r1.basis u = false := fun u hu => (hr1.2.1 u (hcar_nt u hu)).trans (hc0 u hu)
    set r2 := run (subInPlace tmp vt car cin0) n2 r1
    have hr2 := subInPlace_any_correct tmp vt car cin0 hnd_s2 (by omega) (by omega) r1 n2 hr1_car
    have hr2_c : r2.basis ctrl = st.basis ctrl := (hr2.2.1 ctrl hc_nv).trans (hr1.2.1 ctrl hc_nt)
    have hr2_t : regValue tmp r2.basis = if st.basis ctrl then K else 0 :=
      (regValue_congr _ _ _ (fun u hu => hr2.2.1 u (hdisj_tv u hu))).trans hr1_t
    set r3 := run (maskedConstant ctrl tmp K) n3 r2
    have hr3 := maskedConstant_correct ctrl tmp K hnd_t hc_nt (ht ▸ hK) r2 n3
    refine ⟨hr3.1.trans (hr2.1.trans hr1.1), fun u hu => ?_, ?_⟩
    · by_cases hut : u ∈ tmp
      · have hz : regValue tmp r3.basis = 0 := by rw [hr3.2.2, hr2_t, hr2_c, Nat.xor_self]
        rw [(regValue_zero tmp r3.basis).mp hz u hut, ht0 u hut]
      · rw [hr3.2.1 u hut, hr2.2.1 u hu, hr1.2.1 u hut]
    · have hv3 : regValue vt r3.basis = regValue vt r2.basis :=
        regValue_congr _ _ _ (fun u hu => hr3.2.1 u (fun hm => hdisj_tv u hm hu))
      rw [hv3, hr2.2.2, hr1_v, hr1_t, hr1_cin, Bool.toNat_false, Nat.sub_zero, hv]
  · simp only [maskedAddConst, ↓reduceIte, run_append]
    generalize ((m.take _).take _) = n1; generalize ((m.take _).drop _) = n2; generalize (m.drop _) = n3
    set r1 := run (maskedConstant ctrl tmp K) n1 st
    have hr1 := maskedConstant_correct ctrl tmp K hnd_t hc_nt (ht ▸ hK) st n1
    have hr1_t : regValue tmp r1.basis = if st.basis ctrl then K else 0 := by
      rw [hr1.2.2, (regValue_zero tmp st.basis).mpr ht0, Nat.zero_xor]
    have hr1_v : regValue vt r1.basis = regValue vt st.basis :=
      regValue_congr _ _ _ (fun u hu => hr1.2.1 u (fun hm => hdisj_tv u hm hu))
    have hr1_cin : r1.basis cin0 = false := (hr1.2.1 cin0 hcin_nt).trans hcin0
    have hr1_car : ∀ u ∈ car, r1.basis u = false := fun u hu => (hr1.2.1 u (hcar_nt u hu)).trans (hc0 u hu)
    set r2 := run (addInPlace tmp vt car cin0) n2 r1
    have hr2 := addInPlace_correct tmp vt car cin0 hnd_s2 (by omega) (by omega) r1 n2 hr1_car
    have hr2_c : r2.basis ctrl = st.basis ctrl := (hr2.2.1 ctrl hc_nv).trans (hr1.2.1 ctrl hc_nt)
    have hr2_t : regValue tmp r2.basis = if st.basis ctrl then K else 0 :=
      (regValue_congr _ _ _ (fun u hu => hr2.2.1 u (hdisj_tv u hu))).trans hr1_t
    set r3 := run (maskedConstant ctrl tmp K) n3 r2
    have hr3 := maskedConstant_correct ctrl tmp K hnd_t hc_nt (ht ▸ hK) r2 n3
    refine ⟨hr3.1.trans (hr2.1.trans hr1.1), fun u hu => ?_, ?_⟩
    · by_cases hut : u ∈ tmp
      · have hz : regValue tmp r3.basis = 0 := by rw [hr3.2.2, hr2_t, hr2_c, Nat.xor_self]
        rw [(regValue_zero tmp r3.basis).mp hz u hut, ht0 u hut]
      · rw [hr3.2.1 u hut, hr2.2.1 u hu, hr1.2.1 u hut]
    · have hv3 : regValue vt r3.basis = regValue vt r2.basis :=
        regValue_congr _ _ _ (fun u hu => hr3.2.1 u (fun hm => hdisj_tv u hm hu))
      rw [hv3, hr2.2.2, hr1_v, hr1_t, hr1_cin, Bool.toNat_false, Nat.add_zero, hv, Nat.add_comm]


private theorem fw32_none_arith (isAdd coutB : Bool) (N C sl : Nat) (_hC : C < N) (hsl : sl < N)
    (hbd : let del : Int := (if isAdd then 1 else -1) * (coutB.toNat : Int) * (C : Int)
           0 ≤ (sl : Int) + del ∧ (sl : Int) + del < (N : Int)) :
    ((if isAdd then (sl + (if coutB then C else 0)) % N
      else (sl + N - (if coutB then C else 0)) % N : Nat) : Int) =
      (sl : Int) + (if isAdd then 1 else -1) * (coutB.toNat : Int) * (C : Int) := by
  dsimp only at hbd
  cases isAdd <;> cases coutB
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsl]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true, Nat.cast_one, mul_one, neg_mul, one_mul] at hbd ⊢
    have hrew : sl + N - C = (sl - C) + N := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, CharP.cast_eq_zero, mul_zero, zero_mul, add_zero]
    rw [Nat.mod_eq_of_lt hsl]
  · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one, mul_one, one_mul] at hbd ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem fw32_opp_arith (isAdd coutB eb : Bool) (N C sl : Nat) (hC : C < N) (hsl : sl < N)
    (hbd : let del : Int := (if isAdd then 1 else -1) * ((coutB.toNat : Int) - (eb.toNat : Int)) * (C : Int)
           0 ≤ (sl : Int) + del ∧ (sl : Int) + del < (N : Int)) :
    let actB := coutB ^^ eb
    let v2 := if eb then N - 1 - sl else sl
    let v3 := if isAdd then (v2 + (if actB then C else 0)) % N else (v2 + N - (if actB then C else 0)) % N
    let v4 := if eb then N - 1 - v3 else v3
    (v4 : Int) = (sl : Int) + (if isAdd then 1 else -1) * ((coutB.toNat : Int) - (eb.toNat : Int)) * (C : Int) := by
  dsimp only at hbd ⊢
  cases isAdd <;> cases coutB <;> cases eb
  · simp only [Bool.false_eq_true, Bool.false_xor, ↓reduceIte, Bool.toNat_false, CharP.cast_eq_zero, sub_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsl]
  · simp only [Bool.false_eq_true, Bool.false_xor, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, CharP.cast_eq_zero, Nat.cast_one, zero_sub, neg_mul, neg_neg, one_mul] at hbd ⊢
    have hrew : N - 1 - sl + N - C = (N - 1 - (sl + C)) + N := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.false_eq_true, Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, CharP.cast_eq_zero, sub_zero, mul_one, neg_mul, one_mul] at hbd ⊢
    have hrew : sl + N - C = (sl - C) + N := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.false_eq_true, Bool.true_xor, Bool.not_true, ↓reduceIte, Bool.toNat_true, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.false_eq_true, Bool.false_xor, ↓reduceIte, Bool.toNat_false, CharP.cast_eq_zero, sub_zero, mul_zero, zero_mul, add_zero]
    rw [Nat.mod_eq_of_lt hsl]
  · simp only [Bool.false_xor, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, CharP.cast_eq_zero, Nat.cast_one, zero_sub, one_mul, neg_mul] at hbd ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.false_eq_true, Bool.true_xor, Bool.not_false, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, CharP.cast_eq_zero, sub_zero, one_mul] at hbd ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Bool.false_eq_true, Bool.true_xor, Bool.not_true, ↓reduceIte, Bool.toNat_true, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem fw32_step2_none (isAdd : Bool) (g : Nat) (hg : 6 ≤ g)
    (cout cin0 : Wire) (tmp vt car : List Wire)
    (ht : tmp.length = 33 + g) (hv : vt.length = 33 + g) (hc : car.length + 1 = 33 + g)
    (hnd : (cout :: cin0 :: (tmp ++ vt ++ car)).Nodup)
    (st1 : State) (m2 : List Bool) (coutB : Bool) (sl : Nat)
    (hsl : regValue vt st1.basis = sl) (hsl_lt : sl < 2 ^ (33 + g))
    (hcout : st1.basis cout = coutB)
    (ht0 : ∀ u ∈ tmp, st1.basis u = false) (hc0 : ∀ u ∈ car, st1.basis u = false) (hcin0 : st1.basis cin0 = false)
    (hbd : let del : Int := (if isAdd then 1 else -1) * (coutB.toNat : Int) * (secpC : Int)
           0 ≤ (sl : Int) + del ∧ (sl : Int) + del < (2 ^ (33 + g) : Int)) :
    let pr := if isAdd then maskedAddConst cout tmp vt car cin0 secpC else maskedSubConst cout tmp vt car cin0 secpC
    let out := run pr m2 st1
    out.phase = st1.phase ∧
    (∀ u, u ∉ vt → out.basis u = st1.basis u) ∧
    (regValue vt out.basis : Int) = (sl : Int) + (if isAdd then 1 else -1) * (coutB.toNat : Int) * (secpC : Int) := by
  have hsecpC_lt : secpC < 2 ^ (33 + g) := (by unfold secpC; omega : secpC < 2 ^ 33).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hm := maskedAddSubConst_correct isAdd (33 + g) secpC cout cin0 tmp vt car ht hv hc hsecpC_lt hnd st1 m2 ht0 hc0 hcin0
  refine ⟨hm.1, hm.2.1, ?_⟩
  rw [hm.2.2, hsl, hcout]
  exact fw32_none_arith isAdd coutB (2 ^ (33 + g)) secpC sl hsecpC_lt hsl_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbd)

private theorem fw32_step2_opp (isAdd : Bool) (g : Nat) (hg : 6 ≤ g)
    (e cout cin0 : Wire) (tmp vt car : List Wire)
    (ht : tmp.length = 33 + g) (hv : vt.length = 33 + g) (hc : car.length + 1 = 33 + g)
    (hnd : (e :: cout :: cin0 :: (tmp ++ vt ++ car)).Nodup)
    (st1 : State) (m2 : List Bool) (eb coutB : Bool) (sl : Nat)
    (hsl : regValue vt st1.basis = sl) (hsl_lt : sl < 2 ^ (33 + g))
    (he : st1.basis e = eb) (hcout : st1.basis cout = coutB)
    (ht0 : ∀ u ∈ tmp, st1.basis u = false) (hc0 : ∀ u ∈ car, st1.basis u = false) (hcin0 : st1.basis cin0 = false)
    (hbd : let del : Int := (if isAdd then 1 else -1) * ((coutB.toNat : Int) - (eb.toNat : Int)) * (secpC : Int)
           0 ≤ (sl : Int) + del ∧ (sl : Int) + del < (2 ^ (33 + g) : Int)) :
    let pr := [CX e cout] ++ maskedConstant e vt (2 ^ (33 + g) - 1) ++
      (if isAdd then maskedAddConst cout tmp vt car cin0 secpC else maskedSubConst cout tmp vt car cin0 secpC) ++
      maskedConstant e vt (2 ^ (33 + g) - 1) ++ [CX e cout]
    let out := run pr m2 st1
    out.phase = st1.phase ∧
    (∀ u, u ∉ vt → out.basis u = st1.basis u) ∧
    (regValue vt out.basis : Int) = (sl : Int) + (if isAdd then 1 else -1) * ((coutB.toNat : Int) - (eb.toNat : Int)) * (secpC : Int) := by
  have hsecpC_lt : secpC < 2 ^ (33 + g) := (by unfold secpC; omega : secpC < 2 ^ 33).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_vt : vt.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this; omega
  have hnd_m : (cout :: cin0 :: (tmp ++ vt ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have he_ne_c : e ≠ cout := fun eq => by have := hcnt e; subst eq; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have he_nv : e ∉ vt := fun hm => by have := hcnt e; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hc_nv : cout ∉ vt := fun hm => by have := hcnt cout; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcin_nv : cin0 ∉ vt := fun hm => by have := hcnt cin0; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcin_ne_c : cin0 ≠ cout := fun eq => by have := hcnt cin0; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have ht_nv : ∀ u ∈ tmp, u ∉ vt := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at this; omega
  have ht_nc : ∀ u ∈ tmp, u ≠ cout := fun u hu eq => by subst eq; have := hcnt u; have p := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcar_nv : ∀ u ∈ car, u ∉ vt := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at this; omega
  have hcar_nc : ∀ u ∈ car, u ≠ cout := fun u hu eq => by subst eq; have := hcnt u; have p := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  set actB := coutB ^^ eb
  dsimp only; rw [run_append, run_append, run_append, run_append]
  generalize ((((m2.take _).take _).take _).take _) = q1
  generalize ((((m2.take _).take _).take _).drop _) = q2
  generalize (((m2.take _).take _).drop _) = q3
  generalize ((m2.take _).drop _) = q4
  generalize (m2.drop _) = q5
  set r1 := run [CX e cout] q1 st1
  have hr1 : r1 = ⟨st1.phase, writeBit st1.basis cout actB⟩ := by simp only [r1, run, he, hcout, actB, Bool.xor_comm]
  have hr1_e : r1.basis e = eb := by rw [hr1]; simp [writeBit, Function.update, he_ne_c, he]
  have hr1_vt : regValue vt r1.basis = sl := (regValue_congr _ _ _ (fun u hu => by rw [hr1]; simp [writeBit, Function.update, show u ≠ cout from fun eq => hc_nv (eq ▸ hu)])).trans hsl
  set r2 := run (maskedConstant e vt (2 ^ (33 + g) - 1)) q2 r1
  have hr2 := maskedConstant_correct e vt (2 ^ (33 + g) - 1) hnd_vt he_nv (hv ▸ Nat.sub_lt (Nat.two_pow_pos _) (by decide)) r1 q2
  have hr2_vt : regValue vt r2.basis = if eb then 2 ^ (33 + g) - 1 - sl else sl := by
    rw [hr2.2.2, hr1_vt, hr1_e]; cases eb
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    · simp only [↓reduceIte]; exact nat_xor_mask_eq (33 + g) sl hsl_lt
  have hr2_c : r2.basis cout = actB := (hr2.2.1 cout hc_nv).trans (by rw [hr1]; simp [writeBit])
  have hr2_t0 : ∀ u ∈ tmp, r2.basis u = false := fun u hu => (hr2.2.1 u (ht_nv u hu)).trans (by rw [hr1]; simp [writeBit, Function.update, ht_nc u hu, ht0 u hu])
  have hr2_car0 : ∀ u ∈ car, r2.basis u = false := fun u hu => (hr2.2.1 u (hcar_nv u hu)).trans (by rw [hr1]; simp [writeBit, Function.update, hcar_nc u hu, hc0 u hu])
  have hr2_cin0 : r2.basis cin0 = false := (hr2.2.1 cin0 hcin_nv).trans (by rw [hr1]; simp [writeBit, Function.update, hcin_ne_c, hcin0])
  set r3 := run (if isAdd then maskedAddConst cout tmp vt car cin0 secpC else maskedSubConst cout tmp vt car cin0 secpC) q3 r2
  have hr3 := maskedAddSubConst_correct isAdd (33 + g) secpC cout cin0 tmp vt car ht hv hc hsecpC_lt hnd_m r2 q3 hr2_t0 hr2_car0 hr2_cin0
  set r4 := run (maskedConstant e vt (2 ^ (33 + g) - 1)) q4 r3
  have hr4 := maskedConstant_correct e vt (2 ^ (33 + g) - 1) hnd_vt he_nv (hv ▸ Nat.sub_lt (Nat.two_pow_pos _) (by decide)) r3 q4
  have hr3_e : r3.basis e = eb := (hr3.2.1 e he_nv).trans ((hr2.2.1 e he_nv).trans hr1_e)
  have hr4_e : r4.basis e = eb := (hr4.2.1 e he_nv).trans hr3_e
  have hr4_c : r4.basis cout = actB := (hr4.2.1 cout hc_nv).trans ((hr3.2.1 cout hc_nv).trans hr2_c)
  set r5 := run [CX e cout] q5 r4
  have hr5 : r5 = ⟨r4.phase, writeBit r4.basis cout coutB⟩ := by
    simp only [r5, run, hr4_e, hr4_c, actB]; congr 2; cases coutB <;> cases eb <;> rfl
  refine ⟨(by rw [hr5]; exact hr4.1.trans (hr3.1.trans (hr2.1.trans (by rw [hr1])))), fun u hu => ?_, ?_⟩
  · by_cases huc : u = cout
    · subst huc; rw [hr5]; simp [writeBit, hcout]
    · rw [hr5]; simp only [writeBit, Function.update_of_ne huc]
      rw [hr4.2.1 u hu, hr3.2.1 u hu, hr2.2.1 u hu, hr1]; simp [writeBit, Function.update_of_ne huc]
  · have hr5_vt : regValue vt r5.basis = regValue vt r4.basis :=
      regValue_congr _ _ _ (fun u hu => by rw [hr5]; simp [writeBit, Function.update, show u ≠ cout from fun eq => hc_nv (eq ▸ hu)])
    have hv4_eq : regValue vt r5.basis =
        let v2 := if eb then 2 ^ (33 + g) - 1 - sl else sl
        let v3 := if isAdd then (v2 + (if actB then secpC else 0)) % 2 ^ (33 + g)
                  else (v2 + 2 ^ (33 + g) - (if actB then secpC else 0)) % 2 ^ (33 + g)
        if eb then 2 ^ (33 + g) - 1 - v3 else v3 := by
      rw [hr5_vt, hr4.2.2, hr3_e, hr3.2.2, hr2_c, hr2_vt]
      cases eb
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
      · simp only [↓reduceIte]
        exact nat_xor_mask_eq (33 + g) _ (by cases isAdd <;> exact Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [hv4_eq]
    exact fw32_opp_arith isAdd coutB eb (2 ^ (33 + g)) secpC sl hsecpC_lt hsl_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbd)


private theorem fw32_same_arith (isAdd : Bool) (N C sl k : Nat) (_hC : k * C < N) (_hsl : sl < N)
    (hbd : let del : Int := (if isAdd then 1 else -1) * (k : Int) * (C : Int)
           0 ≤ (sl : Int) + del ∧ (sl : Int) + del < (N : Int)) :
    ((if isAdd then (sl + k * C) % N else (sl + N - k * C) % N : Nat) : Int) =
      (sl : Int) + (if isAdd then 1 else -1) * (k : Int) * (C : Int) := by
  dsimp only at hbd
  cases isAdd
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hbd ⊢
    have hle : k * C ≤ sl := by
      have hc : ((k * C : Nat) : Int) = (k : Int) * (C : Int) := by push_cast; rfl
      omega
    have hrew : sl + N - k * C = (sl - k * C) + N := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hsub : ((sl - k * C : Nat) : Int) = (sl : Int) - ((k * C : Nat) : Int) := by
      exact_mod_cast (Nat.cast_sub hle : ((sl - k * C : Nat) : Int) = _)
    rw [hsub]; push_cast; ring
  · simp only [↓reduceIte, one_mul] at hbd ⊢
    have hlt : sl + k * C < N := by
      have hc : ((k * C : Nat) : Int) = (k : Int) * (C : Int) := by push_cast; rfl
      omega
    rw [Nat.mod_eq_of_lt hlt]; push_cast; ring

private theorem fw32_step2_same (isAdd : Bool) (g : Nat) (hg : 6 ≤ g)
    (e cout z0 cin0 s1w : Wire) (tmp vt car : List Wire)
    (ht : tmp.length = 34 + g) (hv : vt.length = 34 + g) (hc : car.length + 1 = 34 + g)
    (hnd : (e :: cout :: z0 :: cin0 :: s1w :: (tmp ++ vt ++ car)).Nodup)
    (st1 : State) (m2 : List Bool) (eb coutB : Bool) (sl : Nat)
    (hsl : regValue vt st1.basis = sl) (hsl_lt : sl < 2 ^ (34 + g))
    (he : st1.basis e = eb) (hcout : st1.basis cout = coutB)
    (hz0 : st1.basis z0 = false) (hs10 : st1.basis s1w = false)
    (ht0 : ∀ u ∈ tmp, st1.basis u = false) (hc0 : ∀ u ∈ car, st1.basis u = false) (hcin0 : st1.basis cin0 = false)
    (hbd : let del : Int := (if isAdd then 1 else -1) * ((coutB.toNat : Int) + (eb.toNat : Int)) * (secpC : Int)
           0 ≤ (sl : Int) + del ∧ (sl : Int) + del < (2 ^ (34 + g) : Int)) :
    let pr := majority cout e z0 s1w ++ [CX e cout] ++ maskedConstant cout tmp secpC ++ maskedConstant s1w tmp (2 * secpC) ++
      (if isAdd then addInPlace tmp vt car cin0 else subInPlace tmp vt car cin0) ++
      maskedConstant s1w tmp (2 * secpC) ++ maskedConstant cout tmp secpC ++ [CX e cout] ++ eraseCarry cout e z0 s1w
    let out := run pr m2 st1
    out.phase = st1.phase ∧
    (∀ u, u ∉ vt → out.basis u = st1.basis u) ∧
    (regValue vt out.basis : Int) = (sl : Int) + (if isAdd then 1 else -1) * ((coutB.toNat : Int) + (eb.toNat : Int)) * (secpC : Int) := by
  have hsecpC_lt : secpC < 2 ^ (34 + g) := (by unfold secpC; omega : secpC < 2 ^ 34).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsecpC2_lt : 2 * secpC < 2 ^ (34 + g) := (by unfold secpC; omega : 2 * secpC < 2 ^ 34).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_t : tmp.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this; omega
  have hnd_s2 : (cin0 :: (tmp ++ vt ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_maj : [cout, e, z0, s1w].Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have he_ne_c : e ≠ cout := fun eq => by have := hcnt e; subst eq; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hs1_ne_c : s1w ≠ cout := fun eq => by have := hcnt s1w; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hs1_ne_e : s1w ≠ e := fun eq => by have := hcnt s1w; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hz0_ne_c : z0 ≠ cout := fun eq => by have := hcnt z0; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hz0_ne_s1 : z0 ≠ s1w := fun eq => by have := hcnt z0; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcin_ne_c : cin0 ≠ cout := fun eq => by have := hcnt cin0; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcin_ne_s1 : cin0 ≠ s1w := fun eq => by have := hcnt cin0; rw [eq] at this; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcin_nt : cin0 ∉ tmp := fun hm => by have := hcnt cin0; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hc_nt : cout ∉ tmp := fun hm => by have := hcnt cout; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hs1_nt : s1w ∉ tmp := fun hm => by have := hcnt s1w; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have he_nt : e ∉ tmp := fun hm => by have := hcnt e; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hz0_nt : z0 ∉ tmp := fun hm => by have := hcnt z0; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hc_nv : cout ∉ vt := fun hm => by have := hcnt cout; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hs1_nv : s1w ∉ vt := fun hm => by have := hcnt s1w; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have he_nv : e ∉ vt := fun hm => by have := hcnt e; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hz0_nv : z0 ∉ vt := fun hm => by have := hcnt z0; have p := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hdisj_tv : ∀ u ∈ tmp, u ∉ vt := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at this; omega
  have hcar_nt : ∀ u ∈ car, u ∉ tmp := fun u hu hm => by have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at this; omega
  have hcar_nc : ∀ u ∈ car, u ≠ cout := fun u hu eq => by subst eq; have := hcnt u; have p := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcar_ns1 : ∀ u ∈ car, u ≠ s1w := fun u hu eq => by subst eq; have := hcnt u; have p := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at this; omega
  set s0B := coutB ^^ eb
  set s1B := coutB && eb
  dsimp only; rw [run_append, run_append, run_append, run_append, run_append, run_append, run_append, run_append]
  generalize ((((((((m2.take _).take _).take _).take _).take _).take _).take _).take _) = q1
  generalize ((((((((m2.take _).take _).take _).take _).take _).take _).take _).drop _) = q2
  generalize (((((((m2.take _).take _).take _).take _).take _).take _).drop _) = q3
  generalize ((((((m2.take _).take _).take _).take _).take _).drop _) = q4
  generalize (((((m2.take _).take _).take _).take _).drop _) = q5
  generalize ((((m2.take _).take _).take _).drop _) = q6
  generalize (((m2.take _).take _).drop _) = q7
  generalize ((m2.take _).drop _) = q8
  generalize (m2.drop _) = q9
  set r1 := run (majority cout e z0 s1w) q1 st1
  have hr1_eq : r1 = ⟨st1.phase, writeBit st1.basis s1w s1B⟩ := by
    have h := majority_correct cout e z0 s1w hnd_maj st1 q1
    change r1 = _ at h
    rw [h, hs10, hcout, he, hz0]; congr 2; cases coutB <;> cases eb <;> rfl
  have hr1_ph : r1.phase = st1.phase := by rw [hr1_eq]
  have hr1_out : ∀ u, u ≠ s1w → r1.basis u = st1.basis u := fun u hu => by
    rw [hr1_eq]; simp [writeBit, Function.update, hu]
  have hr1_s1 : r1.basis s1w = s1B := by rw [hr1_eq]; simp [writeBit]
  set r2 := run [CX e cout] q2 r1
  have hr2 : r2 = ⟨r1.phase, writeBit r1.basis cout s0B⟩ := by
    have hre : r1.basis e = eb := (hr1_out e hs1_ne_e.symm).trans he
    have hrc : r1.basis cout = coutB := (hr1_out cout hs1_ne_c.symm).trans hcout
    simp only [r2, run, hre, hrc, s0B, Bool.xor_comm]
  have hr2_c : r2.basis cout = s0B := by rw [hr2]; simp [writeBit]
  have hr2_s1 : r2.basis s1w = s1B := by rw [hr2]; simp [writeBit, Function.update, hs1_ne_c, hr1_s1]
  have hr2_tmp0 : ∀ u ∈ tmp, r2.basis u = false := fun u hu => by
    rw [hr2]; simp only [writeBit, Function.update_of_ne (show u ≠ cout from fun eq => hc_nt (eq ▸ hu))]
    exact (hr1_out u (show u ≠ s1w from fun eq => hs1_nt (eq ▸ hu))).trans (ht0 u hu)
  set r3 := run (maskedConstant cout tmp secpC) q3 r2
  have hr3 := maskedConstant_correct cout tmp secpC hnd_t hc_nt (ht ▸ hsecpC_lt) r2 q3
  have hr3_t : regValue tmp r3.basis = if s0B then secpC else 0 := by rw [hr3.2.2, (regValue_zero tmp r2.basis).mpr hr2_tmp0, Nat.zero_xor, hr2_c]
  have hr3_s1 : r3.basis s1w = s1B := (hr3.2.1 s1w hs1_nt).trans hr2_s1
  set r4 := run (maskedConstant s1w tmp (2 * secpC)) q4 r3
  have hr4 := maskedConstant_correct s1w tmp (2 * secpC) hnd_t hs1_nt (ht ▸ hsecpC2_lt) r3 q4
  have hr4_t : regValue tmp r4.basis = (coutB.toNat + eb.toNat) * secpC := by
    rw [hr4.2.2, hr3_t, hr3_s1]; dsimp only [s0B, s1B]
    cases coutB <;> cases eb <;> simp [Nat.zero_xor, Nat.xor_zero]
  have hr4_vt : regValue vt r4.basis = sl := (regValue_congr _ _ _ (fun u hu => by
    rw [hr4.2.1 u (fun hm => hdisj_tv u hm hu), hr3.2.1 u (fun hm => hdisj_tv u hm hu), hr2]
    simp only [writeBit, Function.update_of_ne (show u ≠ cout from fun eq => hc_nv (eq ▸ hu))]
    exact hr1_out u (show u ≠ s1w from fun eq => hs1_nv (eq ▸ hu)))).trans hsl
  have hr4_cin : r4.basis cin0 = false := by
    rw [hr4.2.1 cin0 hcin_nt, hr3.2.1 cin0 hcin_nt, hr2]; simp [writeBit, Function.update, hcin_ne_c, hr1_out cin0 hcin_ne_s1, hcin0]
  have hr4_car : ∀ u ∈ car, r4.basis u = false := fun u hu => by
    rw [hr4.2.1 u (hcar_nt u hu), hr3.2.1 u (hcar_nt u hu), hr2]; simp [writeBit, Function.update, hcar_nc u hu, hr1_out u (hcar_ns1 u hu), hc0 u hu]
  set r5 := run (if isAdd then addInPlace tmp vt car cin0 else subInPlace tmp vt car cin0) q5 r4
  have hr5 : r5.phase = r4.phase ∧ (∀ u, u ∉ vt → r5.basis u = r4.basis u) ∧
      regValue vt r5.basis =
        if isAdd then (sl + (coutB.toNat + eb.toNat) * secpC) % 2 ^ (34 + g)
        else (sl + 2 ^ (34 + g) - (coutB.toNat + eb.toNat) * secpC) % 2 ^ (34 + g) := by
    cases isAdd
    · simp only [r5, Bool.false_eq_true, ↓reduceIte]
      have h := subInPlace_any_correct tmp vt car cin0 hnd_s2 (by omega) (by omega) r4 q5 hr4_car
      refine ⟨h.1, h.2.1, ?_⟩; rw [h.2.2, hr4_vt, hr4_t, hr4_cin, Bool.toNat_false, Nat.sub_zero, hv]
    · simp only [r5, ↓reduceIte]
      have h := addInPlace_correct tmp vt car cin0 hnd_s2 (by omega) (by omega) r4 q5 hr4_car
      refine ⟨h.1, h.2.1, ?_⟩; rw [h.2.2, hr4_vt, hr4_t, hr4_cin, Bool.toNat_false, Nat.add_zero, hv, Nat.add_comm]
  have hr5_c : r5.basis cout = s0B := (hr5.2.1 cout hc_nv).trans ((hr4.2.1 cout hc_nt).trans ((hr3.2.1 cout hc_nt).trans hr2_c))
  have hr5_s1 : r5.basis s1w = s1B := (hr5.2.1 s1w hs1_nv).trans ((hr4.2.1 s1w hs1_nt).trans hr3_s1)
  have hr5_t : regValue tmp r5.basis = (coutB.toNat + eb.toNat) * secpC :=
    (regValue_congr _ _ _ (fun u hu => hr5.2.1 u (hdisj_tv u hu))).trans hr4_t
  set r6 := run (maskedConstant s1w tmp (2 * secpC)) q6 r5
  have hr6 := maskedConstant_correct s1w tmp (2 * secpC) hnd_t hs1_nt (ht ▸ hsecpC2_lt) r5 q6
  have hr6_c : r6.basis cout = s0B := (hr6.2.1 cout hc_nt).trans hr5_c
  set r7 := run (maskedConstant cout tmp secpC) q7 r6
  have hr7 := maskedConstant_correct cout tmp secpC hnd_t hc_nt (ht ▸ hsecpC_lt) r6 q7
  have hr7_t0 : ∀ u ∈ tmp, r7.basis u = false := by
    have hz : regValue tmp r7.basis = 0 := by
      rw [hr7.2.2, hr6_c, hr6.2.2, hr5_t, hr5_s1]; dsimp only [s0B, s1B]
      cases coutB <;> cases eb <;> simp [Nat.zero_xor, Nat.xor_zero, Nat.xor_self]
    exact (regValue_zero tmp r7.basis).mp hz
  have hr7_e : r7.basis e = eb := (hr7.2.1 e he_nt).trans ((hr6.2.1 e he_nt).trans ((hr5.2.1 e he_nv).trans ((hr4.2.1 e he_nt).trans ((hr3.2.1 e he_nt).trans (by rw [hr2]; simp [writeBit, Function.update, he_ne_c, hr1_out e hs1_ne_e.symm, he])))))
  have hr7_c : r7.basis cout = s0B := (hr7.2.1 cout hc_nt).trans hr6_c
  have hr7_s1 : r7.basis s1w = s1B := (hr7.2.1 s1w hs1_nt).trans ((hr6.2.1 s1w hs1_nt).trans hr5_s1)
  have hr7_z0 : r7.basis z0 = false := (hr7.2.1 z0 hz0_nt).trans ((hr6.2.1 z0 hz0_nt).trans ((hr5.2.1 z0 hz0_nv).trans ((hr4.2.1 z0 hz0_nt).trans ((hr3.2.1 z0 hz0_nt).trans (by rw [hr2]; simp [writeBit, Function.update, hz0_ne_c, hr1_out z0 hz0_ne_s1, hz0])))))
  set r8 := run [CX e cout] q8 r7
  have hr8 : r8 = ⟨r7.phase, writeBit r7.basis cout coutB⟩ := by
    simp only [r8, run, hr7_e, hr7_c, s0B]; congr 2; cases coutB <;> cases eb <;> rfl
  have hr8_s1 : r8.basis s1w = carryBit (r8.basis cout) (r8.basis e) (r8.basis z0) := by
    rw [hr8]; simp only [writeBit, Function.update_self, Function.update_of_ne hs1_ne_c, Function.update_of_ne he_ne_c, Function.update_of_ne hz0_ne_c,
      hr7_s1, hr7_e, hr7_z0]; dsimp only [s1B]; cases coutB <;> cases eb <;> rfl
  set r9 := run (eraseCarry cout e z0 s1w) q9 r8
  have hr9_eq : r9 = ⟨r8.phase, writeBit r8.basis s1w false⟩ := by
    have h := eraseCarry_correct cout e z0 s1w hs1_ne_c.symm hs1_ne_e.symm hz0_ne_s1 r8 hr8_s1 q9
    change r9 = _ at h; exact h
  have hr9_ph : r9.phase = r8.phase := by rw [hr9_eq]
  have hr9_out : ∀ u, u ≠ s1w → r9.basis u = r8.basis u := fun u hu => by rw [hr9_eq]; simp [writeBit, Function.update, hu]
  have hr9_s1 : r9.basis s1w = false := by rw [hr9_eq]; simp [writeBit]
  refine ⟨hr9_ph.trans ((by rw [hr8]; exact hr7.1.trans (hr6.1.trans (hr5.1.trans (hr4.1.trans (hr3.1.trans (by rw [hr2]; exact hr1_ph))))))), fun u hu => ?_, ?_⟩
  · by_cases hus : u = s1w
    · subst hus; rw [hr9_s1, hs10]
    · rw [hr9_out u hus]
      by_cases huc : u = cout
      · subst huc; rw [hr8]; simp [writeBit, hcout]
      · rw [hr8]; simp only [writeBit, Function.update_of_ne huc]
        by_cases hut : u ∈ tmp
        · rw [hr7_t0 u hut, ht0 u hut]
        · rw [hr7.2.1 u hut, hr6.2.1 u hut, hr5.2.1 u hu, hr4.2.1 u hut, hr3.2.1 u hut, hr2]
          simp only [writeBit, Function.update_of_ne huc]; exact hr1_out u hus
  · have hr9_vt : regValue vt r9.basis = regValue vt r5.basis := regValue_congr _ _ _ (fun u hu => by
      rw [hr9_out u (fun eq => hs1_nv (eq ▸ hu)), hr8]; simp only [writeBit, Function.update_of_ne (show u ≠ cout from fun eq => hc_nv (eq ▸ hu))]
      rw [hr7.2.1 u (fun hm => hdisj_tv u hm hu), hr6.2.1 u (fun hm => hdisj_tv u hm hu)])
    rw [hr9_vt, hr5.2.2]
    have hk_le : coutB.toNat + eb.toNat ≤ 2 := by cases coutB <;> cases eb <;> decide
    have hkC : (coutB.toNat + eb.toNat) * secpC < 2 ^ (34 + g) :=
      (Nat.mul_le_mul_right secpC hk_le).trans_lt hsecpC2_lt
    have hres := fw32_same_arith isAdd (2 ^ (34 + g)) secpC sl (coutB.toNat + eb.toNat) hkC hsl_lt (by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hbd)
    simpa only [Nat.cast_add] using hres

theorem foldWrapped32_correct (isAdd : Bool) (ex : WrapExtra) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (src view scratch : List Wire) (hs : src.length = 32) (hv : view.length = 256)
    (hsc : 71 + 2 * g ≤ scratch.length) (hnd : (ex.toList ++ src ++ view ++ scratch).Nodup)
    (s : State) (m : List Bool) (hsc0 : ∀ u ∈ scratch, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodFoldWrapped32 isAdd ex.wc g (regValue src s.basis) (ex.val s.basis) (regValue view s.basis)) :
    let out := run (foldWrapped32 isAdd ex g src view scratch) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if isAdd then (1 : ECDSAAdd.Fp) else -1) *
          (((2 ^ 224 : Nat) : ECDSAAdd.Fp) * ((regValue src s.basis : Nat) : ECDSAAdd.Fp) +
           ((2 ^ 256 : Nat) : ECDSAAdd.Fp) * (ex.val s.basis : ECDSAAdd.Fp)) := by
  set wc := ex.wc
  set cout := scratch.getD 0 0
  set z0 := scratch.getD 1 0
  set cin0 := scratch.getD 2 0
  set s1w := scratch.getD 3 0
  set tmp := (scratch.drop 4).take (wc + g)
  set car := (scratch.drop (4 + wc + g)).take (wc + g - 1)
  set car32 := car.take 32
  have hwc : wc = 33 ∨ wc = 34 := by cases ex <;> simp [wc, WrapExtra.wc]
  have hcout_eq : cout = scratch[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz0_eq : z0 = scratch[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_eq : cin0 = scratch[2]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hs1_eq : s1w = scratch[3]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp : scratch = [cout, z0, cin0, s1w] ++ tmp ++ car ++ scratch.drop (3 + 2 * (wc + g)) := by
    have h0 := List.drop_eq_getElem_cons (l := scratch) (i := 0) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := scratch) (i := 1) (by omega)
    have h2 := List.drop_eq_getElem_cons (l := scratch) (i := 2) (by omega)
    have h3 := List.drop_eq_getElem_cons (l := scratch) (i := 3) (by omega)
    have h4 : scratch.drop 4 = tmp ++ scratch.drop (4 + wc + g) := by
      simpa [tmp, List.drop_drop, show 4 + (wc + g) = 4 + wc + g by omega] using (List.take_append_drop (wc + g) (scratch.drop 4)).symm
    have h5 : scratch.drop (4 + wc + g) = car ++ scratch.drop (3 + 2 * (wc + g)) := by
      simpa [car, List.drop_drop, show 4 + wc + g + (wc + g - 1) = 3 + 2 * (wc + g) by omega] using
        (List.take_append_drop (wc + g - 1) (scratch.drop (4 + wc + g))).symm
    rw [← hcout_eq] at h0; rw [← hz0_eq] at h1; rw [← hcin_eq] at h2; rw [← hs1_eq] at h3
    simp only [List.drop_zero] at h0
    conv_lhs => rw [h0, h1, h2, h3, h4, h5]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have hcnt := List.nodup_iff_count.mp (hsc_sp ▸ hnd)
  have hmem_sc : ∀ u ∈ [cout, z0, cin0, s1w] ++ tmp ++ car, u ∈ scratch := fun u hu => by
    rw [hsc_sp]; simp only [List.mem_append] at hu ⊢; tauto
  have hnd_v : view.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hnd_tmp : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hnd_s1 : (cin0 :: ((src ++ [z0]) ++ (view.drop 224 ++ [cout]) ++ car32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hv1 : List.count u (view.drop 224) ≤ List.count u view := by
      conv_rhs => rw [← List.take_append_drop 224 view]
      rw [List.count_append]; omega
    have hc1 : List.count u car32 ≤ List.count u car := by
      conv_rhs => rw [← List.take_append_drop 32 car]
      rw [List.count_append]; dsimp only [car32]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_s2 : (cin0 :: (tmp ++ view.take (wc + g) ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hv1 : List.count u (view.take (wc + g)) ≤ List.count u view := by
      conv_rhs => rw [← List.take_append_drop (wc + g) view]
      rw [List.count_append]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_cmp : (cout :: cin0 :: (view.drop 224 ++ src ++ car32)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hv1 : List.count u (view.drop 224) ≤ List.count u view := by
      conv_rhs => rw [← List.take_append_drop 224 view]
      rw [List.count_append]; omega
    have hc1 : List.count u car32 ≤ List.count u car := by
      conv_rhs => rw [← List.take_append_drop 32 car]
      rw [List.count_append]; dsimp only [car32]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_vd : (view.drop 224).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp hnd_v u
    conv at this => lhs; rw [← List.take_append_drop 224 view]; rw [List.count_append]
    omega
  have hnd_vt : (view.take (wc + g)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := List.nodup_iff_count.mp hnd_v u
    conv at this => lhs; rw [← List.take_append_drop (wc + g) view]; rw [List.count_append]
    omega
  have hcar32_len : car32.length = 32 := by simp [car32, car]; omega
  have htmp_len : tmp.length = wc + g := by simp [tmp]; omega
  have hcar_len : car.length = wc + g - 1 := by simp [car]; omega
  have hvt_len : (view.take (wc + g)).length = wc + g := by simp [hv]; omega
  have hcout_not_tmp : cout ∉ tmp := fun hm => by
    have := hcnt cout; have p := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
  have hs1_not_tmp : s1w ∉ tmp := fun hm => by
    have := hcnt s1w; have p := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
  have hcout_not_v : cout ∉ view := fun hm => by
    have := hcnt cout; have p := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
  set V := regValue view s.basis
  set V_hi := V / 2 ^ 224
  set V_lo := V % 2 ^ 224
  set d := regValue src s.basis
  have hd_lt : d < 2 ^ 32 := hs ▸ regValue_lt src s.basis
  have hV_lt256 : V < 2 ^ 256 := hv ▸ regValue_lt view s.basis
  have hVhi_lt : V_hi < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
    have hm : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by rw [← pow_add]
    rw [hm]; exact hV_lt256)
  have hVlo_lt : V_lo < 2 ^ 224 := Nat.mod_lt _ (Nat.two_pow_pos 224)
  have hV_sp : V = V_lo + 2 ^ 224 * V_hi := by
    have hdm := Nat.div_add_mod V (2 ^ 224); omega
  have hv_drop_val : regValue (view.drop 224) s.basis = V_hi := regValue_drop_eq view 224 (by omega) s.basis
  have hv_take_val : regValue (view.take 224) s.basis = V_lo := regValue_take_eq view 224 (by omega) s.basis
  set coutB : Bool := if isAdd then decide (2 ^ 32 ≤ V_hi + d) else decide (V_hi < d)
  set V_hi' : Nat := if isAdd then (V_hi + d) % 2 ^ 32 else (V_hi + 2 ^ 32 - d) % 2 ^ 32
  have hVhi'_lt : V_hi' < 2 ^ 32 := by dsimp only [V_hi']; split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  -- Unfold `foldWrapped32` into `step1 ++ step2 ++ step3`!
  have hfw_prog_c : foldWrapped32 isAdd ex g src view scratch =
      (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
       else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) ++
      (match (generalizing := false) ex with
       | .none => if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
                  else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC
       | .opp e =>
         [CX e cout] ++
         maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
         (if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
          else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC) ++
         maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
         [CX e cout]
       | .same e =>
         majority cout e z0 s1w ++
         [CX e cout] ++
         maskedConstant cout tmp secpC ++
         maskedConstant s1w tmp (2 * secpC) ++
         (if isAdd then addInPlace tmp (view.take (34 + g)) car cin0
          else subInPlace tmp (view.take (34 + g)) car cin0) ++
         maskedConstant s1w tmp (2 * secpC) ++
         maskedConstant cout tmp secpC ++
         [CX e cout] ++
         eraseCarry cout e z0 s1w) ++
      (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
       else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) := by cases ex <;> rfl
  rw [hfw_prog_c]
  rw [run_append, run_append]
  generalize ((m.take _).take _) = m1
  generalize ((m.take _).drop _) = m2
  generalize (m.drop _) = m3
  -- STEP 1: updates `view.drop 224 ++ [cout]`!
  set st1 := run (if isAdd then addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0
    else subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) m1 s
  have hst1 : st1.phase = s.phase ∧
      (∀ u, u ∉ view.drop 224 ++ [cout] → st1.basis u = s.basis u) ∧
      regValue (view.drop 224) st1.basis = V_hi' ∧
      st1.basis cout = coutB := by
    have hsz : regValue (src ++ [z0]) s.basis = d := by
      rw [regValue_append, show regValue [z0] s.basis = 0 by simp [regValue, hsc0 z0 (hmem_sc _ (by simp))], Nat.mul_zero, Nat.add_zero]
    have hvc : regValue (view.drop 224 ++ [cout]) s.basis = V_hi := by
      rw [regValue_append, hv_drop_val, show regValue [cout] s.basis = 0 by simp [regValue, hsc0 cout (hmem_sc _ (by simp))], Nat.mul_zero, Nat.add_zero]
    have hcin0 : s.basis cin0 = false := hsc0 cin0 (hmem_sc _ (by simp))
    have hcar0 : ∀ u ∈ car32, s.basis u = false := fun u hu => hsc0 u (hmem_sc _ (by simp [List.mem_of_mem_take hu]))
    have hvd_len : (view.drop 224).length = 32 := by simp [hv]
    by_cases his : isAdd = true
    · have hst1_eq : st1 = run (addInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) m1 s := by
        dsimp only [st1]; rw [if_pos his]
      have hadd := addInPlace_correct (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0 hnd_s1
        (by simp [hs, hv]) (by simp [hv, hcar32_len]) s m1 hcar0
      rw [← hst1_eq] at hadd
      have hrv := hadd.2.2
      rw [hsz, hvc, hcin0, Bool.toNat_false, Nat.add_zero, show (view.drop 224 ++ [cout]).length = 33 by simp [hv],
        Nat.mod_eq_of_lt (by omega)] at hrv
      have hsp1 : regValue (view.drop 224 ++ [cout]) st1.basis =
          regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat := by
        rw [regValue_append, hvd_len]; cases h : st1.basis cout <;> simp [regValue, h]
      have hlt32 : regValue (view.drop 224) st1.basis < 2 ^ 32 := hvd_len ▸ regValue_lt _ _
      have h1' : regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat = d + V_hi := hsp1.symm.trans hrv
      refine ⟨hadd.1, hadd.2.1, ?_, ?_⟩
      · dsimp only [V_hi']; rw [if_pos his]
        by_cases hge : 2 ^ 32 ≤ V_hi + d
        · have hm : (V_hi + d) % 2 ^ 32 = V_hi + d - 2 ^ 32 := by
            have hrew : V_hi + d = (V_hi + d - 2 ^ 32) + 2 ^ 32 := by omega
            conv_lhs => rw [hrew]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]; cases hc : st1.basis cout <;> simp [hc] at h1' <;> omega
        · rw [Nat.mod_eq_of_lt (by omega)]; cases hc : st1.basis cout <;> simp [hc] at h1' <;> omega
      · dsimp only [coutB]; rw [if_pos his]
        by_cases hge : 2 ^ 32 ≤ V_hi + d
        · rw [decide_eq_true hge]
          cases hc : st1.basis cout
          · simp [hc] at h1'; omega
          · rfl
        · rw [decide_eq_false hge]
          cases hc : st1.basis cout
          · rfl
          · simp [hc] at h1'; omega
    · have hst1_eq : st1 = run (subInPlace (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0) m1 s := by
        dsimp only [st1]; rw [if_neg his]
      have hsub := subInPlace_any_correct (src ++ [z0]) (view.drop 224 ++ [cout]) car32 cin0 hnd_s1
        (by simp [hs, hv]) (by simp [hv, hcar32_len]) s m1 hcar0
      rw [← hst1_eq] at hsub
      have hrv := hsub.2.2
      rw [hsz, hvc, hcin0, Bool.toNat_false, Nat.sub_zero, show (view.drop 224 ++ [cout]).length = 33 by simp [hv]] at hrv
      have hsp1 : regValue (view.drop 224 ++ [cout]) st1.basis =
          regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat := by
        rw [regValue_append, hvd_len]; cases h : st1.basis cout <;> simp [regValue, h]
      have hlt32 : regValue (view.drop 224) st1.basis < 2 ^ 32 := hvd_len ▸ regValue_lt _ _
      refine ⟨hsub.1, hsub.2.1, ?_, ?_⟩
      · by_cases hlt : V_hi < d
        · have hm : (V_hi + 2 ^ 33 - d) % 2 ^ 33 = 2 ^ 32 + (V_hi + 2 ^ 32 - d) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hm2 : (V_hi + 2 ^ 32 - d) % 2 ^ 32 = V_hi + 2 ^ 32 - d := Nat.mod_eq_of_lt (by omega)
          have h1' : regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat = 2 ^ 32 + (V_hi + 2 ^ 32 - d) := hsp1.symm.trans (hrv.trans hm)
          dsimp only [V_hi']; rw [if_neg his, hm2]
          cases hc : st1.basis cout <;> simp [hc] at h1' <;> omega
        · have hm : (V_hi + 2 ^ 33 - d) % 2 ^ 33 = V_hi - d := by
            have hrew : V_hi + 2 ^ 33 - d = (V_hi - d) + 2 ^ 33 := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (V_hi + 2 ^ 32 - d) % 2 ^ 32 = V_hi - d := by
            have hrew : V_hi + 2 ^ 32 - d = (V_hi - d) + 2 ^ 32 := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h1' : regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat = V_hi - d := hsp1.symm.trans (hrv.trans hm)
          dsimp only [V_hi']; rw [if_neg his, hm2]
          cases hc : st1.basis cout <;> simp [hc] at h1' <;> omega
      · by_cases hlt : V_hi < d
        · have hm : (V_hi + 2 ^ 33 - d) % 2 ^ 33 = 2 ^ 32 + (V_hi + 2 ^ 32 - d) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h1' : regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat = 2 ^ 32 + (V_hi + 2 ^ 32 - d) := hsp1.symm.trans (hrv.trans hm)
          dsimp only [coutB]; rw [if_neg his, decide_eq_true hlt]
          cases hc : st1.basis cout
          · simp [hc] at h1'; omega
          · rfl
        · have hm : (V_hi + 2 ^ 33 - d) % 2 ^ 33 = V_hi - d := by
            have hrew : V_hi + 2 ^ 33 - d = (V_hi - d) + 2 ^ 33 := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h1' : regValue (view.drop 224) st1.basis + 2 ^ 32 * (st1.basis cout).toNat = V_hi - d := hsp1.symm.trans (hrv.trans hm)
          dsimp only [coutB]; rw [if_neg his, decide_eq_false hlt]
          cases hc : st1.basis cout
          · rfl
          · simp [hc] at h1'; omega
  -- Extract key facts about `GoodFoldWrapped32`:
  have hcout_int : (coutB.toNat : Int) = if isAdd then (if V_hi + d < 2 ^ 32 then 0 else 1) else (if d ≤ V_hi then 0 else 1) := by
    dsimp only [coutB]; by_cases his : isAdd = true
    · rw [if_pos his, if_pos his]
      by_cases h : V_hi + d < 2 ^ 32
      · simp only [h, ↓reduceIte, decide_eq_false (show ¬(2 ^ 32 ≤ V_hi + d) by omega), Bool.toNat_false, CharP.cast_eq_zero]
      · simp only [h, ↓reduceIte, decide_eq_true (show 2 ^ 32 ≤ V_hi + d by omega), Bool.toNat_true, Nat.cast_one]
    · rw [if_neg his, if_neg his]
      by_cases h : V_hi < d <;> simp [h]
  set k : Int := (if isAdd then 1 else -1) * ((coutB.toNat : Int) + ex.val s.basis)
  set delta : Int := k * (secpC : Int)
  have hgood_un : 0 ≤ ((V_lo % 2 ^ (wc + g) : Nat) : Int) + delta ∧
      ((V_lo % 2 ^ (wc + g) : Nat) : Int) + delta < (2 ^ (wc + g) : Int) ∧
      (V_lo : Int) + delta + (2 ^ 224 : Int) * (V_hi' : Int) < (ECDSAAdd.p : Int) := by
    unfold GoodFoldWrapped32 at hgood
    simpa only [← hcout_int, V_hi, V_lo, V_hi', k, delta, wc] using hgood
  -- Frame facts after Step 1: `view.take 224`, `src`, `ex`, `z0, cin0, s1w, tmp, car` are untouched!
  have hdisj_sc : ∀ u ∈ [z0, cin0, s1w] ++ tmp ++ car, u ∉ view.drop 224 ++ [cout] := fun u hu hm => by
    have hc := hcnt u; have p1 := List.count_pos_iff.mpr hu
    rcases List.mem_append.mp hm with hv' | hc'
    · have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hv')
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [List.count_append, List.count_cons, List.count_nil] at hc p1; omega
    · simp only [List.mem_singleton] at hc'; subst hc'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hc p1; omega
  have hdisj_vt224 : ∀ u ∈ view.take 224, u ∉ view.drop 224 ++ [cout] := fun u hu hm => by
    rcases List.mem_append.mp hm with hv' | hc'
    · have hc := List.nodup_iff_count.mp ((List.take_append_drop 224 view).symm ▸ hnd_v) u
      have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hv'
      rw [List.count_append] at hc; omega
    · simp only [List.mem_singleton] at hc'; subst hc'; exact hcout_not_v (List.mem_of_mem_take hu)
  have hdisj_vt : ∀ u ∈ view.take (wc + g), u ∉ view.drop 224 ++ [cout] := fun u hu => by
    have hmem224 : u ∈ view.take 224 := by
      have h1' : view.take (wc + g) = (view.take 224).take (wc + g) := by rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h1'] at hu; exact List.mem_of_mem_take hu
    exact hdisj_vt224 u hmem224
  have hst1_vt : regValue (view.take (wc + g)) st1.basis = V_lo % 2 ^ (wc + g) := by
    have heq : regValue (view.take (wc + g)) st1.basis = regValue (view.take (wc + g)) s.basis :=
      regValue_congr _ _ _ (fun u hu => hst1.2.1 u (hdisj_vt u hu))
    rw [heq, regValue_take_eq view (wc + g) (by omega) s.basis]
    have hmod : V % 2 ^ (wc + g) = (V % 2 ^ 224) % 2 ^ (wc + g) := by
      have hdvd : 2 ^ (wc + g) ∣ 2 ^ 224 := Nat.pow_dvd_pow 2 (by omega)
      exact (Nat.mod_mod_of_dvd V hdvd).symm
    exact hmod
  have hst1_tmp0 : ∀ u ∈ tmp, st1.basis u = false := fun u hu => (hst1.2.1 u (hdisj_sc u (by simp [hu]))).trans (hsc0 u (hmem_sc _ (by simp [hu])))
  have hst1_car0 : ∀ u ∈ car, st1.basis u = false := fun u hu => (hst1.2.1 u (hdisj_sc u (by simp [hu]))).trans (hsc0 u (hmem_sc _ (by simp [hu])))
  have hst1_cin0 : st1.basis cin0 = false := (hst1.2.1 cin0 (hdisj_sc cin0 (by simp))).trans (hsc0 cin0 (hmem_sc _ (by simp)))
  have hst1_z0 : st1.basis z0 = false := (hst1.2.1 z0 (hdisj_sc z0 (by simp))).trans (hsc0 z0 (hmem_sc _ (by simp)))
  have hst1_s10 : st1.basis s1w = false := (hst1.2.1 s1w (hdisj_sc s1w (by simp))).trans (hsc0 s1w (hmem_sc _ (by simp)))
  have hsecpC_lt33 : secpC < 2 ^ (33 + g) := by
    have h1 : secpC < 2 ^ 33 := by unfold secpC; omega
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsecpC2_lt34 : 2 * secpC < 2 ^ (34 + g) := by
    have h1 : 2 * secpC < 2 ^ 34 := by unfold secpC; omega
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsecpC_lt34 : secpC < 2 ^ (34 + g) := by omega
  -- Helper: running `maskedAddConst` or `maskedSubConst` (or plain `addInPlace`/`subInPlace`) updates `view.take (wc + g)` by `+ delta`!
  set st2 := run (match (generalizing := false) ex with
    | .none =>
      if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
      else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC
    | .opp e =>
      [CX e cout] ++
      maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
      (if isAdd then maskedAddConst cout tmp (view.take (33 + g)) car cin0 secpC
       else maskedSubConst cout tmp (view.take (33 + g)) car cin0 secpC) ++
      maskedConstant e (view.take (33 + g)) (2 ^ (33 + g) - 1) ++
      [CX e cout]
    | .same e =>
      majority cout e z0 s1w ++
      [CX e cout] ++
      maskedConstant cout tmp secpC ++
      maskedConstant s1w tmp (2 * secpC) ++
      (if isAdd then addInPlace tmp (view.take (34 + g)) car cin0
       else subInPlace tmp (view.take (34 + g)) car cin0) ++
      maskedConstant s1w tmp (2 * secpC) ++
      maskedConstant cout tmp secpC ++
      [CX e cout] ++
      eraseCarry cout e z0 s1w) m2 st1
  have hst2 : st2.phase = st1.phase ∧
      (∀ u, u ∉ view.take (wc + g) → st2.basis u = st1.basis u) ∧
      (regValue (view.take (wc + g)) st2.basis : Int) = ((V_lo % 2 ^ (wc + g) : Nat) : Int) + delta := by
    cases ex with
    | none =>
      have hnd_m : (cout :: cin0 :: (tmp ++ view.take (33 + g) ++ car)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        have hv1 : List.count u (view.take (33 + g)) ≤ List.count u view := by
          conv_rhs => rw [← List.take_append_drop (33 + g) view]
          rw [List.count_append]; omega
        simp only [WrapExtra.toList, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hres := fw32_step2_none isAdd g hg cout cin0 tmp (view.take (33 + g)) car htmp_len (by simp [hv]; omega) (by rw [hcar_len]; dsimp only [wc, WrapExtra.wc]; omega)
        hnd_m st1 m2 coutB (V_lo % 2 ^ (33 + g)) hst1_vt (Nat.mod_lt _ (Nat.two_pow_pos _)) hst1.2.2.2
        hst1_tmp0 hst1_car0 hst1_cin0 (by
          dsimp only [delta, k, WrapExtra.val] at hgood_un; simpa only [add_zero] using ⟨hgood_un.1, hgood_un.2.1⟩)
      refine ⟨hres.1, hres.2.1, ?_⟩
      simpa only [delta, k, WrapExtra.val, add_zero] using hres.2.2
    | opp e =>
      have hnd_m : (e :: cout :: cin0 :: (tmp ++ view.take (33 + g) ++ car)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        have hv1 : List.count u (view.take (33 + g)) ≤ List.count u view := by
          conv_rhs => rw [← List.take_append_drop (33 + g) view]
          rw [List.count_append]; omega
        simp only [WrapExtra.toList, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hst1_e : st1.basis e = s.basis e := hst1.2.1 e (fun hm => by
        have := hcnt e
        rcases List.mem_append.mp hm with h' | h'
        · have p := List.count_pos_iff.mpr (List.mem_of_mem_drop h')
          simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
        · simp only [List.mem_singleton] at h'; subst h'
          simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)
      have hres := fw32_step2_opp isAdd g hg e cout cin0 tmp (view.take (33 + g)) car htmp_len (by simp [hv]; omega) (by rw [hcar_len]; dsimp only [wc, WrapExtra.wc]; omega)
        hnd_m st1 m2 (s.basis e) coutB (V_lo % 2 ^ (33 + g)) hst1_vt (Nat.mod_lt _ (Nat.two_pow_pos _)) hst1_e hst1.2.2.2
        hst1_tmp0 hst1_car0 hst1_cin0 (by
          dsimp only [delta, k, WrapExtra.val] at hgood_un; simpa only [sub_eq_add_neg] using ⟨hgood_un.1, hgood_un.2.1⟩)
      refine ⟨hres.1, hres.2.1, ?_⟩
      simpa only [delta, k, WrapExtra.val, sub_eq_add_neg] using hres.2.2
    | same e =>
      have hnd_m : (e :: cout :: z0 :: cin0 :: s1w :: (tmp ++ view.take (34 + g) ++ car)).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        have hv1 : List.count u (view.take (34 + g)) ≤ List.count u view := by
          conv_rhs => rw [← List.take_append_drop (34 + g) view]
          rw [List.count_append]; omega
        simp only [WrapExtra.toList, List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hst1_e : st1.basis e = s.basis e := hst1.2.1 e (fun hm => by
        have := hcnt e
        rcases List.mem_append.mp hm with h' | h'
        · have p := List.count_pos_iff.mpr (List.mem_of_mem_drop h')
          simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
        · simp only [List.mem_singleton] at h'; subst h'
          simp only [WrapExtra.toList, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)
      exact fw32_step2_same isAdd g hg e cout z0 cin0 s1w tmp (view.take (34 + g)) car htmp_len (by simp [hv]; omega) (by rw [hcar_len]; dsimp only [wc, WrapExtra.wc]; omega)
        hnd_m st1 m2 (s.basis e) coutB (V_lo % 2 ^ (34 + g)) hst1_vt (Nat.mod_lt _ (Nat.two_pow_pos _)) hst1_e hst1.2.2.2
        hst1_z0 hst1_s10 hst1_tmp0 hst1_car0 hst1_cin0 ⟨hgood_un.1, hgood_un.2.1⟩
  -- STEP 3: erase `cout` via exact 32-bit `compareLt`!
  have hst2_vd : regValue (view.drop 224) st2.basis = V_hi' :=
    (regValue_congr _ _ _ (fun u hu => hst2.2.1 u (fun hm => by
      have hmem224 : u ∈ view.take 224 := by
        have h1' : view.take (wc + g) = (view.take 224).take (wc + g) := by rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1'] at hm; exact List.mem_of_mem_take hm
      exact hdisj_vt224 u hmem224 (List.mem_append_left _ hu)))).trans hst1.2.2.1
  have hst2_src : regValue src st2.basis = d :=
    regValue_congr _ _ _ (fun u hu => by
      have h1' : u ∉ view.take (wc + g) := fun hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
        simp only [List.count_append] at this; omega
      have h2' : u ∉ view.drop 224 ++ [cout] := fun hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr hu
        rcases List.mem_append.mp hm with h' | h'
        · have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop h'); simp only [List.count_append] at this; omega
        · simp only [List.mem_singleton] at h'; subst h'; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
      exact (hst2.2.1 u h1').trans (hst1.2.1 u h2'))
  have hst2_cout : st2.basis cout = coutB := (hst2.2.1 cout (fun hm => hcout_not_v (List.mem_of_mem_take hm))).trans hst1.2.2.2
  have hst2_cin : st2.basis cin0 = false := (hst2.2.1 cin0 (fun hm => by
    have := hcnt cin0; have p := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans hst1_cin0
  have hst2_car32 : ∀ u ∈ car32, st2.basis u = false := fun u hu => (hst2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hu); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_take hm)
    simp only [List.count_append] at this; omega)).trans (hst1_car0 u (List.mem_of_mem_take hu))
  set st3 := run (if isAdd then compareLt none (view.drop 224) src car32 cin0 cout
    else notRegister (view.drop 224) ++ compareLt none (view.drop 224) src car32 cin0 cout ++ notRegister (view.drop 224)) m3 st2
  have hst3 : st3.phase = st2.phase ∧ (∀ u, u ≠ cout → st3.basis u = st2.basis u) ∧ st3.basis cout = false := by
    have hvd_len : (view.drop 224).length = 32 := by simp [hv]
    by_cases his : isAdd = true
    · simp only [st3, if_pos his]
      have hu2 := compareLt_correct none (view.drop 224) src car32 cin0 cout hnd_cmp (by simp) (by simp [hs, hv]) (by simp [hs, hcar32_len]) st2 m3 hst2_cin hst2_car32
      refine ⟨hu2.1, hu2.2.1, ?_⟩
      rw [hu2.2.2, hst2_cout, hst2_vd, hst2_src, controlValue, Bool.true_and]
      have heq : decide (V_hi' < d) = coutB := by
        dsimp only [V_hi', coutB]; rw [if_pos his, if_pos his]
        by_cases hge : 2 ^ 32 ≤ V_hi + d
        · have hm : (V_hi + d) % 2 ^ 32 = V_hi + d - 2 ^ 32 := by
            have hrew : V_hi + d = (V_hi + d - 2 ^ 32) + 2 ^ 32 := by omega
            conv_lhs => rw [hrew]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, decide_eq_true hge, decide_eq_true (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega), decide_eq_false hge, decide_eq_false (by omega)]
      rw [heq, Bool.xor_self]
    · simp only [st3, if_neg his, run_append]
      generalize ((m3.take _).take _) = n1; generalize ((m3.take _).drop _) = n2; generalize (m3.drop _) = n3
      set u1 := run (notRegister (view.drop 224)) n1 st2
      have hu1 := notRegister_correct (view.drop 224) hnd_vd st2 n1; change u1 = _ at hu1
      have hcout_nvd : cout ∉ view.drop 224 := fun hm => hcout_not_v (List.mem_of_mem_drop hm)
      have hcin_nvd : cin0 ∉ view.drop 224 := fun hm => by
        have := hcnt cin0; have p := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
      have hsrc_nvd : ∀ u ∈ src, u ∉ view.drop 224 := fun u hu hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
        simp only [List.count_append] at this; omega
      have hcar_nvd : ∀ u ∈ car32, u ∉ view.drop 224 := fun u hu hm => by
        have := hcnt u; have p1 := List.count_pos_iff.mpr (List.mem_of_mem_take hu); have p2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm)
        simp only [List.count_append] at this; omega
      have hu1_vd : regValue (view.drop 224) u1.basis = 2 ^ 32 - 1 - V_hi' := by
        have hc : regValue (view.drop 224) u1.basis = regValue (view.drop 224) (fun u => !st2.basis u) :=
          regValue_congr _ _ _ (fun u hu => by rw [hu1]; simp [hu])
        rw [hc, regValue_complement, hst2_vd, hvd_len]
      have hu1_src : regValue src u1.basis = d :=
        (regValue_congr _ _ _ (fun u hu => by rw [hu1]; simp [hsrc_nvd u hu])).trans hst2_src
      have hu1_cout : u1.basis cout = coutB := by rw [hu1]; simp [hcout_nvd, hst2_cout]
      have hu1_cin : u1.basis cin0 = false := by rw [hu1]; simp [hcin_nvd, hst2_cin]
      have hu1_car : ∀ u ∈ car32, u1.basis u = false := fun u hu => by rw [hu1]; simp [hcar_nvd u hu, hst2_car32 u hu]
      set u2 := run (compareLt none (view.drop 224) src car32 cin0 cout) n2 u1
      have hu2 := compareLt_correct none (view.drop 224) src car32 cin0 cout hnd_cmp (by simp) (by simp [hs, hv]) (by simp [hs, hcar32_len]) u1 n2 hu1_cin hu1_car
      have hu2_cout : u2.basis cout = false := by
        rw [hu2.2.2, hu1_cout, hu1_vd, hu1_src, controlValue, Bool.true_and]
        have heq : decide (2 ^ 32 - 1 - V_hi' < d) = coutB := by
          dsimp only [V_hi', coutB]; rw [if_neg his, if_neg his]
          by_cases hlt : V_hi < d
          · have hm : (V_hi + 2 ^ 32 - d) % 2 ^ 32 = V_hi + 2 ^ 32 - d := Nat.mod_eq_of_lt (by omega)
            rw [hm, decide_eq_true hlt, decide_eq_true (by omega)]
          · have hm : (V_hi + 2 ^ 32 - d) % 2 ^ 32 = V_hi - d := by
              have hrew : V_hi + 2 ^ 32 - d = (V_hi - d) + 2 ^ 32 := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm, decide_eq_false hlt, decide_eq_false (by omega)]
        rw [heq, Bool.xor_self]
      have hu3 := notRegister_correct (view.drop 224) hnd_vd u2 n3
      refine ⟨(by rw [hu3]; exact hu2.1.trans (by rw [hu1])), fun u hu => ?_, by rw [hu3]; simp [hcout_nvd, hu2_cout]⟩
      rw [hu3]; dsimp only
      by_cases huv : u ∈ view.drop 224
      · simp only [huv, ↓reduceIte]; rw [hu2.2.1 u hu, hu1]; simp [huv]
      · simp only [huv, ↓reduceIte]; rw [hu2.2.1 u hu, hu1]; simp [huv]
  -- Combine Steps 1..3 to prove exact `regValue view st3.basis`!
  have hst3_v : regValue view st3.basis = regValue view st2.basis :=
    regValue_congr _ _ _ (fun u hu => hst3.2.1 u (fun eq => hcout_not_v (eq ▸ hu)))
  have hst2_vlo : (regValue (view.take 224) st2.basis : Int) = (V_lo : Int) + delta := by
    have hsp : view.take 224 = view.take (wc + g) ++ (view.take 224).drop (wc + g) := by
      have h := (List.take_append_drop (wc + g) (view.take 224)).symm
      rwa [List.take_take, Nat.min_eq_left (by omega)] at h
    have hfr : ∀ u ∈ (view.take 224).drop (wc + g), st2.basis u = s.basis u := fun u hu => by
      have hu224 : u ∈ view.take 224 := List.mem_of_mem_drop hu
      have hnt : u ∉ view.take (wc + g) := fun hm => by
        have hnd224 : (view.take 224).Nodup := by
          apply List.nodup_iff_count.mpr; intro x; have := List.nodup_iff_count.mp hnd_v x
          conv at this => lhs; rw [← List.take_append_drop 224 view]; rw [List.count_append]
          omega
        have hc := List.nodup_iff_count.mp (hsp ▸ hnd224) u
        have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu
        rw [List.count_append] at hc; omega
      exact (hst2.2.1 u hnt).trans (hst1.2.1 u (hdisj_vt224 u hu224))
    have hdr_eq : regValue ((view.take 224).drop (wc + g)) st2.basis = regValue ((view.take 224).drop (wc + g)) s.basis :=
      regValue_congr _ _ _ hfr
    have hs_eq : regValue (view.take 224) s.basis =
        regValue (view.take (wc + g)) s.basis + 2 ^ (wc + g) * regValue ((view.take 224).drop (wc + g)) s.basis := by
      conv_lhs => rw [hsp]
      rw [regValue_append, hvt_len]
    have h2_eq : regValue (view.take 224) st2.basis =
        regValue (view.take (wc + g)) st2.basis + 2 ^ (wc + g) * regValue ((view.take 224).drop (wc + g)) st2.basis := by
      conv_lhs => rw [hsp]
      rw [regValue_append, hvt_len]
    have hvt_s : regValue (view.take (wc + g)) s.basis = V_lo % 2 ^ (wc + g) := by
      rw [regValue_take_eq view (wc + g) (by omega) s.basis]
      exact (Nat.mod_mod_of_dvd V (Nat.pow_dvd_pow 2 (by omega))).symm
    rw [h2_eq, hdr_eq]; rw [hv_take_val, hvt_s] at hs_eq
    have h2i : (regValue (view.take (wc + g)) st2.basis : Int) + (2 ^ (wc + g) : Int) * (regValue ((view.take 224).drop (wc + g)) s.basis : Int) =
        ((V_lo % 2 ^ (wc + g) : Nat) : Int) + delta + (2 ^ (wc + g) : Int) * (regValue ((view.take 224).drop (wc + g)) s.basis : Int) := by
      rw [hst2.2.2]
    have hsi : (V_lo : Int) = ((V_lo % 2 ^ (wc + g) : Nat) : Int) + (2 ^ (wc + g) : Int) * (regValue ((view.take 224).drop (wc + g)) s.basis : Int) := by
      exact_mod_cast hs_eq
    push_cast; linarith
  have hst2_v_int : (regValue view st2.basis : Int) = (V_lo : Int) + delta + (2 ^ 224 : Int) * (V_hi' : Int) := by
    have hsp : view = view.take 224 ++ view.drop 224 := (List.take_append_drop 224 view).symm
    have h2 : regValue view st2.basis = regValue (view.take 224) st2.basis + 2 ^ 224 * regValue (view.drop 224) st2.basis := by
      conv_lhs => rw [hsp]
      rw [regValue_append, show (view.take 224).length = 224 by simp [hv]]
    rw [h2, hst2_vd]; push_cast; rw [hst2_vlo]
  change st3.phase = s.phase ∧ (∀ u, u ∉ view → st3.basis u = s.basis u) ∧ regValue view st3.basis < ECDSAAdd.p ∧ _
  refine ⟨hst3.1.trans (hst2.1.trans hst1.1), fun u hu => ?_, ?_, ?_⟩
  · by_cases huc : u = cout
    · subst huc; rw [hst3.2.2, hsc0 cout (hmem_sc _ (by simp))]
    · rw [hst3.2.1 u huc, hst2.2.1 u (fun hm => hu (List.mem_of_mem_take hm)), hst1.2.1 u (fun hm => by
        rcases List.mem_append.mp hm with h' | h'
        · exact hu (List.mem_of_mem_drop h')
        · exact huc (List.mem_singleton.mp h'))]
  · have hlt_i : ((regValue view st3.basis : Nat) : Int) < (ECDSAAdd.p : Int) := by
      rw [hst3_v, hst2_v_int]; exact hgood_un.2.2
    exact Int.ofNat_lt.mp hlt_i
  · -- Prove exact congruence in `ECDSAAdd.Fp`!
    have hhi_int : (V_hi' : Int) = (V_hi : Int) + (if isAdd then 1 else -1) * ((d : Int) - (2 ^ 32 : Int) * (coutB.toNat : Int)) := by
      dsimp only [V_hi', coutB]
      by_cases his : isAdd = true
      · rw [if_pos his, if_pos his, if_pos his]
        by_cases hge : 2 ^ 32 ≤ V_hi + d
        · have hm : (V_hi + d) % 2 ^ 32 = V_hi + d - 2 ^ 32 := by
            have hrew : V_hi + d = (V_hi + d - 2 ^ 32) + 2 ^ 32 := by omega
            conv_lhs => rw [hrew]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, decide_eq_true hge]; simp only [Bool.toNat_true]; omega
        · rw [Nat.mod_eq_of_lt (by omega), decide_eq_false hge]; simp only [Bool.toNat_false]; omega
      · rw [if_neg his, if_neg his, if_neg his]
        by_cases hlt : V_hi < d
        · have hm : (V_hi + 2 ^ 32 - d) % 2 ^ 32 = V_hi + 2 ^ 32 - d := Nat.mod_eq_of_lt (by omega)
          rw [hm, decide_eq_true hlt]; simp only [Bool.toNat_true]; omega
        · have hm : (V_hi + 2 ^ 32 - d) % 2 ^ 32 = V_hi - d := by
            have hrew : V_hi + 2 ^ 32 - d = (V_hi - d) + 2 ^ 32 := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm, decide_eq_false hlt]; simp only [Bool.toNat_false]; omega
    have hV_i : (V : Int) = (V_lo : Int) + (2 ^ 224 : Int) * (V_hi : Int) := by exact_mod_cast hV_sp
    have hst3_v_int : (regValue view st3.basis : Int) = (V_lo : Int) + delta + (2 ^ 224 : Int) * (V_hi' : Int) := by rw [hst3_v]; exact hst2_v_int
    have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hst3_v_int
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hcast
    have hhi_fp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hhi_int
    have hV_fp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hV_i
    have h256 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = ((2 ^ 256 : Nat) : ECDSAAdd.Fp) := by
      rw [← Nat.cast_mul, ← pow_add]
    have hc_fp : (secpC : ECDSAAdd.Fp) = ((2 ^ 256 : Nat) : ECDSAAdd.Fp) := secpC_fp_eq.symm
    rw [hcast]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at hhi_fp hV_fp
    dsimp only [delta, k]
    have h224' : ((2 : ECDSAAdd.Fp) ^ 224) = ((2 ^ 224 : Nat) : ECDSAAdd.Fp) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have h32' : ((2 : ECDSAAdd.Fp) ^ 32) = ((2 ^ 32 : Nat) : ECDSAAdd.Fp) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    simp only [h224', h32'] at hhi_fp hV_fp ⊢
    by_cases his : isAdd = true
    · simp only [if_pos his, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_natCast] at hhi_fp ⊢
      rw [hhi_fp, hc_fp]
      generalize ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = A at hV_fp h256 ⊢
      generalize ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B at h256 ⊢
      generalize ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = C at h256 ⊢
      linear_combination hV_fp.symm - (coutB.toNat : ECDSAAdd.Fp) * h256
    · simp only [if_neg his, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_natCast] at hhi_fp ⊢
      rw [hhi_fp, hc_fp]
      generalize ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = A at hV_fp h256 ⊢
      generalize ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B at h256 ⊢
      generalize ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = C at h256 ⊢
      linear_combination hV_fp.symm + (coutB.toNat : ECDSAAdd.Fp) * h256

/-- Tight bad-value cardinality for `GoodFoldWrapped32`: `≤ 1 * 2 ^ (256 - g)`! -/
theorem goodFoldWrapped32_bad_card (isAdd : Bool) (wc g d : Nat) (eVal : Int)
    (hg : 6 ≤ g) (hg27 : g ≤ 27) (hd : d < 2 ^ 32)
    (hmode : (wc = 33 ∧ -1 ≤ eVal ∧ eVal ≤ 0) ∨ (wc = 34 ∧ 0 ≤ eVal ∧ eVal ≤ 1)) :
    (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 isAdd wc g d eVal x.val)).card ≤
      2 ^ (256 - g) := by
  have hp_lt : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
  set M : Nat := if wc = 34 then 2 * secpC else secpC
  have hwc_le : wc + g ≤ 224 := by rcases hmode with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
  let coutOf : Nat → Int := fun V_hi =>
    if isAdd then (if V_hi + d < 2 ^ 32 then 0 else 1) else (if d ≤ V_hi then 0 else 1)
  let deltaOf : Nat → Int := fun V_hi =>
    (if isAdd then (1 : Int) else -1) * (coutOf V_hi + eVal) * (secpC : Int)
  let Vhi'Of : Nat → Nat := fun V_hi =>
    if isAdd then (V_hi + d) % 2 ^ 32 else (V_hi + 2 ^ 32 - d) % 2 ^ 32
  have hdel_abs : ∀ V_hi, -(M : Int) ≤ deltaOf V_hi ∧ deltaOf V_hi ≤ (M : Int) := fun V_hi => by
    have hc01 : 0 ≤ coutOf V_hi ∧ coutOf V_hi ≤ 1 := by dsimp only [coutOf]; cases isAdd <;> split_ifs <;> omega
    have hsc_nn : (0 : Int) ≤ (secpC : Int) := Int.natCast_nonneg _
    dsimp only [deltaOf, M]
    rcases hmode with ⟨rfl, he1, he2⟩ | ⟨rfl, he1, he2⟩
    · simp only [show (33 : Nat) ≠ 34 by decide, ↓reduceIte]
      cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith
    · simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith
  let B1 := Finset.univ.filter (fun x : ECDSAAdd.Fp =>
    let sl : Int := (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int)
    let del := deltaOf (x.val / 2 ^ 224)
    ¬ (0 ≤ sl + del ∧ sl + del < (2 ^ (wc + g) : Int)))
  let B2 := Finset.univ.filter (fun x : ECDSAAdd.Fp =>
    let sl : Int := (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int)
    let del := deltaOf (x.val / 2 ^ 224)
    0 ≤ sl + del ∧ sl + del < (2 ^ (wc + g) : Int) ∧
    (ECDSAAdd.p : Int) ≤ ((x.val % 2 ^ 224 : Nat) : Int) + del + (2 ^ 224 : Int) * (Vhi'Of (x.val / 2 ^ 224) : Int))
  have hsub : Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 isAdd wc g d eVal x.val) ⊆ B1 ∪ B2 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, GoodFoldWrapped32] at hx ⊢
    by_cases h1 : 0 ≤ (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int) + deltaOf (x.val / 2 ^ 224) ∧
        (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int) + deltaOf (x.val / 2 ^ 224) < (2 ^ (wc + g) : Int)
    · right; refine ⟨h1.1, h1.2, ?_⟩; dsimp only [deltaOf, coutOf, Vhi'Of] at h1 ⊢; omega
    · left; exact h1
  have hB1 : B1.card ≤ M * 2 ^ (256 - wc - g) := by
    let f : ECDSAAdd.Fp → Nat × Nat × Nat := fun x =>
      let V_hi := x.val / 2 ^ 224
      let mid := (x.val % 2 ^ 224) / 2 ^ (wc + g)
      let sl := (x.val % 2 ^ 224) % 2 ^ (wc + g)
      let del := deltaOf V_hi
      (V_hi, mid, if 0 ≤ del then 2 ^ (wc + g) - 1 - sl else sl)
    let T : Finset (Nat × Nat × Nat) :=
      Finset.range (2 ^ 32) ×ˢ (Finset.range (2 ^ (224 - (wc + g))) ×ˢ Finset.range M)
    have hmaps : Set.MapsTo f (B1 : Set ECDSAAdd.Fp) (T : Set (Nat × Nat × Nat)) := fun x hx => by
      simp only [Finset.mem_coe, B1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, f]
      have hVlt : x.val < 2 ^ 256 := (ZMod.val_lt x).trans hp_lt
      have hVhi : x.val / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
        have hm : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by rw [← pow_add]
        rw [hm]; exact hVlt)
      have hmid : (x.val % 2 ^ 224) / 2 ^ (wc + g) < 2 ^ (224 - (wc + g)) := Nat.div_lt_of_lt_mul (by
        have hm : 2 ^ (wc + g) * 2 ^ (224 - (wc + g)) = 2 ^ 224 := by rw [← pow_add]; congr 1; omega
        rw [hm]; exact Nat.mod_lt _ (Nat.two_pow_pos 224))
      have hsl_lt : (x.val % 2 ^ 224) % 2 ^ (wc + g) < 2 ^ (wc + g) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have habs := hdel_abs (x.val / 2 ^ 224)
      refine ⟨hVhi, hmid, ?_⟩
      have hpow_cast : ((2 ^ (wc + g) : Nat) : Int) = (2 ^ (wc + g) : Int) := by push_cast; rfl
      split_ifs with hnn
      · have hfail : ((2 ^ (wc + g) : Nat) : Int) ≤ (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int) + deltaOf (x.val / 2 ^ 224) := by
          rw [hpow_cast]; by_contra hlt; push_neg at hlt; exact hx ⟨by omega, hlt⟩
        omega
      · have hfail : (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int) + deltaOf (x.val / 2 ^ 224) < 0 := by
          by_contra hge; push_neg at hge; exact hx ⟨hge, by rw [← hpow_cast]; omega⟩
        omega
    have hinj : Set.InjOn f (B1 : Set ECDSAAdd.Fp) := fun a _ b _ heq => by
      have h1 := congrArg (fun p => p.1) heq
      have h2 := congrArg (fun p => p.2.1) heq
      have h3 := congrArg (fun p => p.2.2) heq
      dsimp only [f] at h1 h2 h3
      rw [h1] at h3
      have ha_sl := Nat.mod_lt (a.val % 2 ^ 224) (Nat.two_pow_pos (wc + g))
      have hb_sl := Nat.mod_lt (b.val % 2 ^ 224) (Nat.two_pow_pos (wc + g))
      have hsl : (a.val % 2 ^ 224) % 2 ^ (wc + g) = (b.val % 2 ^ 224) % 2 ^ (wc + g) := by
        split_ifs at h3 <;> omega
      have hlo : a.val % 2 ^ 224 = b.val % 2 ^ 224 := by
        rw [← Nat.div_add_mod (a.val % 2 ^ 224) (2 ^ (wc + g)), ← Nat.div_add_mod (b.val % 2 ^ 224) (2 ^ (wc + g)), h2, hsl]
      exact ZMod.val_injective ECDSAAdd.p (by
        rw [← Nat.div_add_mod a.val (2 ^ 224), ← Nat.div_add_mod b.val (2 ^ 224), h1, hlo])
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    simp only [T, Finset.card_product, Finset.card_range] at hcard
    have hpow : 2 ^ 32 * (2 ^ (224 - (wc + g)) * M) = M * 2 ^ (256 - wc - g) := by
      calc 2 ^ 32 * (2 ^ (224 - (wc + g)) * M) = M * (2 ^ 32 * 2 ^ (224 - (wc + g))) := by ring
        _ = M * 2 ^ (32 + (224 - (wc + g))) := by rw [← pow_add]
        _ = M * 2 ^ (256 - wc - g) := by congr 2; omega
    rwa [hpow] at hcard
  have hB2 : B2.card ≤ secpC := by
    -- On `B2`, `V'(x) = (x % 2^224) + del + 2^224 * Vhi'` lies in `[p, 2^256)` and equals `x + const` in `Fp`!
    let V' : ECDSAAdd.Fp → Int := fun x =>
      ((x.val % 2 ^ 224 : Nat) : Int) + deltaOf (x.val / 2 ^ 224) + (2 ^ 224 : Int) * (Vhi'Of (x.val / 2 ^ 224) : Int)
    let f : ECDSAAdd.Fp → Fin secpC := fun x =>
      ⟨(V' x - (ECDSAAdd.p : Int)).toNat % secpC, Nat.mod_lt _ (by unfold secpC; omega)⟩
    have hV'_lt : ∀ x ∈ B2, V' x < (2 ^ 256 : Int) := fun x hx => by
      simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hVlo_dm : x.val % 2 ^ 224 = (x.val % 2 ^ 224) % 2 ^ (wc + g) + 2 ^ (wc + g) * ((x.val % 2 ^ 224) / 2 ^ (wc + g)) := by
        have := Nat.div_add_mod (x.val % 2 ^ 224) (2 ^ (wc + g)); omega
      have hdiv_lt : (x.val % 2 ^ 224) / 2 ^ (wc + g) < 2 ^ (224 - (wc + g)) := Nat.div_lt_of_lt_mul (by
        have hm : 2 ^ (wc + g) * 2 ^ (224 - (wc + g)) = 2 ^ 224 := by rw [← pow_add]; congr 1; omega
        rw [hm]; exact Nat.mod_lt _ (Nat.two_pow_pos 224))
      have hVlo'_lt : ((x.val % 2 ^ 224 : Nat) : Int) + deltaOf (x.val / 2 ^ 224) < (2 ^ 224 : Int) := by
        have hdm_i : ((x.val % 2 ^ 224 : Nat) : Int) =
            (((x.val % 2 ^ 224) % 2 ^ (wc + g) : Nat) : Int) + (2 ^ (wc + g) : Int) * (((x.val % 2 ^ 224) / 2 ^ (wc + g) : Nat) : Int) := by
          exact_mod_cast hVlo_dm
        have hmul_pow : (2 ^ (wc + g) : Int) * (2 ^ (224 - (wc + g)) : Int) = (2 ^ 224 : Int) := by
          rw [← pow_add]; congr 1; omega
        have hle1 : (((x.val % 2 ^ 224) / 2 ^ (wc + g) : Nat) : Int) + 1 ≤ (2 ^ (224 - (wc + g)) : Int) := by exact_mod_cast hdiv_lt
        have hpos : (0 : Int) < (2 ^ (wc + g) : Int) := by positivity
        nlinarith [hx.2.1]
      have hVhi'_lt : Vhi'Of (x.val / 2 ^ 224) < 2 ^ 32 := by dsimp only [Vhi'Of]; split_ifs <;> exact Nat.mod_lt _ (Nat.two_pow_pos 32)
      have h256 : (2 ^ 224 : Int) * (2 ^ 32 : Int) = (2 ^ 256 : Int) := by rw [← pow_add]
      have hle2 : (Vhi'Of (x.val / 2 ^ 224) : Int) + 1 ≤ (2 ^ 32 : Int) := by exact_mod_cast hVhi'_lt
      dsimp only [V']; nlinarith
    have hV'_fp : ∀ x : ECDSAAdd.Fp, (V' x : ECDSAAdd.Fp) =
        x + (if isAdd then (1 : ECDSAAdd.Fp) else -1) *
          (((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (d : ECDSAAdd.Fp) + ((2 ^ 256 : Nat) : ECDSAAdd.Fp) * (eVal : ECDSAAdd.Fp)) := fun x => by
      have hVlt : x.val < 2 ^ 256 := (ZMod.val_lt x).trans hp_lt
      have hVhi : x.val / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by
        have hm : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by rw [← pow_add]
        rw [hm]; exact hVlt)
      have hhi_int : (Vhi'Of (x.val / 2 ^ 224) : Int) =
          ((x.val / 2 ^ 224 : Nat) : Int) + (if isAdd then 1 else -1) * ((d : Int) - (2 ^ 32 : Int) * coutOf (x.val / 2 ^ 224)) := by
        dsimp only [Vhi'Of, coutOf]; cases isAdd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hle : d ≤ x.val / 2 ^ 224
          · have hm : (x.val / 2 ^ 224 + 2 ^ 32 - d) % 2 ^ 32 = x.val / 2 ^ 224 - d := by
              have hrew : x.val / 2 ^ 224 + 2 ^ 32 - d = (x.val / 2 ^ 224 - d) + 2 ^ 32 := by omega
              rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; simp only [hle, ↓reduceIte]; omega
          · have hm : (x.val / 2 ^ 224 + 2 ^ 32 - d) % 2 ^ 32 = x.val / 2 ^ 224 + 2 ^ 32 - d := Nat.mod_eq_of_lt (by omega)
            rw [hm]; simp only [hle, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          by_cases hlt : x.val / 2 ^ 224 + d < 2 ^ 32
          · rw [Nat.mod_eq_of_lt hlt]; simp only [hlt, ↓reduceIte]; omega
          · have hm : (x.val / 2 ^ 224 + d) % 2 ^ 32 = x.val / 2 ^ 224 + d - 2 ^ 32 := by
              have hrew : x.val / 2 ^ 224 + d = (x.val / 2 ^ 224 + d - 2 ^ 32) + 2 ^ 32 := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm]; simp only [hlt, ↓reduceIte]; omega
      have hV_i : (x.val : Int) = ((x.val % 2 ^ 224 : Nat) : Int) + (2 ^ 224 : Int) * ((x.val / 2 ^ 224 : Nat) : Int) := by
        have hdm := Nat.div_add_mod x.val (2 ^ 224); exact_mod_cast (by omega : x.val = x.val % 2 ^ 224 + 2 ^ 224 * (x.val / 2 ^ 224))
      have hhi_fp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hhi_int
      have hV_fp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hV_i
      have h256 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = ((2 ^ 256 : Nat) : ECDSAAdd.Fp) := by
        rw [← Nat.cast_mul, ← pow_add]
      have h224c : ((2 : ECDSAAdd.Fp) ^ 224) = ((2 ^ 224 : Nat) : ECDSAAdd.Fp) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      have h32c : ((2 : ECDSAAdd.Fp) ^ 32) = ((2 ^ 32 : Nat) : ECDSAAdd.Fp) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      have hx_cast : ((x.val : Nat) : ECDSAAdd.Fp) = x := ZMod.natCast_zmod_val x
      dsimp only [V', deltaOf]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, hx_cast, h224c, h32c] at hhi_fp hV_fp ⊢
      cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg] at hhi_fp ⊢
      · rw [hhi_fp, ← secpC_fp_eq]
        generalize ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = A at hV_fp h256 ⊢
        generalize ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B at h256 ⊢
        generalize ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = C at h256 ⊢
        linear_combination hV_fp.symm + (coutOf (x.val / 2 ^ 224) : ECDSAAdd.Fp) * h256
      · rw [hhi_fp, ← secpC_fp_eq]
        generalize ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = A at hV_fp h256 ⊢
        generalize ((2 ^ 32 : Nat) : ECDSAAdd.Fp) = B at h256 ⊢
        generalize ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = C at h256 ⊢
        linear_combination hV_fp.symm - (coutOf (x.val / 2 ^ 224) : ECDSAAdd.Fp) * h256
    have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun a ha b hb heq => by
      have ha' : a ∈ B2 := ha; have hb' : b ∈ B2 := hb
      have h1 := congrArg Fin.val heq; dsimp only [f] at h1
      have ha_lo : (ECDSAAdd.p : Int) ≤ V' a := (Finset.mem_filter.mp ha').2.2.2
      have hb_lo : (ECDSAAdd.p : Int) ≤ V' b := (Finset.mem_filter.mp hb').2.2.2
      have ha_hi := hV'_lt a ha'
      have hb_hi := hV'_lt b hb'
      have hpc : (ECDSAAdd.p : Int) + (secpC : Int) = (2 ^ 256 : Int) := by exact_mod_cast secp_p_add_c
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      have hVeq : V' a = V' b := by omega
      have hfp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hVeq
      dsimp only at hfp
      rw [hV'_fp a, hV'_fp b] at hfp
      exact add_right_cancel hfp
    have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  have htot : (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 isAdd wc g d eVal x.val)).card ≤
      M * 2 ^ (256 - wc - g) + secpC :=
    ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add hB1 hB2)
  refine htot.trans ?_
  have hpow1 : 1 ≤ 2 ^ (256 - wc - g) := Nat.one_le_pow _ 2 (by decide)
  rcases hmode with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
  · have hM : M = secpC := by simp [M]
    rw [hM]
    have hsecp : secpC + 1 ≤ 2 ^ 33 := by unfold secpC; omega
    have hsplit : 2 ^ (256 - g) = 2 ^ 33 * 2 ^ (256 - 33 - g) := by rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have hle1 : secpC ≤ 2 ^ (256 - 33 - g) := by
      have h33 : 33 ≤ 256 - 33 - g := by omega
      have hsc : secpC ≤ 2 ^ 33 := by unfold secpC; omega
      exact hsc.trans (Nat.pow_le_pow_right (by decide) h33)
    nlinarith
  · have hM : M = 2 * secpC := by simp [M]
    rw [hM]
    have hsecp : 2 * secpC + 1 ≤ 2 ^ 34 := by unfold secpC; omega
    have hsplit : 2 ^ (256 - g) = 2 ^ 34 * 2 ^ (256 - 34 - g) := by rw [← pow_add]; congr 1; omega
    rw [hsplit]
    have hle1 : secpC ≤ 2 ^ (256 - 34 - g) := by
      have h33 : 33 ≤ 256 - 34 - g := by omega
      have hsc : secpC ≤ 2 ^ 33 := by unfold secpC; omega
      exact hsc.trans (Nat.pow_le_pow_right (by decide) h33)
    nlinarith

attribute [local irreducible] mul977KeepN mul977UnkeepN subKeep2xFwd subKeep2xRev foldWrapped32

-- ============================================================================
-- SECTION 5B: DATA-DRIVEN `SQC_STRK` SCHEDULE, `sqcStrkCoreSub` & CARDINALITY
-- ============================================================================

private theorem run_meas_zero_irrel (p : Program) (st : State) (r1 r2 : List Bool)
    (hm0 : measurementCount p = 0) : run p r1 st = run p r2 st := by
  induction p generalizing st r1 r2 with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [measurementCount, run] at hm0 ⊢
    all_goals exact ih _ _ _ hm0

private theorem yLimb_disj_nodup (yReg : List Wire) (hy : yReg.length = 256) (hnd : yReg.Nodup)
    (i0 i1 : Nat) (h0 : i0 < 8) (h1 : i1 < 8) (hne : i0 ≠ i1) :
    (yLimb yReg i0 ++ yLimb yReg i1).Nodup := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hlt : ∀ a b, a < b → b < 8 → (yLimb yReg a ++ yLimb yReg b).Nodup := by
    intro a b hab hb
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hsp : yReg = yReg.take (32 * a + 32) ++ yReg.drop (32 * a + 32) := (List.take_append_drop _ yReg).symm
    have hca : List.count u (yLimb yReg a) ≤ List.count u (yReg.take (32 * a + 32)) := by
      have h1' : yReg.take (32 * a + 32) = yReg.take (32 * a) ++ yLimb yReg a := by
        simpa [yLimb] using List.take_add (i := 32 * a) (j := 32) (l := yReg)
      rw [h1', List.count_append]; omega
    have hcb : List.count u (yLimb yReg b) ≤ List.count u (yReg.drop (32 * a + 32)) := by
      have hsub : yLimb yReg b = ((yReg.drop (32 * a + 32)).drop (32 * b - (32 * a + 32))).take 32 := by
        simp [yLimb, List.drop_drop, show (32 * a + 32) + (32 * b - (32 * a + 32)) = 32 * b by omega]
      rw [hsub]
      set r := yReg.drop (32 * a + 32)
      have ha' := (List.take_append_drop (32 * b - (32 * a + 32)) r).symm
      have hb' := (List.take_append_drop 32 (r.drop (32 * b - (32 * a + 32)))).symm
      conv_rhs => rw [ha', hb']
      simp only [List.count_append]; omega
    conv at hu => lhs; rw [hsp]; rw [List.count_append]
    rw [List.count_append]; omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hlt i0 i1 h h1
  · exact List.nodup_append_comm.mp (hlt i1 i0 h h0)

/-- Signed fold sum in `ECDSAAdd.Fp` for an integer `P_tri` value `pv`. -/
def foldManyDeltaInt (pv : Int) : List (Nat × Bool) → ECDSAAdd.Fp
  | [] => 0
  | (off, isAdd) :: rest =>
    (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * (pv : ECDSAAdd.Fp) + foldManyDeltaInt pv rest

theorem foldManyDelta_shift1 (val : Nat) (pv : Int) (h2 : 2 * (val : Int) = pv) :
    ∀ folds : List (Nat × Bool),
      foldManyDelta val (folds.map (fun p => (p.1 + 1, p.2))) = foldManyDeltaInt pv folds := by
  intro folds; induction folds with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨off, isAdd⟩
    simp only [List.map_cons, foldManyDelta, foldManyDeltaInt, ih]
    have hpow : ((2 ^ (off + 1) : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp) =
        ((2 ^ off : Nat) : ECDSAAdd.Fp) * (pv : ECDSAAdd.Fp) := by
      have hcast : (pv : ECDSAAdd.Fp) = ((2 : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp) := by
        rw [← h2, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_ofNat]
      rw [pow_succ, Nat.cast_mul, hcast]; ring
    rw [mul_assoc, hpow, ← mul_assoc]

/-- Shared `ptriLeafFwd ++ foldMany ++ ptriLeafRev` core for any `m ∈ {32, 33, 34, 35}`! -/
def leafCoreProg (m g : Nat) (x view work : List Wire) (folds : List (Nat × Bool)) : Program :=
  let pw := 2 * m - 2
  let hl := (m - 1) * (m - 2) / 2
  let prodAct := work.take pw
  let leafHold := (work.drop pw).take hl
  let zpad := (work.drop (pw + hl)).take g
  let car := (work.drop (pw + hl + g)).take (pw + g - 1)
  let cin0 := work.getD (2 * pw + hl + 2 * g - 1) 0
  let z0 := zpad.getD 0 0
  ptriLeafFwd z0 x prodAct leafHold ++
  foldMany pw g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
  ptriLeafRev z0 x prodAct leafHold

theorem leafCoreProg_counts (m g : Nat) (x view work : List Wire) (folds : List (Nat × Bool))
    (hm : 32 ≤ m) (hg : 6 ≤ g) (hx : x.length = m) (hv : view.length = 256)
    (hw : 2 * (2 * m - 2) + (m - 1) * (m - 2) / 2 + 2 * g ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + (2 * m - 1) + g ≤ 256) :
    toffoliCount (leafCoreProg m g x view work folds) =
      (m - 1) * (m - 2) / 2 + folds.length * (2 * m - 2 + g - 1) ∧
    measurementCount (leafCoreProg m g x view work folds) =
      (m - 1) * (m - 2) / 2 + folds.length * (2 * m - 2 + g - 1) := by
  set pw := 2 * m - 2
  set hl := (m - 1) * (m - 2) / 2
  set prodAct := work.take pw
  set leafHold := (work.drop pw).take hl
  set zpad := (work.drop (pw + hl)).take g
  set car := (work.drop (pw + hl + g)).take (pw + g - 1)
  set cin0 := work.getD (2 * pw + hl + 2 * g - 1) 0
  set z0 := zpad.getD 0 0
  have hf := ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega)
  have hr := ptriLeafRev_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega)
  have hm' := foldMany_counts pw g prodAct view zpad car cin0
    (by simp [prodAct]; omega) (by simp [zpad]; omega) hv (by simp [car]; omega) (by omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  rw [hx] at hf hr
  change toffoliCount (ptriLeafFwd z0 x prodAct leafHold ++
      foldMany pw g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      ptriLeafRev z0 x prodAct leafHold) = _ ∧
    measurementCount (ptriLeafFwd z0 x prodAct leafHold ++
      foldMany pw g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      ptriLeafRev z0 x prodAct leafHold) = _
  rw [List.length_map] at hm'
  simp only [toffoliCount_append, measurementCount_append, hf.1, hf.2, hr.1, hr.2, hm'.1, hm'.2]
  dsimp only [pw]
  exact ⟨by omega, by omega⟩

theorem leafCoreProg_props (m g : Nat) (x view work : List Wire) (folds : List (Nat × Bool))
    (hm : 32 ≤ m) (hg : 6 ≤ g) (hx : x.length = m) (hv : view.length = 256)
    (hw : 2 * (2 * m - 2) + (m - 1) * (m - 2) / 2 + 2 * g ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup)
    (hof : ∀ p ∈ folds, p.1 + (2 * m - 1) + g ≤ 256) :
    ECDSAAdd.wires (leafCoreProg m g x view work folds) ⊆ (x ++ view ++ work).toFinset ∧
    GatePhysical (leafCoreProg m g x view work folds) ∧
    gateSlots (leafCoreProg m g x view work folds) ≤ 32 * m * m + folds.length * (14 * (2 * m - 2 + g)) := by
  set pw := 2 * m - 2
  set hl := (m - 1) * (m - 2) / 2
  set prodAct := work.take pw
  set leafHold := (work.drop pw).take hl
  set zpad := (work.drop (pw + hl)).take g
  set car := (work.drop (pw + hl + g)).take (pw + g - 1)
  set cin0 := work.getD (2 * pw + hl + 2 * g - 1) 0
  set z0 := zpad.getD 0 0
  have hcin_eq : cin0 = work[2 * pw + hl + 2 * g - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ work := hcin_eq ▸ List.getElem_mem _
  have hz0_eq : z0 = zpad[0]'(by simp [zpad]; omega) := List.getD_eq_getElem _ _ (by simp [zpad]; omega)
  have hz0_mem : z0 ∈ zpad := hz0_eq ▸ List.getElem_mem _
  have hwork_sp : work = prodAct ++ leafHold ++ zpad ++ car ++ [cin0] ++ work.drop (2 * pw + hl + 2 * g) := by
    have h1 : work = prodAct ++ work.drop pw := (List.take_append_drop pw work).symm
    have h2 : work.drop pw = leafHold ++ work.drop (pw + hl) := by
      simpa [leafHold, List.drop_drop] using (List.take_append_drop hl (work.drop pw)).symm
    have h3 : work.drop (pw + hl) = zpad ++ work.drop (pw + hl + g) := by
      simpa [zpad, List.drop_drop] using (List.take_append_drop g (work.drop (pw + hl))).symm
    have h4 : work.drop (pw + hl + g) = car ++ work.drop (2 * pw + hl + 2 * g - 1) := by
      have he : (pw + hl + g) + (pw + g - 1) = 2 * pw + hl + 2 * g - 1 := by omega
      simpa [car, List.drop_drop, he] using (List.take_append_drop (pw + g - 1) (work.drop (pw + hl + g))).symm
    have h5 : work.drop (2 * pw + hl + 2 * g - 1) = [cin0] ++ work.drop (2 * pw + hl + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := work) (i := 2 * pw + hl + 2 * g - 1) (by omega)
      rw [← hcin_eq, show (2 * pw + hl + 2 * g - 1) + 1 = 2 * pw + hl + 2 * g by omega] at h
      exact h
    conv_lhs => rw [h1, h2, h3, h4, h5]
    simp only [List.append_assoc]
  have hcnt_sp := List.nodup_iff_count.mp (hwork_sp ▸ hnd)
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
    have hz_sp : zpad = [z0] ++ zpad.drop 1 := by
      have h := List.drop_eq_getElem_cons (l := zpad) (i := 0) (by simp [zpad]; omega)
      simpa [← hz0_eq] using h
    conv at hu => lhs; rw [hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_fm : (cin0 :: (prodAct ++ view ++ zpad ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hp1 := ptriLeafFwd_props z0 x prodAct leafHold (by omega) (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega) hnd_ptri
  have hp2 := foldMany_props pw g prodAct view zpad car cin0
    (by simp [prodAct]; omega) (by simp [zpad]; omega) hv (by simp [car]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hp3 := ptriLeafRev_props z0 x prodAct leafHold (by omega) (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega) hnd_ptri
  unfold leafCoreProg; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro u hu; simp only [wires_append, Finset.mem_union] at hu
    rcases hu with (h1 | h2) | h3
    · have hm' := List.mem_toFinset.mp (hp1.1 h1)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm' ⊢
      rcases hm' with rfl | ((hx' | hp') | hh')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hz0_mem))
      · exact Or.inl (Or.inl hx')
      · exact Or.inr (List.mem_of_mem_take hp')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
    · have hm' := List.mem_toFinset.mp (hp2.1 h2)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm' ⊢
      rcases hm' with rfl | (((hp' | hv') | hz') | hc')
      · exact Or.inr hcin_mem
      · exact Or.inr (List.mem_of_mem_take hp')
      · exact Or.inl (Or.inr hv')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hz'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hc'))
    · have hm' := List.mem_toFinset.mp (hp3.1 h3)
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm' ⊢
      rcases hm' with rfl | ((hx' | hp') | hh')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hz0_mem))
      · exact Or.inl (Or.inl hx')
      · exact Or.inr (List.mem_of_mem_take hp')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
  · simp only [gatePhysical_append]; exact ⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩
  · simp only [gateSlots_append, List.length_map] at hp1 hp2 hp3 ⊢
    rw [hx] at hp1 hp3
    have h1' := hp1.2.2; have h2' := hp2.2.2; have h3' := hp3.2.2
    have h32 : 16 * m * m + 16 * m * m = 32 * m * m := by ring
    dsimp only [pw] at h2' ⊢; linarith [h1', h2', h3', h32]

theorem leafCoreProg_correct (m g : Nat) (x view work : List Wire) (folds : List (Nat × Bool))
    (hm : 32 ≤ m) (hg : 6 ≤ g) (hx : x.length = m) (hv : view.length = 256)
    (hw : 2 * (2 * m - 2) + (m - 1) * (m - 2) / 2 + 2 * g ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup)
    (hof : ∀ p ∈ folds, p.1 + (2 * m - 1) + g ≤ 256)
    (s : State) (mBits : List Bool)
    (hw0 : ∀ u ∈ work, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : foldManyGood (2 * m - 2) g ((ptriVal m (regValue x s.basis : Int)).toNat / 2)
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) (folds.map (fun p => (p.1 + 1, p.2)))) :
    let out := run (leafCoreProg m g x view work folds) mBits s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) + foldManyDeltaInt (ptriVal m (regValue x s.basis : Int)) folds := by
  set pw := 2 * m - 2
  set hl := (m - 1) * (m - 2) / 2
  set prodAct := work.take pw
  set leafHold := (work.drop pw).take hl
  set zpad := (work.drop (pw + hl)).take g
  set car := (work.drop (pw + hl + g)).take (pw + g - 1)
  set cin0 := work.getD (2 * pw + hl + 2 * g - 1) 0
  set z0 := zpad.getD 0 0
  have hcin_eq : cin0 = work[2 * pw + hl + 2 * g - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hcin_mem : cin0 ∈ work := hcin_eq ▸ List.getElem_mem _
  have hz0_eq : z0 = zpad[0]'(by simp [zpad]; omega) := List.getD_eq_getElem _ _ (by simp [zpad]; omega)
  have hz0_mem : z0 ∈ zpad := hz0_eq ▸ List.getElem_mem _
  have hwork_sp : work = prodAct ++ leafHold ++ zpad ++ car ++ [cin0] ++ work.drop (2 * pw + hl + 2 * g) := by
    have h1 : work = prodAct ++ work.drop pw := (List.take_append_drop pw work).symm
    have h2 : work.drop pw = leafHold ++ work.drop (pw + hl) := by
      simpa [leafHold, List.drop_drop] using (List.take_append_drop hl (work.drop pw)).symm
    have h3 : work.drop (pw + hl) = zpad ++ work.drop (pw + hl + g) := by
      simpa [zpad, List.drop_drop] using (List.take_append_drop g (work.drop (pw + hl))).symm
    have h4 : work.drop (pw + hl + g) = car ++ work.drop (2 * pw + hl + 2 * g - 1) := by
      have he : (pw + hl + g) + (pw + g - 1) = 2 * pw + hl + 2 * g - 1 := by omega
      simpa [car, List.drop_drop, he] using (List.take_append_drop (pw + g - 1) (work.drop (pw + hl + g))).symm
    have h5 : work.drop (2 * pw + hl + 2 * g - 1) = [cin0] ++ work.drop (2 * pw + hl + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := work) (i := 2 * pw + hl + 2 * g - 1) (by omega)
      rw [← hcin_eq, show (2 * pw + hl + 2 * g - 1) + 1 = 2 * pw + hl + 2 * g by omega] at h
      exact h
    conv_lhs => rw [h1, h2, h3, h4, h5]
    simp only [List.append_assoc]
  have hcnt_sp := List.nodup_iff_count.mp (hwork_sp ▸ hnd)
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
    have hz_sp : zpad = [z0] ++ zpad.drop 1 := by
      have h := List.drop_eq_getElem_cons (l := zpad) (i := 0) (by simp [zpad]; omega)
      simpa [← hz0_eq] using h
    conv at hu => lhs; rw [hz_sp]
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_fm : (cin0 :: (prodAct ++ view ++ zpad ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  unfold leafCoreProg; dsimp only; rw [run_append, run_append]
  generalize mBits.take _ = m12; generalize mBits.drop _ = m3
  generalize m12.take _ = m1; generalize m12.drop _ = m2
  set s1 := run (ptriLeafFwd z0 x prodAct leafHold) m1 s
  have h1 := ptriLeafFwd_correct z0 x prodAct leafHold (by omega) (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega)
    hnd_ptri s m1 (hw0 z0 (List.mem_of_mem_drop (List.mem_of_mem_take hz0_mem)))
    (fun u hu => hw0 u (List.mem_of_mem_take hu)) (fun u hu => hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hprod_eq : regValue prodAct s1.basis = (ptriVal m (regValue x s.basis : Int)).toNat / 2 := by
    have h2' := h1.2.2; rw [hx] at h2'
    have hnn : 0 ≤ ptriVal m (regValue x s.basis : Int) :=
      (ptri_bounds (by omega) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))).1
    have hto : ((ptriVal m (regValue x s.basis : Int)).toNat : Int) = ptriVal m (regValue x s.basis : Int) := Int.toNat_of_nonneg hnn
    have h2nat : 2 * regValue prodAct s1.basis = (ptriVal m (regValue x s.basis : Int)).toNat :=
      Int.ofNat.inj (h2'.trans hto.symm)
    omega
  have h2val : 2 * ((ptriVal m (regValue x s.basis : Int)).toNat / 2 : Int) = ptriVal m (regValue x s.basis : Int) := by
    have hnn : 0 ≤ ptriVal m (regValue x s.basis : Int) :=
      (ptri_bounds (by omega) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))).1
    have hto : ((ptriVal m (regValue x s.basis : Int)).toNat : Int) = ptriVal m (regValue x s.basis : Int) := Int.toNat_of_nonneg hnn
    have hev := ptri_even m (by omega) (regValue x s.basis : Int)
    rw [← hto] at hev
    have hrem : (ptriVal m (regValue x s.basis : Int)).toNat % 2 = 0 := by exact_mod_cast hev
    have h2nat : 2 * ((ptriVal m (regValue x s.basis : Int)).toNat / 2) = (ptriVal m (regValue x s.basis : Int)).toNat := by omega
    calc (2 : Int) * (((ptriVal m (regValue x s.basis : Int)).toNat / 2 : Nat) : Int)
        = ((2 * ((ptriVal m (regValue x s.basis : Int)).toNat / 2) : Nat) : Int) := by push_cast; rfl
      _ = ((ptriVal m (regValue x s.basis : Int)).toNat : Int) := congrArg Nat.cast h2nat
      _ = ptriVal m (regValue x s.basis : Int) := hto
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm' => by
    have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_append] at this p2; omega))
  have hs1_cin : s1.basis cin0 = false := (h1.2.1 cin0 (fun hm' => by
    have := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p2; omega)).trans (hw0 cin0 hcin_mem)
  have hs1_z : ∀ u ∈ zpad, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm' => by
    have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_append] at this p2; omega)).trans (hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hs1_c : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm' => by
    have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_append] at this p2; omega)).trans (hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  set s2 := run (foldMany pw g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2)))) m2 s1
  have h2 := foldMany_correct pw g prodAct view zpad car cin0
    (by simp [prodAct]; omega) (by simp [zpad]; omega) hv (by simp [car]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
    s1 m2 hs1_cin hs1_z hs1_c (by rwa [hs1_v]) (by rwa [hs1_v, hprod_eq])
  have hm1_eq : s1 = run (ptriLeafFwd z0 x prodAct leafHold) [] s :=
    run_meas_zero_irrel _ s m1 [] (ptriLeafFwd_counts z0 x prodAct leafHold (by omega)
      (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega)).2
  set s3 := run (ptriLeafRev z0 x prodAct leafHold) m3 s2
  have h3 := ptriLeafRev_roundtrip z0 x prodAct leafHold (by omega) (by simp [prodAct, pw, hx]; omega) (by simp [leafHold, hl, hx]; omega)
    hnd_ptri s s2 m3 (fun u hu => hw0 u (List.mem_of_mem_take hu)) (fun u hu => hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (fun u hu => by
      rw [← hm1_eq]; apply h2.2.1 u
      intro hv_m
      have := hcnt_sp u; have pv := List.count_pos_iff.mpr hv_m
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ((h' | h') | h')
      · have p' := List.count_pos_iff.mpr hz0_mem; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
  have hs3_v : regValue view s3.basis = regValue view s2.basis := regValue_congr _ _ _ (fun u hu => h3.2.2.2 u (fun hm' => by
    have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm'
    simp only [List.count_append] at this p2; omega))
  refine ⟨h3.1.trans (h2.1.trans h1.1), fun u hu => ?_, by rw [hs3_v]; exact h2.2.2.1, ?_⟩
  · by_cases hp : u ∈ prodAct
    · rw [h3.2.1 u hp, hw0 u (List.mem_of_mem_take hp)]
    · by_cases hh : u ∈ leafHold
      · rw [h3.2.2.1 u hh, hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hh))]
      · have hwn : u ∉ prodAct ++ leafHold := by simp [hp, hh]
        rw [h3.2.2.2 u hwn, h2.2.1 u hu, h1.2.1 u hwn]
  · rw [hs3_v, h2.2.2.2, hs1_v, hprod_eq, foldManyDelta_shift1 _ _ h2val]

attribute [local irreducible] leafCoreProg

-- ============================================================================
-- SECTION 5A3: `leaf1ExtraWrap`, `leaf2ExtraWrap`, `leaf1WrapProg`, `leaf2WrapProg`
-- ============================================================================

/-- Extra wrap tail for `leaf1` (`m = 32`, `prodAct` = `62` bits, `2 * prodAct = 2 * lo31 + B * hi31`):
    folds `(if wrapPos then 1 else -1) * (B^7 - B^6) * (2 * prodAct)` into `view` mod `p`!
    Requires `182 + 2 * g ≤ scratch.length` (`236` wires at `g = 27`).
    Costs `326 + 4 * g` Toffolis and `326 + 4 * g` measurements; `badMult = if wrapPos then 6 else 5`. -/
def leaf1ExtraWrap (wrapPos : Bool) (g : Nat) (prodAct view scratch : List Wire) : Program :=
  let lo31 := prodAct.take 31
  let hi31 := prodAct.drop 31
  let z1 := scratch.take g
  let c1 := (scratch.drop g).take (30 + g)
  let cin1 := scratch.getD (30 + 2 * g) 0
  let t43 := scratch.take 43
  let mHold := (scratch.drop 43).take 98
  let z3 := (scratch.drop 141).take g
  let c3 := (scratch.drop (141 + g)).take (40 + g)
  let cin3 := scratch.getD (181 + 2 * g) 0
  let out33 := scratch.take 33
  let sHold := (scratch.drop 33).take 32
  let rest := scratch.drop 65
  foldWindowed (!wrapPos) 193 31 g lo31 view z1 c1 cin1 ++
  foldWindowed wrapPos 32 31 g hi31 view z1 c1 cin1 ++
  mul977KeepN 31 hi31 t43 mHold (z3.take 6) cin3 ++
  foldWindowed wrapPos 0 41 g (t43.take 41) view z3 c3 cin3 ++
  mul977UnkeepN 31 hi31 t43 mHold (z3.take 6) cin3 ++
  subKeep2xFwd lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) ++
  foldWrapped32 wrapPos (.opp (out33.getD 32 0)) g (out33.take 32) view rest ++
  subKeep2xRev lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)

def GoodLeaf1Extra (wrapPos : Bool) (g pa : Nat) (v : ECDSAAdd.Fp) : Prop :=
  let lo : Nat := pa % 2 ^ 31
  let hi : Nat := pa / 2 ^ 31
  let v1 := v + (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp)
  let v2 := v1 + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) * (hi : ECDSAAdd.Fp)
  let v3 := v2 + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((977 * hi : Nat) : ECDSAAdd.Fp)
  let diff32 : Nat := if hi ≤ 2 * lo then 2 * lo - hi else 2 ^ 32 + 2 * lo - hi
  let brw : Int := if hi ≤ 2 * lo then 0 else 1
  GoodFold (!wrapPos) 193 31 g lo v.val ∧
  GoodFold wrapPos 32 31 g hi v1.val ∧
  GoodFold wrapPos 0 41 g (977 * hi) v2.val ∧
  GoodFoldWrapped32 wrapPos 33 g diff32 (-brw) v3.val

theorem goodLeaf1Extra_bad_card (wrapPos : Bool) (g pa : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (hpa : pa < 2 ^ 62) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf1Extra wrapPos g pa v)).card ≤
      4 * 2 ^ (256 - g) + (if wrapPos then 2 else 8) * 2 ^ 221 := by
  set lo := pa % 2 ^ 31
  set hi := pa / 2 ^ 31
  have hlo : lo < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
  have hhi : hi < 2 ^ 31 := Nat.div_lt_of_lt_mul (by
    have h62 : 2 ^ 31 * 2 ^ 31 = 2 ^ 62 := by rw [← pow_add]
    rw [h62]; exact hpa)
  have h977 : 977 * hi < 2 ^ 41 := by omega
  set diff32 := if hi ≤ 2 * lo then 2 * lo - hi else 2 ^ 32 + 2 * lo - hi
  set brw : Int := if hi ≤ 2 * lo then 0 else 1
  have hdiff : diff32 < 2 ^ 32 := by dsimp only [diff32]; split_ifs <;> omega
  have hbrw : -1 ≤ -brw ∧ -brw ≤ 0 := by dsimp only [brw]; split_ifs <;> omega
  set d1 : ECDSAAdd.Fp := (if !wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp)
  set d2 : ECDSAAdd.Fp := (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 32 : Nat) : ECDSAAdd.Fp) * (hi : ECDSAAdd.Fp)
  set d3 : ECDSAAdd.Fp := (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * ((977 * hi : Nat) : ECDSAAdd.Fp)
  let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold (!wrapPos) 193 31 g lo v.val)
  let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold wrapPos 32 31 g hi (v + d1).val)
  let B3 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold wrapPos 0 41 g (977 * hi) (v + d1 + d2).val)
  let B4 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapPos 33 g diff32 (-brw) (v + d1 + d2 + d3).val)
  have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf1Extra wrapPos g pa v) ⊆ ((B1 ∪ B2) ∪ B3) ∪ B4 := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3, B4, GoodLeaf1Extra] at hv ⊢
    by_contra hnot
    push_neg at hnot
    exact hv ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
  have h1 : B1.card ≤ 2 ^ (256 - g) + (if !wrapPos then 2 ^ (193 + 31) else 0) :=
    goodFold_bad_card (!wrapPos) 193 31 g lo hlo (by omega)
  have h2 : B2.card ≤ 2 ^ (256 - g) + (if wrapPos then 2 ^ (32 + 31) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel heq
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold wrapPos 32 31 g hi x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card wrapPos 32 31 g hi hhi (by omega))
  have h3 : B3.card ≤ 2 ^ (256 - g) + (if wrapPos then 2 ^ (0 + 41) else 0) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel (add_right_cancel heq)
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2) (B3 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFold wrapPos 0 41 g (977 * hi) x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B3] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFold_bad_card wrapPos 0 41 g (977 * hi) h977 (by omega))
  have h4 : B4.card ≤ 2 ^ (256 - g) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1 + d2 + d3) (B4 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel (add_right_cancel (add_right_cancel heq))
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1 + d2 + d3) (B4 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 wrapPos 33 g diff32 (-brw) x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B4] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFoldWrapped32_bad_card wrapPos 33 g diff32 (-brw) hg hg27 hdiff (Or.inl ⟨rfl, hbrw.1, hbrw.2⟩))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl)) le_rfl))
  have hp224 : 2 ^ (193 + 31) = 8 * 2 ^ 221 := by
    rw [show 193 + 31 = 3 + 221 by decide, pow_add]; norm_num
  have hp63 : 2 ^ (32 + 31) ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by decide)
  have hp41 : 2 ^ (0 + 41) ≤ 2 ^ 221 := Nat.pow_le_pow_right (by decide) (by decide)
  cases wrapPos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢ <;> omega

theorem leaf1ExtraWrap_counts (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (prodAct view scratch : List Wire) (hp : prodAct.length = 62) (hv : view.length = 256)
    (hsc : 182 + 2 * g ≤ scratch.length) :
    toffoliCount (leaf1ExtraWrap wrapPos g prodAct view scratch) = 326 + 4 * g ∧
    measurementCount (leaf1ExtraWrap wrapPos g prodAct view scratch) = 326 + 4 * g := by
  have hf1 := foldWindowed_counts (!wrapPos) 193 31 g (prodAct.take 31) view (scratch.take g) ((scratch.drop g).take (30 + g)) (scratch.getD (30 + 2 * g) 0)
    (by simp [hp]) (by simp; omega) hv (by omega) (by simp; omega) (by omega)
  have hf2 := foldWindowed_counts wrapPos 32 31 g (prodAct.drop 31) view (scratch.take g) ((scratch.drop g).take (30 + g)) (scratch.getD (30 + 2 * g) 0)
    (by simp [hp]) (by simp; omega) hv (by omega) (by simp; omega) (by omega)
  have hm1 := mul977KeepN_counts 31 (prodAct.drop 31) (scratch.take 43) ((scratch.drop 43).take 98) (((scratch.drop 141).take g).take 6) (scratch.getD (181 + 2 * g) 0)
    (by simp [hp]) (by simp; omega) (by simp; omega) (by simp; omega)
  have hm2 := mul977UnkeepN_counts 31 (prodAct.drop 31) (scratch.take 43) ((scratch.drop 43).take 98) (((scratch.drop 141).take g).take 6) (scratch.getD (181 + 2 * g) 0)
    (by simp [hp]) (by simp; omega) (by simp; omega) (by simp; omega)
  have hf3 := foldWindowed_counts wrapPos 0 41 g ((scratch.take 43).take 41) view ((scratch.drop 141).take g) ((scratch.drop (141 + g)).take (40 + g)) (scratch.getD (181 + 2 * g) 0)
    (by simp; omega) (by simp; omega) hv (by omega) (by simp; omega) (by omega)
  have hs1 := subKeep2xFwd_counts (prodAct.take 31) (prodAct.drop 31) (scratch.take 33) ((scratch.drop 33).take 32)
    ((scratch.drop 65).getD 0 0) ((scratch.drop 65).getD 1 0) ((scratch.drop 65).getD 2 0)
    (by simp [hp]) (by simp [hp]) (by simp; omega) (by simp; omega)
  have hs2 := subKeep2xRev_counts (prodAct.take 31) (prodAct.drop 31) (scratch.take 33) ((scratch.drop 33).take 32)
    ((scratch.drop 65).getD 0 0) ((scratch.drop 65).getD 1 0) ((scratch.drop 65).getD 2 0)
    (by simp [hp]) (by simp [hp]) (by simp; omega) (by simp; omega)
  have hw := foldWrapped32_counts wrapPos (.opp ((scratch.take 33).getD 32 0)) g hg hg27 ((scratch.take 33).take 32) view (scratch.drop 65)
    (by simp; omega) hv (by simp; omega)
  unfold leaf1ExtraWrap; dsimp only
  simp only [toffoliCount_append, measurementCount_append, hf1.1, hf1.2, hf2.1, hf2.2, hm1.1, hm1.2, hm2.1, hm2.2,
    hf3.1, hf3.2, hs1.1, hs1.2, hs2.1, hs2.2, hw.1, hw.2, WrapExtra.andTof, WrapExtra.wc]
  exact ⟨by omega, by omega⟩

theorem leaf1ExtraWrap_props (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (prodAct view scratch : List Wire) (hp : prodAct.length = 62) (hv : view.length = 256)
    (hsc : 182 + 2 * g ≤ scratch.length) (hnd : (prodAct ++ view ++ scratch).Nodup) :
    ECDSAAdd.wires (leaf1ExtraWrap wrapPos g prodAct view scratch) ⊆ (prodAct ++ view ++ scratch).toFinset ∧
    GatePhysical (leaf1ExtraWrap wrapPos g prodAct view scratch) ∧
    gateSlots (leaf1ExtraWrap wrapPos g prodAct view scratch) ≤ 8000 + 80 * g := by
  set lo31 := prodAct.take 31
  set hi31 := prodAct.drop 31
  have hpa_sp : prodAct = lo31 ++ hi31 := (List.take_append_drop 31 prodAct).symm
  have hcnt := List.nodup_iff_count.mp (hpa_sp ▸ hnd)
  -- Split scratch cleanly for each of the 4 disjoint sub-layouts:
  set z1 := scratch.take g
  set c1 := (scratch.drop g).take (30 + g)
  set cin1 := scratch.getD (30 + 2 * g) 0
  have hcin1_eq : cin1 = scratch[30 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp1 : scratch = z1 ++ c1 ++ [cin1] ++ scratch.drop (31 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = c1 ++ scratch.drop (30 + 2 * g) := by
      simpa [c1, List.drop_drop, show g + (30 + g) = 30 + 2 * g by omega] using (List.take_append_drop (30 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (30 + 2 * g) = [cin1] ++ scratch.drop (31 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 30 + 2 * g) (by omega)
      rw [← hcin1_eq, show (30 + 2 * g) + 1 = 31 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt1 := List.nodup_iff_count.mp (hsc_sp1 ▸ hpa_sp ▸ hnd)
  have hnd_f1 : (cin1 :: (lo31 ++ view ++ z1 ++ c1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_f2 : (cin1 :: (hi31 ++ view ++ z1 ++ c1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  set t43 := scratch.take 43
  set mHold := (scratch.drop 43).take 98
  set z3 := (scratch.drop 141).take g
  set c3 := (scratch.drop (141 + g)).take (40 + g)
  set cin3 := scratch.getD (181 + 2 * g) 0
  have hcin3_eq : cin3 = scratch[181 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp3 : scratch = t43 ++ mHold ++ z3 ++ c3 ++ [cin3] ++ scratch.drop (182 + 2 * g) := by
    have h1 := (List.take_append_drop 43 scratch).symm
    have h2 : scratch.drop 43 = mHold ++ scratch.drop 141 := by
      simpa [mHold, List.drop_drop] using (List.take_append_drop 98 (scratch.drop 43)).symm
    have h3 : scratch.drop 141 = z3 ++ scratch.drop (141 + g) := by
      simpa [z3, List.drop_drop] using (List.take_append_drop g (scratch.drop 141)).symm
    have h4 : scratch.drop (141 + g) = c3 ++ scratch.drop (181 + 2 * g) := by
      simpa [c3, List.drop_drop, show (141 + g) + (40 + g) = 181 + 2 * g by omega] using (List.take_append_drop (40 + g) (scratch.drop (141 + g))).symm
    have h5 : scratch.drop (181 + 2 * g) = [cin3] ++ scratch.drop (182 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 181 + 2 * g) (by omega)
      rw [← hcin3_eq, show (181 + 2 * g) + 1 = 182 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3, h4, h5]
    simp only [List.append_assoc]; rfl
  have hcnt3 := List.nodup_iff_count.mp (hsc_sp3 ▸ hpa_sp ▸ hnd)
  have hnd_mul : (cin3 :: (hi31 ++ t43 ++ mHold ++ z3.take 6)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt3 u
    have hz6 : List.count u (z3.take 6) ≤ List.count u z3 := by 
      conv_rhs => rw [← List.take_append_drop 6 z3]
      rw [List.count_append]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_f3 : (cin3 :: (t43.take 41 ++ view ++ z3 ++ c3)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt3 u
    have ht41 : List.count u (t43.take 41) ≤ List.count u t43 := by 
      conv_rhs => rw [← List.take_append_drop 41 t43]
      rw [List.count_append]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  set out33 := scratch.take 33
  set sHold := (scratch.drop 33).take 32
  set rest := scratch.drop 65
  set brw := out33.getD 32 0
  have hbrw_eq : brw = out33[32]'(by simp [out33]; omega) := List.getD_eq_getElem _ _ (by simp [out33]; omega)
  have hout_sp : out33 = out33.take 32 ++ [brw] := by
    have h1 := (List.take_append_drop 32 out33).symm
    have h2 : out33.drop 32 = [brw] := by
      have hc := List.drop_eq_getElem_cons (l := out33) (i := 32) (by simp [out33]; omega)
      have hn : out33.drop 33 = [] := List.drop_eq_nil_of_le (by simp [out33])
      simpa [← hbrw_eq, hn] using hc
    rwa [h2] at h1
  have hsc_sp4 : scratch = out33 ++ sHold ++ rest := by
    have h1 := (List.take_append_drop 33 scratch).symm
    have h2 : scratch.drop 33 = sHold ++ rest := by
      simpa [sHold, rest, List.drop_drop] using (List.take_append_drop 32 (scratch.drop 33)).symm
    rw [h1, h2, List.append_assoc]
  have hrest_sp : rest = [rest.getD 0 0, rest.getD 1 0, rest.getD 2 0] ++ rest.drop 3 := by
    have hrlen : 3 ≤ rest.length := by simp [rest]; omega
    have h0 := List.drop_eq_getElem_cons (l := rest) (i := 0) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := rest) (i := 1) (by omega)
    have h2 := List.drop_eq_getElem_cons (l := rest) (i := 2) (by omega)
    rw [← List.getD_eq_getElem rest 0 (by omega)] at h0
    rw [← List.getD_eq_getElem rest 0 (n := 1) (by omega)] at h1
    rw [← List.getD_eq_getElem rest 0 (n := 2) (by omega)] at h2
    simp only [List.drop_zero] at h0
    conv_lhs => rw [h0, h1, h2]
    rfl
  have hcnt4 := List.nodup_iff_count.mp (hsc_sp4 ▸ hpa_sp ▸ hnd)
  have hnd_sub : (rest.getD 2 0 :: rest.getD 0 0 :: rest.getD 1 0 :: (lo31 ++ hi31 ++ out33 ++ sHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt4 u
    have hr1 : List.count u rest = List.count u [rest.getD 0 0, rest.getD 1 0, rest.getD 2 0] + List.count u (rest.drop 3) := by
      conv_lhs => rw [hrest_sp]
      rw [List.count_append]
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hr1 ⊢; omega
  have hnd_wr : ([brw] ++ out33.take 32 ++ view ++ rest).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt4 u
    have ho1 : List.count u out33 = List.count u (out33.take 32) + List.count u [brw] := by
      conv_lhs => rw [hout_sp]
      rw [List.count_append]
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ho1 ⊢; omega
  have hp1 := foldWindowed_props (!wrapPos) 193 31 g lo31 view z1 c1 cin1 (by simp [lo31, hp]) (by simp [z1]; omega) hv (by omega) (by simp [c1]; omega) hnd_f1
  have hp2 := foldWindowed_props wrapPos 32 31 g hi31 view z1 c1 cin1 (by simp [hi31, hp]) (by simp [z1]; omega) hv (by omega) (by simp [c1]; omega) hnd_f2
  have hp3 := mul977KeepN_props 31 (by decide) hi31 t43 mHold (z3.take 6) cin3 (by simp [hi31, hp]) (by simp [t43]; omega) (by simp [mHold]; omega) (by simp [z3]; omega) hnd_mul
  have hp4 := foldWindowed_props wrapPos 0 41 g (t43.take 41) view z3 c3 cin3 (by simp [t43]; omega) (by simp [z3]; omega) hv (by omega) (by simp [c3]; omega) hnd_f3
  have hp5 := mul977UnkeepN_props 31 (by decide) hi31 t43 mHold (z3.take 6) cin3 (by simp [hi31, hp]) (by simp [t43]; omega) (by simp [mHold]; omega) (by simp [z3]; omega) hnd_mul
  have hp6 := subKeep2xFwd_props lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) (by simp [lo31, hp]) (by simp [hi31, hp]) (by simp [out33]; omega) (by simp [sHold]; omega) hnd_sub
  have hp7 := foldWrapped32_props wrapPos (.opp brw) g hg hg27 (out33.take 32) view rest (by simp [out33]; omega) hv (by simp [rest]; omega) hnd_wr
  have hp8 := subKeep2xRev_props lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) (by simp [lo31, hp]) (by simp [hi31, hp]) (by simp [out33]; omega) (by simp [sHold]; omega) hnd_sub
  have hcin1_m : cin1 ∈ scratch := hcin1_eq ▸ List.getElem_mem _
  have hcin3_m : cin3 ∈ scratch := hcin3_eq ▸ List.getElem_mem _
  have hbrw_m : brw ∈ scratch := List.mem_of_mem_take (hbrw_eq ▸ List.getElem_mem _)
  have hr0_m : rest.getD 0 0 ∈ scratch := List.mem_of_mem_drop (List.getD_eq_getElem rest 0 (n := 0) (by simp [rest]; omega) ▸ List.getElem_mem _)
  have hr1_m : rest.getD 1 0 ∈ scratch := List.mem_of_mem_drop (List.getD_eq_getElem rest 0 (n := 1) (by simp [rest]; omega) ▸ List.getElem_mem _)
  have hr2_m : rest.getD 2 0 ∈ scratch := List.mem_of_mem_drop (List.getD_eq_getElem rest 0 (n := 2) (by simp [rest]; omega) ▸ List.getElem_mem _)
  rw [show leaf1ExtraWrap wrapPos g prodAct view scratch =
      foldWindowed (!wrapPos) 193 31 g lo31 view z1 c1 cin1 ++
      foldWindowed wrapPos 32 31 g hi31 view z1 c1 cin1 ++
      mul977KeepN 31 hi31 t43 mHold (z3.take 6) cin3 ++
      foldWindowed wrapPos 0 41 g (t43.take 41) view z3 c3 cin3 ++
      mul977UnkeepN 31 hi31 t43 mHold (z3.take 6) cin3 ++
      subKeep2xFwd lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) ++
      foldWrapped32 wrapPos (.opp brw) g (out33.take 32) view rest ++
      subKeep2xRev lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) from rfl]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨⟨⟨⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩, hp4.2.1⟩, hp5.2.1⟩, hp6.2.1⟩, hp7.2.1⟩, hp8.2.1⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
    · have hm := List.mem_toFinset.mp (hp1.1 h1); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin1_m
      · exact Or.inl (Or.inl (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp2.1 h2); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin1_m
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp3.1 h3); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin3_m
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · have hm := List.mem_toFinset.mp (hp4.1 h4); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin3_m
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp5.1 h5); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin3_m
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · have hm := List.mem_toFinset.mp (hp6.1 h6); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | rfl | rfl | (((h' | h') | h') | h')
      · exact Or.inr hr2_m
      · exact Or.inr hr0_m
      · exact Or.inr hr1_m
      · exact Or.inl (Or.inl (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp7.1 h7); simp only [WrapExtra.toList, List.mem_toFinset, List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with ((rfl | h') | h') | h'
      · exact Or.inr hbrw_m
      · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop h')
    · have hm := List.mem_toFinset.mp (hp8.1 h8); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | rfl | rfl | (((h' | h') | h') | h')
      · exact Or.inr hr2_m
      · exact Or.inr hr0_m
      · exact Or.inr hr1_m
      · exact Or.inl (Or.inl (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inl (List.mem_of_mem_drop h'))
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
  · have h1 := hp1.2.2; have h2 := hp2.2.2; have h3 := hp3.2.2; have h4 := hp4.2.2
    have h5 := hp5.2.2; have h6 := hp6.2.2; have h7 := hp7.2.2; have h8 := hp8.2.2
    omega

theorem leaf1ExtraWrap_correct (wrapPos : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (prodAct view scratch : List Wire) (hp : prodAct.length = 62) (hv : view.length = 256)
    (hsc : 182 + 2 * g ≤ scratch.length) (hnd : (prodAct ++ view ++ scratch).Nodup)
    (s : State) (mBits : List Bool) (hsc0 : ∀ u ∈ scratch, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodLeaf1Extra wrapPos g (regValue prodAct s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (leaf1ExtraWrap wrapPos g prodAct view scratch) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (B ^ 7 - B ^ 6) * (((2 * regValue prodAct s.basis : Nat) : ECDSAAdd.Fp)) := by
  set lo31 := prodAct.take 31
  set hi31 := prodAct.drop 31
  have hpa_sp : prodAct = lo31 ++ hi31 := (List.take_append_drop 31 prodAct).symm
  set z1 := scratch.take g
  set c1 := (scratch.drop g).take (30 + g)
  set cin1 := scratch.getD (30 + 2 * g) 0
  have hcin1_eq : cin1 = scratch[30 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp1 : scratch = z1 ++ c1 ++ [cin1] ++ scratch.drop (31 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = c1 ++ scratch.drop (30 + 2 * g) := by
      simpa [c1, List.drop_drop, show g + (30 + g) = 30 + 2 * g by omega] using (List.take_append_drop (30 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (30 + 2 * g) = [cin1] ++ scratch.drop (31 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 30 + 2 * g) (by omega)
      rw [← hcin1_eq, show (30 + 2 * g) + 1 = 31 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt1 := List.nodup_iff_count.mp (hsc_sp1 ▸ hpa_sp ▸ hnd)
  have hnd_f1 : (cin1 :: (lo31 ++ view ++ z1 ++ c1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_f2 : (cin1 :: (hi31 ++ view ++ z1 ++ c1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  set t43 := scratch.take 43
  set mHold := (scratch.drop 43).take 98
  set z3 := (scratch.drop 141).take g
  set c3 := (scratch.drop (141 + g)).take (40 + g)
  set cin3 := scratch.getD (181 + 2 * g) 0
  have hcin3_eq : cin3 = scratch[181 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp3 : scratch = t43 ++ mHold ++ z3 ++ c3 ++ [cin3] ++ scratch.drop (182 + 2 * g) := by
    have h1 := (List.take_append_drop 43 scratch).symm
    have h2 : scratch.drop 43 = mHold ++ scratch.drop 141 := by
      simpa [mHold, List.drop_drop] using (List.take_append_drop 98 (scratch.drop 43)).symm
    have h3 : scratch.drop 141 = z3 ++ scratch.drop (141 + g) := by
      simpa [z3, List.drop_drop] using (List.take_append_drop g (scratch.drop 141)).symm
    have h4 : scratch.drop (141 + g) = c3 ++ scratch.drop (181 + 2 * g) := by
      simpa [c3, List.drop_drop, show (141 + g) + (40 + g) = 181 + 2 * g by omega] using (List.take_append_drop (40 + g) (scratch.drop (141 + g))).symm
    have h5 : scratch.drop (181 + 2 * g) = [cin3] ++ scratch.drop (182 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 181 + 2 * g) (by omega)
      rw [← hcin3_eq, show (181 + 2 * g) + 1 = 182 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3, h4, h5]
    simp only [List.append_assoc]; rfl
  have hcnt3 := List.nodup_iff_count.mp (hsc_sp3 ▸ hpa_sp ▸ hnd)
  have hnd_mul : (cin3 :: (hi31 ++ t43 ++ mHold ++ z3.take 6)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt3 u
    have hz6 : List.count u (z3.take 6) ≤ List.count u z3 := by 
      conv_rhs => rw [← List.take_append_drop 6 z3]
      rw [List.count_append]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_f3 : (cin3 :: (t43.take 41 ++ view ++ z3 ++ c3)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt3 u
    have ht41 : List.count u (t43.take 41) ≤ List.count u t43 := by 
      conv_rhs => rw [← List.take_append_drop 41 t43]
      rw [List.count_append]; omega
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  set out33 := scratch.take 33
  set sHold := (scratch.drop 33).take 32
  set rest := scratch.drop 65
  set brw := out33.getD 32 0
  have hbrw_eq : brw = out33[32]'(by simp [out33]; omega) := List.getD_eq_getElem _ _ (by simp [out33]; omega)
  have hout_sp : out33 = out33.take 32 ++ [brw] := by
    have h1 := (List.take_append_drop 32 out33).symm
    have h2 : out33.drop 32 = [brw] := by
      have hc := List.drop_eq_getElem_cons (l := out33) (i := 32) (by simp [out33]; omega)
      have hn : out33.drop 33 = [] := List.drop_eq_nil_of_le (by simp [out33])
      simpa [← hbrw_eq, hn] using hc
    rwa [h2] at h1
  have hsc_sp4 : scratch = out33 ++ sHold ++ rest := by
    have h1 := (List.take_append_drop 33 scratch).symm
    have h2 : scratch.drop 33 = sHold ++ rest := by
      simpa [sHold, rest, List.drop_drop] using (List.take_append_drop 32 (scratch.drop 33)).symm
    rw [h1, h2, List.append_assoc]
  have hrest_sp : rest = [rest.getD 0 0, rest.getD 1 0, rest.getD 2 0] ++ rest.drop 3 := by
    have hrlen : 3 ≤ rest.length := by simp [rest]; omega
    have h0 := List.drop_eq_getElem_cons (l := rest) (i := 0) (by omega)
    have h1 := List.drop_eq_getElem_cons (l := rest) (i := 1) (by omega)
    have h2 := List.drop_eq_getElem_cons (l := rest) (i := 2) (by omega)
    rw [← List.getD_eq_getElem rest 0 (by omega)] at h0
    rw [← List.getD_eq_getElem rest 0 (n := 1) (by omega)] at h1
    rw [← List.getD_eq_getElem rest 0 (n := 2) (by omega)] at h2
    simp only [List.drop_zero] at h0
    conv_lhs => rw [h0, h1, h2]
    rfl
  have hcnt4 := List.nodup_iff_count.mp (hsc_sp4 ▸ hpa_sp ▸ hnd)
  have hnd_sub : (rest.getD 2 0 :: rest.getD 0 0 :: rest.getD 1 0 :: (lo31 ++ hi31 ++ out33 ++ sHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt4 u
    have hr1 : List.count u rest = List.count u [rest.getD 0 0, rest.getD 1 0, rest.getD 2 0] + List.count u (rest.drop 3) := by
      conv_lhs => rw [hrest_sp]
      rw [List.count_append]
    simp only [List.count_cons, List.count_append, List.count_nil] at hu hr1 ⊢; omega
  have hnd_wr : ([brw] ++ out33.take 32 ++ view ++ rest).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt4 u
    have ho1 : List.count u out33 = List.count u (out33.take 32) + List.count u [brw] := by
      conv_lhs => rw [hout_sp]
      rw [List.count_append]
    simp only [List.count_cons, List.count_append, List.count_nil] at hu ho1 ⊢; omega
  have hcnt := List.nodup_iff_count.mp hnd
  have hdisj_pv : ∀ u ∈ prodAct, u ∉ view := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  have hdisj_sv : ∀ u ∈ scratch, u ∉ view := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  set pa := regValue prodAct s.basis
  set lo := pa % 2 ^ 31
  set hi := pa / 2 ^ 31
  have hlo_eq : regValue lo31 s.basis = lo := regValue_take_eq prodAct 31 (by omega) s.basis
  have hhi_eq : regValue hi31 s.basis = hi := regValue_drop_eq prodAct 31 (by omega) s.basis
  have hpa_lt : pa < 2 ^ 62 := hp ▸ regValue_lt prodAct s.basis
  have hhi_lt : hi < 2 ^ 31 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hpa_lt)
  have hlo_lt : lo < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
  unfold GoodLeaf1Extra at hgood; dsimp only at hgood
  rw [show leaf1ExtraWrap wrapPos g prodAct view scratch =
      foldWindowed (!wrapPos) 193 31 g lo31 view z1 c1 cin1 ++
      foldWindowed wrapPos 32 31 g hi31 view z1 c1 cin1 ++
      mul977KeepN 31 hi31 t43 mHold (z3.take 6) cin3 ++
      foldWindowed wrapPos 0 41 g (t43.take 41) view z3 c3 cin3 ++
      mul977UnkeepN 31 hi31 t43 mHold (z3.take 6) cin3 ++
      subKeep2xFwd lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) ++
      foldWrapped32 wrapPos (.opp brw) g (out33.take 32) view rest ++
      subKeep2xRev lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) from rfl]
  rw [run_append, run_append, run_append, run_append, run_append, run_append, run_append]
  generalize (((((((mBits.take _).take _).take _).take _).take _).take _).take _) = m1
  generalize (((((((mBits.take _).take _).take _).take _).take _).take _).drop _) = m2
  generalize ((((((mBits.take _).take _).take _).take _).take _).drop _) = m3
  generalize (((((mBits.take _).take _).take _).take _).drop _) = m4
  generalize ((((mBits.take _).take _).take _).drop _) = m5
  generalize (((mBits.take _).take _).drop _) = m6
  generalize ((mBits.take _).drop _) = m7
  generalize (mBits.drop _) = m8
  -- Step 1: foldWindowed lo31 @ 193
  set s1 := run (foldWindowed (!wrapPos) 193 31 g lo31 view z1 c1 cin1) m1 s
  have h1 := foldWindowed_correct (!wrapPos) 193 31 g lo31 view z1 c1 cin1
    (by simp [lo31, hp]) (by simp [z1]; omega) hv (by omega) (by simp [c1]; omega) hnd_f1 s m1
    (hsc0 cin1 (hcin1_eq ▸ List.getElem_mem _)) (fun u hu => hsc0 u (List.mem_of_mem_take hu))
    (fun u hu => hsc0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) hv_lt
    (by rw [hlo_eq]; simpa only [ZMod.val_natCast_of_lt hv_lt] using hgood.1)
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj_sv u hu)).trans (hsc0 u hu)
  have hs1_hi : regValue hi31 s1.basis = hi := (regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj_pv u (List.mem_of_mem_drop hu)))).trans hhi_eq
  -- Step 2: foldWindowed hi31 @ 32
  set s2 := run (foldWindowed wrapPos 32 31 g hi31 view z1 c1 cin1) m2 s1
  have h2 := foldWindowed_correct wrapPos 32 31 g hi31 view z1 c1 cin1
    (by simp [hi31, hp]) (by simp [z1]; omega) hv (by omega) (by simp [c1]; omega) hnd_f2 s1 m2
    (hs1_sc cin1 (hcin1_eq ▸ List.getElem_mem _)) (fun u hu => hs1_sc u (List.mem_of_mem_take hu))
    (fun u hu => hs1_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) h1.2.2.1
    (by rw [hs1_hi]; have h1f := h1.2.2.2; rw [hlo_eq] at h1f; rw [← h1f, ZMod.val_natCast_of_lt h1.2.2.1] at hgood; exact hgood.2.1)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (hdisj_sv u hu)).trans (hs1_sc u hu)
  have hs2_hi : regValue hi31 s2.basis = hi := (regValue_congr _ _ _ (fun u hu => h2.2.1 u (hdisj_pv u (List.mem_of_mem_drop hu)))).trans hs1_hi
  have hs2_lo : regValue lo31 s2.basis = lo := (regValue_congr _ _ _ (fun u hu => (h2.2.1 u (hdisj_pv u (List.mem_of_mem_take hu))).trans (h1.2.1 u (hdisj_pv u (List.mem_of_mem_take hu))))).trans hlo_eq
  -- Step 3-5: mul977KeepN 31 ++ foldWindowed 0 41 ++ mul977UnkeepN 31
  set s3 := run (mul977KeepN 31 hi31 t43 mHold (z3.take 6) cin3) m3 s2
  have h3 := mul977KeepN_correct 31 (by decide) hi31 t43 mHold (z3.take 6) cin3
    (by simp [hi31, hp]) (by simp [t43]; omega) (by simp [mHold]; omega) (by simp [z3]; omega) hnd_mul s2 m3
    (hs2_sc cin3 (hcin3_eq ▸ List.getElem_mem _))
    (fun u hu => hs2_sc u (List.mem_of_mem_take hu))
    (fun u hu => hs2_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (fun u hu => hs2_sc u (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hu))))
  have hs3_v : regValue view s3.basis = regValue view s2.basis := regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun hm => by
    have := hcnt3 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  have hs3_t41 : regValue (t43.take 41) s3.basis = 977 * hi := by
    rw [regValue_take_eq t43 41 (by simp [t43]; omega) s3.basis, h3.2.2, hs2_hi, Nat.mod_eq_of_lt (by omega)]
  have hs3_cin3 : s3.basis cin3 = false := (h3.2.1 cin3 (fun hm => by
    have := hcnt3 cin3; have p := List.count_pos_iff.mpr hm; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p; omega)).trans (hs2_sc cin3 (hcin3_eq ▸ List.getElem_mem _))
  have hs3_z3 : ∀ u ∈ z3, s3.basis u = false := fun u hu => (h3.2.1 u (fun hm => by
    have := hcnt3 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs2_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hs3_c3 : ∀ u ∈ c3, s3.basis u = false := fun u hu => (h3.2.1 u (fun hm => by
    have := hcnt3 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs2_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  set s4 := run (foldWindowed wrapPos 0 41 g (t43.take 41) view z3 c3 cin3) m4 s3
  have h4 := foldWindowed_correct wrapPos 0 41 g (t43.take 41) view z3 c3 cin3
    (by simp [t43]; omega) (by simp [z3]; omega) hv (by omega) (by simp [c3]; omega) hnd_f3 s3 m4 hs3_cin3 hs3_z3 hs3_c3 (by rw [hs3_v]; exact h2.2.2.1)
    (by
      rw [hs3_v, hs3_t41]
      have h1f := h1.2.2.2; rw [hlo_eq] at h1f
      have h2f := h2.2.2.2; rw [hs1_hi, h1f] at h2f
      rw [← h2f, ZMod.val_natCast_of_lt h2.2.2.1] at hgood; exact hgood.2.2.1)
  have hm3_eq : s3 = run (mul977KeepN 31 hi31 t43 mHold (z3.take 6) cin3) [] s2 :=
    run_meas_zero_irrel _ s2 m3 [] (mul977KeepN_counts 31 hi31 t43 mHold (z3.take 6) cin3 (by simp [hi31, hp]) (by simp [t43]; omega) (by simp [mHold]; omega) (by simp [z3]; omega)).2
  set s5 := run (mul977UnkeepN 31 hi31 t43 mHold (z3.take 6) cin3) m5 s4
  have h5 := mul977UnkeepN_roundtrip 31 (by decide) hi31 t43 mHold (z3.take 6) cin3
    (by simp [hi31, hp]) (by simp [t43]; omega) (by simp [mHold]; omega) (by simp [z3]; omega) hnd_mul s2 s4 m5
    (fun u hu => hs2_sc u (List.mem_of_mem_take hu)) (fun u hu => hs2_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (fun u hu => by
      rw [← hm3_eq]; apply h4.2.1 u; intro hvm
      have := hcnt3 u; have pv := List.count_pos_iff.mpr hvm
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | (((h' | h') | h') | h')
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr (List.mem_of_mem_take h'); simp only [List.count_append] at this; omega)
  have hs5_out : ∀ u, u ∉ view → s5.basis u = s.basis u := fun u hu => by
    by_cases ht : u ∈ t43
    · rw [h5.2.1 u ht, hsc0 u (List.mem_of_mem_take ht)]
    · by_cases hh : u ∈ mHold
      · rw [h5.2.2.1 u hh, hsc0 u (List.mem_of_mem_drop (List.mem_of_mem_take hh))]
      · have hwn : u ∉ t43 ++ mHold := by simp [ht, hh]
        rw [h5.2.2.2 u hwn, h4.2.1 u hu, h3.2.1 u hwn, h2.2.1 u hu, h1.2.1 u hu]
  have hs5_v : regValue view s5.basis = regValue view s4.basis := regValue_congr _ _ _ (fun u hu => h5.2.2.2 u (fun hm => by
    have := hcnt3 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  have hs5_sc : ∀ u ∈ scratch, s5.basis u = false := fun u hu => (hs5_out u (hdisj_sv u hu)).trans (hsc0 u hu)
  have hs5_lo : regValue lo31 s5.basis = lo := (regValue_congr _ _ _ (fun u hu => hs5_out u (hdisj_pv u (List.mem_of_mem_take hu)))).trans hlo_eq
  have hs5_hi : regValue hi31 s5.basis = hi := (regValue_congr _ _ _ (fun u hu => hs5_out u (hdisj_pv u (List.mem_of_mem_drop hu)))).trans hhi_eq
  -- Step 6-8: subKeep2xFwd ++ foldWrapped32 ++ subKeep2xRev
  set s6 := run (subKeep2xFwd lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)) m6 s5
  have h6 := subKeep2xFwd_correct lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)
    (by simp [lo31, hp]) (by simp [hi31, hp]) (by simp [out33]; omega) (by simp [sHold]; omega) hnd_sub s5 m6
    (fun u hu => hs5_sc u (List.mem_of_mem_take hu)) (fun u hu => hs5_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (hs5_sc _ (List.mem_of_mem_drop (List.getD_eq_getElem rest 0 (n := 0) (by simp [rest]; omega) ▸ List.getElem_mem _)))
    (hs5_sc _ (List.mem_of_mem_drop (List.getD_eq_getElem rest 0 (n := 1) (by simp [rest]; omega) ▸ List.getElem_mem _)))
    (hs5_sc _ (List.mem_of_mem_drop (List.getD_eq_getElem rest 0 (n := 2) (by simp [rest]; omega) ▸ List.getElem_mem _)))
  have hs6_v : regValue view s6.basis = regValue view s5.basis := regValue_congr _ _ _ (fun u hu => h6.2.1 u (fun hm => by
    have := hcnt4 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  have hs6_rest : ∀ u ∈ rest, s6.basis u = false := fun u hu => (h6.2.1 u (fun hm => by
    have := hcnt4 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hs5_sc u (List.mem_of_mem_drop hu))
  have hs6_diff_brw : regValue (out33.take 32) s6.basis = (if hi ≤ 2 * lo then 2 * lo - hi else 2 ^ 32 + 2 * lo - hi) ∧
      ((s6.basis brw).toNat : Int) = (if hi ≤ 2 * lo then 0 else 1) := by
    have h6_eq : s6 = run (subKeep2xFwd lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)) m6 s5 := rfl
    have heq := h6.2.2; rw [← h6_eq, hs5_lo, hs5_hi, ← hbrw_eq] at heq
    have hlt32 : regValue (out33.take 32) s6.basis < 2 ^ 32 := by have := regValue_lt (out33.take 32) s6.basis; simpa [out33, show min 32 (min 33 scratch.length) = 32 by omega] using this
    by_cases hle : hi ≤ 2 * lo
    · simp only [hle, ↓reduceIte]
      cases hb : s6.basis brw <;> simp [hb] at heq ⊢ <;> omega
    · simp only [hle, ↓reduceIte]
      cases hb : s6.basis brw <;> simp [hb] at heq ⊢ <;> omega
  set s7 := run (foldWrapped32 wrapPos (.opp brw) g (out33.take 32) view rest) m7 s6
  have h7 := foldWrapped32_correct wrapPos (.opp brw) g hg hg27 (out33.take 32) view rest
    (by simp [out33]; omega) hv (by simp [rest]; omega) hnd_wr s6 m7 hs6_rest (by rw [hs6_v, hs5_v]; exact h4.2.2.1)
    (by
      rw [hs6_v, hs5_v, hs6_diff_brw.1]; dsimp only [WrapExtra.val, WrapExtra.wc]; rw [hs6_diff_brw.2]
      have h1f := h1.2.2.2; rw [hlo_eq] at h1f
      have h2f := h2.2.2.2; rw [hs1_hi, h1f] at h2f
      have h4f := h4.2.2.2; rw [hs3_v, hs3_t41, h2f, pow_zero, Nat.cast_one, mul_one] at h4f
      rw [← h4f, ZMod.val_natCast_of_lt h4.2.2.1] at hgood; exact hgood.2.2.2)
  have hm6_eq : s6 = run (subKeep2xFwd lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)) [] s5 :=
    run_meas_zero_irrel _ s5 m6 [] (subKeep2xFwd_counts lo31 hi31 out33 sHold _ _ _ (by simp [lo31, hp]) (by simp [hi31, hp]) (by simp [out33]; omega) (by simp [sHold]; omega)).2
  set s8 := run (subKeep2xRev lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)) m8 s7
  have h8 := subKeep2xRev_roundtrip lo31 hi31 out33 sHold (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0)
    (by simp [lo31, hp]) (by simp [hi31, hp]) (by simp [out33]; omega) (by simp [sHold]; omega) hnd_sub s5 s7 m8
    (fun u hu => hs5_sc u (List.mem_of_mem_take hu)) (fun u hu => hs5_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (fun u hu => by
      rw [← hm6_eq]; apply h7.2.1 u; intro hvm
      have := hcnt4 u; have pv := List.count_pos_iff.mpr hvm
      have hr0_m : rest.getD 0 0 ∈ rest := List.getD_eq_getElem rest 0 (n := 0) (by simp [rest]; omega) ▸ List.getElem_mem _
      have hr1_m : rest.getD 1 0 ∈ rest := List.getD_eq_getElem rest 0 (n := 1) (by simp [rest]; omega) ▸ List.getElem_mem _
      have hr2_m : rest.getD 2 0 ∈ rest := List.getD_eq_getElem rest 0 (n := 2) (by simp [rest]; omega) ▸ List.getElem_mem _
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | rfl | rfl | (((h' | h') | h') | h')
      · have p' := List.count_pos_iff.mpr hr2_m; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr hr0_m; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr hr1_m; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
  have hs8_v : regValue view s8.basis = regValue view s7.basis := regValue_congr _ _ _ (fun u hu => h8.2.2.2 u (fun hm => by
    have := hcnt4 u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  refine ⟨h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))))), fun u hu => ?_, by rw [hs8_v]; exact h7.2.2.1, ?_⟩
  · by_cases ho' : u ∈ out33
    · rw [h8.2.1 u ho', hsc0 u (List.mem_of_mem_take ho')]
    · by_cases hh' : u ∈ sHold
      · rw [h8.2.2.1 u hh', hsc0 u (List.mem_of_mem_drop (List.mem_of_mem_take hh'))]
      · have hwn : u ∉ out33 ++ sHold := by simp [ho', hh']
        rw [h8.2.2.2 u hwn, h7.2.1 u hu, h6.2.1 u hwn, hs5_out u hu]
  · -- Final algebraic identity in `ECDSAAdd.Fp`!
    set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    have hB8 : B ^ 8 = B + (977 : ECDSAAdd.Fp) := by
      have h1' : B ^ 8 = ((2 ^ 256 : Nat) : ECDSAAdd.Fp) := by
        dsimp only [B]; rw [← Nat.cast_pow, ← pow_mul]
      have hsecp : secpC = 2 ^ 32 + 977 := rfl
      rw [h1', secpC_fp_eq, hsecp, Nat.cast_add]; rfl
    have h193 : ((2 ^ 193 : Nat) : ECDSAAdd.Fp) = (2 : ECDSAAdd.Fp) * B ^ 6 := by
      have h1' : (2 ^ 193 : Nat) = 2 * (2 ^ 32) ^ 6 := by rw [← pow_mul, ← pow_succ']
      rw [h1', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h224 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := by
      have h1' : (2 ^ 224 : Nat) = (2 ^ 32) ^ 7 := by rw [← pow_mul]
      rw [h1', Nat.cast_pow]
    have h256 : ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = B ^ 8 := by
      have h1' : (2 ^ 256 : Nat) = (2 ^ 32) ^ 8 := by rw [← pow_mul]
      rw [h1', Nat.cast_pow]
    have h2pa : ((2 * pa : Nat) : ECDSAAdd.Fp) = (2 : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp) + B * (hi : ECDSAAdd.Fp) := by
      have hnat : 2 * pa = 2 * lo + 2 ^ 32 * hi := by
        have hdm := Nat.div_add_mod pa (2 ^ 31); have h232 : 2 * 2 ^ 31 = 2 ^ 32 := rfl; omega
      rw [hnat, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hdiff_fp : ((regValue (out33.take 32) s6.basis : Nat) : ECDSAAdd.Fp) +
        B * ((WrapExtra.opp brw).val s6.basis : ECDSAAdd.Fp) =
        (2 : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp) - (hi : ECDSAAdd.Fp) := by
      have heq := h6.2.2; rw [hs5_lo, hs5_hi, ← hbrw_eq] at heq
      have hcast := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) heq
      dsimp only [WrapExtra.val]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_neg] at hcast ⊢
      have hB_eq : (2 : ECDSAAdd.Fp) ^ 32 = B := by simp [B]
      rw [← hB_eq]; linear_combination hcast
    have h7f := h7.2.2.2
    rw [hs8_v, h7f, hs6_v, hs5_v, h4.2.2.2, hs3_v, hs3_t41, h2.2.2.2, hs1_hi, h1.2.2.2, hlo_eq,
      pow_zero, Nat.cast_one, mul_one, h193, h224, h256, h2pa, Nat.cast_mul, Nat.cast_ofNat]
    cases wrapPos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · clear_value B; linear_combination -B ^ 7 * hdiff_fp + (hi : ECDSAAdd.Fp) * hB8
    · clear_value B; linear_combination B ^ 7 * hdiff_fp - (hi : ECDSAAdd.Fp) * hB8

/-- Extra wrap tail for `leaf2` (`m = 33`, `prodAct` = `64` bits, `B^6 * (2 * prodAct) = 2^193 * lo31 + 2^224 * hi32 + 2^256 * b63`):
    folds `(if isAdd then 1 else -1) * B^6 * (2 * prodAct)` into `view` mod `p`!
    Requires `71 + 2 * g ≤ scratch.length` (`125` wires at `g = 27`).
    Costs `128 + 2 * g` Toffolis and `128 + 2 * g` measurements; `badMult = if isAdd then 3 else 2`. -/
def leaf2ExtraWrap (isAdd : Bool) (g : Nat) (prodAct view scratch : List Wire) : Program :=
  let lo31 := prodAct.take 31
  let hi32 := (prodAct.drop 31).take 32
  let b63 := prodAct.getD 63 0
  foldWindowed isAdd 193 31 g lo31 view (scratch.take g) ((scratch.drop g).take (30 + g)) (scratch.getD (30 + 2 * g) 0) ++
  foldWrapped32 isAdd (.same b63) g hi32 view scratch

def GoodLeaf2Extra (isAdd : Bool) (g pa : Nat) (v : ECDSAAdd.Fp) : Prop :=
  let lo : Nat := pa % 2 ^ 31
  let hi : Nat := (pa / 2 ^ 31) % 2 ^ 32
  let b63 : Int := ((pa / 2 ^ 63 : Nat) : Int)
  let v1 := v + (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp)
  GoodFold isAdd 193 31 g lo v.val ∧
  GoodFoldWrapped32 isAdd 34 g hi b63 v1.val

theorem goodLeaf2Extra_bad_card (isAdd : Bool) (g pa : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (hpa : pa < 2 ^ 64) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2Extra isAdd g pa v)).card ≤
      2 * 2 ^ (256 - g) + (if isAdd then 8 else 0) * 2 ^ 221 := by
  set lo := pa % 2 ^ 31
  set hi := (pa / 2 ^ 31) % 2 ^ 32
  set b63 : Int := ((pa / 2 ^ 63 : Nat) : Int)
  have hlo : lo < 2 ^ 31 := Nat.mod_lt _ (Nat.two_pow_pos 31)
  have hhi : hi < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hb63 : 0 ≤ b63 ∧ b63 ≤ 1 := by
    have hd : pa / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul (by omega)
    dsimp only [b63]; omega
  set d1 : ECDSAAdd.Fp := (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ 193 : Nat) : ECDSAAdd.Fp) * (lo : ECDSAAdd.Fp)
  let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFold isAdd 193 31 g lo v.val)
  let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 isAdd 34 g hi b63 (v + d1).val)
  have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2Extra isAdd g pa v) ⊆ B1 ∪ B2 := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, GoodLeaf2Extra] at hv ⊢
    by_contra hnot; push_neg at hnot; exact hv hnot
  have h1 : B1.card ≤ 2 ^ (256 - g) + (if isAdd then 2 ^ (193 + 31) else 0) :=
    goodFold_bad_card isAdd 193 31 g lo hlo (by omega)
  have h2 : B2.card ≤ 2 ^ (256 - g) := by
    have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => add_right_cancel heq
    have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + d1) (B2 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : ECDSAAdd.Fp => ¬ GoodFoldWrapped32 isAdd 34 g hi b63 x.val) : Set ECDSAAdd.Fp) := fun x hx => by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
    exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodFoldWrapped32_bad_card isAdd 34 g hi b63 hg hg27 hhi (Or.inr ⟨rfl, hb63.1, hb63.2⟩))
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
  have hp224 : 2 ^ (193 + 31) = 8 * 2 ^ 221 := by
    rw [show 193 + 31 = 3 + 221 by decide, pow_add]; norm_num
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega

theorem leaf2ExtraWrap_counts (isAdd : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (prodAct view scratch : List Wire) (hp : prodAct.length = 64) (hv : view.length = 256)
    (hsc : 71 + 2 * g ≤ scratch.length) :
    toffoliCount (leaf2ExtraWrap isAdd g prodAct view scratch) = 128 + 2 * g ∧
    measurementCount (leaf2ExtraWrap isAdd g prodAct view scratch) = 128 + 2 * g := by
  have hf1 := foldWindowed_counts isAdd 193 31 g (prodAct.take 31) view (scratch.take g) ((scratch.drop g).take (30 + g)) (scratch.getD (30 + 2 * g) 0)
    (by simp [hp]) (by simp; omega) hv (by omega) (by simp; omega) (by omega)
  have hw := foldWrapped32_counts isAdd (.same (prodAct.getD 63 0)) g hg hg27 ((prodAct.drop 31).take 32) view scratch
    (by simp [hp]) hv hsc
  unfold leaf2ExtraWrap; dsimp only
  simp only [toffoliCount_append, measurementCount_append, hf1.1, hf1.2, hw.1, hw.2, WrapExtra.andTof, WrapExtra.wc]
  exact ⟨by omega, by omega⟩

theorem leaf2ExtraWrap_props (isAdd : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (prodAct view scratch : List Wire) (hp : prodAct.length = 64) (hv : view.length = 256)
    (hsc : 71 + 2 * g ≤ scratch.length) (hnd : (prodAct ++ view ++ scratch).Nodup) :
    ECDSAAdd.wires (leaf2ExtraWrap isAdd g prodAct view scratch) ⊆ (prodAct ++ view ++ scratch).toFinset ∧
    GatePhysical (leaf2ExtraWrap isAdd g prodAct view scratch) ∧
    gateSlots (leaf2ExtraWrap isAdd g prodAct view scratch) ≤ 3500 + 40 * g := by
  set lo31 := prodAct.take 31
  set hi32 := (prodAct.drop 31).take 32
  set b63 := prodAct.getD 63 0
  have hb63_eq : b63 = prodAct[63]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hpa_sp : prodAct = lo31 ++ hi32 ++ [b63] := by
    have h1 := (List.take_append_drop 31 prodAct).symm
    have h2 : prodAct.drop 31 = hi32 ++ [b63] := by
      have ha := (List.take_append_drop 32 (prodAct.drop 31)).symm
      have hb : (prodAct.drop 31).drop 32 = [b63] := by
        rw [List.drop_drop, show 31 + 32 = 63 from rfl]
        have hc := List.drop_eq_getElem_cons (l := prodAct) (i := 63) (by omega)
        have hn : prodAct.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
        simpa [← hb63_eq, hn] using hc
      rwa [hb] at ha
    rw [h1, h2, List.append_assoc]
  set z1 := scratch.take g
  set c1 := (scratch.drop g).take (30 + g)
  set cin1 := scratch.getD (30 + 2 * g) 0
  have hcin1_eq : cin1 = scratch[30 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp1 : scratch = z1 ++ c1 ++ [cin1] ++ scratch.drop (31 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = c1 ++ scratch.drop (30 + 2 * g) := by
      simpa [c1, List.drop_drop, show g + (30 + g) = 30 + 2 * g by omega] using (List.take_append_drop (30 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (30 + 2 * g) = [cin1] ++ scratch.drop (31 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 30 + 2 * g) (by omega)
      rw [← hcin1_eq, show (30 + 2 * g) + 1 = 31 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt1 := List.nodup_iff_count.mp (hsc_sp1 ▸ hpa_sp ▸ hnd)
  have hcnt2 := List.nodup_iff_count.mp (hpa_sp ▸ hnd)
  have hnd_f1 : (cin1 :: (lo31 ++ view ++ z1 ++ c1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_wr : ([b63] ++ hi32 ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt2 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hp1 := foldWindowed_props isAdd 193 31 g lo31 view z1 c1 cin1 (by simp [lo31, hp]) (by simp [z1]; omega) hv (by omega) (by simp [c1]; omega) hnd_f1
  have hp2 := foldWrapped32_props isAdd (.same b63) g hg hg27 hi32 view scratch (by simp [hi32, hp]) hv hsc hnd_wr
  rw [show leaf2ExtraWrap isAdd g prodAct view scratch =
      foldWindowed isAdd 193 31 g lo31 view z1 c1 cin1 ++
      foldWrapped32 isAdd (.same b63) g hi32 view scratch from rfl]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨hp1.2.1, hp2.2.1⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with h1 | h2
    · have hm := List.mem_toFinset.mp (hp1.1 h1); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr (hcin1_eq ▸ List.getElem_mem _)
      · exact Or.inl (Or.inl (List.mem_of_mem_take h'))
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp2.1 h2); simp only [WrapExtra.toList, List.mem_toFinset, List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with ((rfl | h') | h') | h'
      · exact Or.inl (Or.inl (hb63_eq ▸ List.getElem_mem _))
      · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h')))
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  · have h1 := hp1.2.2; have h2 := hp2.2.2; omega

theorem leaf2ExtraWrap_correct (isAdd : Bool) (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (prodAct view scratch : List Wire) (hp : prodAct.length = 64) (hv : view.length = 256)
    (hsc : 71 + 2 * g ≤ scratch.length) (hnd : (prodAct ++ view ++ scratch).Nodup)
    (s : State) (mBits : List Bool) (hsc0 : ∀ u ∈ scratch, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodLeaf2Extra isAdd g (regValue prodAct s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (leaf2ExtraWrap isAdd g prodAct view scratch) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        (if isAdd then (1 : ECDSAAdd.Fp) else -1) * B ^ 6 * (((2 * regValue prodAct s.basis : Nat) : ECDSAAdd.Fp)) := by
  set lo31 := prodAct.take 31
  set hi32 := (prodAct.drop 31).take 32
  set b63 := prodAct.getD 63 0
  have hb63_eq : b63 = prodAct[63]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hpa_sp : prodAct = lo31 ++ hi32 ++ [b63] := by
    have h1 := (List.take_append_drop 31 prodAct).symm
    have h2 : prodAct.drop 31 = hi32 ++ [b63] := by
      have ha := (List.take_append_drop 32 (prodAct.drop 31)).symm
      have hb : (prodAct.drop 31).drop 32 = [b63] := by
        rw [List.drop_drop, show 31 + 32 = 63 from rfl]
        have hc := List.drop_eq_getElem_cons (l := prodAct) (i := 63) (by omega)
        have hn : prodAct.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
        simpa [← hb63_eq, hn] using hc
      rwa [hb] at ha
    rw [h1, h2, List.append_assoc]
  set z1 := scratch.take g
  set c1 := (scratch.drop g).take (30 + g)
  set cin1 := scratch.getD (30 + 2 * g) 0
  have hcin1_eq : cin1 = scratch[30 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hsc_sp1 : scratch = z1 ++ c1 ++ [cin1] ++ scratch.drop (31 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = c1 ++ scratch.drop (30 + 2 * g) := by
      simpa [c1, List.drop_drop, show g + (30 + g) = 30 + 2 * g by omega] using (List.take_append_drop (30 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (30 + 2 * g) = [cin1] ++ scratch.drop (31 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 30 + 2 * g) (by omega)
      rw [← hcin1_eq, show (30 + 2 * g) + 1 = 31 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt := List.nodup_iff_count.mp hnd
  have hcnt1 := List.nodup_iff_count.mp (hsc_sp1 ▸ hpa_sp ▸ hnd)
  have hcnt2 := List.nodup_iff_count.mp (hpa_sp ▸ hnd)
  have hnd_f1 : (cin1 :: (lo31 ++ view ++ z1 ++ c1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt1 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_wr : ([b63] ++ hi32 ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt2 u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hdisj_pv : ∀ u ∈ prodAct, u ∉ view := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  have hdisj_sv : ∀ u ∈ scratch, u ∉ view := fun u hu hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
  set pa := regValue prodAct s.basis
  have hpa_lt : pa < 2 ^ 64 := hp ▸ regValue_lt prodAct s.basis
  have hlo_eq : regValue lo31 s.basis = pa % 2 ^ 31 := regValue_take_eq prodAct 31 (by omega) s.basis
  have hhi_eq : regValue hi32 s.basis = (pa / 2 ^ 31) % 2 ^ 32 := regValue_slice_eq prodAct 31 32 (by omega) s.basis
  have hb63_val : (s.basis b63).toNat = pa / 2 ^ 63 := by
    have hb := regValue_getElem_bit prodAct 63 (by omega) s.basis
    rw [← hb63_eq] at hb; rw [hb, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]
  unfold GoodLeaf2Extra at hgood; dsimp only at hgood
  rw [show leaf2ExtraWrap isAdd g prodAct view scratch =
      foldWindowed isAdd 193 31 g lo31 view z1 c1 cin1 ++
      foldWrapped32 isAdd (.same b63) g hi32 view scratch from rfl]
  rw [run_append]
  generalize mBits.take _ = m1; generalize mBits.drop _ = m2
  set s1 := run (foldWindowed isAdd 193 31 g lo31 view z1 c1 cin1) m1 s
  have h1 := foldWindowed_correct isAdd 193 31 g lo31 view z1 c1 cin1
    (by simp [lo31, hp]) (by simp [z1]; omega) hv (by omega) (by simp [c1]; omega) hnd_f1 s m1
    (hsc0 cin1 (hcin1_eq ▸ List.getElem_mem _)) (fun u hu => hsc0 u (List.mem_of_mem_take hu))
    (fun u hu => hsc0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) hv_lt
    (by rw [hlo_eq]; simpa only [ZMod.val_natCast_of_lt hv_lt] using hgood.1)
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (hdisj_sv u hu)).trans (hsc0 u hu)
  have hs1_hi : regValue hi32 s1.basis = (pa / 2 ^ 31) % 2 ^ 32 :=
    (regValue_congr _ _ _ (fun u hu => h1.2.1 u (hdisj_pv u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))).trans hhi_eq
  have hs1_b63 : (s1.basis b63).toNat = pa / 2 ^ 63 := by
    rw [h1.2.1 b63 (hdisj_pv b63 (hb63_eq ▸ List.getElem_mem _)), hb63_val]
  have h2 := foldWrapped32_correct isAdd (.same b63) g hg hg27 hi32 view scratch (by simp [hi32, hp]) hv hsc hnd_wr s1 m2
    hs1_sc h1.2.2.1 (by
      rw [hs1_hi]; dsimp only [WrapExtra.val, WrapExtra.wc]; rw [hs1_b63]
      have h1f := h1.2.2.2; rw [hlo_eq] at h1f
      rw [← h1f, ZMod.val_natCast_of_lt h1.2.2.1] at hgood; exact hgood.2)
  refine ⟨h2.1.trans h1.1, fun u hu => (h2.2.1 u hu).trans (h1.2.1 u hu), h2.2.2.1, ?_⟩
  set B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
  have h193 : ((2 ^ 193 : Nat) : ECDSAAdd.Fp) = (2 : ECDSAAdd.Fp) * B ^ 6 := by
    have h1' : (2 ^ 193 : Nat) = 2 * (2 ^ 32) ^ 6 := by rw [← pow_mul, ← pow_succ']
    rw [h1', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h224 : ((2 ^ 224 : Nat) : ECDSAAdd.Fp) = B ^ 7 := by
    have h1' : (2 ^ 224 : Nat) = (2 ^ 32) ^ 7 := by rw [← pow_mul]
    rw [h1', Nat.cast_pow]
  have h256 : ((2 ^ 256 : Nat) : ECDSAAdd.Fp) = B ^ 8 := by
    have h1' : (2 ^ 256 : Nat) = (2 ^ 32) ^ 8 := by rw [← pow_mul]
    rw [h1', Nat.cast_pow]
  have h2pa : ((2 * pa : Nat) : ECDSAAdd.Fp) =
      (2 : ECDSAAdd.Fp) * ((pa % 2 ^ 31 : Nat) : ECDSAAdd.Fp) + B * (((pa / 2 ^ 31) % 2 ^ 32 : Nat) : ECDSAAdd.Fp) + B ^ 2 * ((pa / 2 ^ 63 : Nat) : ECDSAAdd.Fp) := by
    have hnat : 2 * pa = 2 * (pa % 2 ^ 31) + 2 ^ 32 * ((pa / 2 ^ 31) % 2 ^ 32) + (2 ^ 32) ^ 2 * (pa / 2 ^ 63) := by
      have hd1 := Nat.div_add_mod pa (2 ^ 31)
      have hd2 := Nat.div_add_mod (pa / 2 ^ 31) (2 ^ 32)
      have hdiv : (pa / 2 ^ 31) / 2 ^ 32 = pa / 2 ^ 63 := by rw [Nat.div_div_eq_div_mul]; rfl
      rw [hdiv] at hd2; omega
    rw [hnat]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, B]
  rw [h2.2.2.2, h1.2.2.2, hlo_eq, hs1_hi]; dsimp only [WrapExtra.val]; rw [hs1_b63, Int.cast_natCast, h193, h224, h256, h2pa]
  ring

/-- `leaf1WrapProg`: computes `ptriLeafFwd 32` once, applies standard `folds` AND `leaf1ExtraWrap`, then `ptriLeafRev 32`! -/
def leaf1WrapProg (g : Nat) (x view work : List Wire) (folds : List (Nat × Bool)) (wrapPos : Bool) : Program :=
  let prodAct := work.take 62
  let leafHold := (work.drop 62).take 465
  let scratch := work.drop 527
  let zpad := scratch.take g
  let car := (scratch.drop g).take (61 + g)
  let cin0 := scratch.getD (61 + 2 * g) 0
  let z0 := zpad.getD 0 0
  ptriLeafFwd z0 x prodAct leafHold ++
  foldMany 62 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
  leaf1ExtraWrap wrapPos g prodAct view scratch ++
  ptriLeafRev z0 x prodAct leafHold

theorem leaf1WrapProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (folds : List (Nat × Bool)) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 709 + 2 * g ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 63 + g ≤ 256) :
    toffoliCount (leaf1WrapProg g x view work folds wrapPos) = 791 + folds.length * (61 + g) + 4 * g ∧
    measurementCount (leaf1WrapProg g x view work folds wrapPos) = 791 + folds.length * (61 + g) + 4 * g := by
  set prodAct := work.take 62
  set leafHold := (work.drop 62).take 465
  set scratch := work.drop 527
  set zpad := scratch.take g
  set car := (scratch.drop g).take (61 + g)
  set cin0 := scratch.getD (61 + 2 * g) 0
  set z0 := zpad.getD 0 0
  have hf := ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
  have hr := ptriLeafRev_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
  have hm := foldMany_counts 62 g prodAct view zpad car cin0 (by simp [prodAct]; omega) (by simp [zpad, scratch]; omega) hv (by simp [car, scratch]; omega) (by omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have he := leaf1ExtraWrap_counts wrapPos g hg hg27 prodAct view scratch (by simp [prodAct]; omega) hv (by simp [scratch]; omega)
  rw [hx] at hf hr; rw [List.length_map] at hm
  rw [show leaf1WrapProg g x view work folds wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++
      foldMany 62 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      leaf1ExtraWrap wrapPos g prodAct view scratch ++
      ptriLeafRev z0 x prodAct leafHold from rfl]
  simp only [toffoliCount_append, measurementCount_append, hf.1, hf.2, hr.1, hr.2, hm.1, hm.2, he.1, he.2]
  exact ⟨by simp only [show 62 + g - 1 = 61 + g by omega, show 64 + g - 1 = 63 + g by omega]; omega, by simp only [show 62 + g - 1 = 61 + g by omega, show 64 + g - 1 = 63 + g by omega]; omega⟩

theorem leaf1WrapProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (folds : List (Nat × Bool)) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 709 + 2 * g ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup) (hof : ∀ p ∈ folds, p.1 + 63 + g ≤ 256) :
    ECDSAAdd.wires (leaf1WrapProg g x view work folds wrapPos) ⊆ (x ++ view ++ work).toFinset ∧
    GatePhysical (leaf1WrapProg g x view work folds wrapPos) ∧
    gateSlots (leaf1WrapProg g x view work folds wrapPos) ≤ 41000 + folds.length * (14 * (62 + g)) + 80 * g := by
  set prodAct := work.take 62
  set leafHold := (work.drop 62).take 465
  set scratch := work.drop 527
  set zpad := scratch.take g
  set car := (scratch.drop g).take (61 + g)
  set cin0 := scratch.getD (61 + 2 * g) 0
  set z0 := zpad.getD 0 0
  have hcin_eq : cin0 = scratch[61 + 2 * g]'(by simp [scratch]; omega) := List.getD_eq_getElem _ _ (by simp [scratch]; omega)
  have hz0_eq : z0 = zpad[0]'(by simp [zpad, scratch]; omega) := List.getD_eq_getElem _ _ (by simp [zpad, scratch]; omega)
  have hwork_sp : work = prodAct ++ leafHold ++ scratch := by
    have h1 := (List.take_append_drop 62 work).symm
    have h2 : work.drop 62 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 465 (work.drop 62)).symm
    rw [h1, h2, List.append_assoc]
  have hsc_sp : scratch = zpad ++ car ++ [cin0] ++ scratch.drop (62 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = car ++ scratch.drop (61 + 2 * g) := by
      simpa [car, List.drop_drop, show g + (61 + g) = 61 + 2 * g by omega] using (List.take_append_drop (61 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (61 + 2 * g) = [cin0] ++ scratch.drop (62 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 61 + 2 * g) (by simp [scratch]; omega)
      rw [← hcin_eq, show (61 + 2 * g) + 1 = 62 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt := List.nodup_iff_count.mp (hwork_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hwork_sp ▸ hnd)
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    have hz_sp : zpad = [z0] ++ zpad.drop 1 := by
      simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := zpad) (i := 0) (by simp [zpad, scratch]; omega)
    conv at hu => lhs; rw [hz_sp]; simp only [List.count_cons, List.count_append, List.count_nil]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_fm : (cin0 :: (prodAct ++ view ++ zpad ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_ex : (prodAct ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have hp1 := ptriLeafFwd_props z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega) hnd_ptri
  have hp2 := foldMany_props 62 g prodAct view zpad car cin0 (by simp [prodAct]; omega) (by simp [zpad, scratch]; omega) hv (by simp [car, scratch]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hp3 := leaf1ExtraWrap_props wrapPos g hg hg27 prodAct view scratch (by simp [prodAct]; omega) hv (by simp [scratch]; omega) hnd_ex
  have hp4 := ptriLeafRev_props z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega) hnd_ptri
  have hz0_w : z0 ∈ work := List.mem_of_mem_drop (List.mem_of_mem_take (hz0_eq ▸ List.getElem_mem _))
  have hcin_w : cin0 ∈ work := List.mem_of_mem_drop (hcin_eq ▸ List.getElem_mem _)
  rw [show leaf1WrapProg g x view work folds wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++
      foldMany 62 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      leaf1ExtraWrap wrapPos g prodAct view scratch ++
      ptriLeafRev z0 x prodAct leafHold from rfl]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩, hp4.2.1⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with ((h1 | h2) | h3) | h4
    · have hm := List.mem_toFinset.mp (hp1.1 h1); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hz0_w
      · exact Or.inl (Or.inl h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp2.1 h2); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin_w
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take h')))
    · have hm := List.mem_toFinset.mp (hp3.1 h3); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop h')
    · have hm := List.mem_toFinset.mp (hp4.1 h4); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hz0_w
      · exact Or.inl (Or.inl h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
  · rw [hx] at hp1 hp4; rw [List.length_map] at hp2
    have h1 := hp1.2.2; have h2 := hp2.2.2; have h3 := hp3.2.2; have h4 := hp4.2.2; omega

theorem leaf1WrapProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (folds : List (Nat × Bool)) (wrapPos : Bool)
    (hx : x.length = 32) (hv : view.length = 256) (hw : 709 + 2 * g ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup) (hof : ∀ p ∈ folds, p.1 + 63 + g ≤ 256)
    (s : State) (mBits : List Bool) (hw0 : ∀ u ∈ work, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let pa := (ptriVal 32 (regValue x s.basis : Int)).toNat / 2
      let v0 : ECDSAAdd.Fp := ((regValue view s.basis : Nat) : ECDSAAdd.Fp)
      foldManyGood 62 g pa v0 (folds.map (fun p => (p.1 + 1, p.2))) ∧
      GoodLeaf1Extra wrapPos g pa (v0 + foldManyDeltaInt (ptriVal 32 (regValue x s.basis : Int)) folds)) :
    let out := run (leaf1WrapProg g x view work folds wrapPos) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        foldManyDeltaInt (ptriVal 32 (regValue x s.basis : Int)) folds +
        (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (B ^ 7 - B ^ 6) * (ptriVal 32 (regValue x s.basis : Int) : ECDSAAdd.Fp) := by
  set prodAct := work.take 62
  set leafHold := (work.drop 62).take 465
  set scratch := work.drop 527
  set zpad := scratch.take g
  set car := (scratch.drop g).take (61 + g)
  set cin0 := scratch.getD (61 + 2 * g) 0
  set z0 := zpad.getD 0 0
  have hcin_eq : cin0 = scratch[61 + 2 * g]'(by simp [scratch]; omega) := List.getD_eq_getElem _ _ (by simp [scratch]; omega)
  have hz0_eq : z0 = zpad[0]'(by simp [zpad, scratch]; omega) := List.getD_eq_getElem _ _ (by simp [zpad, scratch]; omega)
  have hwork_sp : work = prodAct ++ leafHold ++ scratch := by
    have h1 := (List.take_append_drop 62 work).symm
    have h2 : work.drop 62 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 465 (work.drop 62)).symm
    rw [h1, h2, List.append_assoc]
  have hsc_sp : scratch = zpad ++ car ++ [cin0] ++ scratch.drop (62 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = car ++ scratch.drop (61 + 2 * g) := by
      simpa [car, List.drop_drop, show g + (61 + g) = 61 + 2 * g by omega] using (List.take_append_drop (61 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (61 + 2 * g) = [cin0] ++ scratch.drop (62 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 61 + 2 * g) (by simp [scratch]; omega)
      rw [← hcin_eq, show (61 + 2 * g) + 1 = 62 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt := List.nodup_iff_count.mp (hwork_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hwork_sp ▸ hnd)
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    have hz_sp : zpad = [z0] ++ zpad.drop 1 := by
      simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := zpad) (i := 0) (by simp [zpad, scratch]; omega)
    conv at hu => lhs; rw [hz_sp]; simp only [List.count_cons, List.count_append, List.count_nil]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_fm : (cin0 :: (prodAct ++ view ++ zpad ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_ex : (prodAct ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  rw [show leaf1WrapProg g x view work folds wrapPos =
      ptriLeafFwd z0 x prodAct leafHold ++
      foldMany 62 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      leaf1ExtraWrap wrapPos g prodAct view scratch ++
      ptriLeafRev z0 x prodAct leafHold from rfl]
  rw [run_append, run_append, run_append]
  generalize (((mBits.take _).take _).take _) = m1
  generalize (((mBits.take _).take _).drop _) = m2
  generalize ((mBits.take _).drop _) = m3
  generalize (mBits.drop _) = m4
  set s1 := run (ptriLeafFwd z0 x prodAct leafHold) m1 s
  have h1 := ptriLeafFwd_correct z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
    hnd_ptri s m1 (hw0 z0 (List.mem_of_mem_drop (List.mem_of_mem_take (hz0_eq ▸ List.getElem_mem _))))
    (fun u hu => hw0 u (List.mem_of_mem_take hu)) (fun u hu => hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hprod_eq : regValue prodAct s1.basis = (ptriVal 32 (regValue x s.basis : Int)).toNat / 2 := by
    have h2' := h1.2.2; rw [hx] at h2'
    have hnn : 0 ≤ ptriVal 32 (regValue x s.basis : Int) :=
      (ptri_bounds (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))).1
    have hto : ((ptriVal 32 (regValue x s.basis : Int)).toNat : Int) = ptriVal 32 (regValue x s.basis : Int) := Int.toNat_of_nonneg hnn
    have h2nat : 2 * regValue prodAct s1.basis = (ptriVal 32 (regValue x s.basis : Int)).toNat := Int.ofNat.inj (h2'.trans hto.symm)
    omega
  have h2val : 2 * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2 : Int) = ptriVal 32 (regValue x s.basis : Int) := by
    have hnn : 0 ≤ ptriVal 32 (regValue x s.basis : Int) :=
      (ptri_bounds (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))).1
    have hto : ((ptriVal 32 (regValue x s.basis : Int)).toNat : Int) = ptriVal 32 (regValue x s.basis : Int) := Int.toNat_of_nonneg hnn
    have hev := ptri_even 32 (by decide) (regValue x s.basis : Int)
    rw [← hto] at hev
    have hrem : (ptriVal 32 (regValue x s.basis : Int)).toNat % 2 = 0 := by exact_mod_cast hev
    have h2nat : 2 * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2) = (ptriVal 32 (regValue x s.basis : Int)).toNat := by omega
    calc (2 : Int) * (((ptriVal 32 (regValue x s.basis : Int)).toNat / 2 : Nat) : Int)
        = ((2 * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2) : Nat) : Int) := by push_cast; rfl
      _ = ((ptriVal 32 (regValue x s.basis : Int)).toNat : Int) := congrArg Nat.cast h2nat
      _ = ptriVal 32 (regValue x s.basis : Int) := hto
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hw0 u (List.mem_of_mem_drop hu))
  set s2 := run (foldMany 62 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2)))) m2 s1
  have h2 := foldMany_correct 62 g prodAct view zpad car cin0 (by simp [prodAct]; omega) (by simp [zpad, scratch]; omega) hv (by simp [car, scratch]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
    s1 m2 (hs1_sc cin0 (hcin_eq ▸ List.getElem_mem _)) (fun u hu => hs1_sc u (List.mem_of_mem_take hu))
    (fun u hu => hs1_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) (by rwa [hs1_v]) (by rw [hs1_v, hprod_eq]; exact hgood.1)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs1_sc u hu)
  have hs2_pa : regValue prodAct s2.basis = regValue prodAct s1.basis := regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
  set s3 := run (leaf1ExtraWrap wrapPos g prodAct view scratch) m3 s2
  have h3 := leaf1ExtraWrap_correct wrapPos g hg hg27 prodAct view scratch (by simp [prodAct]; omega) hv (by simp [scratch]; omega) hnd_ex
    s2 m3 hs2_sc h2.2.2.1 (by
      rw [hs2_pa, hprod_eq, h2.2.2.2, hs1_v, hprod_eq, foldManyDelta_shift1 _ _ h2val]; exact hgood.2)
  have hm1_eq : s1 = run (ptriLeafFwd z0 x prodAct leafHold) [] s :=
    run_meas_zero_irrel _ s m1 [] (ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)).2
  set s4 := run (ptriLeafRev z0 x prodAct leafHold) m4 s3
  have h4 := ptriLeafRev_roundtrip z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
    hnd_ptri s s3 m4 (fun u hu => hw0 u (List.mem_of_mem_take hu)) (fun u hu => hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (fun u hu => by
      have hnv : u ∉ view := fun hvm => by
        have := hcnt u; have pv := List.count_pos_iff.mpr hvm
        simp only [List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | ((h' | h') | h')
        · have p' := List.count_pos_iff.mpr (List.mem_of_mem_take (hz0_eq ▸ List.getElem_mem _)); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      rw [← hm1_eq, h3.2.1 u hnv, h2.2.1 u hnv])
  have hs4_v : regValue view s4.basis = regValue view s3.basis := regValue_congr _ _ _ (fun u hu => h4.2.2.2 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  refine ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)), fun u hu => ?_, by rw [hs4_v]; exact h3.2.2.1, ?_⟩
  · by_cases hp' : u ∈ prodAct
    · rw [h4.2.1 u hp', hw0 u (List.mem_of_mem_take hp')]
    · by_cases hh' : u ∈ leafHold
      · rw [h4.2.2.1 u hh', hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hh'))]
      · have hwn : u ∉ prodAct ++ leafHold := by simp [hp', hh']
        rw [h4.2.2.2 u hwn, h3.2.1 u hu, h2.2.1 u hu, h1.2.1 u hwn]
  · rw [hs4_v, h3.2.2.2, h2.2.2.2, hs1_v, hs2_pa, hprod_eq, foldManyDelta_shift1 _ _ h2val]
    have h2cast : ((2 * ((ptriVal 32 (regValue x s.basis : Int)).toNat / 2) : Nat) : ECDSAAdd.Fp) = (ptriVal 32 (regValue x s.basis : Int) : ECDSAAdd.Fp) := by
      have hc := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h2val
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using hc
    rw [h2cast]

/-- `leaf2WrapProg`: computes `ptriLeafFwd 33` once, applies standard `folds` AND `leaf2ExtraWrap`, then `ptriLeafRev 33`! -/
def leaf2WrapProg (g : Nat) (x view work : List Wire) (folds : List (Nat × Bool)) (wrapAdd : Bool) : Program :=
  let prodAct := work.take 64
  let leafHold := (work.drop 64).take 496
  let scratch := work.drop 560
  let zpad := scratch.take g
  let car := (scratch.drop g).take (63 + g)
  let cin0 := scratch.getD (63 + 2 * g) 0
  let z0 := zpad.getD 0 0
  ptriLeafFwd z0 x prodAct leafHold ++
  foldMany 64 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
  leaf2ExtraWrap wrapAdd g prodAct view scratch ++
  ptriLeafRev z0 x prodAct leafHold

theorem leaf2WrapProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (folds : List (Nat × Bool)) (wrapAdd : Bool)
    (hx : x.length = 33) (hv : view.length = 256) (hw : 631 + 2 * g ≤ work.length)
    (hof : ∀ p ∈ folds, p.1 + 65 + g ≤ 256) :
    toffoliCount (leaf2WrapProg g x view work folds wrapAdd) = 624 + folds.length * (63 + g) + 2 * g ∧
    measurementCount (leaf2WrapProg g x view work folds wrapAdd) = 624 + folds.length * (63 + g) + 2 * g := by
  set prodAct := work.take 64
  set leafHold := (work.drop 64).take 496
  set scratch := work.drop 560
  set zpad := scratch.take g
  set car := (scratch.drop g).take (63 + g)
  set cin0 := scratch.getD (63 + 2 * g) 0
  set z0 := zpad.getD 0 0
  have hf := ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
  have hr := ptriLeafRev_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
  have hm := foldMany_counts 64 g prodAct view zpad car cin0 (by simp [prodAct]; omega) (by simp [zpad, scratch]; omega) hv (by simp [car, scratch]; omega) (by omega)
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have he := leaf2ExtraWrap_counts wrapAdd g hg hg27 prodAct view scratch (by simp [prodAct]; omega) hv (by simp [scratch]; omega)
  rw [hx] at hf hr; rw [List.length_map] at hm
  rw [show leaf2WrapProg g x view work folds wrapAdd =
      ptriLeafFwd z0 x prodAct leafHold ++
      foldMany 64 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      leaf2ExtraWrap wrapAdd g prodAct view scratch ++
      ptriLeafRev z0 x prodAct leafHold from rfl]
  simp only [toffoliCount_append, measurementCount_append, hf.1, hf.2, hr.1, hr.2, hm.1, hm.2, he.1, he.2]
  exact ⟨by simp only [show 62 + g - 1 = 61 + g by omega, show 64 + g - 1 = 63 + g by omega]; omega, by simp only [show 62 + g - 1 = 61 + g by omega, show 64 + g - 1 = 63 + g by omega]; omega⟩

theorem leaf2WrapProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (folds : List (Nat × Bool)) (wrapAdd : Bool)
    (hx : x.length = 33) (hv : view.length = 256) (hw : 631 + 2 * g ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup) (hof : ∀ p ∈ folds, p.1 + 65 + g ≤ 256) :
    ECDSAAdd.wires (leaf2WrapProg g x view work folds wrapAdd) ⊆ (x ++ view ++ work).toFinset ∧
    GatePhysical (leaf2WrapProg g x view work folds wrapAdd) ∧
    gateSlots (leaf2WrapProg g x view work folds wrapAdd) ≤ 38500 + folds.length * (14 * (64 + g)) + 40 * g := by
  set prodAct := work.take 64
  set leafHold := (work.drop 64).take 496
  set scratch := work.drop 560
  set zpad := scratch.take g
  set car := (scratch.drop g).take (63 + g)
  set cin0 := scratch.getD (63 + 2 * g) 0
  set z0 := zpad.getD 0 0
  have hcin_eq : cin0 = scratch[63 + 2 * g]'(by simp [scratch]; omega) := List.getD_eq_getElem _ _ (by simp [scratch]; omega)
  have hz0_eq : z0 = zpad[0]'(by simp [zpad, scratch]; omega) := List.getD_eq_getElem _ _ (by simp [zpad, scratch]; omega)
  have hwork_sp : work = prodAct ++ leafHold ++ scratch := by
    have h1 := (List.take_append_drop 64 work).symm
    have h2 : work.drop 64 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 496 (work.drop 64)).symm
    rw [h1, h2, List.append_assoc]
  have hsc_sp : scratch = zpad ++ car ++ [cin0] ++ scratch.drop (64 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = car ++ scratch.drop (63 + 2 * g) := by
      simpa [car, List.drop_drop, show g + (63 + g) = 63 + 2 * g by omega] using (List.take_append_drop (63 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (63 + 2 * g) = [cin0] ++ scratch.drop (64 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 63 + 2 * g) (by simp [scratch]; omega)
      rw [← hcin_eq, show (63 + 2 * g) + 1 = 64 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt := List.nodup_iff_count.mp (hwork_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hwork_sp ▸ hnd)
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    have hz_sp : zpad = [z0] ++ zpad.drop 1 := by
      simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := zpad) (i := 0) (by simp [zpad, scratch]; omega)
    conv at hu => lhs; rw [hz_sp]; simp only [List.count_cons, List.count_append, List.count_nil]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_fm : (cin0 :: (prodAct ++ view ++ zpad ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_ex : (prodAct ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  have hp1 := ptriLeafFwd_props z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega) hnd_ptri
  have hp2 := foldMany_props 64 g prodAct view zpad car cin0 (by simp [prodAct]; omega) (by simp [zpad, scratch]; omega) hv (by simp [car, scratch]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
  have hp3 := leaf2ExtraWrap_props wrapAdd g hg hg27 prodAct view scratch (by simp [prodAct]; omega) hv (by simp [scratch]; omega) hnd_ex
  have hp4 := ptriLeafRev_props z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega) hnd_ptri
  have hz0_w : z0 ∈ work := List.mem_of_mem_drop (List.mem_of_mem_take (hz0_eq ▸ List.getElem_mem _))
  have hcin_w : cin0 ∈ work := List.mem_of_mem_drop (hcin_eq ▸ List.getElem_mem _)
  rw [show leaf2WrapProg g x view work folds wrapAdd =
      ptriLeafFwd z0 x prodAct leafHold ++
      foldMany 64 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      leaf2ExtraWrap wrapAdd g prodAct view scratch ++
      ptriLeafRev z0 x prodAct leafHold from rfl]
  simp only [wires_append, gatePhysical_append, gateSlots_append]
  refine ⟨?_, ⟨⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩, hp4.2.1⟩, ?_⟩
  · intro u hu; simp only [Finset.mem_union] at hu
    rcases hu with ((h1 | h2) | h3) | h4
    · have hm := List.mem_toFinset.mp (hp1.1 h1); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hz0_w
      · exact Or.inl (Or.inl h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
    · have hm := List.mem_toFinset.mp (hp2.1 h2); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | (((h' | h') | h') | h')
      · exact Or.inr hcin_w
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take h')))
    · have hm := List.mem_toFinset.mp (hp3.1 h3); simp only [List.mem_toFinset, List.mem_append] at hm ⊢
      rcases hm with (h' | h') | h'
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (List.mem_of_mem_drop h')
    · have hm := List.mem_toFinset.mp (hp4.1 h4); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | ((h' | h') | h')
      · exact Or.inr hz0_w
      · exact Or.inl (Or.inl h')
      · exact Or.inr (List.mem_of_mem_take h')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
  · rw [hx] at hp1 hp4; rw [List.length_map] at hp2
    have h1 := hp1.2.2; have h2 := hp2.2.2; have h3 := hp3.2.2; have h4 := hp4.2.2; omega

theorem leaf2WrapProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (x view work : List Wire) (folds : List (Nat × Bool)) (wrapAdd : Bool)
    (hx : x.length = 33) (hv : view.length = 256) (hw : 631 + 2 * g ≤ work.length)
    (hnd : (x ++ view ++ work).Nodup) (hof : ∀ p ∈ folds, p.1 + 65 + g ≤ 256)
    (s : State) (mBits : List Bool) (hw0 : ∀ u ∈ work, s.basis u = false)
    (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood :
      let pa := (ptriVal 33 (regValue x s.basis : Int)).toNat / 2
      let v0 : ECDSAAdd.Fp := ((regValue view s.basis : Nat) : ECDSAAdd.Fp)
      foldManyGood 64 g pa v0 (folds.map (fun p => (p.1 + 1, p.2))) ∧
      GoodLeaf2Extra wrapAdd g pa (v0 + foldManyDeltaInt (ptriVal 33 (regValue x s.basis : Int)) folds)) :
    let out := run (leaf2WrapProg g x view work folds wrapAdd) mBits s
    let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis < ECDSAAdd.p ∧
    ((regValue view out.basis : Nat) : ECDSAAdd.Fp) =
      ((regValue view s.basis : Nat) : ECDSAAdd.Fp) +
        foldManyDeltaInt (ptriVal 33 (regValue x s.basis : Int)) folds +
        (if wrapAdd then (1 : ECDSAAdd.Fp) else -1) * B ^ 6 * (ptriVal 33 (regValue x s.basis : Int) : ECDSAAdd.Fp) := by
  set prodAct := work.take 64
  set leafHold := (work.drop 64).take 496
  set scratch := work.drop 560
  set zpad := scratch.take g
  set car := (scratch.drop g).take (63 + g)
  set cin0 := scratch.getD (63 + 2 * g) 0
  set z0 := zpad.getD 0 0
  have hcin_eq : cin0 = scratch[63 + 2 * g]'(by simp [scratch]; omega) := List.getD_eq_getElem _ _ (by simp [scratch]; omega)
  have hz0_eq : z0 = zpad[0]'(by simp [zpad, scratch]; omega) := List.getD_eq_getElem _ _ (by simp [zpad, scratch]; omega)
  have hwork_sp : work = prodAct ++ leafHold ++ scratch := by
    have h1 := (List.take_append_drop 64 work).symm
    have h2 : work.drop 64 = leafHold ++ scratch := by simpa [leafHold, scratch, List.drop_drop] using (List.take_append_drop 496 (work.drop 64)).symm
    rw [h1, h2, List.append_assoc]
  have hsc_sp : scratch = zpad ++ car ++ [cin0] ++ scratch.drop (64 + 2 * g) := by
    have h1 := (List.take_append_drop g scratch).symm
    have h2 : scratch.drop g = car ++ scratch.drop (63 + 2 * g) := by
      simpa [car, List.drop_drop, show g + (63 + g) = 63 + 2 * g by omega] using (List.take_append_drop (63 + g) (scratch.drop g)).symm
    have h3 : scratch.drop (63 + 2 * g) = [cin0] ++ scratch.drop (64 + 2 * g) := by
      have h := List.drop_eq_getElem_cons (l := scratch) (i := 63 + 2 * g) (by simp [scratch]; omega)
      rw [← hcin_eq, show (63 + 2 * g) + 1 = 64 + 2 * g by omega] at h; exact h
    conv_lhs => rw [h1, h2, h3]
    simp only [List.append_assoc]; rfl
  have hcnt := List.nodup_iff_count.mp (hwork_sp ▸ hnd)
  have hcnt_sc := List.nodup_iff_count.mp (hsc_sp ▸ hwork_sp ▸ hnd)
  have hnd_ptri : (z0 :: (x ++ prodAct ++ leafHold)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u
    have hz_sp : zpad = [z0] ++ zpad.drop 1 := by
      simpa [← hz0_eq] using List.drop_eq_getElem_cons (l := zpad) (i := 0) (by simp [zpad, scratch]; omega)
    conv at hu => lhs; rw [hz_sp]; simp only [List.count_cons, List.count_append, List.count_nil]
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_fm : (cin0 :: (prodAct ++ view ++ zpad ++ car)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sc u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
  have hnd_ex : (prodAct ++ view ++ scratch).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u; simp only [List.count_append] at hu ⊢; omega
  rw [show leaf2WrapProg g x view work folds wrapAdd =
      ptriLeafFwd z0 x prodAct leafHold ++
      foldMany 64 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2))) ++
      leaf2ExtraWrap wrapAdd g prodAct view scratch ++
      ptriLeafRev z0 x prodAct leafHold from rfl]
  rw [run_append, run_append, run_append]
  generalize (((mBits.take _).take _).take _) = m1
  generalize (((mBits.take _).take _).drop _) = m2
  generalize ((mBits.take _).drop _) = m3
  generalize (mBits.drop _) = m4
  set s1 := run (ptriLeafFwd z0 x prodAct leafHold) m1 s
  have h1 := ptriLeafFwd_correct z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
    hnd_ptri s m1 (hw0 z0 (List.mem_of_mem_drop (List.mem_of_mem_take (hz0_eq ▸ List.getElem_mem _))))
    (fun u hu => hw0 u (List.mem_of_mem_take hu)) (fun u hu => hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
  have hprod_eq : regValue prodAct s1.basis = (ptriVal 33 (regValue x s.basis : Int)).toNat / 2 := by
    have h2' := h1.2.2; rw [hx] at h2'
    have hnn : 0 ≤ ptriVal 33 (regValue x s.basis : Int) :=
      (ptri_bounds (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))).1
    have hto : ((ptriVal 33 (regValue x s.basis : Int)).toNat : Int) = ptriVal 33 (regValue x s.basis : Int) := Int.toNat_of_nonneg hnn
    have h2nat : 2 * regValue prodAct s1.basis = (ptriVal 33 (regValue x s.basis : Int)).toNat := Int.ofNat.inj (h2'.trans hto.symm)
    omega
  have h2val : 2 * ((ptriVal 33 (regValue x s.basis : Int)).toNat / 2 : Int) = ptriVal 33 (regValue x s.basis : Int) := by
    have hnn : 0 ≤ ptriVal 33 (regValue x s.basis : Int) :=
      (ptri_bounds (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (hx ▸ regValue_lt x s.basis))).1
    have hto : ((ptriVal 33 (regValue x s.basis : Int)).toNat : Int) = ptriVal 33 (regValue x s.basis : Int) := Int.toNat_of_nonneg hnn
    have hev := ptri_even 33 (by decide) (regValue x s.basis : Int)
    rw [← hto] at hev
    have hrem : (ptriVal 33 (regValue x s.basis : Int)).toNat % 2 = 0 := by exact_mod_cast hev
    have h2nat : 2 * ((ptriVal 33 (regValue x s.basis : Int)).toNat / 2) = (ptriVal 33 (regValue x s.basis : Int)).toNat := by omega
    calc (2 : Int) * (((ptriVal 33 (regValue x s.basis : Int)).toNat / 2 : Nat) : Int)
        = ((2 * ((ptriVal 33 (regValue x s.basis : Int)).toNat / 2) : Nat) : Int) := by push_cast; rfl
      _ = ((ptriVal 33 (regValue x s.basis : Int)).toNat : Int) := congrArg Nat.cast h2nat
      _ = ptriVal 33 (regValue x s.basis : Int) := hto
  have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  have hs1_sc : ∀ u ∈ scratch, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hw0 u (List.mem_of_mem_drop hu))
  set s2 := run (foldMany 64 g prodAct view zpad car cin0 (folds.map (fun p => (p.1 + 1, p.2)))) m2 s1
  have h2 := foldMany_correct 64 g prodAct view zpad car cin0 (by simp [prodAct]; omega) (by simp [zpad, scratch]; omega) hv (by simp [car, scratch]; omega) hnd_fm
    (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
    s1 m2 (hs1_sc cin0 (hcin_eq ▸ List.getElem_mem _)) (fun u hu => hs1_sc u (List.mem_of_mem_take hu))
    (fun u hu => hs1_sc u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) (by rwa [hs1_v]) (by rw [hs1_v, hprod_eq]; exact hgood.1)
  have hs2_sc : ∀ u ∈ scratch, s2.basis u = false := fun u hu => (h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs1_sc u hu)
  have hs2_pa : regValue prodAct s2.basis = regValue prodAct s1.basis := regValue_congr _ _ _ (fun u hu => h2.2.1 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
  set s3 := run (leaf2ExtraWrap wrapAdd g prodAct view scratch) m3 s2
  have h3 := leaf2ExtraWrap_correct wrapAdd g hg hg27 prodAct view scratch (by simp [prodAct]; omega) hv (by simp [scratch]; omega) hnd_ex
    s2 m3 hs2_sc h2.2.2.1 (by
      rw [hs2_pa, hprod_eq, h2.2.2.2, hs1_v, hprod_eq, foldManyDelta_shift1 _ _ h2val]; exact hgood.2)
  have hm1_eq : s1 = run (ptriLeafFwd z0 x prodAct leafHold) [] s :=
    run_meas_zero_irrel _ s m1 [] (ptriLeafFwd_counts z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)).2
  set s4 := run (ptriLeafRev z0 x prodAct leafHold) m4 s3
  have h4 := ptriLeafRev_roundtrip z0 x prodAct leafHold (by omega) (by simp [prodAct, hx]; omega) (by simp [leafHold, hx]; omega)
    hnd_ptri s s3 m4 (fun u hu => hw0 u (List.mem_of_mem_take hu)) (fun u hu => hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    (fun u hu => by
      have hnv : u ∉ view := fun hvm => by
        have := hcnt u; have pv := List.count_pos_iff.mpr hvm
        simp only [List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | ((h' | h') | h')
        · have p' := List.count_pos_iff.mpr (List.mem_of_mem_take (hz0_eq ▸ List.getElem_mem _)); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
      rw [← hm1_eq, h3.2.1 u hnv, h2.2.1 u hnv])
  have hs4_v : regValue view s4.basis = regValue view s3.basis := regValue_congr _ _ _ (fun u hu => h4.2.2.2 u (fun hm => by
    have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
  refine ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)), fun u hu => ?_, by rw [hs4_v]; exact h3.2.2.1, ?_⟩
  · by_cases hp' : u ∈ prodAct
    · rw [h4.2.1 u hp', hw0 u (List.mem_of_mem_take hp')]
    · by_cases hh' : u ∈ leafHold
      · rw [h4.2.2.1 u hh', hw0 u (List.mem_of_mem_drop (List.mem_of_mem_take hh'))]
      · have hwn : u ∉ prodAct ++ leafHold := by simp [hp', hh']
        rw [h4.2.2.2 u hwn, h3.2.1 u hu, h2.2.1 u hu, h1.2.1 u hwn]
  · rw [hs4_v, h3.2.2.2, h2.2.2.2, hs1_v, hs2_pa, hprod_eq, foldManyDelta_shift1 _ _ h2val]
    have h2cast : ((2 * ((ptriVal 33 (regValue x s.basis : Int)).toNat / 2) : Nat) : ECDSAAdd.Fp) = (ptriVal 33 (regValue x s.basis : Int) : ECDSAAdd.Fp) := by
      have hc := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) h2val
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using hc
    rw [h2cast]

attribute [local irreducible] leaf1ExtraWrap leaf2ExtraWrap leaf1WrapProg leaf2WrapProg

/-- Unified action type for the strictly-LIFO 8-frame wrap-fold `SQC_STRK` schedule. -/
inductive SqcAction where
  | leaf1Wrap (i0 : Nat) (folds : List (Nat × Bool)) (wrapPos : Bool)
  | leaf2 (i0 i1 : Nat) (folds : List (Nat × Bool)) (wrapSign : Option Bool)
  | leafSeq (i0 : Nat) (tail : List Nat) (m : Nat) (folds : List (Nat × Bool))
  | ySlice (isAdd : Bool) (start nLimbs off : Nat)
  | yWrapSub (k : Nat)
  | yMul977Sub (k : Nat)
  | const (val : Nat) (off : Nat)
  | redcFwd
  | redcInv

def actionValid (g : Nat) : SqcAction → Prop
  | .leaf1Wrap i0 folds _ => i0 < 8 ∧ (∀ p ∈ folds, p.1 + 63 + g ≤ 256)
  | .leaf2 i0 i1 folds _ => i0 < 8 ∧ i1 < 8 ∧ i0 ≠ i1 ∧ (∀ p ∈ folds, p.1 + 65 + g ≤ 256)
  | .leafSeq i0 tail m folds =>
      34 ≤ m ∧ m ≤ 35 ∧ i0 < 8 ∧ (∀ i ∈ tail, i < 8) ∧
      1 + tail.length ≤ 2 ^ (m - 32) ∧ (∀ p ∈ folds, p.1 + (2 * m - 1) + g ≤ 256)
  | .ySlice _ start nLimbs off => 1 ≤ nLimbs ∧ start + nLimbs ≤ 8 ∧ off + 32 * nLimbs + g ≤ 256
  | .yWrapSub k => k < 8
  | .yMul977Sub k => k < 8 ∧ 42 + g ≤ 256
  | .const val off => val < 2 ^ 128 ∧ off + 128 + g ≤ 256
  | .redcFwd => 48 + g ≤ 256
  | .redcInv => 48 + g ≤ 256

def actionProg (g : Nat) (yReg view pool : List Wire) : SqcAction → Program
  | .leaf1Wrap i0 folds wrapPos => leaf1WrapProg g (yLimb yReg i0) view pool folds wrapPos
  | .leaf2 i0 i1 folds wrapSign =>
      let xBuf := pool.take 33
      let sumHold := (pool.drop 33).take 32
      let work := pool.drop 65
      let z0 := work.getD 0 0
      let cin0 := work.getD 1 0
      let core := match wrapSign with
        | none => leafCoreProg 33 g xBuf view work folds
        | some isAdd => leaf2WrapProg g xBuf view work folds isAdd
      limbSum2Fwd (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0 ++
      core ++
      limbSum2Rev (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0
  | .leafSeq i0 tail m folds =>
      let xBuf := pool.take m
      let work := pool.drop m
      let zpad := work.take (m - 32)
      let car := (work.drop (m - 32)).take (m - 1)
      let cin0 := work.getD (2 * m - 33) 0
      copyRegister none (yLimb yReg i0) (xBuf.take 32) ++
      limbSumSeqAdd yReg xBuf zpad car cin0 tail ++
      leafCoreProg m g xBuf view work folds ++
      limbSumSeqSub yReg xBuf zpad car cin0 tail ++
      copyRegister none (yLimb yReg i0) (xBuf.take 32)
  | .ySlice isAdd start nLimbs off =>
      let w := 32 * nLimbs
      foldWindowed isAdd off w g ((yReg.drop (32 * start)).take w) view (pool.take g) ((pool.drop g).take (w + g - 1)) (pool.getD (w + 2 * g - 1) 0)
  | .yWrapSub k =>
      foldWrapped32 false .none g (yLimb yReg k) view pool
  | .yMul977Sub k =>
      let t44 := pool.take 44
      let mHold := (pool.drop 44).take 101
      let zpad := (pool.drop 145).take g
      let car := (pool.drop (145 + g)).take (41 + g)
      let cin0 := pool.getD (186 + 2 * g) 0
      mul977KeepN 32 (yLimb yReg k) t44 mHold (zpad.take 6) cin0 ++
      foldWindowed false 0 42 g (t44.take 42) view zpad car cin0 ++
      mul977UnkeepN 32 (yLimb yReg k) t44 mHold (zpad.take 6) cin0
  | .const val off =>
      let tmp := pool.take 128
      xorConstBits tmp val ++
      foldWindowed true off 128 g tmp view ((pool.drop 128).take g) ((pool.drop (128 + g)).take (127 + g)) (pool.getD (255 + 2 * g) 0) ++
      xorConstBits tmp val
  | .redcFwd => redc16Fwd g view pool
  | .redcInv => redc16Inv g view pool

def actionVP (vp : List Wire × List Wire) : SqcAction → List Wire × List Wire
  | .redcFwd => lifoFwdState vp
  | .redcInv => lifoInvState vp
  | _ => vp

def actionFp (Yval : Nat) (v : ECDSAAdd.Fp) : SqcAction → ECDSAAdd.Fp
  | .leaf1Wrap i0 folds wrapPos =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
      v + foldManyDeltaInt pv folds + (if wrapPos then (1 : ECDSAAdd.Fp) else -1) * (B ^ 7 - B ^ 6) * (pv : ECDSAAdd.Fp)
  | .leaf2 i0 i1 folds wrapSign =>
      let B : ECDSAAdd.Fp := ((2 ^ 32 : Nat) : ECDSAAdd.Fp)
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      match wrapSign with
      | none => v + foldManyDeltaInt pv folds
      | some isAdd => v + foldManyDeltaInt pv folds + (if isAdd then (1 : ECDSAAdd.Fp) else -1) * B ^ 6 * (pv : ECDSAAdd.Fp)
  | .leafSeq i0 tail m folds =>
      v + foldManyDeltaInt (ptriVal m (limbSumVal Yval (i0 :: tail) : Int)) folds
  | .ySlice isAdd start nLimbs off =>
      v + (if isAdd then (1 : ECDSAAdd.Fp) else -1) * ((2 ^ off : Nat) : ECDSAAdd.Fp) * (((Yval / 2 ^ (32 * start)) % 2 ^ (32 * nLimbs) : Nat) : ECDSAAdd.Fp)
  | .yWrapSub k =>
      v + (-1 : ECDSAAdd.Fp) * ((2 ^ 224 : Nat) : ECDSAAdd.Fp) * (((Yval / 2 ^ (32 * k)) % 2 ^ 32 : Nat) : ECDSAAdd.Fp)
  | .yMul977Sub k =>
      v + (-1 : ECDSAAdd.Fp) * ((977 * ((Yval / 2 ^ (32 * k)) % 2 ^ 32) : Nat) : ECDSAAdd.Fp)
  | .const val off => v + ((2 ^ off : Nat) : ECDSAAdd.Fp) * (val : ECDSAAdd.Fp)
  | .redcFwd => inv2Pow16Fp * v
  | .redcInv => (2 ^ 16 : ECDSAAdd.Fp) * v

def actionGood (g Yval : Nat) (v : ECDSAAdd.Fp) : SqcAction → Prop
  | .leaf1Wrap i0 folds wrapPos =>
      let pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
      let pa := pv.toNat / 2
      foldManyGood 62 g pa v (folds.map (fun p => (p.1 + 1, p.2))) ∧
      GoodLeaf1Extra wrapPos g pa (v + foldManyDeltaInt pv folds)
  | .leaf2 i0 i1 folds wrapSign =>
      let pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
      let pa := pv.toNat / 2
      match wrapSign with
      | none => foldManyGood 64 g pa v (folds.map (fun p => (p.1 + 1, p.2)))
      | some isAdd =>
          foldManyGood 64 g pa v (folds.map (fun p => (p.1 + 1, p.2))) ∧
          GoodLeaf2Extra isAdd g pa (v + foldManyDeltaInt pv folds)
  | .leafSeq i0 tail m folds =>
      foldManyGood (2 * m - 2) g ((ptriVal m (limbSumVal Yval (i0 :: tail) : Int)).toNat / 2) v (folds.map (fun p => (p.1 + 1, p.2)))
  | .ySlice isAdd start nLimbs off =>
      GoodFold isAdd off (32 * nLimbs) g ((Yval / 2 ^ (32 * start)) % 2 ^ (32 * nLimbs)) v.val
  | .yWrapSub k =>
      GoodFoldWrapped32 false 33 g ((Yval / 2 ^ (32 * k)) % 2 ^ 32) 0 v.val
  | .yMul977Sub k =>
      GoodFold false 0 42 g (977 * ((Yval / 2 ^ (32 * k)) % 2 ^ 32)) v.val
  | .const val off => GoodFold true off 128 g val v.val
  | .redcFwd => GoodRedc16Fwd g v.val
  | .redcInv => GoodRedc16Inv g v.val

def actionTof (g : Nat) : SqcAction → Nat
  | .leaf1Wrap _ folds _ => 791 + folds.length * (61 + g) + 4 * g
  | .leaf2 _ _ folds wrapSign =>
      match wrapSign with
      | none => 528 + folds.length * (63 + g)
      | some _ => 656 + folds.length * (63 + g) + 2 * g
  | .leafSeq _ tail m folds => 2 * tail.length * (m - 1) + (m - 1) * (m - 2) / 2 + folds.length * (2 * m - 2 + g - 1)
  | .ySlice _ _ nLimbs _ => 32 * nLimbs + g - 1
  | .yWrapSub _ => 96 + g
  | .yMul977Sub _ => 142 + g
  | .const _ _ => 127 + g
  | .redcFwd => 116 + g
  | .redcInv => 116 + g

def actionSlots (g : Nat) : SqcAction → Nat
  | .leaf1Wrap _ folds _ => 41000 + folds.length * (14 * (62 + g)) + 80 * g
  | .leaf2 _ _ folds wrapSign =>
      match wrapSign with
      | none => 35848 + folds.length * (14 * (64 + g))
      | some _ => 39500 + folds.length * (14 * (64 + g)) + 40 * g
  | .leafSeq _ tail m folds => 64 + tail.length * (26 * m) + 32 * m * m + folds.length * (14 * (2 * m - 2 + g))
  | .ySlice _ _ nLimbs _ => 14 * (32 * nLimbs + g)
  | .yWrapSub _ => 2600 + 20 * g
  | .yMul977Sub _ => 2800 + 14 * g
  | .const _ _ => 256 + 14 * (128 + g)
  | .redcFwd => 3400 + 28 * g
  | .redcInv => 3400 + 28 * g

def actionBadMult : SqcAction → Nat
  | .leaf1Wrap _ folds _ => foldManyBadMult folds + 4
  | .leaf2 _ _ folds wrapSign =>
      match wrapSign with
      | none => foldManyBadMult folds
      | some _ => foldManyBadMult folds + 2
  | .leafSeq _ _ _ folds => foldManyBadMult folds
  | .ySlice _ _ _ _ => 1
  | .yWrapSub _ => 1
  | .yMul977Sub _ => 1
  | .const _ _ => 1
  | .redcFwd => 1
  | .redcInv => 1

def actionB2Units : SqcAction → Nat
  | .leaf1Wrap _ folds wrapPos =>
      foldManyB2Units 62 (folds.map (fun p => (p.1 + 1, p.2))) + (if wrapPos then 2 else 8)
  | .leaf2 _ _ folds wrapSign =>
      foldManyB2Units 64 (folds.map (fun p => (p.1 + 1, p.2))) +
      match wrapSign with
      | none => 0
      | some isAdd => if isAdd then 8 else 0
  | .leafSeq _ _ m folds => foldManyB2Units (2 * m - 2) (folds.map (fun p => (p.1 + 1, p.2)))
  | .ySlice isAdd _ nLimbs off => if isAdd then b2Unit (off + 32 * nLimbs) else 0
  | .yWrapSub _ => 0
  | .yMul977Sub _ => 0
  | .const _ off => b2Unit (off + 128)
  | .redcFwd => 0
  | .redcInv => 0

theorem foldManyBadMult_map_shift1 : ∀ folds : List (Nat × Bool),
    foldManyBadMult (folds.map (fun p => (p.1 + 1, p.2))) = foldManyBadMult folds := by
  intro folds; induction folds with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨_, _⟩; simp [foldManyBadMult, ih]

theorem actionFp_inj (Yval : Nat) (a : SqcAction) : Function.Injective (fun v => actionFp Yval v a) := by
  intro u v heq
  cases a with
  | leaf1Wrap _ _ _ => simp only [actionFp] at heq; exact add_right_cancel (add_right_cancel heq)
  | leaf2 _ _ _ ws =>
    cases ws <;> simp only [actionFp] at heq
    · exact add_right_cancel heq
    · exact add_right_cancel (add_right_cancel heq)
  | leafSeq _ _ _ _ => simp only [actionFp] at heq; exact add_right_cancel heq
  | ySlice _ _ _ _ => simp only [actionFp] at heq; exact add_right_cancel heq
  | yWrapSub _ => simp only [actionFp] at heq; exact add_right_cancel heq
  | yMul977Sub _ => simp only [actionFp] at heq; exact add_right_cancel heq
  | const _ _ => simp only [actionFp] at heq; exact add_right_cancel heq
  | redcFwd =>
    simp only [actionFp] at heq
    have h := congrArg (fun z => (2 ^ 16 : ECDSAAdd.Fp) * z) heq
    dsimp only at h
    rw [← mul_assoc, ← mul_assoc, mul_comm (2 ^ 16 : ECDSAAdd.Fp) inv2Pow16Fp, inv2Pow16Fp_mul, one_mul, one_mul] at h
    exact h
  | redcInv => simp only [actionFp] at heq; exact mul_2Pow16_inj heq

theorem action_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (a : SqcAction) (hval : actionValid g a) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGood g Yval v a)).card ≤
      actionBadMult a * 2 ^ (256 - g) + actionB2Units a * 2 ^ 221 := by
  cases a with
  | leaf1Wrap i0 folds wrapPos =>
    have hx_lt : (Yval / 2 ^ (32 * i0)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 32) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast hx_lt)
    set pv := ptriVal 32 ((Yval / 2 ^ (32 * i0)) % 2 ^ 32 : Nat)
    set pa := pv.toNat / 2
    have hlt : pa < 2 ^ 62 := by omega
    let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldManyGood 62 g pa v (folds.map (fun p => (p.1 + 1, p.2))))
    let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf1Extra wrapPos g pa (v + foldManyDeltaInt pv folds))
    have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGood g Yval v (.leaf1Wrap i0 folds wrapPos)) ⊆ B1 ∪ B2 := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, actionGood, not_and_or] at hv ⊢; exact hv
    have h1 := foldMany_bad_card 62 g pa hlt (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hval.2 p hp; omega)
    rw [foldManyBadMult_map_shift1] at h1
    have h2 : B2.card ≤ 4 * 2 ^ (256 - g) + (if wrapPos then 2 else 8) * 2 ^ 221 := by
      have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + foldManyDeltaInt pv folds) (B2 : Set ECDSAAdd.Fp) := fun x _ y _ heq => add_right_cancel heq
      have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + foldManyDeltaInt pv folds) (B2 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodLeaf1Extra wrapPos g pa z) : Set ECDSAAdd.Fp) := fun x hx => by
        simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodLeaf1Extra_bad_card wrapPos g pa hg hg27 hlt)
    have htot := ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add h1 h2)
    simp only [actionBadMult, actionB2Units, Nat.add_mul]; omega
  | leaf2 i0 i1 folds wrapSign =>
    have h0 := Nat.mod_lt (Yval / 2 ^ (32 * i0)) (Nat.two_pow_pos 32)
    have h1 := Nat.mod_lt (Yval / 2 ^ (32 * i1)) (Nat.two_pow_pos 32)
    have hpb := ptri_bounds (m := 33) (by decide) (Int.natCast_nonneg _) (by exact_mod_cast (show (Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 < 2 ^ 33 by omega))
    set pv := ptriVal 33 (((Yval / 2 ^ (32 * i0)) % 2 ^ 32 + (Yval / 2 ^ (32 * i1)) % 2 ^ 32 : Nat) : Int)
    set pa := pv.toNat / 2
    have hlt : pa < 2 ^ 64 := by omega
    have hfm := foldMany_bad_card 64 g pa hlt (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hval.2.2.2 p hp; omega)
    rw [foldManyBadMult_map_shift1] at hfm
    cases wrapSign with
    | none => simpa only [actionGood, actionBadMult, actionB2Units, add_zero] using hfm
    | some isAdd =>
      let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ foldManyGood 64 g pa v (folds.map (fun p => (p.1 + 1, p.2))))
      let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodLeaf2Extra isAdd g pa (v + foldManyDeltaInt pv folds))
      have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGood g Yval v (.leaf2 i0 i1 folds (some isAdd))) ⊆ B1 ∪ B2 := by
        intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, actionGood, not_and_or] at hv ⊢; exact hv
      have h2 : B2.card ≤ 2 * 2 ^ (256 - g) + (if isAdd then 8 else 0) * 2 ^ 221 := by
        have hinj : Set.InjOn (fun v : ECDSAAdd.Fp => v + foldManyDeltaInt pv folds) (B2 : Set ECDSAAdd.Fp) := fun x _ y _ heq => add_right_cancel heq
        have hmaps : Set.MapsTo (fun v : ECDSAAdd.Fp => v + foldManyDeltaInt pv folds) (B2 : Set ECDSAAdd.Fp)
            (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodLeaf2Extra isAdd g pa z) : Set ECDSAAdd.Fp) := fun x hx => by
          simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2] using hx
        exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (goodLeaf2Extra_bad_card isAdd g pa hg hg27 hlt)
      have htot := ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add hfm h2)
      simp only [actionBadMult, actionB2Units, Nat.add_mul]; omega
  | leafSeq i0 tail m folds =>
    rcases hval with ⟨hm1, hm2, _, _, hlen, hof⟩
    have hls : limbSumVal Yval (i0 :: tail) < 2 ^ m := by
      have h1 := limbSumVal_lt Yval (i0 :: tail)
      rcases h1 with hlt | hnil
      · simp only [List.length_cons] at hlt
        have hmul : (tail.length + 1) * 2 ^ 32 ≤ 2 ^ (m - 32) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
        have hpow : 2 ^ (m - 32) * 2 ^ 32 = 2 ^ m := by rw [← pow_add]; congr 1; omega
        omega
      · simp at hnil
    have hpb := ptri_bounds (m := m) (by omega) (Int.natCast_nonneg _) (by exact_mod_cast hls)
    have hlt : (ptriVal m (limbSumVal Yval (i0 :: tail) : Int)).toNat / 2 < 2 ^ (2 * m - 2) := by
      have hto : ((ptriVal m (limbSumVal Yval (i0 :: tail) : Int)).toNat : Int) = ptriVal m (limbSumVal Yval (i0 :: tail) : Int) := Int.toNat_of_nonneg hpb.1
      have hpow : (2 ^ (2 * m - 1) : Int) = 2 * (2 ^ (2 * m - 2) : Int) := by
        rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ']
      have hnat : (ptriVal m (limbSumVal Yval (i0 :: tail) : Int)).toNat < 2 * 2 ^ (2 * m - 2) := by
        have h1' : ((ptriVal m (limbSumVal Yval (i0 :: tail) : Int)).toNat : Int) < ((2 * 2 ^ (2 * m - 2) : Nat) : Int) := by
          push_cast; linarith [hpb.2, hto, hpow]
        exact Int.ofNat_lt.mp h1'
      omega
    have h := foldMany_bad_card (2 * m - 2) g _ hlt (folds.map (fun p => (p.1 + 1, p.2))) (fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; have := hof p hp; omega)
    simpa [actionGood, actionBadMult, actionB2Units, foldManyBadMult_map_shift1] using h
  | ySlice isAdd start nLimbs off =>
    have h := goodFold_bad_card isAdd off (32 * nLimbs) g ((Yval / 2 ^ (32 * start)) % 2 ^ (32 * nLimbs)) (Nat.mod_lt _ (Nat.two_pow_pos _)) hval.2.2
    have hb : (if isAdd then 2 ^ (off + 32 * nLimbs) else 0) ≤ (if isAdd then b2Unit (off + 32 * nLimbs) else 0) * 2 ^ 221 := by
      cases isAdd
      · simp
      · simpa using two_pow_le_b2Unit (off + 32 * nLimbs)
    simp only [actionGood, actionBadMult, actionB2Units, one_mul]
    exact h.trans (Nat.add_le_add_left hb _)
  | yWrapSub k =>
    simpa only [actionGood, actionBadMult, actionB2Units, one_mul, zero_mul, add_zero] using
      goodFoldWrapped32_bad_card false 33 g _ 0 hg hg27 (Nat.mod_lt _ (Nat.two_pow_pos 32)) (Or.inl ⟨rfl, by omega, by omega⟩)
  | yMul977Sub k =>
    have hlt : (Yval / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have h977 : 977 * ((Yval / 2 ^ (32 * k)) % 2 ^ 32) < 2 ^ 42 := by omega
    simpa only [actionGood, actionBadMult, actionB2Units, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero] using
      goodFold_bad_card false 0 42 g _ h977 (by omega)
  | const val off =>
    have h := goodFold_bad_card true off 128 g val hval.1 hval.2
    have hb := two_pow_le_b2Unit (off + 128)
    simp only [actionGood, actionBadMult, actionB2Units, ↓reduceIte, one_mul] at h ⊢; omega
  | redcFwd =>
    simpa only [actionGood, actionBadMult, actionB2Units, zero_mul, add_zero] using goodRedc16Fwd_bad_card g hg hval
  | redcInv =>
    simpa only [actionGood, actionBadMult, actionB2Units, zero_mul, add_zero] using goodRedc16Inv_bad_card g hg hval

theorem actionProg_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (a : SqcAction) (hval : actionValid g a) :
    toffoliCount (actionProg g yReg view pool a) = actionTof g a ∧
    measurementCount (actionProg g yReg view pool a) = actionTof g a := by
  cases a with
  | leaf1Wrap i0 folds wrapPos =>
    exact leaf1WrapProg_counts g hg hg27 (yLimb yReg i0) view pool folds wrapPos (yLimb_len yReg hy i0 hval.1) hv (by omega) hval.2
  | leaf2 i0 i1 folds wrapSign =>
    rcases hval with ⟨h0, h1, _, hof⟩
    have hf := limbSum2Fwd_counts (yLimb yReg i0) (yLimb yReg i1) (pool.take 33) ((pool.drop 33).take 32)
      ((pool.drop 65).getD 0 0) ((pool.drop 65).getD 1 0) (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp; omega) (by simp; omega)
    have hr := limbSum2Rev_counts (yLimb yReg i0) (yLimb yReg i1) (pool.take 33) ((pool.drop 33).take 32)
      ((pool.drop 65).getD 0 0) ((pool.drop 65).getD 1 0) (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp; omega) (by simp; omega)
    cases wrapSign with
    | none =>
      have hc := leafCoreProg_counts 33 g (pool.take 33) view (pool.drop 65) folds (by decide) hg (by simp; omega) hv (by simp; omega) hof
      have h63 : 2 * 33 - 2 + g - 1 = 63 + g := by omega
      simp only [actionProg, actionTof, toffoliCount_append, measurementCount_append, hf.1, hf.2, hr.1, hr.2, hc.1, hc.2, h63]
      exact ⟨by omega, by omega⟩
    | some isAdd =>
      have hc := leaf2WrapProg_counts g hg hg27 (pool.take 33) view (pool.drop 65) folds isAdd (by simp; omega) hv (by simp; omega) hof
      simp only [actionProg, actionTof, toffoliCount_append, measurementCount_append, hf.1, hf.2, hr.1, hr.2, hc.1, hc.2]
      exact ⟨by omega, by omega⟩
  | leafSeq i0 tail m folds =>
    rcases hval with ⟨hm1, hm2, hi0, htail, _, hof⟩
    have hhl : (m - 1) * (m - 2) / 2 ≤ 561 := by rcases (show m = 34 ∨ m = 35 by omega) with rfl | rfl <;> decide
    have hnone : (none : Option Wire).isSome = false := rfl
    have hcp := copyRegister_counts none (yLimb yReg i0) ((pool.take m).take 32) (by simp [yLimb_len yReg hy i0 hi0]; omega)
    have ha := limbSumSeqAdd_counts yReg (pool.take m) ((pool.drop m).take (m - 32)) (((pool.drop m).drop (m - 32)).take (m - 1))
      ((pool.drop m).getD (2 * m - 33) 0) m hy (by simp; omega) (by simp; omega) (by omega) (by simp; omega) tail htail
    have hs := limbSumSeqSub_counts yReg (pool.take m) ((pool.drop m).take (m - 32)) (((pool.drop m).drop (m - 32)).take (m - 1))
      ((pool.drop m).getD (2 * m - 33) 0) m hy (by simp; omega) (by simp; omega) (by omega) (by simp; omega) tail htail
    have hc := leafCoreProg_counts m g (pool.take m) view (pool.drop m) folds (by omega) hg (by simp; omega) hv (by simp; omega) hof
    simp only [actionProg, actionTof, toffoliCount_append, measurementCount_append, hcp.1, hcp.2, hnone, Bool.false_eq_true, ↓reduceIte,
      ha.1, ha.2, hs.1, hs.2, hc.1, hc.2]
    exact ⟨by ring, by ring⟩
  | ySlice isAdd start nLimbs off =>
    rcases hval with ⟨hn1, hsn, hof⟩
    have hsrc : ((yReg.drop (32 * start)).take (32 * nLimbs)).length = 32 * nLimbs := by simp [hy]; omega
    have h := foldWindowed_counts isAdd off (32 * nLimbs) g ((yReg.drop (32 * start)).take (32 * nLimbs)) view (pool.take g)
      ((pool.drop g).take (32 * nLimbs + g - 1)) (pool.getD (32 * nLimbs + 2 * g - 1) 0)
      hsrc (by simp; omega) hv hof (by simp; omega) (by omega)
    exact h
  | yWrapSub k =>
    have h := foldWrapped32_counts false .none g hg hg27 (yLimb yReg k) view pool (yLimb_len yReg hy k hval) hv (by omega)
    simpa only [actionProg, actionTof, WrapExtra.andTof, WrapExtra.wc] using h
  | yMul977Sub k =>
    have hm1 := mul977KeepN_counts 32 (yLimb yReg k) (pool.take 44) ((pool.drop 44).take 101) (((pool.drop 145).take g).take 6) (pool.getD (186 + 2 * g) 0)
      (yLimb_len yReg hy k hval.1) (by simp; omega) (by simp; omega) (by simp; omega)
    have hm2 := mul977UnkeepN_counts 32 (yLimb yReg k) (pool.take 44) ((pool.drop 44).take 101) (((pool.drop 145).take g).take 6) (pool.getD (186 + 2 * g) 0)
      (yLimb_len yReg hy k hval.1) (by simp; omega) (by simp; omega) (by simp; omega)
    have hf := foldWindowed_counts false 0 42 g ((pool.take 44).take 42) view ((pool.drop 145).take g) ((pool.drop (145 + g)).take (41 + g)) (pool.getD (186 + 2 * g) 0)
      (by simp; omega) (by simp; omega) hv (by omega) (by simp; omega) (by omega)
    simp only [actionProg, actionTof, toffoliCount_append, measurementCount_append, hm1.1, hm1.2, hm2.1, hm2.2, hf.1, hf.2]
    exact ⟨by omega, by omega⟩
  | const val off =>
    have hx := xorConstBits_counts (pool.take 128) val
    have hf := foldWindowed_counts true off 128 g (pool.take 128) view ((pool.drop 128).take g) ((pool.drop (128 + g)).take (127 + g)) (pool.getD (255 + 2 * g) 0)
      (by simp; omega) (by simp; omega) hv hval.2 (by simp; omega) (by omega)
    simp only [actionProg, actionTof, toffoliCount_append, measurementCount_append, hx.1, hx.2, hf.1, hf.2]
    exact ⟨by omega, by omega⟩
  | redcFwd => exact redc16Fwd_counts g hg view pool hv (by omega) hval
  | redcInv => exact redc16Inv_counts g hg view pool hv (by omega) hval

theorem actionProg_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcAction) (hval : actionValid g a) :
    ECDSAAdd.wires (actionProg g yReg view pool a) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (actionProg g yReg view pool a) ∧
    gateSlots (actionProg g yReg view pool a) ≤ actionSlots g a := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_y : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hcnt_yLimb : ∀ (k : Nat) (u : Wire), List.count u (yLimb yReg k) ≤ List.count u yReg := fun k u => by
    conv_rhs => rw [← List.take_append_drop (32 * k) yReg, ← List.take_append_drop 32 (yReg.drop (32 * k))]
    simp only [yLimb, List.count_append]; omega
  cases a with
  | leaf1Wrap i0 folds wrapPos =>
    have hnd1 : (yLimb yReg i0 ++ view ++ pool).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u; have h1 := hcnt_yLimb i0 u
      simp only [List.count_append] at this ⊢; omega
    have h := leaf1WrapProg_props g hg hg27 (yLimb yReg i0) view pool folds wrapPos (yLimb_len yReg hy i0 hval.1) hv (by omega) hnd1 hval.2
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu)
    simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h1 | h2) | h3
    · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1)))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  | leaf2 i0 i1 folds wrapSign =>
    rcases hval with ⟨h0, h1, hne, hof⟩
    set xBuf := pool.take 33
    set sumHold := (pool.drop 33).take 32
    set work := pool.drop 65
    set z0 := work.getD 0 0
    set cin0 := work.getD 1 0
    have hz0_eq : z0 = work[0]'(by simp [work]; omega) := List.getD_eq_getElem _ _ (by simp [work]; omega)
    have hcin_eq : cin0 = work[1]'(by simp [work]; omega) := List.getD_eq_getElem _ _ (by simp [work]; omega)
    have hpool_sp : pool = xBuf ++ sumHold ++ work := by
      have ha := (List.take_append_drop 33 pool).symm
      have hb : pool.drop 33 = sumHold ++ work := by simpa [sumHold, work, List.drop_drop] using (List.take_append_drop 32 (pool.drop 33)).symm
      rw [ha, hb, List.append_assoc]
    have hwork_sp : work = [z0, cin0] ++ work.drop 2 := by
      have ha : work = work[0]'(by simp [work]; omega) :: work.drop 1 := by simpa using List.drop_eq_getElem_cons (l := work) (i := 0) (by simp [work]; omega)
      have hb : work.drop 1 = work[1]'(by simp [work]; omega) :: work.drop 2 := List.drop_eq_getElem_cons (by simp [work]; omega)
      rw [hz0_eq, hcin_eq]
      conv_lhs => rw [ha, hb]
      rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_ls : (cin0 :: z0 :: (yLimb yReg i0 ++ yLimb yReg i1 ++ xBuf ++ sumHold)).Nodup := by
      have hnd_yy := List.nodup_iff_count.mp (yLimb_disj_nodup yReg hy hnd_y i0 i1 h0 h1 hne)
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
      have hw' : List.count u work = List.count u [z0, cin0] + List.count u (work.drop 2) := by 
        conv_lhs => rw [hwork_sp]
        rw [List.count_append]
      have hyy : List.count u (yLimb yReg i0) + List.count u (yLimb yReg i1) ≤ List.count u yReg := by
        have h1' := hnd_yy u; rw [List.count_append] at h1'
        by_cases hmem : u ∈ yReg
        · have hp' := List.count_pos_iff.mpr hmem; omega
        · have hz1 : List.count u (yLimb yReg i0) = 0 := List.count_eq_zero.mpr (fun hm => hmem (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
          have hz2 : List.count u (yLimb yReg i1) = 0 := List.count_eq_zero.mpr (fun hm => hmem (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
          omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu hw' ⊢; omega
    have hnd_lc : (xBuf ++ view ++ work).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; simp only [List.count_append] at hu ⊢; omega
    have hp1 := limbSum2Fwd_props (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp [xBuf]; omega) (by simp [sumHold]; omega) hnd_ls
    have hp3 := limbSum2Rev_props (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp [xBuf]; omega) (by simp [sumHold]; omega) hnd_ls
    have hz0_p : z0 ∈ pool := List.mem_of_mem_drop (hz0_eq ▸ List.getElem_mem _)
    have hcin_p : cin0 ∈ pool := List.mem_of_mem_drop (hcin_eq ▸ List.getElem_mem _)
    have hls_w : ∀ u ∈ (cin0 :: z0 :: (yLimb yReg i0 ++ yLimb yReg i1 ++ xBuf ++ sumHold)).toFinset, u ∈ (yReg ++ view ++ pool).toFinset := fun u hu => by
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hu ⊢
      rcases hu with rfl | rfl | (((ha' | hb') | hx') | hh')
      · exact Or.inr hcin_p
      · exact Or.inr hz0_p
      · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take ha')))
      · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take hb')))
      · exact Or.inr (List.mem_of_mem_take hx')
      · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take hh'))
    have hcore_w : ∀ u ∈ (xBuf ++ view ++ work).toFinset, u ∈ (yReg ++ view ++ pool).toFinset := fun u hu => by
      simp only [List.mem_toFinset, List.mem_append] at hu ⊢
      rcases hu with (hx' | hv') | hw'
      · exact Or.inr (List.mem_of_mem_take hx')
      · exact Or.inl (Or.inr hv')
      · exact Or.inr (List.mem_of_mem_drop hw')
    cases wrapSign with
    | none =>
      have hp2 := leafCoreProg_props 33 g xBuf view work folds (by decide) hg (by simp [xBuf]; omega) hv (by simp [work]; omega) hnd_lc hof
      simp only [actionProg, actionSlots, wires_append, gatePhysical_append, gateSlots_append]
      refine ⟨Finset.union_subset (Finset.union_subset (fun u hu => hls_w u (hp1.1 hu)) (fun u hu => hcore_w u (hp2.1 hu))) (fun u hu => hls_w u (hp3.1 hu)),
        ⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩, ?_⟩
      have h1' := hp1.2.2; have h2' := hp2.2.2; have h3' := hp3.2.2
      dsimp only [xBuf, sumHold, work, z0, cin0] at h1' h2' h3'
      have h64 : 2 * 33 - 2 = 64 := rfl; rw [h64] at h2'; omega
    | some isAdd =>
      have hp2 := leaf2WrapProg_props g hg hg27 xBuf view work folds isAdd (by simp [xBuf]; omega) hv (by simp [work]; omega) hnd_lc hof
      simp only [actionProg, actionSlots, wires_append, gatePhysical_append, gateSlots_append]
      refine ⟨Finset.union_subset (Finset.union_subset (fun u hu => hls_w u (hp1.1 hu)) (fun u hu => hcore_w u (hp2.1 hu))) (fun u hu => hls_w u (hp3.1 hu)),
        ⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩, ?_⟩
      have h1' := hp1.2.2; have h2' := hp2.2.2; have h3' := hp3.2.2
      dsimp only [xBuf, sumHold, work, z0, cin0] at h1' h2' h3'; omega
  | leafSeq i0 tail m folds =>
    rcases hval with ⟨hm1, hm2, hi0, htail, _, hof⟩
    set xBuf := pool.take m
    set work := pool.drop m
    set zpad := work.take (m - 32)
    set car := (work.drop (m - 32)).take (m - 1)
    set cin0 := work.getD (2 * m - 33) 0
    have hcin_eq : cin0 = work[2 * m - 33]'(by simp [work]; omega) := List.getD_eq_getElem _ _ (by simp [work]; omega)
    have hcin_p : cin0 ∈ pool := List.mem_of_mem_drop (hcin_eq ▸ List.getElem_mem _)
    have hpool_sp : pool = xBuf ++ work := (List.take_append_drop m pool).symm
    have hwork_sp : work = zpad ++ car ++ [cin0] ++ work.drop (2 * m - 32) := by
      have ha := (List.take_append_drop (m - 32) work).symm
      have hb : work.drop (m - 32) = car ++ work.drop (2 * m - 33) := by
        simpa [car, List.drop_drop, show (m - 32) + (m - 1) = 2 * m - 33 by omega] using (List.take_append_drop (m - 1) (work.drop (m - 32))).symm
      have hc : work.drop (2 * m - 33) = [cin0] ++ work.drop (2 * m - 32) := by
        have h := List.drop_eq_getElem_cons (l := work) (i := 2 * m - 33) (by simp [work]; omega)
        rw [← hcin_eq, show (2 * m - 33) + 1 = 2 * m - 32 by omega] at h; exact h
      conv_lhs => rw [ha, hb, hc]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hcnt_w := List.nodup_iff_count.mp (hwork_sp ▸ hpool_sp ▸ hnd)
    have hnd_cp : (yLimb yReg i0 ++ xBuf.take 32).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; have h1' := hcnt_yLimb i0 u
      have h2' : List.count u (xBuf.take 32) ≤ List.count u xBuf := by 
        conv_rhs => rw [← List.take_append_drop 32 xBuf]
        rw [List.count_append]; omega
      simp only [List.count_append] at hu ⊢; omega
    have hnd_seq : (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_w u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hnd_lc : (xBuf ++ view ++ work).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; simp only [List.count_append] at hu ⊢; omega
    have hp_a := limbSumSeqAdd_props yReg xBuf zpad car cin0 m hy (by simp [xBuf]; omega) (by simp [zpad, work]; omega) (by omega) (by simp [car, work]; omega) hnd_seq tail htail
    have hp_s := limbSumSeqSub_props yReg xBuf zpad car cin0 m hy (by simp [xBuf]; omega) (by simp [zpad, work]; omega) (by omega) (by simp [car, work]; omega) hnd_seq tail htail
    have hhl : (m - 1) * (m - 2) / 2 ≤ 561 := by rcases (show m = 34 ∨ m = 35 by omega) with rfl | rfl <;> decide
    have hp_c := leafCoreProg_props m g xBuf view work folds (by omega) hg (by simp [xBuf]; omega) hv (by simp [work]; omega) hnd_lc hof
    simp only [actionProg, actionSlots, wires_append, gatePhysical_append, gateSlots_append, copyRegister_gateSlots]
    refine ⟨?_, ⟨⟨⟨⟨copyRegister_physical none _ _ hnd_cp (by simp), hp_a.2.1⟩, hp_c.2.1⟩, hp_s.2.1⟩, copyRegister_physical none _ _ hnd_cp (by simp)⟩, ?_⟩
    · intro u hu; simp only [Finset.mem_union] at hu
      have hcp_w : ∀ w ∈ ECDSAAdd.wires (copyRegister none (yLimb yReg i0) (xBuf.take 32)), w ∈ (yReg ++ view ++ pool).toFinset := fun w hw => by
        rw [copyRegister_wires none _ _ (by simp [yLimb_len yReg hy i0 hi0, xBuf]; omega)] at hw
        have hne : yLimb yReg i0 ≠ [] := fun he => by have := yLimb_len yReg hy i0 hi0; simp [he] at this
        simp only [List.isEmpty_iff, hne, ↓reduceIte, Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append] at hw
        simp only [List.mem_toFinset, List.mem_append]
        rcases hw with h1' | h2'
        · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1')))
        · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h2'))
      have hseq_w : ∀ w ∈ (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).toFinset, w ∈ (yReg ++ view ++ pool).toFinset := fun w hw => by
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
        rcases hw with rfl | (((h1' | h2') | h3') | h4')
        · exact Or.inr hcin_p
        · exact Or.inl (Or.inl h1')
        · exact Or.inr (List.mem_of_mem_take h2')
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3'))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take h4')))
      rcases hu with (((h1' | h2') | h3') | h4') | h5'
      · exact hcp_w u h1'
      · exact hseq_w u (hp_a.1 h2')
      · have hm := List.mem_toFinset.mp (hp_c.1 h3')
        simp only [List.mem_toFinset, List.mem_append] at hm ⊢
        rcases hm with (hx' | hv') | hw'
        · exact Or.inr (List.mem_of_mem_take hx')
        · exact Or.inl (Or.inr hv')
        · exact Or.inr (List.mem_of_mem_drop hw')
      · exact hseq_w u (hp_s.1 h4')
      · exact hcp_w u h5'
    · have hl1 := yLimb_len yReg hy i0 hi0
      have hmul : tail.length * (12 * m) + tail.length * (14 * m) = tail.length * (26 * m) := by ring
      have hcp_le : min (yLimb yReg i0).length (xBuf.take 32).length ≤ 32 := by rw [hl1]; exact Nat.min_le_left _ _
      linarith [hp_a.2.2, hp_s.2.2, hp_c.2.2, hcp_le, hmul]
  | ySlice isAdd start nLimbs off =>
    rcases hval with ⟨hn1, hsn, hof⟩
    set w := 32 * nLimbs
    set src := (yReg.drop (32 * start)).take w
    set zpad := pool.take g
    set car := (pool.drop g).take (w + g - 1)
    set cin0 := pool.getD (w + 2 * g - 1) 0
    have hcin_eq : cin0 = pool[w + 2 * g - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hpool_sp : pool = zpad ++ car ++ [cin0] ++ pool.drop (w + 2 * g) := by
      have ha := (List.take_append_drop g pool).symm
      have hb : pool.drop g = car ++ pool.drop (w + 2 * g - 1) := by
        simpa [car, List.drop_drop, show g + (w + g - 1) = w + 2 * g - 1 by omega] using (List.take_append_drop (w + g - 1) (pool.drop g)).symm
      have hc : pool.drop (w + 2 * g - 1) = [cin0] ++ pool.drop (w + 2 * g) := by
        have h := List.drop_eq_getElem_cons (l := pool) (i := w + 2 * g - 1) (by omega)
        rw [← hcin_eq, show (w + 2 * g - 1) + 1 = w + 2 * g by omega] at h; exact h
      conv_lhs => rw [ha, hb, hc]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_f : (cin0 :: (src ++ view ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
      have h1 : List.count u src ≤ List.count u yReg := by
        conv_rhs => rw [← List.take_append_drop (32 * start) yReg, ← List.take_append_drop w (yReg.drop (32 * start))]
        simp only [src, List.count_append]; omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have h := foldWindowed_props isAdd off w g src view zpad car cin0 (by simp [src, hy, w]; omega) (by simp [zpad]; omega) hv hof (by simp [car]; omega) hnd_f
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu)
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | (((h1 | h2) | h3) | h4)
    · exact Or.inr (hcin_eq ▸ List.getElem_mem _)
    · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1)))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (List.mem_of_mem_take h3)
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h4))
  | yWrapSub k =>
    have hnd1 : (WrapExtra.none.toList ++ yLimb yReg k ++ view ++ pool).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u; have h1 := hcnt_yLimb k u
      simp only [WrapExtra.toList, List.nil_append, List.count_append] at this ⊢; omega
    have h := foldWrapped32_props false .none g hg hg27 (yLimb yReg k) view pool (yLimb_len yReg hy k hval) hv (by omega) hnd1
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu)
    simp only [WrapExtra.toList, List.nil_append, List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (h1 | h2) | h3
    · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1)))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  | yMul977Sub k =>
    set t44 := pool.take 44
    set mHold := (pool.drop 44).take 101
    set zpad := (pool.drop 145).take g
    set car := (pool.drop (145 + g)).take (41 + g)
    set cin0 := pool.getD (186 + 2 * g) 0
    have hcin_eq : cin0 = pool[186 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hpool_sp : pool = t44 ++ mHold ++ zpad ++ car ++ [cin0] ++ pool.drop (187 + 2 * g) := by
      have h1 := (List.take_append_drop 44 pool).symm
      have h2 : pool.drop 44 = mHold ++ pool.drop 145 := by simpa [mHold, List.drop_drop] using (List.take_append_drop 101 (pool.drop 44)).symm
      have h3 : pool.drop 145 = zpad ++ pool.drop (145 + g) := by simpa [zpad, List.drop_drop] using (List.take_append_drop g (pool.drop 145)).symm
      have h4 : pool.drop (145 + g) = car ++ pool.drop (186 + 2 * g) := by
        simpa [car, List.drop_drop, show (145 + g) + (41 + g) = 186 + 2 * g by omega] using (List.take_append_drop (41 + g) (pool.drop (145 + g))).symm
      have h5 : pool.drop (186 + 2 * g) = [cin0] ++ pool.drop (187 + 2 * g) := by
        have h := List.drop_eq_getElem_cons (l := pool) (i := 186 + 2 * g) (by omega)
        rw [← hcin_eq, show (186 + 2 * g) + 1 = 187 + 2 * g by omega] at h; exact h
      conv_lhs => rw [h1, h2, h3, h4, h5]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_mul : (cin0 :: (yLimb yReg k ++ t44 ++ mHold ++ zpad.take 6)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; have hy1 := hcnt_yLimb k u
      have hz6 : List.count u (zpad.take 6) ≤ List.count u zpad := by 
        conv_rhs => rw [← List.take_append_drop 6 zpad]
        rw [List.count_append]; omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hnd_f : (cin0 :: (t44.take 42 ++ view ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
      have ht42 : List.count u (t44.take 42) ≤ List.count u t44 := by 
        conv_rhs => rw [← List.take_append_drop 42 t44]
        rw [List.count_append]; omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hp1 := mul977KeepN_props 32 (by decide) (yLimb yReg k) t44 mHold (zpad.take 6) cin0 (yLimb_len yReg hy k hval.1) (by simp [t44]; omega) (by simp [mHold]; omega) (by simp [zpad]; omega) hnd_mul
    have hp2 := foldWindowed_props false 0 42 g (t44.take 42) view zpad car cin0 (by simp [t44]; omega) (by simp [zpad]; omega) hv (by omega) (by simp [car]; omega) hnd_f
    have hp3 := mul977UnkeepN_props 32 (by decide) (yLimb yReg k) t44 mHold (zpad.take 6) cin0 (yLimb_len yReg hy k hval.1) (by simp [t44]; omega) (by simp [mHold]; omega) (by simp [zpad]; omega) hnd_mul
    have hcin_p : cin0 ∈ pool := hcin_eq ▸ List.getElem_mem _
    simp only [actionProg, actionSlots, wires_append, gatePhysical_append, gateSlots_append]
    refine ⟨?_, ⟨⟨hp1.2.1, hp2.2.1⟩, hp3.2.1⟩, ?_⟩
    · intro u hu; simp only [Finset.mem_union] at hu
      rcases hu with (h1 | h2) | h3
      · have hm := List.mem_toFinset.mp (hp1.1 h1); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | (((h' | h') | h') | h')
        · exact Or.inr hcin_p
        · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h')))
        · exact Or.inr (List.mem_of_mem_take h')
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
      · have hm := List.mem_toFinset.mp (hp2.1 h2); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | (((h' | h') | h') | h')
        · exact Or.inr hcin_p
        · exact Or.inr (List.mem_of_mem_take (List.mem_of_mem_take h'))
        · exact Or.inl (Or.inr h')
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · have hm := List.mem_toFinset.mp (hp3.1 h3); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | (((h' | h') | h') | h')
        · exact Or.inr hcin_p
        · exact Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h')))
        · exact Or.inr (List.mem_of_mem_take h')
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h')))
    · have h1 := hp1.2.2; have h2 := hp2.2.2; have h3 := hp3.2.2
      dsimp only [t44, mHold, zpad, car, cin0] at h1 h2 h3; omega
  | const val off =>
    set tmp := pool.take 128
    set zpad := (pool.drop 128).take g
    set car := (pool.drop (128 + g)).take (127 + g)
    set cin0 := pool.getD (255 + 2 * g) 0
    have hcin_eq : cin0 = pool[255 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hpool_sp : pool = tmp ++ zpad ++ car ++ [cin0] ++ pool.drop (256 + 2 * g) := by
      have ha := (List.take_append_drop 128 pool).symm
      have hb : pool.drop 128 = zpad ++ pool.drop (128 + g) := by simpa [zpad, List.drop_drop] using (List.take_append_drop g (pool.drop 128)).symm
      have hc : pool.drop (128 + g) = car ++ pool.drop (255 + 2 * g) := by
        simpa [car, List.drop_drop, show (128 + g) + (127 + g) = 255 + 2 * g by omega] using (List.take_append_drop (127 + g) (pool.drop (128 + g))).symm
      have hd : pool.drop (255 + 2 * g) = [cin0] ++ pool.drop (256 + 2 * g) := by
        have h := List.drop_eq_getElem_cons (l := pool) (i := 255 + 2 * g) (by omega)
        rw [← hcin_eq, show (255 + 2 * g) + 1 = 256 + 2 * g by omega] at h; exact h
      conv_lhs => rw [ha, hb, hc, hd]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_f : (cin0 :: (tmp ++ view ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hx := xorConstBits_props tmp val
    have hf := foldWindowed_props true off 128 g tmp view zpad car cin0 (by simp [tmp]; omega) (by simp [zpad]; omega) hv hval.2 (by simp [car]; omega) hnd_f
    simp only [actionProg, actionSlots, wires_append, gatePhysical_append, gateSlots_append]
    refine ⟨?_, ⟨⟨hx.2.1, hf.2.1⟩, hx.2.1⟩, ?_⟩
    · intro u hu; simp only [Finset.mem_union] at hu
      rcases hu with (h1 | h2) | h3
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_of_mem_take (List.mem_toFinset.mp (hx.1 h1))))
      · have hm := List.mem_toFinset.mp (hf.1 h2); simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | (((h' | h') | h') | h')
        · exact Or.inr (hcin_eq ▸ List.getElem_mem _)
        · exact Or.inr (List.mem_of_mem_take h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
        · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h'))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_of_mem_take (List.mem_toFinset.mp (hx.1 h3))))
    · have h1' := hx.2.2; have h2' := hf.2.2; dsimp only [tmp, zpad, car, cin0] at h1' h2'
      rw [show (pool.take 128).length = 128 by simp; omega] at h1'; omega
  | redcFwd =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16Fwd_props g hg view pool hv (by omega) hval hnd_vp
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢; tauto
  | redcInv =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16Inv_props g hg view pool hv (by omega) hval hnd_vp
    refine ⟨fun u hu => ?_, h.2.1, h.2.2⟩
    have hm := List.mem_toFinset.mp (h.1 hu); simp only [List.mem_toFinset, List.mem_append] at hm ⊢; tauto

theorem actionProg_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcAction) (hval : actionValid g a)
    (s : State) (mBits : List Bool)
    (hp0 : ∀ u ∈ pool, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : actionGood g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) a) :
    let out := run (actionProg g yReg view pool a) mBits s
    let vp1 := actionVP (view, pool) a
    out.phase = s.phase ∧
    (∀ u, u ∉ view ++ pool → out.basis u = s.basis u) ∧
    (∀ u ∈ vp1.2, out.basis u = false) ∧
    regValue vp1.1 out.basis < ECDSAAdd.p ∧
    ((regValue vp1.1 out.basis : Nat) : ECDSAAdd.Fp) =
      actionFp (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) a := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_y : yReg.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this; omega
  have hcnt_yLimb : ∀ (k : Nat) (u : Wire), List.count u (yLimb yReg k) ≤ List.count u yReg := fun k u => by
    conv_rhs => rw [← List.take_append_drop (32 * k) yReg, ← List.take_append_drop 32 (yReg.drop (32 * k))]
    simp only [yLimb, List.count_append]; omega
  cases a with
  | leaf1Wrap i0 folds wrapPos =>
    have hnd1 : (yLimb yReg i0 ++ view ++ pool).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u; have h1 := hcnt_yLimb i0 u
      simp only [List.count_append] at this ⊢; omega
    have h := leaf1WrapProg_correct g hg hg27 (yLimb yReg i0) view pool folds wrapPos (yLimb_len yReg hy i0 hval.1) hv (by omega) hnd1 hval.2
      s mBits hp0 hv_lt (by simpa only [actionGood, yLimb_val yReg hy i0 hval.1] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (fun hm => by
        simp only [actionVP] at hu
        have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega)).trans (hp0 u hu),
      h.2.2.1, ?_⟩
    simpa only [actionFp, yLimb_val yReg hy i0 hval.1] using h.2.2.2
  | leaf2 i0 i1 folds wrapSign =>
    rcases hval with ⟨h0, h1, hne, hof⟩
    set xBuf := pool.take 33
    set sumHold := (pool.drop 33).take 32
    set work := pool.drop 65
    set z0 := work.getD 0 0
    set cin0 := work.getD 1 0
    have hz0_eq : z0 = work[0]'(by simp [work]; omega) := List.getD_eq_getElem _ _ (by simp [work]; omega)
    have hcin_eq : cin0 = work[1]'(by simp [work]; omega) := List.getD_eq_getElem _ _ (by simp [work]; omega)
    have hpool_sp : pool = xBuf ++ sumHold ++ work := by
      have ha := (List.take_append_drop 33 pool).symm
      have hb : pool.drop 33 = sumHold ++ work := by simpa [sumHold, work, List.drop_drop] using (List.take_append_drop 32 (pool.drop 33)).symm
      rw [ha, hb, List.append_assoc]
    have hwork_sp : work = [z0, cin0] ++ work.drop 2 := by
      have ha : work = work[0]'(by simp [work]; omega) :: work.drop 1 := by simpa using List.drop_eq_getElem_cons (l := work) (i := 0) (by simp [work]; omega)
      have hb : work.drop 1 = work[1]'(by simp [work]; omega) :: work.drop 2 := List.drop_eq_getElem_cons (by simp [work]; omega)
      rw [hz0_eq, hcin_eq]
      conv_lhs => rw [ha, hb]
      rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_ls : (cin0 :: z0 :: (yLimb yReg i0 ++ yLimb yReg i1 ++ xBuf ++ sumHold)).Nodup := by
      have hnd_yy := List.nodup_iff_count.mp (yLimb_disj_nodup yReg hy hnd_y i0 i1 h0 h1 hne)
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
      have hw' : List.count u work = List.count u [z0, cin0] + List.count u (work.drop 2) := by 
        conv_lhs => rw [hwork_sp]
        rw [List.count_append]
      have hyy : List.count u (yLimb yReg i0) + List.count u (yLimb yReg i1) ≤ List.count u yReg := by
        have h1' := hnd_yy u; rw [List.count_append] at h1'
        by_cases hmem : u ∈ yReg
        · have hp' := List.count_pos_iff.mpr hmem; omega
        · have hz1 : List.count u (yLimb yReg i0) = 0 := List.count_eq_zero.mpr (fun hm => hmem (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
          have hz2 : List.count u (yLimb yReg i1) = 0 := List.count_eq_zero.mpr (fun hm => hmem (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
          omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu hw' ⊢; omega
    have hnd_lc : (xBuf ++ view ++ work).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; simp only [List.count_append] at hu ⊢; omega
    simp only [actionProg, actionVP, run_append]
    generalize mBits.take _ = m12; generalize mBits.drop _ = m3
    generalize m12.take _ = m1; generalize m12.drop _ = m2
    set s1 := run (limbSum2Fwd (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0) m1 s
    have hf1 := limbSum2Fwd_correct (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp [xBuf]; omega) (by simp [sumHold]; omega) hnd_ls s m1
      (fun u hu => hp0 u (List.mem_of_mem_take hu)) (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      (hp0 z0 (List.mem_of_mem_drop (hz0_eq ▸ List.getElem_mem _))) (hp0 cin0 (List.mem_of_mem_drop (hcin_eq ▸ List.getElem_mem _)))
    have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => hf1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
    have hs1_w : ∀ u ∈ work, s1.basis u = false := fun u hu => (hf1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hp0 u (List.mem_of_mem_drop hu))
    have hs1_x : regValue xBuf s1.basis = (regValue yReg s.basis / 2 ^ (32 * i0)) % 2 ^ 32 + (regValue yReg s.basis / 2 ^ (32 * i1)) % 2 ^ 32 := by
      rw [hf1.2.2, yLimb_val yReg hy i0 h0, yLimb_val yReg hy i1 h1]
    have hm1_eq : s1 = run (limbSum2Fwd (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0) [] s :=
      run_meas_zero_irrel _ s m1 [] (limbSum2Fwd_counts _ _ _ _ _ _ (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp [xBuf]; omega) (by simp [sumHold]; omega)).2
    set coreP : Program := match (generalizing := false) wrapSign with | none => leafCoreProg 33 g xBuf view work folds | some isAdd => leaf2WrapProg g xBuf view work folds isAdd
    set s2 := run coreP m2 s1
    have hcore_spec :
        s2.phase = s1.phase ∧
        (∀ u, u ∉ view → s2.basis u = s1.basis u) ∧
        regValue view s2.basis < ECDSAAdd.p ∧
        ((regValue view s2.basis : Nat) : ECDSAAdd.Fp) =
          actionFp (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp) (.leaf2 i0 i1 folds wrapSign) := by
      cases wrapSign with
      | none =>
        have hf2 := leafCoreProg_correct 33 g xBuf view work folds (by decide) hg (by simp [xBuf]; omega) hv (by simp [work]; omega) hnd_lc hof
          s1 m2 hs1_w (by rwa [hs1_v]) (by rwa [hs1_v, hs1_x])
        refine ⟨hf2.1, hf2.2.1, hf2.2.2.1, ?_⟩
        rw [show s2 = run (leafCoreProg 33 g xBuf view work folds) m2 s1 from rfl, hf2.2.2.2, hs1_v, hs1_x]; rfl
      | some isAdd =>
        have hf2 := leaf2WrapProg_correct g hg hg27 xBuf view work folds isAdd (by simp [xBuf]; omega) hv (by simp [work]; omega) hnd_lc hof
          s1 m2 hs1_w (by rwa [hs1_v]) (by simpa only [actionGood, hs1_v, hs1_x] using hgood)
        refine ⟨hf2.1, hf2.2.1, hf2.2.2.1, ?_⟩
        rw [show s2 = run (leaf2WrapProg g xBuf view work folds isAdd) m2 s1 from rfl, hf2.2.2.2, hs1_v, hs1_x]; rfl
    set s3 := run (limbSum2Rev (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0) m3 s2
    have hf3 := limbSum2Rev_roundtrip (yLimb yReg i0) (yLimb yReg i1) xBuf sumHold z0 cin0
      (yLimb_len yReg hy i0 h0) (yLimb_len yReg hy i1 h1) (by simp [xBuf]; omega) (by simp [sumHold]; omega) hnd_ls s s2 m3
      (fun u hu => hp0 u (List.mem_of_mem_take hu)) (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      (fun u hu => by
        rw [← hm1_eq]; apply hcore_spec.2.1 u; intro hv_m
        have := hcnt_sp u; have pv := List.count_pos_iff.mpr hv_m
        simp only [List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | rfl | (((h' | h') | h') | h')
        · have p' := List.count_pos_iff.mpr (hcin_eq ▸ List.getElem_mem _); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr (hz0_eq ▸ List.getElem_mem _); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h')); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h')); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega)
    have hs3_v : regValue view s3.basis = regValue view s2.basis := regValue_congr _ _ _ (fun u hu => hf3.2.2.2 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
    refine ⟨hf3.1.trans (hcore_spec.1.trans hf1.1), fun u hu => ?_, fun u hu => ?_, by rw [hs3_v]; exact hcore_spec.2.2.1, ?_⟩
    · have hnv : u ∉ view := fun hm => hu (List.mem_append_left _ hm)
      have hnp : u ∉ xBuf ++ sumHold := fun hm => hu (List.mem_append_right _ (by
        rcases List.mem_append.mp hm with h' | h'
        · exact List.mem_of_mem_take h'
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h')))
      rw [hf3.2.2.2 u hnp, hcore_spec.2.1 u hnv, hf1.2.1 u hnp]
    · by_cases hx' : u ∈ xBuf
      · exact hf3.2.1 u hx'
      · by_cases hh' : u ∈ sumHold
        · exact hf3.2.2.1 u hh'
        · have hwn : u ∉ xBuf ++ sumHold := by simp [hx', hh']
          have hnv : u ∉ view := fun hm => by
            have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
          rw [hf3.2.2.2 u hwn, hcore_spec.2.1 u hnv, hf1.2.1 u hwn, hp0 u hu]
    · rw [hs3_v]; exact hcore_spec.2.2.2
  | leafSeq i0 tail m folds =>
    rcases hval with ⟨hm1, hm2, hi0, htail, hlen, hof⟩
    set xBuf := pool.take m
    set work := pool.drop m
    set zpad := work.take (m - 32)
    set car := (work.drop (m - 32)).take (m - 1)
    set cin0 := work.getD (2 * m - 33) 0
    have hcin_eq : cin0 = work[2 * m - 33]'(by simp [work]; omega) := List.getD_eq_getElem _ _ (by simp [work]; omega)
    have hpool_sp : pool = xBuf ++ work := (List.take_append_drop m pool).symm
    have hwork_sp : work = zpad ++ car ++ [cin0] ++ work.drop (2 * m - 32) := by
      have ha := (List.take_append_drop (m - 32) work).symm
      have hb : work.drop (m - 32) = car ++ work.drop (2 * m - 33) := by
        simpa [car, List.drop_drop, show (m - 32) + (m - 1) = 2 * m - 33 by omega] using (List.take_append_drop (m - 1) (work.drop (m - 32))).symm
      have hc : work.drop (2 * m - 33) = [cin0] ++ work.drop (2 * m - 32) := by
        have h := List.drop_eq_getElem_cons (l := work) (i := 2 * m - 33) (by simp [work]; omega)
        rw [← hcin_eq, show (2 * m - 33) + 1 = 2 * m - 32 by omega] at h; exact h
      conv_lhs => rw [ha, hb, hc]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hcnt_w := List.nodup_iff_count.mp (hwork_sp ▸ hpool_sp ▸ hnd)
    have hnd_cp : (yLimb yReg i0 ++ xBuf.take 32).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; have h1' := hcnt_yLimb i0 u
      have h2' : List.count u (xBuf.take 32) ≤ List.count u xBuf := by 
        conv_rhs => rw [← List.take_append_drop 32 xBuf]
        rw [List.count_append]; omega
      simp only [List.count_append] at hu ⊢; omega
    have hnd_seq : (cin0 :: (yReg ++ xBuf ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_w u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hnd_lc : (xBuf ++ view ++ work).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; simp only [List.count_append] at hu ⊢; omega
    have hls_lt : limbSumVal (regValue yReg s.basis) (i0 :: tail) < 2 ^ m := by
      rcases limbSumVal_lt (regValue yReg s.basis) (i0 :: tail) with hlt | hnil
      · simp only [List.length_cons] at hlt
        have hmul : (tail.length + 1) * 2 ^ 32 ≤ 2 ^ (m - 32) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
        have hpow : 2 ^ (m - 32) * 2 ^ 32 = 2 ^ m := by rw [← pow_add]; congr 1; omega
        omega
      · simp at hnil
    have hhl : (m - 1) * (m - 2) / 2 ≤ 561 := by rcases (show m = 34 ∨ m = 35 by omega) with rfl | rfl <;> decide
    have hdisj_wx : ∀ u ∈ work, u ∉ xBuf := fun u hu hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
    have hdisj_vx : ∀ u ∈ view, u ∉ xBuf := fun u hu hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
    have hdisj_yx : ∀ u ∈ yReg, u ∉ xBuf := fun u hu hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
    simp only [actionProg, actionVP, run_append]
    generalize ((((mBits.take _).take _).take _).take _) = m1
    generalize ((((mBits.take _).take _).take _).drop _) = m2
    generalize (((mBits.take _).take _).drop _) = m3
    generalize ((mBits.take _).drop _) = m4
    generalize (mBits.drop _) = m5
    set s1 := run (copyRegister none (yLimb yReg i0) (xBuf.take 32)) m1 s
    have h1 := copyRegister_correct none (yLimb yReg i0) (xBuf.take 32) (by simp [yLimb_len yReg hy i0 hi0, xBuf]; omega) hnd_cp (by simp) s m1
    have h1_not_x : ∀ u, u ∉ xBuf → s1.basis u = s.basis u := fun u hu => h1.2.1 u (fun hm => hu (List.mem_of_mem_take hm))
    have hs1_x : regValue xBuf s1.basis = (regValue yReg s.basis / 2 ^ (32 * i0)) % 2 ^ 32 := by
      have hdrop0 : ∀ u ∈ xBuf.drop 32, s1.basis u = false := fun u hu => by
        have hwn : u ∉ xBuf.take 32 := fun hm => by
          have hnd_x : xBuf.Nodup := by apply List.nodup_iff_count.mpr; intro v; have := hcnt_sp v; simp only [List.count_append] at this; omega
          have hc := List.nodup_iff_count.mp ((List.take_append_drop 32 xBuf).symm ▸ hnd_x) u
          have p1 := List.count_pos_iff.mpr hm; have p2 := List.count_pos_iff.mpr hu; rw [List.count_append] at hc; omega
        exact (h1.2.1 u hwn).trans (hp0 u (List.mem_of_mem_take (List.mem_of_mem_drop hu)))
      rw [regValue_eq_take_of_drop_zero xBuf 32 s1.basis hdrop0, h1.2.2,
        (regValue_zero (xBuf.take 32) s.basis).mpr (fun u hu => hp0 u (List.mem_of_mem_take (List.mem_of_mem_take hu))),
        copyValue, Nat.zero_xor, yLimb_val yReg hy i0 hi0]
    have hs1_y : regValue yReg s1.basis = regValue yReg s.basis := regValue_congr _ _ _ (fun u hu => h1_not_x u (hdisj_yx u hu))
    set s2 := run (limbSumSeqAdd yReg xBuf zpad car cin0 tail) m2 s1
    have h2 := limbSumSeqAdd_correct yReg xBuf zpad car cin0 m hy (by simp [xBuf]; omega) (by simp [zpad, work]; omega) (by omega) (by simp [car, work]; omega) hnd_seq tail htail s1 m2
      ((h1_not_x cin0 (hdisj_wx cin0 (hcin_eq ▸ List.getElem_mem _))).trans (hp0 cin0 (List.mem_of_mem_drop (hcin_eq ▸ List.getElem_mem _))))
      (fun u hu => (h1_not_x u (hdisj_wx u (List.mem_of_mem_take hu))).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
      (fun u hu => (h1_not_x u (hdisj_wx u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_drop (List.mem_of_mem_take hu)))))
      (by rw [hs1_x, hs1_y]; simpa only [limbSumVal] using hls_lt)
    have hs2_v : regValue view s2.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => (h2.2.1 u (hdisj_vx u hu)).trans (h1_not_x u (hdisj_vx u hu)))
    have hs2_w : ∀ u ∈ work, s2.basis u = false := fun u hu => (h2.2.1 u (hdisj_wx u hu)).trans ((h1_not_x u (hdisj_wx u hu)).trans (hp0 u (List.mem_of_mem_drop hu)))
    have hs2_x : regValue xBuf s2.basis = limbSumVal (regValue yReg s.basis) (i0 :: tail) := by rw [h2.2.2, hs1_x, hs1_y]; rfl
    set s3 := run (leafCoreProg m g xBuf view work folds) m3 s2
    have h3 := leafCoreProg_correct m g xBuf view work folds (by omega) hg (by simp [xBuf]; omega) hv (by simp [work]; omega) hnd_lc hof
      s2 m3 hs2_w (by rwa [hs2_v]) (by rwa [hs2_v, hs2_x])
    have hs3_not_v : ∀ u, u ∉ view → s3.basis u = s2.basis u := h3.2.1
    have hs3_x : regValue xBuf s3.basis = limbSumVal (regValue yReg s.basis) (i0 :: tail) :=
      (regValue_congr _ _ _ (fun u hu => hs3_not_v u (fun hm => hdisj_vx u hm hu))).trans hs2_x
    have hs3_y : regValue yReg s3.basis = regValue yReg s.basis :=
      (regValue_congr _ _ _ (fun u hu => hs3_not_v u (fun hm => by
        have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))).trans
        ((regValue_congr _ _ _ (fun u hu => h2.2.1 u (hdisj_yx u hu))).trans hs1_y)
    have hs3_w : ∀ u ∈ work, s3.basis u = false := fun u hu => (hs3_not_v u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hs2_w u hu)
    set s4 := run (limbSumSeqSub yReg xBuf zpad car cin0 tail) m4 s3
    have h4 := limbSumSeqSub_correct yReg xBuf zpad car cin0 m hy (by simp [xBuf]; omega) (by simp [zpad, work]; omega) (by omega) (by simp [car, work]; omega) hnd_seq tail htail s3 m4
      (hs3_w cin0 (hcin_eq ▸ List.getElem_mem _)) (fun u hu => hs3_w u (List.mem_of_mem_take hu))
      (fun u hu => hs3_w u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) (by rw [hs3_x, hs3_y]; simp only [limbSumVal]; omega)
    have hs4_x : regValue xBuf s4.basis = (regValue yReg s.basis / 2 ^ (32 * i0)) % 2 ^ 32 := by
      rw [h4.2.2, hs3_x, hs3_y]; simp only [limbSumVal]; omega
    have hs4_y : regValue yReg s4.basis = regValue yReg s.basis := (regValue_congr _ _ _ (fun u hu => h4.2.1 u (hdisj_yx u hu))).trans hs3_y
    have hs4_drop : ∀ u ∈ xBuf.drop 32, s4.basis u = false := by
      apply (regValue_zero (xBuf.drop 32) s4.basis).mp
      rw [regValue_drop_eq xBuf 32 (by simp [xBuf]; omega) s4.basis, hs4_x]
      exact Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 32))
    have hs4_tak : regValue (xBuf.take 32) s4.basis = (regValue yReg s.basis / 2 ^ (32 * i0)) % 2 ^ 32 := by
      rw [← regValue_eq_take_of_drop_zero xBuf 32 s4.basis hs4_drop, hs4_x]
    set s5 := run (copyRegister none (yLimb yReg i0) (xBuf.take 32)) m5 s4
    have h5 := copyRegister_correct none (yLimb yReg i0) (xBuf.take 32) (by simp [yLimb_len yReg hy i0 hi0, xBuf]; omega) hnd_cp (by simp) s4 m5
    have h5_not_x : ∀ u, u ∉ xBuf → s5.basis u = s4.basis u := fun u hu => h5.2.1 u (fun hm => hu (List.mem_of_mem_take hm))
    have hs5_v : regValue view s5.basis = regValue view s3.basis :=
      regValue_congr _ _ _ (fun u hu => (h5_not_x u (hdisj_vx u hu)).trans (h4.2.1 u (hdisj_vx u hu)))
    have hs5_tak0 : ∀ u ∈ xBuf.take 32, s5.basis u = false := by
      apply (regValue_zero (xBuf.take 32) s5.basis).mp
      rw [h5.2.2, hs4_tak, yLimb_val yReg hy i0 hi0, hs4_y, copyValue, Nat.xor_self]
    refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), fun u hu => ?_, fun u hu => ?_, by rw [hs5_v]; exact h3.2.2.1, ?_⟩
    · have hnv : u ∉ view := fun hm => hu (List.mem_append_left _ hm)
      have hnx : u ∉ xBuf := fun hm => hu (List.mem_append_right _ (List.mem_of_mem_take hm))
      rw [h5_not_x u hnx, h4.2.1 u hnx, h3.2.1 u hnv, h2.2.1 u hnx, h1_not_x u hnx]
    · rw [hpool_sp] at hu
      rcases List.mem_append.mp hu with hx' | hw'
      · by_cases h32 : u ∈ xBuf.take 32
        · exact hs5_tak0 u h32
        · have hdr : u ∈ xBuf.drop 32 := by
            have hsp := (List.take_append_drop 32 xBuf).symm
            rw [hsp] at hx'; rcases List.mem_append.mp hx' with h' | h'
            · exact absurd h' h32
            · exact h'
          rw [h5.2.1 u h32, hs4_drop u hdr]
      · rw [h5_not_x u (hdisj_wx u hw'), h4.2.1 u (hdisj_wx u hw'), hs3_w u hw']
    · rw [hs5_v, h3.2.2.2, hs2_v, hs2_x]; rfl
  | ySlice isAdd start nLimbs off =>
    rcases hval with ⟨hn1, hsn, hof⟩
    set w := 32 * nLimbs
    set src := (yReg.drop (32 * start)).take w
    set zpad := pool.take g
    set car := (pool.drop g).take (w + g - 1)
    set cin0 := pool.getD (w + 2 * g - 1) 0
    have hcin_eq : cin0 = pool[w + 2 * g - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hpool_sp : pool = zpad ++ car ++ [cin0] ++ pool.drop (w + 2 * g) := by
      have ha := (List.take_append_drop g pool).symm
      have hb : pool.drop g = car ++ pool.drop (w + 2 * g - 1) := by
        simpa [car, List.drop_drop, show g + (w + g - 1) = w + 2 * g - 1 by omega] using (List.take_append_drop (w + g - 1) (pool.drop g)).symm
      have hc : pool.drop (w + 2 * g - 1) = [cin0] ++ pool.drop (w + 2 * g) := by
        have h := List.drop_eq_getElem_cons (l := pool) (i := w + 2 * g - 1) (by omega)
        rw [← hcin_eq, show (w + 2 * g - 1) + 1 = w + 2 * g by omega] at h; exact h
      conv_lhs => rw [ha, hb, hc]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_f : (cin0 :: (src ++ view ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
      have h1 : List.count u src ≤ List.count u yReg := by
        conv_rhs => rw [← List.take_append_drop (32 * start) yReg, ← List.take_append_drop w (yReg.drop (32 * start))]
        simp only [src, List.count_append]; omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hsrc_val : regValue src s.basis = (regValue yReg s.basis / 2 ^ (32 * start)) % 2 ^ w :=
      regValue_slice_eq yReg (32 * start) w (by omega) s.basis
    have h := foldWindowed_correct isAdd off w g src view zpad car cin0 (by simp [src, hy, w]; omega) (by simp [zpad]; omega) hv hof (by simp [car]; omega) hnd_f s mBits
      (hp0 cin0 (hcin_eq ▸ List.getElem_mem _)) (fun u hu => hp0 u (List.mem_of_mem_take hu))
      (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) hv_lt
      (by rw [hsrc_val]; simpa only [actionGood, ZMod.val_natCast_of_lt hv_lt, w] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (fun hm => by
        simp only [actionVP] at hu
        have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega)).trans (hp0 u hu),
      h.2.2.1, ?_⟩
    simpa only [actionFp, hsrc_val, w] using h.2.2.2
  | yWrapSub k =>
    have hnd1 : (WrapExtra.none.toList ++ yLimb yReg k ++ view ++ pool).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u; have h1 := hcnt_yLimb k u
      simp only [WrapExtra.toList, List.nil_append, List.count_append] at this ⊢; omega
    have h := foldWrapped32_correct false .none g hg hg27 (yLimb yReg k) view pool (yLimb_len yReg hy k hval) hv (by omega) hnd1 s mBits hp0 hv_lt
      (by rw [yLimb_val yReg hy k hval]; simpa only [actionGood, WrapExtra.wc, WrapExtra.val, ZMod.val_natCast_of_lt hv_lt] using hgood)
    refine ⟨h.1, fun u hu => h.2.1 u (fun hm => hu (List.mem_append_left _ hm)),
      fun u hu => (h.2.1 u (fun hm => by
        simp only [actionVP] at hu
        have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm
        simp only [List.count_append] at this; omega)).trans (hp0 u hu),
      h.2.2.1, ?_⟩
    have hf := h.2.2.2; simp only [actionProg, actionVP, actionFp, yLimb_val yReg hy k hval, WrapExtra.val, Int.cast_zero, mul_zero, add_zero, Bool.false_eq_true, ↓reduceIte] at hf ⊢; rw [hf]; ring
  | yMul977Sub k =>
    set t44 := pool.take 44
    set mHold := (pool.drop 44).take 101
    set zpad := (pool.drop 145).take g
    set car := (pool.drop (145 + g)).take (41 + g)
    set cin0 := pool.getD (186 + 2 * g) 0
    have hcin_eq : cin0 = pool[186 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hpool_sp : pool = t44 ++ mHold ++ zpad ++ car ++ [cin0] ++ pool.drop (187 + 2 * g) := by
      have h1 := (List.take_append_drop 44 pool).symm
      have h2 : pool.drop 44 = mHold ++ pool.drop 145 := by simpa [mHold, List.drop_drop] using (List.take_append_drop 101 (pool.drop 44)).symm
      have h3 : pool.drop 145 = zpad ++ pool.drop (145 + g) := by simpa [zpad, List.drop_drop] using (List.take_append_drop g (pool.drop 145)).symm
      have h4 : pool.drop (145 + g) = car ++ pool.drop (186 + 2 * g) := by
        simpa [car, List.drop_drop, show (145 + g) + (41 + g) = 186 + 2 * g by omega] using (List.take_append_drop (41 + g) (pool.drop (145 + g))).symm
      have h5 : pool.drop (186 + 2 * g) = [cin0] ++ pool.drop (187 + 2 * g) := by
        have h := List.drop_eq_getElem_cons (l := pool) (i := 186 + 2 * g) (by omega)
        rw [← hcin_eq, show (186 + 2 * g) + 1 = 187 + 2 * g by omega] at h; exact h
      conv_lhs => rw [h1, h2, h3, h4, h5]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_mul : (cin0 :: (yLimb yReg k ++ t44 ++ mHold ++ zpad.take 6)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; have hy1 := hcnt_yLimb k u
      have hz6 : List.count u (zpad.take 6) ≤ List.count u zpad := by 
        conv_rhs => rw [← List.take_append_drop 6 zpad]
        rw [List.count_append]; omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    have hnd_f : (cin0 :: (t44.take 42 ++ view ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u
      have ht42 : List.count u (t44.take 42) ≤ List.count u t44 := by 
        conv_rhs => rw [← List.take_append_drop 42 t44]
        rw [List.count_append]; omega
      simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    simp only [actionProg, actionVP, run_append]
    generalize ((mBits.take _).take _) = m1; generalize ((mBits.take _).drop _) = m2; generalize (mBits.drop _) = m3
    set s1 := run (mul977KeepN 32 (yLimb yReg k) t44 mHold (zpad.take 6) cin0) m1 s
    have h1 := mul977KeepN_correct 32 (by decide) (yLimb yReg k) t44 mHold (zpad.take 6) cin0 (yLimb_len yReg hy k hval.1) (by simp [t44]; omega) (by simp [mHold]; omega) (by simp [zpad]; omega) hnd_mul s m1
      (hp0 cin0 (hcin_eq ▸ List.getElem_mem _)) (fun u hu => hp0 u (List.mem_of_mem_take hu))
      (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))) (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hu))))
    have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
    have hyk_lt : (regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
    have hs1_t42 : regValue (t44.take 42) s1.basis = 977 * ((regValue yReg s.basis / 2 ^ (32 * k)) % 2 ^ 32) := by
      rw [regValue_take_eq t44 42 (by simp [t44]; omega) s1.basis, h1.2.2, yLimb_val yReg hy k hval.1, Nat.mod_eq_of_lt (by omega)]
    have hs1_cin : s1.basis cin0 = false := (h1.2.1 cin0 (fun hm => by
      have := hcnt_sp cin0; have p := List.count_pos_iff.mpr hm; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this p; omega)).trans (hp0 cin0 (hcin_eq ▸ List.getElem_mem _))
    have hs1_z : ∀ u ∈ zpad, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    have hs1_c : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega)).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    set s2 := run (foldWindowed false 0 42 g (t44.take 42) view zpad car cin0) m2 s1
    have h2 := foldWindowed_correct false 0 42 g (t44.take 42) view zpad car cin0 (by simp [t44]; omega) (by simp [zpad]; omega) hv (by omega) (by simp [car]; omega) hnd_f s1 m2 hs1_cin hs1_z hs1_c (by rwa [hs1_v])
      (by rw [hs1_v, hs1_t42]; simpa only [actionGood, ZMod.val_natCast_of_lt hv_lt] using hgood)
    have hm1_eq : s1 = run (mul977KeepN 32 (yLimb yReg k) t44 mHold (zpad.take 6) cin0) [] s :=
      run_meas_zero_irrel _ s m1 [] (mul977KeepN_counts 32 (yLimb yReg k) t44 mHold (zpad.take 6) cin0 (yLimb_len yReg hy k hval.1) (by simp [t44]; omega) (by simp [mHold]; omega) (by simp [zpad]; omega)).2
    set s3 := run (mul977UnkeepN 32 (yLimb yReg k) t44 mHold (zpad.take 6) cin0) m3 s2
    have h3 := mul977UnkeepN_roundtrip 32 (by decide) (yLimb yReg k) t44 mHold (zpad.take 6) cin0 (yLimb_len yReg hy k hval.1) (by simp [t44]; omega) (by simp [mHold]; omega) (by simp [zpad]; omega) hnd_mul s s2 m3
      (fun u hu => hp0 u (List.mem_of_mem_take hu)) (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      (fun u hu => by
        rw [← hm1_eq]; apply h2.2.1 u; intro hvm
        have := hcnt_sp u; have pv := List.count_pos_iff.mpr hvm
        simp only [List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | (((h' | h') | h') | h')
        · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega
        · have p' := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h')); simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr h'; simp only [List.count_append] at this; omega
        · have p' := List.count_pos_iff.mpr (List.mem_of_mem_take h'); simp only [List.count_append] at this; omega)
    have hs3_v : regValue view s3.basis = regValue view s2.basis := regValue_congr _ _ _ (fun u hu => h3.2.2.2 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
    refine ⟨h3.1.trans (h2.1.trans h1.1), fun u hu => ?_, fun u hu => ?_, by rw [hs3_v]; exact h2.2.2.1, ?_⟩
    · have hnv : u ∉ view := fun hm => hu (List.mem_append_left _ hm)
      have hnt : u ∉ t44 ++ mHold := fun hm => hu (List.mem_append_right _ (by
        rcases List.mem_append.mp hm with h' | h'
        · exact List.mem_of_mem_take h'
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h')))
      rw [h3.2.2.2 u hnt, h2.2.1 u hnv, h1.2.1 u hnt]
    · by_cases ht : u ∈ t44
      · exact h3.2.1 u ht
      · by_cases hh : u ∈ mHold
        · exact h3.2.2.1 u hh
        · have hwn : u ∉ t44 ++ mHold := by simp [ht, hh]
          have hnv : u ∉ view := fun hm => by
            have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
          rw [h3.2.2.2 u hwn, h2.2.1 u hnv, h1.2.1 u hwn, hp0 u hu]
    · rw [hs3_v, h2.2.2.2, hs1_v, hs1_t42]; simp only [actionFp, Bool.false_eq_true, ↓reduceIte, pow_zero, Nat.cast_one, mul_one]
  | const val off =>
    set tmp := pool.take 128
    set zpad := (pool.drop 128).take g
    set car := (pool.drop (128 + g)).take (127 + g)
    set cin0 := pool.getD (255 + 2 * g) 0
    have hcin_eq : cin0 = pool[255 + 2 * g]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hpool_sp : pool = tmp ++ zpad ++ car ++ [cin0] ++ pool.drop (256 + 2 * g) := by
      have ha := (List.take_append_drop 128 pool).symm
      have hb : pool.drop 128 = zpad ++ pool.drop (128 + g) := by simpa [zpad, List.drop_drop] using (List.take_append_drop g (pool.drop 128)).symm
      have hc : pool.drop (128 + g) = car ++ pool.drop (255 + 2 * g) := by
        simpa [car, List.drop_drop, show (128 + g) + (127 + g) = 255 + 2 * g by omega] using (List.take_append_drop (127 + g) (pool.drop (128 + g))).symm
      have hd : pool.drop (255 + 2 * g) = [cin0] ++ pool.drop (256 + 2 * g) := by
        have h := List.drop_eq_getElem_cons (l := pool) (i := 255 + 2 * g) (by omega)
        rw [← hcin_eq, show (255 + 2 * g) + 1 = 256 + 2 * g by omega] at h; exact h
      conv_lhs => rw [ha, hb, hc, hd]
      simp only [List.append_assoc]; rfl
    have hcnt_sp := List.nodup_iff_count.mp (hpool_sp ▸ hnd)
    have hnd_tmp : tmp.Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt_sp u; simp only [List.count_append] at this; omega
    have hnd_f : (cin0 :: (tmp ++ view ++ zpad ++ car)).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt_sp u; simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
    simp only [actionProg, actionVP, run_append]
    generalize mBits.take _ = m12; generalize mBits.drop _ = m3
    generalize m12.take _ = m1; generalize m12.drop _ = m2
    set s1 := run (xorConstBits tmp val) m1 s
    have h1 := xorConstBits_run tmp val hnd_tmp s m1
    have hs1_tmp : regValue tmp s1.basis = val := by
      rw [xorConstBits_set tmp val hnd_tmp s m1 (fun u hu => hp0 u (List.mem_of_mem_take hu)),
        show tmp.length = 128 by simp [tmp]; omega, Nat.mod_eq_of_lt hval.1]
    have hs1_v : regValue view s1.basis = regValue view s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
    have hs1_cin : s1.basis cin0 = false := (h1.2.1 cin0 (fun hm => by
      have := hcnt_sp cin0; have p2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)).trans (hp0 cin0 (hcin_eq ▸ List.getElem_mem _))
    have hs1_z : ∀ u ∈ zpad, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    have hs1_c : ∀ u ∈ car, s1.basis u = false := fun u hu => (h1.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega)).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
    set s2 := run (foldWindowed true off 128 g tmp view zpad car cin0) m2 s1
    have h2 := foldWindowed_correct true off 128 g tmp view zpad car cin0 (by simp [tmp]; omega) (by simp [zpad]; omega) hv hval.2 (by simp [car]; omega) hnd_f s1 m2
      hs1_cin hs1_z hs1_c (by rwa [hs1_v]) (by rw [hs1_v, hs1_tmp]; simpa only [actionGood, ZMod.val_natCast_of_lt hv_lt] using hgood)
    have hm1_eq : s1 = run (xorConstBits tmp val) [] s := run_meas_zero_irrel _ s m1 [] (xorConstBits_counts tmp val).2
    set s3 := run (xorConstBits tmp val) m3 s2
    have h3 := xorConstBits_run tmp val hnd_tmp s2 m3
    have h3_clr : ∀ u ∈ tmp, s3.basis u = false :=
      xorConstBits_clear tmp val hnd_tmp s s2 m3 (fun u hu => hp0 u (List.mem_of_mem_take hu))
        (fun u hu => by
          rw [← hm1_eq]; apply h2.2.1 u; intro hv_m
          have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hv_m; simp only [List.count_append] at this; omega)
    have hs3_v : regValue view s3.basis = regValue view s2.basis := regValue_congr _ _ _ (fun u hu => h3.2.1 u (fun hm => by
      have := hcnt_sp u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega))
    refine ⟨h3.1.trans (h2.1.trans h1.1), fun u hu => ?_, fun u hu => ?_, by rw [hs3_v]; exact h2.2.2.1, ?_⟩
    · have hwn_v : u ∉ view := fun hm => hu (List.mem_append_left _ hm)
      have hwn_t : u ∉ tmp := fun hm => hu (List.mem_append_right _ (List.mem_of_mem_take hm))
      rw [h3.2.1 u hwn_t, h2.2.1 u hwn_v, h1.2.1 u hwn_t]
    · by_cases ht : u ∈ tmp
      · exact h3_clr u ht
      · have hwn_v : u ∉ view := fun hm => by
          have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this; omega
        rw [h3.2.1 u ht, h2.2.1 u hwn_v, h1.2.1 u ht, hp0 u hu]
    · rw [hs3_v, h2.2.2.2, hs1_v, hs1_tmp]; simp only [actionFp, ↓reduceIte, one_mul]
  | redcFwd =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16Fwd_correct g hg view pool hv (by omega) hval hnd_vp s mBits hv_lt
      (by simpa only [actionGood, ZMod.val_natCast_of_lt hv_lt] using hgood) hp0
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    have hfp : (2 ^ 16 : ECDSAAdd.Fp) * ((regValue (lifoFwdState (view, pool)).1 (run (redc16Fwd g view pool) mBits s).basis : Nat) : ECDSAAdd.Fp) =
        ((regValue view s.basis : Nat) : ECDSAAdd.Fp) := by
      have hd := Nat.div_add_mod (2 ^ 16 * regValue (lifoFwdState (view, pool)).1 (run (redc16Fwd g view pool) mBits s).basis) ECDSAAdd.p
      have h1 := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hd
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, zero_mul, zero_add] at h1
      rw [h.2.2.2.2] at h1; exact h1.symm
    have h2 := congrArg (fun z => inv2Pow16Fp * z) hfp
    dsimp only at h2
    rw [← mul_assoc, inv2Pow16Fp_mul, one_mul] at h2
    exact h2
  | redcInv =>
    have hnd_vp : (view ++ pool).Nodup := by apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_append] at this ⊢; omega
    have h := redc16Inv_correct g hg view pool hv (by omega) hval hnd_vp s mBits hv_lt
      (by simpa only [actionGood, ZMod.val_natCast_of_lt hv_lt] using hgood) hp0
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    simp only [actionProg, actionVP, actionFp]
    rw [h.2.2.2.2]
    have hd := Nat.div_add_mod (2 ^ 16 * regValue view s.basis) ECDSAAdd.p
    have hc := congrArg (fun n : Nat => (n : ECDSAAdd.Fp)) hd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, zero_mul, zero_add] at hc
    exact hc

/-- Sequential execution of a `List SqcAction` threading the LIFO `(view, pool)` pair! -/
def runActionsProg (g : Nat) (yReg : List Wire) : List Wire × List Wire → List SqcAction → Program
  | _, [] => []
  | vp, a :: rest =>
    actionProg g yReg vp.1 vp.2 a ++ runActionsProg g yReg (actionVP vp a) rest

def listActionVP : List Wire × List Wire → List SqcAction → List Wire × List Wire
  | vp, [] => vp
  | vp, a :: rest => listActionVP (actionVP vp a) rest

def listActionFp (Yval : Nat) : ECDSAAdd.Fp → List SqcAction → ECDSAAdd.Fp
  | v, [] => v
  | v, a :: rest => listActionFp Yval (actionFp Yval v a) rest

def listActionGood (g Yval : Nat) : ECDSAAdd.Fp → List SqcAction → Prop
  | _, [] => True
  | v, a :: rest => actionGood g Yval v a ∧ listActionGood g Yval (actionFp Yval v a) rest

def listActionTof (g : Nat) : List SqcAction → Nat
  | [] => 0
  | a :: rest => actionTof g a + listActionTof g rest

def listActionSlots (g : Nat) : List SqcAction → Nat
  | [] => 0
  | a :: rest => actionSlots g a + listActionSlots g rest

def listActionBadMult : List SqcAction → Nat
  | [] => 0
  | a :: rest => actionBadMult a + listActionBadMult rest

def listActionB2Units : List SqcAction → Nat
  | [] => 0
  | a :: rest => actionB2Units a + listActionB2Units rest

theorem actionVP_preserves (yReg view pool : List Wire) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) (a : SqcAction) :
    let vp1 := actionVP (view, pool) a
    vp1.1.length = 256 ∧ vp1.2.length = pool.length ∧ (yReg ++ vp1.1 ++ vp1.2).Nodup ∧
    (∀ u, u ∈ vp1.1 ++ vp1.2 ↔ u ∈ view ++ pool) := by
  have hcnt := List.nodup_iff_count.mp hnd
  cases a <;> try exact ⟨hv, rfl, hnd, fun _ => Iff.rfl⟩
  · have hlen := lifoFwd_lengths view pool hv (by omega)
    have hnd' : (yReg ++ (lifoFwdState (view, pool)).1 ++ (lifoFwdState (view, pool)).2).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      conv at hu => lhs; rw [(List.take_append_drop 16 view).symm, (List.take_append_drop 16 pool).symm]
      simp only [lifoFwdState, List.count_append] at hu ⊢; omega
    refine ⟨hlen.1, hlen.2, hnd', fun u => ?_⟩
    have hv_m : u ∈ view ↔ u ∈ view.take 16 ∨ u ∈ view.drop 16 := by 
      conv_lhs => rw [← List.take_append_drop 16 view]
      exact List.mem_append
    have hp_m : u ∈ pool ↔ u ∈ pool.take 16 ∨ u ∈ pool.drop 16 := by 
      conv_lhs => rw [← List.take_append_drop 16 pool]
      exact List.mem_append
    dsimp only [actionVP, lifoFwdState]; simp only [List.mem_append, hv_m, hp_m]; tauto
  · have hlen := lifoInv_lengths view pool hv (by omega)
    have hnd' : (yReg ++ (lifoInvState (view, pool)).1 ++ (lifoInvState (view, pool)).2).Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
      conv at hu => lhs; rw [(List.take_append_drop 240 view).symm, (List.take_append_drop (pool.length - 16) pool).symm]
      simp only [lifoInvState, List.count_append] at hu ⊢; omega
    refine ⟨hlen.1, hlen.2, hnd', fun u => ?_⟩
    have hv_m : u ∈ view ↔ u ∈ view.take 240 ∨ u ∈ view.drop 240 := by 
      conv_lhs => rw [← List.take_append_drop 240 view]
      exact List.mem_append
    have hp_m : u ∈ pool ↔ u ∈ pool.take (pool.length - 16) ∨ u ∈ pool.drop (pool.length - 16) := by 
      conv_lhs => rw [← List.take_append_drop (pool.length - 16) pool]
      exact List.mem_append
    dsimp only [actionVP, lifoInvState]; simp only [List.mem_append, hv_m, hp_m]; tauto

theorem runActions_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcAction) (vp : List Wire × List Wire),
      vp.1.length = 256 → 786 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValid g a) →
      toffoliCount (runActionsProg g yReg vp acts) = listActionTof g acts ∧
      measurementCount (runActionsProg g yReg vp acts) = listActionTof g acts := by
  intro acts; induction acts with
  | nil => intro _ _ _ _ _; simp [runActionsProg, listActionTof, toffoliCount, measurementCount]
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval
    have h1 := actionProg_counts g hg hg27 yReg view pool hy hv hp a (hval a List.mem_cons_self)
    have hpr := actionVP_preserves yReg view pool hv hp hnd a
    have h2 := ih (actionVP (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
    simp only [runActionsProg, listActionTof, toffoliCount_append, measurementCount_append, h1.1, h1.2, h2.1, h2.2]
    exact ⟨trivial, trivial⟩

theorem runActions_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcAction) (vp : List Wire × List Wire),
      vp.1.length = 256 → 786 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValid g a) →
      ECDSAAdd.wires (runActionsProg g yReg vp acts) ⊆ (yReg ++ vp.1 ++ vp.2).toFinset ∧
      GatePhysical (runActionsProg g yReg vp acts) ∧
      gateSlots (runActionsProg g yReg vp acts) ≤ listActionSlots g acts := by
  intro acts; induction acts with
  | nil =>
    intro _ _ _ _ _
    exact ⟨fun _ hw => by simp [runActionsProg, ECDSAAdd.wires] at hw,
      by simp [runActionsProg, GatePhysical], by simp [runActionsProg, listActionSlots, gateSlots]⟩
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval
    have h1 := actionProg_props g hg hg27 yReg view pool hy hv hp hnd a (hval a List.mem_cons_self)
    have hpr := actionVP_preserves yReg view pool hv hp hnd a
    have h2 := ih (actionVP (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
    simp only [runActionsProg, listActionSlots, wires_append, gatePhysical_append, gateSlots_append]
    refine ⟨Finset.union_subset h1.1 (fun u hu => ?_), ⟨h1.2.1, h2.2.1⟩, by omega⟩
    have hm := List.mem_toFinset.mp (h2.1 hu)
    simp only [List.mem_toFinset, List.mem_append] at hm ⊢
    rcases hm with (hy' | hv') | hp'
    · exact Or.inl (Or.inl hy')
    · have := (hpr.2.2.2 u).mp (List.mem_append_left _ hv'); rcases List.mem_append.mp this with h' | h' <;> tauto
    · have := (hpr.2.2.2 u).mp (List.mem_append_right _ hp'); rcases List.mem_append.mp this with h' | h' <;> tauto

theorem runActions_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) (yReg : List Wire) (hy : yReg.length = 256) :
    ∀ (acts : List SqcAction) (vp : List Wire × List Wire),
      vp.1.length = 256 → 786 ≤ vp.2.length → (yReg ++ vp.1 ++ vp.2).Nodup →
      (∀ a ∈ acts, actionValid g a) →
      ∀ (s : State) (mBits : List Bool),
        (∀ u ∈ vp.2, s.basis u = false) →
        regValue vp.1 s.basis < ECDSAAdd.p →
        listActionGood g (regValue yReg s.basis) ((regValue vp.1 s.basis : Nat) : ECDSAAdd.Fp) acts →
        let out := run (runActionsProg g yReg vp acts) mBits s
        let vpEnd := listActionVP vp acts
        out.phase = s.phase ∧
        (∀ u, u ∉ vp.1 ++ vp.2 → out.basis u = s.basis u) ∧
        (∀ u ∈ vpEnd.2, out.basis u = false) ∧
        regValue vpEnd.1 out.basis < ECDSAAdd.p ∧
        ((regValue vpEnd.1 out.basis : Nat) : ECDSAAdd.Fp) =
          listActionFp (regValue yReg s.basis) ((regValue vp.1 s.basis : Nat) : ECDSAAdd.Fp) acts := by
  intro acts; induction acts with
  | nil => intro ⟨view, pool⟩ _ _ _ _ s _ hp0 hlt _; exact ⟨rfl, fun _ _ => rfl, hp0, hlt, rfl⟩
  | cons a rest ih =>
    intro ⟨view, pool⟩ hv hp hnd hval s mBits hp0 hlt hgood
    simp only [runActionsProg, listActionVP, listActionFp, run_append]
    generalize mBits.take _ = m1; generalize mBits.drop _ = m2
    set s1 := run (actionProg g yReg view pool a) m1 s
    have h1 := actionProg_correct g hg hg27 yReg view pool hy hv hp hnd a (hval a List.mem_cons_self) s m1 hp0 hlt hgood.1
    have hpr := actionVP_preserves yReg view pool hv hp hnd a
    have hcnt := List.nodup_iff_count.mp hnd
    have hs1_y : regValue yReg s1.basis = regValue yReg s.basis := regValue_congr _ _ _ (fun u hu => h1.2.1 u (fun hm => by
      have := hcnt u; have p1 := List.count_pos_iff.mpr hu; have p2 := List.count_pos_iff.mpr hm; simp only [List.count_append] at this p2; omega))
    have h2 := ih (actionVP (view, pool) a) hpr.1 (by rw [hpr.2.1]; exact hp) hpr.2.2.1 (fun b hb => hval b (List.mem_cons_of_mem _ hb))
      s1 m2 h1.2.2.1 h1.2.2.2.1 (by rw [hs1_y, h1.2.2.2.2]; exact hgood.2)
    refine ⟨h2.1.trans h1.1, fun u hu => ?_, h2.2.2.1, h2.2.2.2.1, ?_⟩
    · have hu1 : u ∉ (actionVP (view, pool) a).1 ++ (actionVP (view, pool) a).2 := fun hm => hu ((hpr.2.2.2 u).mp hm)
      exact (h2.2.1 u hu1).trans (h1.2.1 u hu)
    · rw [h2.2.2.2.2, hs1_y, h1.2.2.2.2]

theorem runActions_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) :
    ∀ acts : List SqcAction, (∀ a ∈ acts, actionValid g a) →
      (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ listActionGood g Yval v acts)).card ≤
        listActionBadMult acts * 2 ^ (256 - g) + listActionB2Units acts * 2 ^ 221 := by
  intro acts; induction acts with
  | nil => intro _; simp [listActionGood, listActionBadMult, listActionB2Units]
  | cons a rest ih =>
    intro hval
    let B1 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ actionGood g Yval v a)
    let B2 := Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ listActionGood g Yval (actionFp Yval v a) rest)
    have hsub : Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ listActionGood g Yval v (a :: rest)) ⊆ B1 ∪ B2 := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, listActionGood, not_and_or] at hv ⊢
      exact hv
    have hB1 := action_bad_card g Yval hg hg27 a (hval a List.mem_cons_self)
    have hB2 : B2.card ≤ listActionBadMult rest * 2 ^ (256 - g) + listActionB2Units rest * 2 ^ 221 := by
      let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun v => actionFp Yval v a
      have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun u _ v _ heq => actionFp_inj Yval a heq
      have hmaps : Set.MapsTo f (B2 : Set ECDSAAdd.Fp)
          (Finset.univ.filter (fun y : ECDSAAdd.Fp => ¬ listActionGood g Yval y rest) : Set ECDSAAdd.Fp) := fun x hx => by
        simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, B2, f] using hx
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (ih (fun b hb => hval b (List.mem_cons_of_mem _ hb)))
    have htot := ((Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)).trans (Nat.add_le_add hB1 hB2)
    simp only [listActionBadMult, listActionB2Units, Nat.add_mul]
    omega

theorem listActionVP_append (vp : List Wire × List Wire) (xs ys : List SqcAction) :
    listActionVP vp (xs ++ ys) = listActionVP (listActionVP vp xs) ys := by
  induction xs generalizing vp with
  | nil => rfl
  | cons a rest ih => exact ih (actionVP vp a)

theorem listActionFp_append (Yval : Nat) (v : ECDSAAdd.Fp) (xs ys : List SqcAction) :
    listActionFp Yval v (xs ++ ys) = listActionFp Yval (listActionFp Yval v xs) ys := by
  induction xs generalizing v with
  | nil => rfl
  | cons a rest ih => exact ih (actionFp Yval v a)

-- ============================================================================
-- EXACT 8-FRAME (14-REDC) NO-RECOMPUTE WRAP-FOLD `secp256k1` `SQC_STRK` SCHEDULE
-- ============================================================================

def secpCPtriLo : Nat := secpCPtri % 2 ^ 128
def secpCPtriHi : Nat := secpCPtri / 2 ^ 128

theorem secpCPtriLo_lt : secpCPtriLo < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos 128)
theorem secpCPtriHi_lt : secpCPtriHi < 2 ^ 128 := by
  have hlt : secpCPtri < 2 ^ 256 := secpCPtri_lt.trans (by norm_num [ECDSAAdd.p])
  exact Nat.div_lt_of_lt_mul (by omega)
theorem secpCPtri_split : secpCPtriLo + 2 ^ 128 * secpCPtriHi = secpCPtri := by
  unfold secpCPtriLo secpCPtriHi; have := Nat.div_add_mod secpCPtri (2 ^ 128); omega

def frame0 : List SqcAction := [
  .leaf1Wrap 0 [(0, false), (32, true), (64, true), (96, false), (128, true), (160, false)] true,
  .ySlice true 0 1 0,
  .const secpCPtriLo 0
]
def frame1 : List SqcAction := [
  .leaf1Wrap 1 [(0, true), (32, false), (64, false), (96, true), (128, false), (160, true)] false,
  .leaf2 0 1 [(0, false), (64, true), (128, true)] (some false),
  .ySlice false 0 1 0,
  .ySlice false 2 2 64
]
def frame2 : List SqcAction := [
  .leaf1Wrap 2 [(0, true), (32, false), (64, false), (96, true), (128, false), (160, true)] false,
  .leaf2 0 2 [(0, false), (32, true), (128, true), (160, false)] none,
  .ySlice false 0 2 0,
  .ySlice false 3 1 96
]
def frame3 : List SqcAction := [
  .leaf1Wrap 3 [(0, false), (32, true), (64, true), (96, false), (128, true), (160, false)] true,
  .leaf2 2 3 [(0, true), (64, false), (128, false)] (some true),
  .leaf2 1 3 [(0, true), (32, false), (128, false), (160, true)] none,
  .leafSeq 0 [2, 1, 3] 34 [(0, false), (128, true)],
  .ySlice false 0 3 0
]
def frame4 : List SqcAction := [
  .leaf1Wrap 4 [(0, true), (32, false), (64, false), (96, true), (128, false), (160, true)] false,
  .leaf2 0 4 [(0, false), (32, true), (64, true), (96, false)] none,
  .ySlice false 0 4 0,
  .const secpCPtriHi 0
]
def frame5 : List SqcAction := [
  .leaf1Wrap 5 [(0, false), (32, true), (64, true), (96, false), (128, true), (160, false)] true,
  .leaf2 4 5 [(0, true), (64, false), (128, false)] (some true),
  .leaf2 1 5 [(0, true), (32, false), (64, false), (96, true)] none,
  .leafSeq 0 [4, 1, 5] 34 [(0, false), (64, true)],
  .ySlice false 4 4 0,
  .ySlice false 0 4 0
]
def frame6 : List SqcAction := [
  .leaf1Wrap 6 [(0, false), (32, true), (64, true), (96, false), (128, true), (160, false)] true,
  .leaf2 4 6 [(0, true), (32, false), (128, false), (160, true)] none,
  .leaf2 2 6 [(0, true), (32, false), (64, false), (96, true)] none,
  .leafSeq 0 [4, 2, 6] 34 [(0, false), (32, true)],
  .ySlice false 4 4 0,
  .ySlice false 0 4 0
]
def frame7 : List SqcAction := [
  .leaf1Wrap 7 [(0, true), (32, false), (64, false), (96, true), (128, false), (160, true)] false,
  .leaf2 6 7 [(0, false), (64, true), (128, true)] (some false),
  .leaf2 5 7 [(0, false), (32, true), (128, true), (160, false)] none,
  .leafSeq 4 [6, 5, 7] 34 [(0, true), (128, false)],
  .leaf2 3 7 [(0, false), (32, true), (64, true), (96, false)] none,
  .leafSeq 2 [6, 3, 7] 34 [(0, true), (64, false)],
  .leafSeq 1 [5, 3, 7] 34 [(0, true), (32, false)],
  .leafSeq 0 [4, 2, 6, 1, 5, 3, 7] 35 [(0, false)],
  .ySlice false 0 7 0,
  .ySlice false 0 6 32,
  .ySlice false 4 4 0,
  .ySlice false 5 3 64,
  .ySlice false 4 1 64,
  .ySlice false 6 2 128,
  .ySlice false 4 2 96,
  .ySlice false 7 1 192,
  .yWrapSub 6,
  .ySlice false 7 1 32,
  .yMul977Sub 7
]

def secpSqcSchedule : List SqcAction :=
  frame0 ++ [.redcFwd, .redcFwd] ++
  frame1 ++ [.redcFwd, .redcFwd] ++
  frame2 ++ [.redcFwd, .redcFwd] ++
  frame3 ++ [.redcFwd, .redcFwd] ++
  frame4 ++ [.redcFwd, .redcFwd] ++
  frame5 ++ [.redcFwd, .redcFwd] ++
  frame6 ++ [.redcFwd, .redcFwd] ++
  frame7 ++ List.replicate 14 .redcInv

theorem secpSqcSchedule_valid (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) :
    ∀ a ∈ secpSqcSchedule, actionValid g a := by
  have h128 : 0 + 128 + g ≤ 256 := by omega
  intro a ha
  simp only [secpSqcSchedule, frame0, frame1, frame2, frame3, frame4, frame5, frame6, frame7,
    List.replicate, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [actionValid, List.mem_cons, List.not_mem_nil, or_false, List.length_cons, List.length_nil]
      try exact (by omega)
      try exact ⟨secpCPtriLo_lt, h128⟩
      try exact ⟨secpCPtriHi_lt, h128⟩
      try exact ⟨by omega, by omega⟩
      try exact ⟨by omega, by omega, by omega⟩
      try refine ⟨by omega, fun p hp => ?_⟩
      try refine ⟨by omega, by omega, by omega, fun p hp => ?_⟩
      try refine ⟨by omega, by omega, by omega, fun i hi => by rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega, by decide, fun p hp => ?_⟩
      all_goals
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem secpSqcSchedule_tof (g : Nat) (hg : 6 ≤ g) :
    listActionTof g secpSqcSchedule = 30660 + 197 * g := by
  simp only [secpSqcSchedule, frame0, frame1, frame2, frame3, frame4, frame5, frame6, frame7,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionTof, actionTof, List.length_cons, List.length_nil]
  omega

theorem secpSqcSchedule_slots (g : Nat) (hg27 : g ≤ 27) :
    listActionSlots g secpSqcSchedule ≤ 2600000 := by
  simp only [secpSqcSchedule, frame0, frame1, frame2, frame3, frame4, frame5, frame6, frame7,
    List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionSlots, actionSlots, List.length_cons, List.length_nil]
  omega

theorem secpSqcSchedule_badMult : listActionBadMult secpSqcSchedule = 197 := by decide
theorem secpSqcSchedule_b2Units : listActionB2Units secpSqcSchedule ≤ 256 := by decide

theorem secpSqcSchedule_vp (view pool : List Wire) (hv : view.length = 256) (hp : 16 ≤ pool.length) :
    listActionVP (view, pool) secpSqcSchedule = (view, pool) := by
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
  have h14 : listActionVP (view, pool) secpSqcSchedule = lifoInvState^[14] (lifoFwdState^[14] (view, pool)) := by
    simp only [secpSqcSchedule, frame0, frame1, frame2, frame3, frame4, frame5, frame6, frame7,
      List.replicate, List.append_assoc, List.cons_append, List.nil_append, listActionVP, actionVP,
      Function.iterate_succ_apply, Function.iterate_zero, id_eq]
  rw [h14, hiter 14 (view, pool) hv hp]

/-- Abstract polynomial cancellation theorem over `ECDSAAdd.Fp` (`ring` in `< 0.5s`!). -/
private theorem secp_poly_identity
    (B y0 y1 y2 y3 y4 y5 y6 y7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17
      p18 p19 p20 p21 p22 p23 p24 p25 p26 D0 D1 : ECDSAAdd.Fp) :
    let Ylo := y0 + B * y1 + B ^ 2 * y2 + B ^ 3 * y3
    let Yhi := y4 + B * y5 + B ^ 2 * y6 + B ^ 3 * y7
    let Y := Ylo + B ^ 4 * Yhi
    let f0 := ((-1) * 1 * p0 + 1 * B * p0 + 1 * B ^ 2 * p0 + (-1) * B ^ 3 * p0 + 1 * B ^ 4 * p0 + (-1) * B ^ 5 * p0 + (B ^ 7 - B ^ 6) * p0) + y0 + D0
    let f1 := (1 * 1 * p1 + (-1) * B * p1 + (-1) * B ^ 2 * p1 + 1 * B ^ 3 * p1 + (-1) * B ^ 4 * p1 + 1 * B ^ 5 * p1 - (B ^ 7 - B ^ 6) * p1) + ((-1) * 1 * p2 + 1 * B ^ 2 * p2 + 1 * B ^ 4 * p2 - B ^ 6 * p2) + (-y0 - B ^ 2 * (y2 + B * y3))
    let f2 := (1 * 1 * p3 + (-1) * B * p3 + (-1) * B ^ 2 * p3 + 1 * B ^ 3 * p3 + (-1) * B ^ 4 * p3 + 1 * B ^ 5 * p3 - (B ^ 7 - B ^ 6) * p3) + ((-1) * 1 * p6 + 1 * B * p6 + 1 * B ^ 4 * p6 + (-1) * B ^ 5 * p6) + (-(y0 + B * y1) - B ^ 3 * y3)
    let f3 := ((-1) * 1 * p4 + 1 * B * p4 + 1 * B ^ 2 * p4 + (-1) * B ^ 3 * p4 + 1 * B ^ 4 * p4 + (-1) * B ^ 5 * p4 + (B ^ 7 - B ^ 6) * p4) + (1 * 1 * p5 + (-1) * B ^ 2 * p5 + (-1) * B ^ 4 * p5 + B ^ 6 * p5) + (1 * 1 * p7 + (-1) * B * p7 + (-1) * B ^ 4 * p7 + 1 * B ^ 5 * p7) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8) + (-(y0 + B * y1 + B ^ 2 * y2))
    let f4 := (1 * 1 * p9 + (-1) * B * p9 + (-1) * B ^ 2 * p9 + 1 * B ^ 3 * p9 + (-1) * B ^ 4 * p9 + 1 * B ^ 5 * p9 - (B ^ 7 - B ^ 6) * p9) + ((-1) * 1 * p18 + 1 * B * p18 + 1 * B ^ 2 * p18 + (-1) * B ^ 3 * p18) + (-Ylo) + D1
    let f5 := ((-1) * 1 * p10 + 1 * B * p10 + 1 * B ^ 2 * p10 + (-1) * B ^ 3 * p10 + 1 * B ^ 4 * p10 + (-1) * B ^ 5 * p10 + (B ^ 7 - B ^ 6) * p10) + (1 * 1 * p11 + (-1) * B ^ 2 * p11 + (-1) * B ^ 4 * p11 + B ^ 6 * p11) + (1 * 1 * p19 + (-1) * B * p19 + (-1) * B ^ 2 * p19 + 1 * B ^ 3 * p19) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20) + (-Yhi) + (-Ylo)
    let f6 := ((-1) * 1 * p12 + 1 * B * p12 + 1 * B ^ 2 * p12 + (-1) * B ^ 3 * p12 + 1 * B ^ 4 * p12 + (-1) * B ^ 5 * p12 + (B ^ 7 - B ^ 6) * p12) + (1 * 1 * p15 + (-1) * B * p15 + (-1) * B ^ 4 * p15 + 1 * B ^ 5 * p15) + (1 * 1 * p21 + (-1) * B * p21 + (-1) * B ^ 2 * p21 + 1 * B ^ 3 * p21) + ((-1) * 1 * p24 + 1 * B * p24) + (-Yhi) + (-Ylo)
    let f7 := (1 * 1 * p13 + (-1) * B * p13 + (-1) * B ^ 2 * p13 + 1 * B ^ 3 * p13 + (-1) * B ^ 4 * p13 + 1 * B ^ 5 * p13 - (B ^ 7 - B ^ 6) * p13) + ((-1) * 1 * p14 + 1 * B ^ 2 * p14 + 1 * B ^ 4 * p14 - B ^ 6 * p14) + ((-1) * 1 * p16 + 1 * B * p16 + 1 * B ^ 4 * p16 + (-1) * B ^ 5 * p16) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) + ((-1) * 1 * p22 + 1 * B * p22 + 1 * B ^ 2 * p22 + (-1) * B ^ 3 * p22) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) + ((-1) * 1 * p26) + (-Ylo - B * Ylo - Yhi - B ^ 2 * (y5 + B * y6 + B ^ 2 * y7) - B ^ 2 * y4 - B ^ 4 * (y6 + B * y7) - B ^ 3 * (y4 + B * y5) - B ^ 6 * y7 - B ^ 4 * (y4 + B * y5 + B ^ 2 * y6) - B ^ 5 * (y4 + B * y5) - B ^ 7 * y6 - B ^ 8 * y7)
    let kLo := (1 - B ^ 2) * ((1 - B) * p0 + (B * B - B) * p1 + B * p2) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p3 + (B * B - B) * p4 + B * p5) + B ^ 2 * ((1 - B) * p6 + (B * B - B) * p7 + B * p8)
    let kHi := (1 - B ^ 2) * ((1 - B) * p9 + (B * B - B) * p10 + B * p11) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p12 + (B * B - B) * p13 + B * p14) + B ^ 2 * ((1 - B) * p15 + (B * B - B) * p16 + B * p17)
    let kMd := (1 - B ^ 2) * ((1 - B) * p18 + (B * B - B) * p19 + B * p20) + (B ^ 2 * B ^ 2 - B ^ 2) * ((1 - B) * p21 + (B * B - B) * p22 + B * p23) + B ^ 2 * ((1 - B) * p24 + (B * B - B) * p25 + B * p26)
    let k2 := (1 - B ^ 4) * kLo + (B ^ 4 * B ^ 4 - B ^ 4) * kHi + B ^ 4 * kMd
    let diag := y0 + B ^ 2 * (y1 + B ^ 2 * (y2 + B ^ 2 * (y3 + B ^ 2 * (y4 + B ^ 2 * (y5 + B ^ 2 * (y6 + B ^ 2 * y7))))))
    let geom := 1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B * (1 + B))))))
    f0 + B * f1 + B ^ 2 * f2 + B ^ 3 * f3 + B ^ 4 * f4 + B ^ 5 * f5 + B ^ 6 * f6 + B ^ 7 * f7 =
      -k2 + diag - B * geom * Y + (D0 + B ^ 4 * D1) := by
  dsimp only; ring

theorem secpSqcSchedule_fp (Yval : Nat) (hY : Yval < 2 ^ 256) (v0 : ECDSAAdd.Fp) :
    listActionFp Yval v0 secpSqcSchedule = v0 - (Yval : ECDSAAdd.Fp) * (Yval : ECDSAAdd.Fp) := by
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
      (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp) + B ^ 3 * (y 3 : ECDSAAdd.Fp) := by
    simpa using hyslice4 0
  have hYhi : (((Yval / 2 ^ 128) % 2 ^ 128 : Nat) : ECDSAAdd.Fp) =
      (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp) + B ^ 3 * (y 7 : ECDSAAdd.Fp) := by
    simpa using hyslice4 4
  have hY_full : (Yval : ECDSAAdd.Fp) =
      ((Yval % 2 ^ 128 : Nat) : ECDSAAdd.Fp) + B ^ 4 * (((Yval / 2 ^ 128) % 2 ^ 128 : Nat) : ECDSAAdd.Fp) := by
    have hnat : Yval = Yval % 2 ^ 128 + 2 ^ 128 * ((Yval / 2 ^ 128) % 2 ^ 128) := by
      have h1 := Nat.div_add_mod Yval (2 ^ 128)
      have hlt' : Yval / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by omega)
      rw [Nat.mod_eq_of_lt hlt']; omega
    conv_lhs => rw [hnat]
    simp only [Nat.cast_add, Nat.cast_mul, h128_eq]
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
      rw [hd1] at h1; rw [hd2] at h2; rw [hd3] at h3; rw [hd4] at h4; rw [hd5] at h5; rw [hd6] at h6; rw [hd7, htop] at h7
      omega
    exact_mod_cast hnat.symm
  have hkar := ptri_karatsuba_universal (2 ^ 32) 3 32
    [(y 0 : Int), (y 1 : Int), (y 2 : Int), (y 3 : Int), (y 4 : Int), (y 5 : Int), (y 6 : Int), (y 7 : Int)] rfl
  rw [hY_eval] at hkar
  have hkar_fp := congrArg (fun z : Int => (z : ECDSAAdd.Fp)) hkar
  have hD_fp : ((secpCPtriLo : Nat) : ECDSAAdd.Fp) + B ^ 4 * ((secpCPtriHi : Nat) : ECDSAAdd.Fp) =
      ((k2PtriGenConst (2 ^ 32) 3 32 : Int) : ECDSAAdd.Fp) := by
    rw [← secpCPtri_cast, ← secpCPtri_split, Nat.cast_add, Nat.cast_mul, h128_eq]
  have h2_16_sq : (2 ^ 16 : ECDSAAdd.Fp) * (2 ^ 16 : ECDSAAdd.Fp) = B := by
    have hnat : (2 ^ 32 : Nat) = 2 ^ 16 * 2 ^ 16 := by rw [← pow_add]
    rw [show B = ((2 ^ 32 : Nat) : ECDSAAdd.Fp) from rfl, hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hredc2 : ∀ x : ECDSAAdd.Fp, listActionFp Yval x [.redcFwd, .redcFwd] = invB * x := fun x => by
    simp only [listActionFp, actionFp, invB, mul_assoc]
  have hredc14 : ∀ x : ECDSAAdd.Fp, listActionFp Yval x (List.replicate 14 .redcInv) = B ^ 7 * x := fun x => by
    simp only [List.replicate, listActionFp, actionFp]
    rw [← h2_16_sq]; ring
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
  set D0 : ECDSAAdd.Fp := ((secpCPtriLo : Nat) : ECDSAAdd.Fp)
  set D1 : ECDSAAdd.Fp := ((secpCPtriHi : Nat) : ECDSAAdd.Fp)
  have hsum4 : ∀ a b c d : Nat, ((limbSumVal Yval [a, b, c, d] : Int)) = (y a : Int) + (y b : Int) + ((y c : Int) + (y d : Int)) := fun a b c d => by
    simp only [limbSumVal, y]; push_cast; ring
  have hsum8 : ((limbSumVal Yval [0, 4, 2, 6, 1, 5, 3, 7] : Int)) =
      (y 0 : Int) + (y 4 : Int) + ((y 2 : Int) + (y 6 : Int)) + ((y 1 : Int) + (y 5 : Int) + ((y 3 : Int) + (y 7 : Int))) := by
    simp only [limbSumVal, y]; push_cast; ring
  have hys01 : ((Yval % 2 ^ 32 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) := by simp [y]
  have hys02 : ((Yval % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) := by simpa using hyslice2 0
  have hys22 : (((Yval / 2 ^ 64) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp) := by simpa using hyslice2 2
  have hys03 : ((Yval % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp) := by simpa using hyslice3 0
  have hys53 : (((Yval / 2 ^ 160) % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 5 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp) + B ^ 2 * (y 7 : ECDSAAdd.Fp) := by simpa using hyslice3 5
  have hys62 : (((Yval / 2 ^ 192) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp) := by simpa using hyslice2 6
  have hys42 : (((Yval / 2 ^ 128) % 2 ^ 64 : Nat) : ECDSAAdd.Fp) = (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) := by simpa using hyslice2 4
  have hys43 : (((Yval / 2 ^ 128) % 2 ^ 96 : Nat) : ECDSAAdd.Fp) = (y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp) := by simpa using hyslice3 4
  have hys06 : ((Yval % 2 ^ 192 : Nat) : ECDSAAdd.Fp) = Ylo + B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) := by
    have hnat : Yval % 2 ^ 192 = Yval % 2 ^ 128 + 2 ^ 128 * ((Yval / 2 ^ 128) % 2 ^ 64) := by
      have hd1 := Nat.div_add_mod Yval (2 ^ 128)
      have hd2 := Nat.div_add_mod (Yval / 2 ^ 128) (2 ^ 64)
      have hd3 := Nat.div_add_mod Yval (2 ^ 192)
      have hdiv : (Yval / 2 ^ 128) / 2 ^ 64 = Yval / 2 ^ 192 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hdiv] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, hYlo, hys42, h128_eq]
  have hys07 : ((Yval % 2 ^ 224 : Nat) : ECDSAAdd.Fp) = Ylo + B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp)) := by
    have hnat : Yval % 2 ^ 224 = Yval % 2 ^ 128 + 2 ^ 128 * ((Yval / 2 ^ 128) % 2 ^ 96) := by
      have hd1 := Nat.div_add_mod Yval (2 ^ 128)
      have hd2 := Nat.div_add_mod (Yval / 2 ^ 128) (2 ^ 96)
      have hd3 := Nat.div_add_mod Yval (2 ^ 224)
      have hdiv : (Yval / 2 ^ 128) / 2 ^ 96 = Yval / 2 ^ 224 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [hdiv] at hd2; omega
    rw [hnat, Nat.cast_add, Nat.cast_mul, hYlo, hys43, h128_eq]
  have hls_fp0 : ∀ x, listActionFp Yval x frame0 =
      x + (((-1) * 1 * p0 + 1 * B * p0 + 1 * B ^ 2 * p0 + (-1) * B ^ 3 * p0 + 1 * B ^ 4 * p0 + (-1) * B ^ 5 * p0 + (B ^ 7 - B ^ 6) * p0) + (y 0 : ECDSAAdd.Fp) + D0) := fun x => by
    simp only [frame0, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys01]
    have hy0 : ((Yval % 2 ^ 32 : Nat) : Int) = (y 0 : Int) := by simp [y]
    rw [hy0]; change _ = _; ring
  have hls_fp1 : ∀ x, listActionFp Yval x frame1 =
      x + ((1 * 1 * p1 + (-1) * B * p1 + (-1) * B ^ 2 * p1 + 1 * B ^ 3 * p1 + (-1) * B ^ 4 * p1 + 1 * B ^ 5 * p1 - (B ^ 7 - B ^ 6) * p1) + ((-1) * 1 * p2 + 1 * B ^ 2 * p2 + 1 * B ^ 4 * p2 - B ^ 6 * p2) + (-(y 0 : ECDSAAdd.Fp) - B ^ 2 * ((y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp)))) := fun x => by
    simp only [frame1, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys01, hys22]
    have h2' : (((Yval % 2 ^ 32 + (Yval / 2 ^ 32) % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 1 : Int) := by simp [y]
    rw [h2']; change _ = _; ring
  have hls_fp2 : ∀ x, listActionFp Yval x frame2 =
      x + ((1 * 1 * p3 + (-1) * B * p3 + (-1) * B ^ 2 * p3 + 1 * B ^ 3 * p3 + (-1) * B ^ 4 * p3 + 1 * B ^ 5 * p3 - (B ^ 7 - B ^ 6) * p3) + ((-1) * 1 * p6 + 1 * B * p6 + 1 * B ^ 4 * p6 + (-1) * B ^ 5 * p6) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp)) - B ^ 3 * (y 3 : ECDSAAdd.Fp))) := fun x => by
    simp only [frame2, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys02]
    have h6' : (((Yval % 2 ^ 32 + (Yval / 2 ^ 64) % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 2 : Int) := by simp [y]
    rw [h6']; change _ = _; ring
  have hls_fp3 : ∀ x, listActionFp Yval x frame3 =
      x + (((-1) * 1 * p4 + 1 * B * p4 + 1 * B ^ 2 * p4 + (-1) * B ^ 3 * p4 + 1 * B ^ 4 * p4 + (-1) * B ^ 5 * p4 + (B ^ 7 - B ^ 6) * p4) + (1 * 1 * p5 + (-1) * B ^ 2 * p5 + (-1) * B ^ 4 * p5 + B ^ 6 * p5) + (1 * 1 * p7 + (-1) * B * p7 + (-1) * B ^ 4 * p7 + 1 * B ^ 5 * p7) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp)))) := fun x => by
    simp only [frame3, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hys03, hsum4 0 2 1 3]
    have h5' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 : Nat) : Int)) = (y 2 : Int) + (y 3 : Int) := by simp [y]
    have h7' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 96 % 2 ^ 32 : Nat) : Int)) = (y 1 : Int) + (y 3 : Int) := by simp [y]
    rw [h5', h7']; change _ = _; ring
  have hls_fp4 : ∀ x, listActionFp Yval x frame4 =
      x + ((1 * 1 * p9 + (-1) * B * p9 + (-1) * B ^ 2 * p9 + 1 * B ^ 3 * p9 + (-1) * B ^ 4 * p9 + 1 * B ^ 5 * p9 - (B ^ 7 - B ^ 6) * p9) + ((-1) * 1 * p18 + 1 * B * p18 + 1 * B ^ 2 * p18 + (-1) * B ^ 3 * p18) + (-Ylo) + D1) := fun x => by
    simp only [frame4, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYlo]
    have h18' : (((Yval % 2 ^ 32 + Yval / 2 ^ 128 % 2 ^ 32 : Nat) : Int)) = (y 0 : Int) + (y 4 : Int) := by simp [y]
    rw [h18']; change _ = _; ring
  have hls_fp5 : ∀ x, listActionFp Yval x frame5 =
      x + (((-1) * 1 * p10 + 1 * B * p10 + 1 * B ^ 2 * p10 + (-1) * B ^ 3 * p10 + 1 * B ^ 4 * p10 + (-1) * B ^ 5 * p10 + (B ^ 7 - B ^ 6) * p10) + (1 * 1 * p11 + (-1) * B ^ 2 * p11 + (-1) * B ^ 4 * p11 + B ^ 6 * p11) + (1 * 1 * p19 + (-1) * B * p19 + (-1) * B ^ 2 * p19 + 1 * B ^ 3 * p19) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20) + (-Yhi) + (-Ylo)) := fun x => by
    simp only [frame5, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYlo, hYhi, hsum4 0 4 1 5]
    have h11' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 : Nat) : Int)) = (y 4 : Int) + (y 5 : Int) := by simp [y]
    have h19' : (((Yval / 2 ^ 32 % 2 ^ 32 + Yval / 2 ^ 160 % 2 ^ 32 : Nat) : Int)) = (y 1 : Int) + (y 5 : Int) := by simp [y]
    rw [h11', h19']; change _ = _; ring
  have hls_fp6 : ∀ x, listActionFp Yval x frame6 =
      x + (((-1) * 1 * p12 + 1 * B * p12 + 1 * B ^ 2 * p12 + (-1) * B ^ 3 * p12 + 1 * B ^ 4 * p12 + (-1) * B ^ 5 * p12 + (B ^ 7 - B ^ 6) * p12) + (1 * 1 * p15 + (-1) * B * p15 + (-1) * B ^ 4 * p15 + 1 * B ^ 5 * p15) + (1 * 1 * p21 + (-1) * B * p21 + (-1) * B ^ 2 * p21 + 1 * B ^ 3 * p21) + ((-1) * 1 * p24 + 1 * B * p24) + (-Yhi) + (-Ylo)) := fun x => by
    simp only [frame6, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYlo, hYhi, hsum4 0 4 2 6]
    have h15' : (((Yval / 2 ^ 128 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 : Nat) : Int)) = (y 4 : Int) + (y 6 : Int) := by simp [y]
    have h21' : (((Yval / 2 ^ 64 % 2 ^ 32 + Yval / 2 ^ 192 % 2 ^ 32 : Nat) : Int)) = (y 2 : Int) + (y 6 : Int) := by simp [y]
    rw [h15', h21']; change _ = _; ring
  have hls_fp7 : ∀ x, listActionFp Yval x frame7 =
      x + ((1 * 1 * p13 + (-1) * B * p13 + (-1) * B ^ 2 * p13 + 1 * B ^ 3 * p13 + (-1) * B ^ 4 * p13 + 1 * B ^ 5 * p13 - (B ^ 7 - B ^ 6) * p13) + ((-1) * 1 * p14 + 1 * B ^ 2 * p14 + 1 * B ^ 4 * p14 - B ^ 6 * p14) + ((-1) * 1 * p16 + 1 * B * p16 + 1 * B ^ 4 * p16 + (-1) * B ^ 5 * p16) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) + ((-1) * 1 * p22 + 1 * B * p22 + 1 * B ^ 2 * p22 + (-1) * B ^ 3 * p22) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) + ((-1) * 1 * p26) + (-Ylo - B * Ylo - Yhi - B ^ 2 * ((y 5 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp) + B ^ 2 * (y 7 : ECDSAAdd.Fp)) - B ^ 2 * (y 4 : ECDSAAdd.Fp) - B ^ 4 * ((y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp)) - B ^ 3 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 6 * (y 7 : ECDSAAdd.Fp) - B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp)) - B ^ 5 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 7 * (y 6 : ECDSAAdd.Fp) - B ^ 8 * (y 7 : ECDSAAdd.Fp))) := fun x => by
    simp only [frame7, listActionFp, actionFp, foldManyDeltaInt, Bool.false_eq_true, ↓reduceIte, add_zero, h0_eq, h32_eq, h64_eq, h96_eq, h128_eq, h160_eq, h192_eq, h224_eq, Nat.mul_zero, pow_zero, Nat.div_one, hYhi, hys06, hys07, hys53, hys62, hys42, hsum4 4 6 5 7, hsum4 2 6 3 7, hsum4 1 5 3 7, hsum8, Nat.cast_mul, Nat.cast_ofNat]
    have h14' : (((Yval / 2 ^ 192 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 6 : Int) + (y 7 : Int) := by simp [y]
    have h16' : (((Yval / 2 ^ 160 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 5 : Int) + (y 7 : Int) := by simp [y]
    have h22' : (((Yval / 2 ^ 96 % 2 ^ 32 + Yval / 2 ^ 224 % 2 ^ 32 : Nat) : Int)) = (y 3 : Int) + (y 7 : Int) := by simp [y]
    rw [h14', h16', h22']; change _ = _
    linear_combination -(y 7 : ECDSAAdd.Fp) * hB8_eq
  have hsched : listActionFp Yval v0 secpSqcSchedule =
      v0 + (
        (((-1) * 1 * p0 + 1 * B * p0 + 1 * B ^ 2 * p0 + (-1) * B ^ 3 * p0 + 1 * B ^ 4 * p0 + (-1) * B ^ 5 * p0 + (B ^ 7 - B ^ 6) * p0) + (y 0 : ECDSAAdd.Fp) + D0) +
        B * ((1 * 1 * p1 + (-1) * B * p1 + (-1) * B ^ 2 * p1 + 1 * B ^ 3 * p1 + (-1) * B ^ 4 * p1 + 1 * B ^ 5 * p1 - (B ^ 7 - B ^ 6) * p1) + ((-1) * 1 * p2 + 1 * B ^ 2 * p2 + 1 * B ^ 4 * p2 - B ^ 6 * p2) + (-(y 0 : ECDSAAdd.Fp) - B ^ 2 * ((y 2 : ECDSAAdd.Fp) + B * (y 3 : ECDSAAdd.Fp)))) +
        B ^ 2 * ((1 * 1 * p3 + (-1) * B * p3 + (-1) * B ^ 2 * p3 + 1 * B ^ 3 * p3 + (-1) * B ^ 4 * p3 + 1 * B ^ 5 * p3 - (B ^ 7 - B ^ 6) * p3) + ((-1) * 1 * p6 + 1 * B * p6 + 1 * B ^ 4 * p6 + (-1) * B ^ 5 * p6) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp)) - B ^ 3 * (y 3 : ECDSAAdd.Fp))) +
        B ^ 3 * (((-1) * 1 * p4 + 1 * B * p4 + 1 * B ^ 2 * p4 + (-1) * B ^ 3 * p4 + 1 * B ^ 4 * p4 + (-1) * B ^ 5 * p4 + (B ^ 7 - B ^ 6) * p4) + (1 * 1 * p5 + (-1) * B ^ 2 * p5 + (-1) * B ^ 4 * p5 + B ^ 6 * p5) + (1 * 1 * p7 + (-1) * B * p7 + (-1) * B ^ 4 * p7 + 1 * B ^ 5 * p7) + ((-1) * 1 * p8 + 1 * B ^ 4 * p8) + (-((y 0 : ECDSAAdd.Fp) + B * (y 1 : ECDSAAdd.Fp) + B ^ 2 * (y 2 : ECDSAAdd.Fp)))) +
        B ^ 4 * ((1 * 1 * p9 + (-1) * B * p9 + (-1) * B ^ 2 * p9 + 1 * B ^ 3 * p9 + (-1) * B ^ 4 * p9 + 1 * B ^ 5 * p9 - (B ^ 7 - B ^ 6) * p9) + ((-1) * 1 * p18 + 1 * B * p18 + 1 * B ^ 2 * p18 + (-1) * B ^ 3 * p18) + (-Ylo) + D1) +
        B ^ 5 * (((-1) * 1 * p10 + 1 * B * p10 + 1 * B ^ 2 * p10 + (-1) * B ^ 3 * p10 + 1 * B ^ 4 * p10 + (-1) * B ^ 5 * p10 + (B ^ 7 - B ^ 6) * p10) + (1 * 1 * p11 + (-1) * B ^ 2 * p11 + (-1) * B ^ 4 * p11 + B ^ 6 * p11) + (1 * 1 * p19 + (-1) * B * p19 + (-1) * B ^ 2 * p19 + 1 * B ^ 3 * p19) + ((-1) * 1 * p20 + 1 * B ^ 2 * p20) + (-Yhi) + (-Ylo)) +
        B ^ 6 * (((-1) * 1 * p12 + 1 * B * p12 + 1 * B ^ 2 * p12 + (-1) * B ^ 3 * p12 + 1 * B ^ 4 * p12 + (-1) * B ^ 5 * p12 + (B ^ 7 - B ^ 6) * p12) + (1 * 1 * p15 + (-1) * B * p15 + (-1) * B ^ 4 * p15 + 1 * B ^ 5 * p15) + (1 * 1 * p21 + (-1) * B * p21 + (-1) * B ^ 2 * p21 + 1 * B ^ 3 * p21) + ((-1) * 1 * p24 + 1 * B * p24) + (-Yhi) + (-Ylo)) +
        B ^ 7 * ((1 * 1 * p13 + (-1) * B * p13 + (-1) * B ^ 2 * p13 + 1 * B ^ 3 * p13 + (-1) * B ^ 4 * p13 + 1 * B ^ 5 * p13 - (B ^ 7 - B ^ 6) * p13) + ((-1) * 1 * p14 + 1 * B ^ 2 * p14 + 1 * B ^ 4 * p14 - B ^ 6 * p14) + ((-1) * 1 * p16 + 1 * B * p16 + 1 * B ^ 4 * p16 + (-1) * B ^ 5 * p16) + (1 * 1 * p17 + (-1) * B ^ 4 * p17) + ((-1) * 1 * p22 + 1 * B * p22 + 1 * B ^ 2 * p22 + (-1) * B ^ 3 * p22) + (1 * 1 * p23 + (-1) * B ^ 2 * p23) + (1 * 1 * p25 + (-1) * B * p25) + ((-1) * 1 * p26) + (-Ylo - B * Ylo - Yhi - B ^ 2 * ((y 5 : ECDSAAdd.Fp) + B * (y 6 : ECDSAAdd.Fp) + B ^ 2 * (y 7 : ECDSAAdd.Fp)) - B ^ 2 * (y 4 : ECDSAAdd.Fp) - B ^ 4 * ((y 6 : ECDSAAdd.Fp) + B * (y 7 : ECDSAAdd.Fp)) - B ^ 3 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 6 * (y 7 : ECDSAAdd.Fp) - B ^ 4 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp) + B ^ 2 * (y 6 : ECDSAAdd.Fp)) - B ^ 5 * ((y 4 : ECDSAAdd.Fp) + B * (y 5 : ECDSAAdd.Fp)) - B ^ 7 * (y 6 : ECDSAAdd.Fp) - B ^ 8 * (y 7 : ECDSAAdd.Fp)))) := by
    unfold secpSqcSchedule
    simp only [listActionFp_append, hls_fp0, hls_fp1, hls_fp2, hls_fp3, hls_fp4, hls_fp5, hls_fp6, hls_fp7, hredc2, hredc14]
    exact hscale _ _ _ _ _ _ _ _
  rw [hsched, secp_poly_identity B (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7)
      p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 D0 D1]
  simp only [k2PtriGen, diagLimbs, geomSum0, List.take, List.drop, List.zipWith,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero, Int.cast_one] at hkar_fp
  have hB_cast : (2 ^ 32 : ECDSAAdd.Fp) = B := by simp [B]
  have hY_eq : Ylo + B ^ 4 * Yhi = (Yval : ECDSAAdd.Fp) := by rw [hY_full, hYlo, hYhi]
  rw [hB_cast] at hkar_fp
  rw [hY_eq, hD_fp]
  linear_combination -hkar_fp

/-- Top-level `SQC_STRK` core subcircuit: computes `view ← (view - yReg^2) mod p` using `pool` (`≥ 786` clean wires)! -/
def sqcStrkCoreSub (g : Nat) (yReg view pool : List Wire) : Program :=
  runActionsProg g yReg (view, pool) secpSqcSchedule

def GoodSqcStrk (g Yval : Nat) (v : ECDSAAdd.Fp) : Prop :=
  listActionGood g Yval v secpSqcSchedule

theorem sqcStrkCoreSub_counts (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    toffoliCount (sqcStrkCoreSub g yReg view pool) = 30660 + 197 * g ∧
    measurementCount (sqcStrkCoreSub g yReg view pool) = 30660 + 197 * g := by
  have h := runActions_counts g hg hg27 yReg hy secpSqcSchedule (view, pool) hv hp hnd (secpSqcSchedule_valid g hg hg27)
  rw [secpSqcSchedule_tof g hg] at h; exact h

theorem sqcStrkCoreSub_props (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup) :
    ECDSAAdd.wires (sqcStrkCoreSub g yReg view pool) ⊆ (yReg ++ view ++ pool).toFinset ∧
    GatePhysical (sqcStrkCoreSub g yReg view pool) ∧
    gateSlots (sqcStrkCoreSub g yReg view pool) ≤ 2600000 := by
  have h := runActions_props g hg hg27 yReg hy secpSqcSchedule (view, pool) hv hp hnd (secpSqcSchedule_valid g hg hg27)
  exact ⟨h.1, h.2.1, h.2.2.trans (secpSqcSchedule_slots g hg27)⟩

theorem sqcStrkCoreSub_correct (g : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27)
    (yReg view pool : List Wire) (hy : yReg.length = 256) (hv : view.length = 256) (hp : 786 ≤ pool.length)
    (hnd : (yReg ++ view ++ pool).Nodup)
    (s : State) (mBits : List Bool)
    (hp0 : ∀ u ∈ pool, s.basis u = false) (hv_lt : regValue view s.basis < ECDSAAdd.p)
    (hgood : GoodSqcStrk g (regValue yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)) :
    let out := run (sqcStrkCoreSub g yReg view pool) mBits s
    out.phase = s.phase ∧
    (∀ u, u ∉ view → out.basis u = s.basis u) ∧
    regValue view out.basis =
      (((regValue view s.basis : Nat) : ECDSAAdd.Fp) - ((regValue yReg s.basis : Nat) : ECDSAAdd.Fp) * ((regValue yReg s.basis : Nat) : ECDSAAdd.Fp)).val := by
  have h := runActions_correct g hg hg27 yReg hy secpSqcSchedule (view, pool) hv hp hnd (secpSqcSchedule_valid g hg hg27) s mBits hp0 hv_lt hgood
  have hvp := secpSqcSchedule_vp view pool hv (by omega)
  rw [hvp] at h
  have hfp := secpSqcSchedule_fp (regValue yReg s.basis) (hy ▸ regValue_lt yReg s.basis) ((regValue view s.basis : Nat) : ECDSAAdd.Fp)
  refine ⟨h.1, fun u hu => ?_, ?_⟩
  · by_cases hp' : u ∈ pool
    · dsimp only [sqcStrkCoreSub]
      rw [h.2.2.1 u hp', hp0 u hp']
    · exact h.2.1 u (by simp [hu, hp'])
  · have hval := congrArg ZMod.val (h.2.2.2.2.trans hfp)
    rwa [ZMod.val_natCast_of_lt h.2.2.2.1] at hval

theorem goodSqcStrk_bad_card (g Yval : Nat) (hg : 6 ≤ g) (hg27 : g ≤ 27) :
    (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodSqcStrk g Yval v)).card ≤ 198 * 2 ^ (256 - g) := by
  unfold GoodSqcStrk
  have h := runActions_bad_card g Yval hg hg27 secpSqcSchedule (secpSqcSchedule_valid g hg hg27)
  have hb := secpSqcSchedule_b2Units
  have hpow : 256 * 2 ^ 221 ≤ 2 ^ (256 - g) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : listActionB2Units secpSqcSchedule * 2 ^ 221 ≤ 2 ^ (256 - g) :=
    (Nat.mul_le_mul_right _ hb).trans hpow
  rw [secpSqcSchedule_badMult] at h
  omega

end
end ShorECDLP.Entrant.SQCSTRK
