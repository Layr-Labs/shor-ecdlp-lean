-- Vendored from ECDSAAdd (ecdsa.fail Lean challenge), Apache-2.0, Copyright 2026 Runzhou Tao, Anirudh and ECDSAAdd contributors; 207 source modules at c3f340a (listed in MODULES.txt), concatenated. Changes: module paths, expanded notation, private-name renames.
import Mathlib.Data.List.Basic
import Lean
import Mathlib.Data.Finset.Card
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.DivMod
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators

-- source: ECDSAAdd/Framework/Syntax.lean
noncomputable section

namespace ECDSAAdd
open Lean

abbrev Wire := Nat
abbrev BasisState := Wire → Bool

structure State where
  phase : Bool
  basis : BasisState

inductive Correction where
  | Z (target : Wire)
  | CZ (left right : Wire)
  deriving DecidableEq, Repr

/-- 测量只选择即时 Z/CZ 修正；后续算术与测量顺序固定。 -/
inductive Instr where
  | X (target : Wire)
  | CX (control target : Wire)
  | CCX (left right target : Wire)
  | measureX (target : Wire) (onZero onOne : List Correction)
  deriving DecidableEq, Repr

abbrev Program := List Instr

def measurementCount : Program → Nat
  | [] => 0
  | .measureX _ _ _ :: p => 1 + measurementCount p
  | _ :: p => measurementCount p

end ECDSAAdd
end

-- source: ECDSAAdd/Framework/Semantics.lean
noncomputable section

namespace ECDSAAdd

def writeBit (bits : BasisState) (w : Wire) (v : Bool) : BasisState :=
  Function.update bits w v

def correct : List Correction → State → State
  | [], s => s
  | .Z t :: cs, s => correct cs ⟨s.phase ^^ s.basis t, s.basis⟩
  | .CZ a b :: cs, s => correct cs ⟨s.phase ^^ (s.basis a && s.basis b), s.basis⟩

/-- 先用清零前的位更新相位，再清零，最后按测量结果立即修正。 -/
def measureAndCorrect (t : Wire) (c₀ c₁ : List Correction) (m : Bool) (s : State) : State :=
  correct (if m then c₁ else c₀)
    ⟨s.phase ^^ (m && s.basis t), writeBit s.basis t false⟩

/-- 按表头消费测量结果；不足时补 0，多余结果忽略。全称量化仍覆盖所有分支。 -/
def run : Program → List Bool → State → State
  | [], _, s => s
  | .X t :: p, m, s => run p m ⟨s.phase, writeBit s.basis t (!s.basis t)⟩
  | .CX c t :: p, m, s => run p m ⟨s.phase, writeBit s.basis t (s.basis t ^^ s.basis c)⟩
  | .CCX a b t :: p, m, s =>
      run p m ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩
  | .measureX t c₀ c₁ :: p, m, s =>
      run p m.tail (measureAndCorrect t c₀ c₁ (m.headD false) s)

/-- 相位修正不改变任何 basis 位。 -/
@[simp] theorem correct_basis (cs : List Correction) (s : State) :
    (correct cs s).basis = s.basis := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [correct, ih]

/-- 执行只读取本程序需要的测量结果。 -/
theorem run_take (p : Program) (m : List Bool) (s : State) :
    run p (m.take (measurementCount p)) s = run p m s := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp only [measurementCount, run]
    all_goals try exact ih m _
    cases m <;> simp [ih, Nat.add_comm]

/-- 顺序执行两个程序，记录用 take/drop 按第一段的测量次数拆分。 -/
theorem run_append (p q : Program) (m : List Bool) (s : State) :
    run (p ++ q) m s =
      run q (m.drop (measurementCount p)) (run p (m.take (measurementCount p)) s) := by
  rw [run_take]
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp only [List.cons_append, run, measurementCount]
    all_goals try exact ih m _
    cases m <;> simp [ih, Nat.add_comm]

end ECDSAAdd
end

-- source: ECDSAAdd/Framework/Cost.lean
noncomputable section

namespace ECDSAAdd

def toffoliCount : Program → Nat
  | [] => 0
  | .CCX _ _ _ :: p => 1 + toffoliCount p
  | _ :: p => toffoliCount p

def correctionWires : List Correction → Finset Wire
  | [] => ∅
  | .Z t :: cs => {t} ∪ correctionWires cs
  | .CZ a b :: cs => {a, b} ∪ correctionWires cs

def Instr.wires : Instr → Finset Wire
  | .X t => {t}
  | .CX c t => {c, t}
  | .CCX a b t => {a, b, t}
  | .measureX t c₀ c₁ => {t} ∪ correctionWires c₀ ∪ correctionWires c₁

/-- 静态线路并集包含两条修正列表，不是每条指令的线路数之和。 -/
def wires : Program → Finset Wire
  | [] => ∅
  | i :: p => i.wires ∪ wires p

/-- 不同物理线路数，不声称最大同时存活数。 -/
def qubitCount (p : Program) : Nat := (wires p).card

@[simp] theorem measurementCount_append (p q : Program) :
    measurementCount (p ++ q) = measurementCount p + measurementCount q := by
  induction p with
  | nil => simp [measurementCount]
  | cons i p ih => cases i <;> simp [measurementCount, ih, Nat.add_assoc]

@[simp] theorem toffoliCount_append (p q : Program) :
    toffoliCount (p ++ q) = toffoliCount p + toffoliCount q := by
  induction p with
  | nil => simp [toffoliCount]
  | cons i p ih => cases i <;> simp [toffoliCount, ih, Nat.add_assoc]

@[simp] theorem wires_append (p q : Program) : wires (p ++ q) = wires p ∪ wires q := by
  induction p with
  | nil => simp [wires]
  | cons i p ih => simp [wires, ih, Finset.union_assoc]

/-- 对所有测量结果，程序不会修改声明线路集合以外的位。 -/
theorem run_preserves_outside (p : Program) (m : List Bool) (s : State) (w : Wire)
    (hw : w ∉ wires p) : (run p m s).basis w = s.basis w := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    have hi : w ∉ i.wires := fun h => hw (Finset.mem_union_left _ h)
    have hp : w ∉ wires p := fun h => hw (Finset.mem_union_right _ h)
    cases i <;> simp only [run] <;> rw [ih _ _ hp] <;>
      simp_all [Instr.wires, measureAndCorrect, writeBit, Function.update]

end ECDSAAdd
end

-- source: ECDSAAdd/Math/BitcoinCurve.lean
noncomputable section

/-!
# Bitcoin's secp256k1 mathematical problem

This module fixes only the mathematical objects needed to state the Bitcoin
ECDLP problem: the base field, curve, standard generator, and group order.  It
contains no point encoding, oracle circuit, arithmetic implementation, or
resource claim; those remain choices made by a submission.
-/

namespace ECDSAAdd

/-- The secp256k1 base-field prime `p = 2^256 − 2^32 − 977`. -/
def p : ℕ := 2 ^ 256 - 2 ^ 32 - 977

/-- secp256k1 short-Weierstrass coefficient `a = 0` (curve `y² = x³ + 7`). -/
def curveA : ℕ := 0

/-- secp256k1 short-Weierstrass coefficient `b = 7`. -/
def curveB : ℕ := 7

/-- The secp256k1 base field `F_p`. -/
abbrev Fp := ZMod p

/-- The secp256k1 group order `n` (number of points on the curve). -/
def order : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

namespace Secp256k1

/-- The standard generator's `x` coordinate, represented canonically in `[0, p)`. -/
def generatorX : Nat :=
  55066263022277343669578718895168534326250603453777594175500187360389116729240

/-- The standard generator's `y` coordinate, represented canonically in `[0, p)`. -/
def generatorY : Nat :=
  32670510020758816978083085130507043184471273380659243275938904335757337482424

/-- The short-Weierstrass secp256k1 curve `y² = x³ + 7` over `Fp`. -/
def curve : WeierstrassCurve Fp where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := curveA
  a₆ := curveB

/-- The canonical mathematical type of secp256k1 points. -/
abbrev Point := curve.toAffine.Point

/-- The generator's natural `x` representative is canonical modulo `p`. -/
theorem generatorX_lt_p : generatorX < p := by
  norm_num [generatorX, p]

/-- The generator's natural `y` representative is canonical modulo `p`. -/
theorem generatorY_lt_p : generatorY < p := by
  norm_num [generatorY, p]

@[simp]
theorem generatorX_val : (generatorX : Fp).val = generatorX :=
  ZMod.val_natCast_of_lt generatorX_lt_p

@[simp]
theorem generatorY_val : (generatorY : Fp).val = generatorY :=
  ZMod.val_natCast_of_lt generatorY_lt_p

/-- The secp256k1 discriminant is nonzero in `Fp`. -/
theorem curve_discriminant_ne_zero : curve.Δ ≠ 0 := by
  have hΔ : curve.Δ = (-21168 : Fp) := by
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, curveA, curveB]
    norm_num
  rw [hΔ]
  intro h
  have hdvd : (p : Int) ∣ (-21168 : Int) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (-21168) p).mp h
  norm_num [p] at hdvd


/-- The standard generator coordinates satisfy the secp256k1 curve equation. -/
theorem generator_equation :
    curve.toAffine.Equation (generatorX : Fp) (generatorY : Fp) := by
  rw [curve.toAffine.equation_iff]
  change ((generatorY : Fp) ^ 2 = (generatorX : Fp) ^ 3 + 7)
  simp only [generatorX, generatorY]
  unfold Fp p
  reduce_mod_char

/-- The standard generator is a nonsingular affine point. -/
theorem generator_nonsingular :
    curve.toAffine.Nonsingular (generatorX : Fp) (generatorY : Fp) :=
  (curve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero curve_discriminant_ne_zero).mp
    generator_equation

/-- The standard secp256k1 generator as a value of the canonical point type. -/
def G : Point :=
  .some generator_nonsingular

/-- Reveal affine coordinates while representing the point at infinity by `none`. -/
def coordinates : Point → Option (Fp × Fp)
  | .zero => none
  | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x, y)

@[simp]
theorem coordinates_zero : coordinates (0 : Point) = none :=
  rfl

@[simp]
theorem coordinates_some {x y : Fp} (h : curve.toAffine.Nonsingular x y) :
    coordinates (.some h) = some (x, y) :=
  rfl

@[simp]
theorem coordinates_G :
    coordinates G = some ((generatorX : Fp), (generatorY : Fp)) :=
  rfl


end Secp256k1
end ECDSAAdd
end

-- source: ECDSAAdd/Framework/Hoare.lean
noncomputable section

namespace ECDSAAdd
open Lean

/-- 按寄存器类型读取逻辑值；断言里的 r=v 就展开为此谓词。 -/
class Holds (α : Type) (β : Type) where
  holds : BasisState → α → β → Prop

instance : Holds Wire Bool := ⟨fun st w v => st w = v⟩

def regValue (r : List Wire) (st : BasisState) : Nat :=
  r.foldr (fun w acc => (if st w then 1 else 0) + 2 * acc) 0

instance : Holds (List Wire) Nat := ⟨fun st r n => regValue r st = n⟩

/-- 对所有初始相位和所有测量结果：满足前置条件时，相位恢复且后置条件成立。
这是 monomial 判断；相位恢复必须证明，不由语法保证。 -/
def Triple (P : BasisState → Prop) (c : Program) (Q : BasisState → Prop) : Prop :=
  ∀ (s : State) (m : List Bool), P s.basis →
    (run c m s).phase = s.phase ∧ Q (run c m s).basis

/-! The `{{ P,.. }} c {{ Q,.. }}` notation of the original file is expanded at every
use site to `Triple (fun st => ..) c (fun st => ..)`, where each `x = v` conjunct is
`Holds.holds st x v` and conjuncts nest to the left. -/

namespace Triple
variable {P P' Q Q' R : BasisState → Prop} {c d : Program}

/-- 顺序组合：前一段的后置条件是后一段的前置条件。 -/
theorem seq (hc : Triple P c Q) (hd : Triple Q d R) : Triple P (c ++ d) R := by
  intro s m hP
  rw [run_append]
  obtain ⟨hphase, hQ⟩ := hc s (m.take (measurementCount c)) hP
  obtain ⟨hphase', hR⟩ := hd _ (m.drop (measurementCount c)) hQ
  exact ⟨hphase'.trans hphase, hR⟩

end Triple
end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/Registers.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 小端读值相等恰好表示寄存器中的每一位相等。 -/
theorem regValue_eq_iff (r : List Wire) (s t : BasisState) :
    regValue r s = regValue r t ↔ ∀ w ∈ r, s w = t w := by
  constructor
  · intro h
    induction r with
    | nil => simp
    | cons a r ih =>
      have hb : s a = t a := by
        change (if s a then 1 else 0) + 2 * regValue r s =
          (if t a then 1 else 0) + 2 * regValue r t at h
        cases hs : s a <;> cases ht : t a <;>
          simp only [hs, ht, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
      have hr : regValue r s = regValue r t := by
        change (if s a then 1 else 0) + 2 * regValue r s =
          (if t a then 1 else 0) + 2 * regValue r t at h
        rw [hb] at h
        omega
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hb
      · exact ih hr w hw
  · intro h
    induction r with
    | nil => rfl
    | cons a r ih =>
      change (if s a then 1 else 0) + 2 * regValue r s =
        (if t a then 1 else 0) + 2 * regValue r t
      rw [h a (by simp), ih (fun w hw => h w (by simp [hw]))]

/-- XOR 按小端的最低位与高位分解。 -/
theorem xor_value_step (a b : Bool) (x y : Nat) :
    (a ^^ b).toNat + 2 * (x ^^^ y) = (a.toNat + 2 * x) ^^^ (b.toNat + 2 * y) := by
  have h := (Nat.xor_bit a x b y).symm
  cases a <;> cases b <;> simpa [Nat.bit, Bool.toNat, Nat.add_comm] using h

/-- 小端寄存器读取只依赖其自身线路。 -/
theorem regValue_congr (r : List Wire) (s t : BasisState)
    (h : ∀ w ∈ r, s w = t w) : regValue r s = regValue r t := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    change (if s w then 1 else 0) + 2 * regValue ws s =
      (if t w then 1 else 0) + 2 * regValue ws t
    rw [h w (by simp), ih (fun w hw => h w (by simp [hw]))]

/-- 零值恰好表示每一位均为 false。 -/
theorem regValue_zero (r : List Wire) (s : BasisState) :
    regValue r s = 0 ↔ ∀ w ∈ r, s w = false := by
  induction r with
  | nil => simp [regValue]
  | cons w ws ih =>
    change (if s w then 1 else 0) + 2 * regValue ws s = 0 ↔ _
    cases h : s w <;> simp [h, ih]

/-- n 位寄存器总是表示小于 2^n 的自然数。 -/
theorem regValue_lt (r : List Wire) (s : BasisState) : regValue r s < 2^r.length := by
  induction r with
  | nil => simp [regValue]
  | cons w ws ih =>
    change (if s w then 1 else 0) + 2 * regValue ws s < 2^(ws.length+1)
    rw [Nat.pow_succ]
    split <;> omega

/-- 对寄存器每根线路执行 X。 -/
def notRegister (r : List Wire) : Program := r.map Instr.X

/-- 寄存器内每一位取反，其他线路与相位保持。 -/
theorem notRegister_correct (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    run (notRegister r) m s =
      ⟨s.phase, fun w => if w ∈ r then !s.basis w else s.basis w⟩ := by
  induction r generalizing s with
  | nil => simp [notRegister, run]
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hnd
    simp only [notRegister, List.map_cons, run]
    rw [show List.map Instr.X r = notRegister r from rfl, ih hr]
    apply congrArg (State.mk s.phase)
    funext w
    by_cases hw : w = a
    · subst w; simp [writeBit, ha]
    · simp [writeBit, hw]

/-- 全位取反的读值为 2^n-1-X。 -/
theorem regValue_complement (r : List Wire) (s : BasisState) :
    regValue r (fun w => !s w) = 2^r.length - 1 - regValue r s := by
  have hsum : regValue r (fun w => !s w) + regValue r s + 1 = 2^r.length := by
    induction r with
    | nil => simp [regValue]
    | cons w ws ih =>
      change ((if !s w then 1 else 0) + 2 * regValue ws (fun w => !s w)) +
        ((if s w then 1 else 0) + 2 * regValue ws s) + 1 = 2^(ws.length+1)
      rw [Nat.pow_succ]
      cases s w <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
        if_true, if_false] <;> omega
  omega

/-- 全位取反的可读寄存器规格。 -/
theorem notRegister_spec (r : List Wire) (hnd : r.Nodup) (X : Nat) :
    (Triple (fun st => Holds.holds st r X) (notRegister r)
      (fun st => Holds.holds st r (2^r.length - 1 - X))) := by
  intro s m hP
  rw [notRegister_correct r hnd]
  refine ⟨rfl, ?_⟩
  change regValue r _ = _
  rw [regValue_congr r _ (fun w => !s.basis w) (by intro w hw; simp [hw]),
    regValue_complement]
  exact congrArg (2^r.length - 1 - ·) hP

/-- 全位取反只含 X 门，没有 Toffoli 或测量。 -/
theorem notRegister_counts (r : List Wire) :
    toffoliCount (notRegister r) = 0 ∧ measurementCount (notRegister r) = 0 := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih => simpa [notRegister, toffoliCount, measurementCount] using ih

theorem notRegister_wires (r : List Wire) : wires (notRegister r) = r.toFinset := by
  induction r with
  | nil => rfl
  | cons w ws ih => simpa [notRegister, wires, Instr.wires] using congrArg (insert w) ih


/-- 小端寄存器第 i 位与自然数除法表示一致。 -/
theorem regValue_bit (r : List Wire) (i : Nat) (fallback : Wire) (s : BasisState) (hi : i<r.length) :
    (s (r.getD i fallback)).toNat=(regValue r s/2^i)%2 := by
  induction r generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp [regValue,Bool.toNat]; cases s a <;> simp
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [ih i (by simpa using hi)]
      have hd : regValue (a::as) s/2=regValue as s := by
        change ((if s a then 1 else 0)+2*regValue as s)/2=regValue as s
        cases s a <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega
      rw [Nat.pow_succ,Nat.mul_comm (2^i) 2,← Nat.div_div_eq_div_mul,hd]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/Constant.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 经典常量按小端展开，只有常量位为 1 的线路才执行 X。 -/
def xorConstant : List Wire → Nat → Program
  | [], _ => []
  | w :: ws, k => (if k % 2 = 1 then [Instr.X w] else []) ++ xorConstant ws (k / 2)

/-- 异或经典常量，保持相位和寄存器外全部线路。 -/
theorem xorConstant_correct (r : List Wire) (hnd : r.Nodup) (k : Nat)
    (hk : k < 2^r.length) (s : State) (m : List Bool) :
    (run (xorConstant r k) m s).phase = s.phase ∧
    (∀ w, w ∉ r → (run (xorConstant r k) m s).basis w = s.basis w) ∧
    regValue r (run (xorConstant r k) m s).basis = regValue r s.basis ^^^ k := by
  induction r generalizing k s with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    simp [xorConstant, run, regValue, hk0]
  | cons w ws ih =>
    obtain ⟨hw, hn⟩ := List.nodup_cons.mp hnd
    have htail : k / 2 < 2^ws.length := by
      simp only [List.length_cons, Nat.pow_succ] at hk
      omega
    let s1 : State := if k % 2 = 1 then ⟨s.phase, writeBit s.basis w (!s.basis w)⟩ else s
    have hfirst : run (if k % 2 = 1 then [Instr.X w] else []) m s = s1 := by
      by_cases h : k % 2 = 1 <;> simp [h, run, s1]
    have hs1 : ∀ v, v ≠ w → s1.basis v = s.basis v := by
      intro v hv
      by_cases h : k % 2 = 1 <;> simp [s1, h, writeBit, hv]
    have hp1 : s1.phase = s.phase := by by_cases h : k % 2 = 1 <;> simp [s1, h]
    have hm : measurementCount (if k % 2 = 1 then [Instr.X w] else []) = 0 := by
      by_cases h : k % 2 = 1 <;> simp [h, measurementCount]
    let t := run (xorConstant ws (k/2)) m s1
    obtain ⟨hp, he, hv⟩ := ih hn (k/2) htail s1
    change t.phase = s1.phase at hp
    change ∀ v, v ∉ ws → t.basis v = s1.basis v at he
    change regValue ws t.basis = regValue ws s1.basis ^^^ (k/2) at hv
    rw [xorConstant, run_append, run_take, hm, List.drop_zero, hfirst]
    refine ⟨hp.trans hp1, ?_, ?_⟩
    · intro v hv
      have hv' : v ≠ w ∧ v ∉ ws := by simpa only [List.mem_cons, not_or] using hv
      exact (he v hv'.2).trans (hs1 v hv'.1)
    · have hreg : regValue ws s1.basis = regValue ws s.basis :=
        regValue_congr _ _ _ (fun v hv => hs1 v (by intro h; apply hw; simpa [h] using hv))
      have hbit : t.basis w = (s.basis w ^^ decide (k % 2 = 1)) := by
        rw [he w hw]
        by_cases h : k % 2 = 1 <;> simp [s1, h, writeBit]
      have hkbit : (decide (k % 2 = 1)).toNat + 2 * (k / 2) = k := by
        have hdiv := Nat.mod_add_div k 2
        have hmod := Nat.mod_lt k (by decide : 0 < 2)
        by_cases h : k % 2 = 1
        · simp only [h, decide_true, Bool.toNat_true]; omega
        · have hz : k % 2 = 0 := by omega
          simp only [h, decide_false, Bool.toNat_false]; omega
      change (if t.basis w then 1 else 0) + 2 * regValue ws t.basis = _
      rw [hbit, hv, hreg]
      have hxor := xor_value_step (s.basis w) (decide (k % 2 = 1))
        (regValue ws s.basis) (k/2)
      rw [hkbit] at hxor
      simpa only [regValue, List.foldr_cons, Bool.toNat, Bool.cond_eq_ite] using hxor


/-- 常量 XOR 不使用 Toffoli 或测量。 -/
theorem xorConstant_counts (r : List Wire) (k : Nat) :
    toffoliCount (xorConstant r k) = 0 ∧ measurementCount (xorConstant r k) = 0 := by
  induction r generalizing k with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    by_cases h : k % 2 = 1 <;>
      simp [xorConstant, h,
        toffoliCount, measurementCount, (ih (k/2)).1, (ih (k/2)).2]

/-- 常量 XOR 只触碰常量寄存器；实际支持集可能更小，因为 0 位不施门。 -/
theorem xorConstant_wires_subset (r : List Wire) (k : Nat) :
    wires (xorConstant r k) ⊆ r.toFinset := by
  induction r generalizing k with
  | nil => simp [xorConstant, wires]
  | cons w ws ih =>
    intro v hv
    by_cases h : k % 2 = 1
    · simp only [xorConstant, h, if_true, wires_append, wires, Instr.wires] at hv
      simp only [Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hv
      rcases hv with rfl | hv
      · simp
      · simpa only [List.toFinset_cons, Finset.mem_insert] using Or.inr (a := v = w) (ih (k/2) hv)
    · simp only [xorConstant, h, if_false, List.nil_append] at hv
      simpa only [List.toFinset_cons, Finset.mem_insert] using Or.inr (a := v = w) (ih (k/2) hv)

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/FullAdder.lean
noncomputable section

namespace ECDSAAdd.Arithmetic
open Instr Correction

def sumBit (a b c : Bool) : Bool := (a ^^ b) ^^ c

def carryBit (a b c : Bool) : Bool := ((a && b) ^^ (a && c)) ^^ (b && c)

/-- 先临时异或输入，用一个 Toffoli 计算 majority，再恢复输入并异或输出和位。 -/
def fullAdder (a b cin out carry : Wire) : Program := ([
  CX a b, CX a cin, CCX b cin carry,
  CX a carry, CX a cin, CX a b,
  CX a out, CX b out, CX cin out
] : Program)

/-- 进位是三项 AND 的异或；测量后立即执行对应的三个 CZ 修正。 -/
def eraseCarry (a b cin carry : Wire) : Program :=
  ([ Instr.measureX carry ([] : List Correction) ([CZ a b, CZ a cin, CZ b cin]) ] : Program)

/-- 只要 carry 保存正确的进位，就能对任意测量结果清零它，且恢复原相位。 -/
theorem eraseCarry_correct (a b cin carry : Wire)
    (ha : a ≠ carry) (hb : b ≠ carry) (hc : cin ≠ carry)
    (s : State)
    (hcarry : s.basis carry = carryBit (s.basis a) (s.basis b) (s.basis cin))
    (m : List Bool) :
    run (eraseCarry a b cin carry) m s =
      ⟨s.phase, writeBit s.basis carry false⟩ := by
  simp only [eraseCarry, run]
  cases hm : m.headD false <;>
    simp [measureAndCorrect, correct, writeBit, ha, hb, hc,
      hcarry, carryBit]
  cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> simp




theorem eraseCarry_wires (a b cin carry : Wire) :
    wires (eraseCarry a b cin carry) = {a, b, cin, carry} := by
  ext w
  simp [eraseCarry, wires, Instr.wires, correctionWires]
  tauto



/-- 和位加上二倍进位，恰好等于三个输入位的自然数之和。 -/
theorem fullAdder_bit_value (a b c : Bool) :
    (sumBit a b c).toNat + 2 * (carryBit a b c).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/RippleAdder.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 每一位的两根输入线、输出线和进位工作线；列表按小端排列。 -/
structure AddBit where
  x : Wire
  y : Wire
  out : Wire
  carry : Wire

/-- 正向计算各位，递归返回时按逆序测量清理进位。 -/
def rippleAdder : List AddBit → Wire → Program
  | [], _ => []
  | b :: bs, cin =>
      fullAdder b.x b.y cin b.out b.carry ++ rippleAdder bs b.carry ++
        eraseCarry b.x b.y cin b.carry

theorem sum_value_step (A B C : Bool) (X Y n : Nat) :
    (sumBit A B C).toNat + 2 * ((X + Y + (carryBit A B C).toNat) % 2^n) =
      ((A.toNat + 2 * X) + (B.toNat + 2 * Y) + C.toNat) % 2^(n+1) := by
  have hv := fullAdder_bit_value A B C
  have hs : (sumBit A B C).toNat < 2 := by cases sumBit A B C <;> decide
  have hn : 0 < 2^n := by positivity
  have hr := Nat.mod_lt (X + Y + (carryBit A B C).toNat) hn
  have he : (A.toNat + 2 * X) + (B.toNat + 2 * Y) + C.toNat =
      (sumBit A B C).toNat + 2 * (X + Y + (carryBit A B C).toNat) := by omega
  rw [he, Nat.pow_succ, Nat.mul_comm (2^n) 2]
  have hsmod : (sumBit A B C).toNat < 2 * 2^n := by omega
  have hsmall : (sumBit A B C).toNat +
      2 * ((X + Y + (carryBit A B C).toNat) % 2^n) < 2 * 2^n := by omega
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt hsmod, Nat.mod_eq_of_lt hsmall]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/Reduction.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 小端拼接：高段的权重是低段位宽对应的 2 的幂。 -/
theorem regValue_append (lo hi : List Wire) (s : BasisState) :
    regValue (lo ++ hi) s = regValue lo s + 2^lo.length * regValue hi s := by
  induction lo with
  | nil => simp [regValue]
  | cons w lo ih =>
    change (if s w then 1 else 0) + 2 * regValue (lo ++ hi) s =
      ((if s w then 1 else 0) + 2 * regValue lo s) + 2^(lo.length+1) * regValue hi s
    rw [ih, Nat.pow_succ]
    ring

/-- 最高位为 1 恰好表示整个寄存器读值不小于该位的权重。 -/
theorem regValue_highBit (lo : List Wire) (high : Wire) (s : BasisState) :
    s high = true ↔ 2^lo.length ≤ regValue (lo ++ [high]) s := by
  rw [regValue_append]
  have h := regValue_lt lo s
  change s high = true ↔ 2^lo.length ≤ regValue lo s + 2^lo.length * (if s high then 1 else 0)
  cases s high <;> simp [Nat.not_le.mpr h]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/Copy.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

def copyGate (control : Option Wire) (a b : Wire) : Instr :=
  match control with | none => Instr.CX a b | some c => Instr.CCX c a b

/-- 普通复制用 CX；受控复制逐位用 CCX。两者都按 XOR 更新目标。 -/
def copyRegister (control : Option Wire) : List Wire → List Wire → Program
  | a :: src, b :: dst =>
      [copyGate control a b] ++
        copyRegister control src dst
  | _, _ => []

def copyValue (control : Option Wire) (st : BasisState) (X : Nat) : Nat :=
  match control with | none => X | some c => if st c then X else 0

theorem copyRegister_correct (control : Option Wire) (src dst : List Wire)
    (hlen : src.length = dst.length) (hnd : (src ++ dst).Nodup)
    (hc : ∀ c ∈ control, c ∉ dst) (s : State) (m : List Bool) :
    (run (copyRegister control src dst) m s).phase = s.phase ∧
    (∀ w, w ∉ dst → (run (copyRegister control src dst) m s).basis w = s.basis w) ∧
    regValue dst (run (copyRegister control src dst) m s).basis =
      regValue dst s.basis ^^^ copyValue control s.basis (regValue src s.basis) := by
  induction src generalizing dst s with
  | nil =>
    have hd : dst = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst dst
    cases control <;> simp [copyRegister, copyValue, run, regValue]
  | cons a src ih =>
    cases dst with
    | nil => simp at hlen
    | cons b dst =>
      have hlen' : src.length = dst.length := by simpa using hlen
      obtain ⟨hs, hd, hsd⟩ := List.nodup_append'.mp hnd
      have hbs : b ∉ src := by
        intro h; exact List.disjoint_left.mp hsd (List.mem_cons_of_mem a h) (List.mem_cons_self)
      have hbd : b ∉ dst := (List.nodup_cons.mp hd).1
      have ht : (src ++ dst).Nodup :=
        List.nodup_append'.mpr ⟨(List.nodup_cons.mp hs).2, (List.nodup_cons.mp hd).2,
          List.disjoint_left.mpr (fun _ h₁ h₂ => List.disjoint_left.mp hsd (List.mem_cons_of_mem a h₁) (List.mem_cons_of_mem b h₂))⟩
      have hc' : ∀ c ∈ control, c ∉ dst := by
        intro c hm hd; exact hc c hm (by simp [hd])
      have hcb : ∀ c ∈ control, c ≠ b := by
        intro c hm he; exact hc c hm (by simp [he])
      let bit := match control with | none => s.basis a | some c => s.basis c && s.basis a
      let s1 : State := ⟨s.phase, writeBit s.basis b (s.basis b ^^ bit)⟩
      have hfirst : run [copyGate control a b] m s = s1 := by
        cases control <;> rfl
      have hm0 : measurementCount [copyGate control a b] = 0 := by
        cases control <;> rfl
      have hs1 (w : Wire) (hw : w ≠ b) : s1.basis w = s.basis w := by simp [s1, writeBit, hw]
      obtain ⟨hp, he, hv⟩ := ih dst hlen' ht hc' s1
      simp only [copyRegister]
      rw [run_append, run_take, hm0, List.drop_zero, hfirst]
      refine ⟨hp, ?_, ?_⟩
      · intro w hw
        have hw' : w ≠ b ∧ w ∉ dst := by simpa only [List.mem_cons, not_or] using hw
        exact (he w hw'.2).trans (hs1 w hw'.1)
      · have hb := he b hbd
        have hsrc : regValue src s1.basis = regValue src s.basis :=
          regValue_congr _ _ _ (fun w hw => hs1 w (by intro h; exact hbs (h ▸ hw)))
        have hdst : regValue dst s1.basis = regValue dst s.basis :=
          regValue_congr _ _ _ (fun w hw => hs1 w (by intro h; exact hbd (h ▸ hw)))
        have hval : copyValue control s1.basis (regValue src s1.basis) =
            copyValue control s.basis (regValue src s.basis) := by
          rw [hsrc]
          cases control with
          | none => rfl
          | some c => simp only [copyValue, hs1 c (hcb c (by simp))]
        change (if (run (copyRegister control src dst) m s1).basis b then 1 else 0) +
          2 * regValue dst (run (copyRegister control src dst) m s1).basis = _
        rw [hb, hv, hdst, hval]
        have hx := xor_value_step (s.basis b) bit (regValue dst s.basis)
          (copyValue control s.basis (regValue src s.basis))
        have hvbit : bit.toNat + 2 * copyValue control s.basis (regValue src s.basis) =
            copyValue control s.basis (regValue (a :: src) s.basis) := by
          cases control with
          | none => simp [bit, copyValue, regValue, Bool.toNat]
          | some c => cases h : s.basis c <;> simp [bit, copyValue, regValue, Bool.toNat, Bool.cond_eq_ite, h]
        rw [hvbit] at hx
        simpa only [s1, writeBit, Function.update_self, regValue, List.foldr_cons,
          Bool.toNat, Bool.cond_eq_ite] using hx


theorem maskedCopy_spec (c : Wire) (src dst : List Wire) (hlen : src.length = dst.length)
    (hnd : (c :: (src ++ dst)).Nodup) (C : Bool) (X O : Nat) :
    (Triple (fun st => (Holds.holds st c C ∧ Holds.holds st src X) ∧ Holds.holds st dst O) (copyRegister (some c) src dst)
      (fun st => (Holds.holds st c C ∧ Holds.holds st src X) ∧ Holds.holds st dst (O ^^^ (if C then X else 0)))) := by
  intro s m h
  simp only [Holds.holds] at h ⊢
  have hc : c ∉ dst := fun hw => (List.nodup_cons.mp hnd).1 (List.mem_append_right _ hw)
  obtain ⟨hp, he, hv⟩ := copyRegister_correct (some c) src dst hlen (List.nodup_cons.mp hnd).2
    (by simpa using hc) s m
  have hr := regValue_congr src (run (copyRegister (some c) src dst) m s).basis s.basis
    (fun w hw => he w (List.disjoint_left.mp (List.nodup_append'.mp (List.nodup_cons.mp hnd).2).2.2 hw))
  exact ⟨hp, ⟨(he c hc).trans h.1.1, hr.trans h.1.2⟩,
    by simpa only [copyValue, h.1.1, h.1.2, h.2] using hv⟩

theorem copyRegister_counts (control : Option Wire) (src dst : List Wire)
    (hlen : src.length = dst.length) :
    toffoliCount (copyRegister control src dst) = (if control.isSome then src.length else 0) ∧
    measurementCount (copyRegister control src dst) = 0 := by
  induction src generalizing dst with
  | nil => cases dst <;> simp_all [copyRegister, toffoliCount, measurementCount]
  | cons a src ih =>
    cases dst with
    | nil => simp at hlen
    | cons b dst =>
      have ht := ih dst (by simpa using hlen)
      cases control <;> simp_all [copyRegister, copyGate, toffoliCount, measurementCount, Nat.add_comm]

theorem copyRegister_wires (control : Option Wire) (src dst : List Wire)
    (hlen : src.length = dst.length) :
    wires (copyRegister control src dst) =
      if src.isEmpty then ∅ else (control.toList ++ src ++ dst).toFinset := by
  induction src generalizing dst with
  | nil => cases dst <;> simp_all [copyRegister, wires]
  | cons a src ih =>
    cases dst with
    | nil => simp at hlen
    | cons b dst =>
      have ht := ih dst (by simpa using hlen)
      simp only [copyRegister, wires_append, ht, List.isEmpty_cons, Bool.false_eq_true, if_false]
      cases src with
      | nil =>
        have hd : dst = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst dst
        cases control <;> ext w <;> simp [copyGate, wires, Instr.wires]
      | cons a' src =>
        cases control <;> ext w <;> simp [copyGate, wires, Instr.wires] <;> tauto


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MaskedConstant.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 经典位为 1 时执行 CX；控制位不属于目标寄存器。 -/
def maskedConstant (c : Wire) : List Wire → Nat → Program
  | [],_ => []
  | w::ws,k => (if k%2=1 then [.CX c w] else [])++maskedConstant c ws (k/2)

theorem maskedConstant_run (c : Wire) (r : List Wire) (k : Nat) (hc : c∉r)
    (s : State) (m : List Bool) :
    run (maskedConstant c r k) m s = if s.basis c then run (xorConstant r k) m s else s := by
  induction r generalizing s k with
  | nil => cases s.basis c <;> simp [maskedConstant,xorConstant,run]
  | cons w ws ih =>
    have hcw : c≠w := fun h => hc (by simp [h])
    have hcs : c∉ws := fun h => hc (by simp [h])
    by_cases hk : k%2=1
    · simp only [maskedConstant,xorConstant,hk,if_true,List.singleton_append,run]
      rw [ih (k/2) hcs]
      cases hs : s.basis c <;> simp [hs,writeBit,hcw]
    · simp only [maskedConstant,xorConstant,hk,if_false,List.nil_append]
      exact ih (k/2) hcs s

theorem maskedConstant_correct (c : Wire) (r : List Wire) (k : Nat)
    (hn : r.Nodup) (hc : c∉r) (hk : k<2^r.length) (s : State) (m : List Bool) :
    (run (maskedConstant c r k) m s).phase=s.phase ∧
    (∀ w∉r,(run (maskedConstant c r k) m s).basis w=s.basis w) ∧
    regValue r (run (maskedConstant c r k) m s).basis=
      regValue r s.basis ^^^ (if s.basis c then k else 0) := by
  rw [maskedConstant_run c r k hc]
  cases hs : s.basis c
  · simp
  · exact xorConstant_correct r hn k hk s m

theorem maskedConstant_counts (c : Wire) (r : List Wire) (k : Nat) :
    toffoliCount (maskedConstant c r k)=0 ∧ measurementCount (maskedConstant c r k)=0 := by
  induction r generalizing k with
  | nil => simp [maskedConstant,toffoliCount,measurementCount]
  | cons w ws ih =>
    by_cases hk : k%2=1 <;> simp [maskedConstant,hk,toffoliCount,measurementCount,ih]

theorem maskedConstant_wires_subset (c : Wire) (r : List Wire) (k : Nat) :
    wires (maskedConstant c r k) ⊆ (c::r).toFinset := by
  induction r generalizing k with
  | nil => simp [maskedConstant,wires]
  | cons w ws ih =>
    intro v hv
    by_cases hk : k%2=1
    · simp only [maskedConstant,hk,if_true,wires_append,wires,Instr.wires,
        Finset.union_empty,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with (rfl|rfl)|hv
      · simp
      · simp
      · have hh := ih (k/2) hv
        simp only [List.mem_toFinset,List.mem_cons] at hh ⊢
        tauto
    · simp only [maskedConstant,hk,if_false,List.nil_append] at hv
      have hh := ih (k/2) hv
      simp only [List.mem_toFinset,List.mem_cons] at hh ⊢
      tauto

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/InPlaceAdder.lean
noncomputable section

namespace ECDSAAdd.Arithmetic
open Instr

/-- fullAdder 的前六门：carry ^= MAJ(a,b,cin)，三个输入恢复，不写和位。 -/
def majority (a b cin carry : Wire) : Program := ([
  CX a b, CX a cin, CCX b cin carry, CX a carry, CX a cin, CX a b
] : Program)

/-- 原地加法 y ← (x + y + cin) mod 2^n：每位先算进位、递归处理高位，
再用现有 eraseCarry 擦除本位进位（此时 x、y、cin 仍是原值），最后把和位写回 y。
最高位只写和位，不算进位，进位链比位宽少一根。 -/
def addInPlace : List Wire → List Wire → List Wire → Wire → Program
  | a :: (a' :: as), b :: (b' :: bs), c :: cs, cin =>
      majority a b cin c ++ addInPlace (a' :: as) (b' :: bs) cs c ++
        eraseCarry a b cin c ++ [CX a b, CX cin b]
  | [a], [b], _, cin => [CX a b, CX cin b]
  | _, _, _, _ => []

/-- 进位异或写入 carry，其余状态保持。 -/
theorem majority_correct (a b cin carry : Wire) (hnd : [a, b, cin, carry].Nodup)
    (s : State) (m : List Bool) :
    run (majority a b cin carry) m s =
      ⟨s.phase, writeBit s.basis carry
        (s.basis carry ^^ carryBit (s.basis a) (s.basis b) (s.basis cin))⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hab, hac, hak⟩, ⟨hbc, hbk⟩, hck⟩ := hnd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hcb := Ne.symm hbc
  simp only [majority, run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases hwa : w = a <;> by_cases hwb : w = b <;>
    by_cases hwc : w = cin <;> by_cases hwk : w = carry <;>
    simp_all [writeBit, Function.update, carryBit]
  all_goals cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;>
    cases s.basis carry <;> simp_all

/-- 进位链初始为零时：x、cin 保持，y 原地得到低 n 位的和，进位链归零，相位对所有测量记录恢复。 -/
theorem addInPlace_correct (x y carry : List Wire) (cin : Wire)
    (hnd : (cin :: (x ++ y ++ carry)).Nodup) (hx : x.length = y.length)
    (hc : carry.length + 1 = y.length) (s : State) (m : List Bool)
    (hclean : ∀ w ∈ carry, s.basis w = false) :
    (run (addInPlace x y carry cin) m s).phase = s.phase ∧
    (∀ w, w ∉ y → (run (addInPlace x y carry cin) m s).basis w = s.basis w) ∧
    regValue y (run (addInPlace x y carry cin) m s).basis =
      (regValue x s.basis + regValue y s.basis + (s.basis cin).toNat) % 2^y.length := by
  induction y generalizing x carry cin s m with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    have hcin : cin ∉ a :: as ++ b :: bs ++ carry := (List.nodup_cons.mp hnd).1
    have hrest : ((a :: as) ++ ((b :: bs) ++ carry)).Nodup := by
      simpa only [List.append_assoc] using (List.nodup_cons.mp hnd).2
    obtain ⟨has, hbk, hdisA⟩ := List.nodup_append'.mp hrest
    obtain ⟨hbs, hk, hdisB⟩ := List.nodup_append'.mp hbk
    have hca : cin ≠ a := fun h => hcin (by simp [h])
    have hcb : cin ≠ b := fun h => hcin (by simp [h])
    have hcbs : cin ∉ bs := fun h => hcin (by simp [h])
    have hab : a ≠ b := fun h => List.disjoint_left.mp hdisA List.mem_cons_self (by simp [h])
    have habs : a ∉ bs := fun h => List.disjoint_left.mp hdisA List.mem_cons_self (by simp [h])
    have hbbs : b ∉ bs := (List.nodup_cons.mp hbs).1
    let A := s.basis a
    let B := s.basis b
    let C := s.basis cin
    cases bs with
    | nil =>
      have hx0 : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      have hc0 : carry = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst hx0 hc0
      simp only [addInPlace, run]
      refine ⟨trivial, ?_, ?_⟩
      · intro w hw
        have hwb : w ≠ b := by simpa using hw
        simp [writeBit, hwb]
      · simp only [regValue, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil,
          writeBit, Function.update_self, Function.update_of_ne hcb]
        cases s.basis a <;> cases s.basis b <;> cases s.basis cin <;> simp
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have hx' : (a' :: as').length = (b' :: bs').length := by simpa using hx
      have hc' : cs.length + 1 = (b' :: bs').length := by simpa using hc
      have hbc : b ≠ c := fun h => List.disjoint_left.mp hdisB List.mem_cons_self (by simp [h])
      have hcbs' : c ∉ b' :: bs' := fun h =>
        List.disjoint_left.mp hdisB (List.mem_cons_of_mem _ h) List.mem_cons_self
      have hccs : c ∉ cs := (List.nodup_cons.mp hk).1
      have hac : a ≠ c := fun h => List.disjoint_left.mp hdisA List.mem_cons_self (by simp [h])
      have hcas : c ∉ a' :: as' := fun h =>
        List.disjoint_left.mp hdisA (List.mem_cons_of_mem _ h) (by simp)
      have hcc : cin ≠ c := fun h => hcin (by simp [h])
      have h4 : [a, b, cin, c].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          not_or, not_false_eq_true, and_true]
        exact ⟨⟨hab, Ne.symm hca, hac⟩, ⟨Ne.symm hcb, hbc⟩, hcc⟩
      have hnd' : (c :: ((a' :: as') ++ (b' :: bs') ++ cs)).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, ?_⟩
        · simp only [List.mem_append, not_or]
          exact ⟨⟨hcas, hcbs'⟩, hccs⟩
        · apply List.nodup_append'.mpr
          refine ⟨List.nodup_append'.mpr ⟨(List.nodup_cons.mp has).2, (List.nodup_cons.mp hbs).2, ?_⟩,
            (List.nodup_cons.mp hk).2, ?_⟩
          · exact List.disjoint_left.mpr (fun w hw hw' =>
              List.disjoint_left.mp hdisA (List.mem_cons_of_mem _ hw)
                (List.mem_cons_of_mem _ (List.mem_append_left _ hw')))
          · exact List.disjoint_left.mpr (fun w hw hw' => by
              rcases List.mem_append.mp hw with hw | hw
              · exact List.disjoint_left.mp hdisA (List.mem_cons_of_mem _ hw)
                  (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw')))
              · exact List.disjoint_left.mp hdisB (List.mem_cons_of_mem _ hw) (List.mem_cons_of_mem _ hw'))
      have hzero : s.basis c = false := hclean c (by simp)
      -- 第一步：进位写入 c
      let s1 : State := ⟨s.phase, writeBit s.basis c (carryBit A B C)⟩
      have hfirst (record : List Bool) : run (majority a b cin c) record s = s1 := by
        rw [majority_correct _ _ _ _ h4]
        simp [s1, hzero, A, B, C]
      have hs1 (w : Wire) (hw : w ≠ c) : s1.basis w = s.basis w := by simp [s1, writeBit, hw]
      have hclean' : ∀ d ∈ cs, s1.basis d = false := by
        intro d hd
        rw [hs1 d (fun h => hccs (h ▸ hd))]
        exact hclean d (by simp [hd])
      -- 第二步：高位递归
      obtain ⟨hphase, hsame, hsum⟩ := ih (a' :: as') cs c hnd' hx' hc' s1 m hclean'
      set t := run (addInPlace (a' :: as') (b' :: bs') cs c) m s1 with ht
      have heq (w : Wire) (hw : w ∉ b' :: bs') : t.basis w = s1.basis w := hsame w hw
      have htA : t.basis a = A := by rw [heq a habs, hs1 a hac]
      have htB : t.basis b = B := by rw [heq b hbbs, hs1 b hbc]
      have htC : t.basis cin = C := by rw [heq cin hcbs, hs1 cin hcc]
      have htK : t.basis c = carryBit A B C := by rw [heq c hcbs']; simp [s1, writeBit]
      -- 第三步：擦除本位进位（x、y、cin 仍是原值）
      have herase (record : List Bool) : run (eraseCarry a b cin c) record t =
          ⟨t.phase, writeBit t.basis c false⟩ :=
        eraseCarry_correct _ _ _ _ hac hbc hcc t (by rw [htA, htB, htC, htK]) record
      -- 第四步：写和位
      have hlast (record : List Bool) :
          run [CX a b, CX cin b] record ⟨t.phase, writeBit t.basis c false⟩ =
            ⟨t.phase, writeBit (writeBit t.basis c false) b (sumBit A B C)⟩ := by
        simp only [run]
        apply congrArg (State.mk t.phase)
        funext w
        by_cases hwb : w = b
        · subst hwb
          simp only [writeBit, Function.update_self, Function.update_of_ne hcb,
            Function.update_of_ne hac, Function.update_of_ne hbc, Function.update_of_ne hcc,
            htA, htB, htC, sumBit]
          cases A <;> cases B <;> cases C <;> rfl
        · simp [writeBit, Function.update, hwb]
      -- 组合：按右结合展开，各段记录由 run_take 收回
      have hm0 : measurementCount (majority a b cin c) = 0 := rfl
      simp only [addInPlace, List.append_assoc, run_append, run_take, hm0, List.take_zero,
        List.drop_zero]
      rw [hfirst, ← ht, herase, hlast]
      refine ⟨hphase, ?_, ?_⟩
      · intro w hw
        have hw' : w ≠ b ∧ w ∉ b' :: bs' := by simpa only [List.mem_cons, not_or] using hw
        change (writeBit (writeBit t.basis c false) b (sumBit A B C)) w = s.basis w
        rw [writeBit, Function.update_of_ne hw'.1]
        by_cases hwc : w = c
        · subst hwc; simp [writeBit, hzero]
        · rw [writeBit, Function.update_of_ne hwc, heq w hw'.2, hs1 w hwc]
      · have hbs_t : regValue (b' :: bs') (writeBit (writeBit t.basis c false) b (sumBit A B C)) =
            regValue (b' :: bs') t.basis := by
          apply regValue_congr
          intro w hw
          have hwb : w ≠ b := fun h => hbbs (h ▸ hw)
          have hwc : w ≠ c := fun h => hcbs' (h ▸ hw)
          simp [writeBit, hwb, hwc]
        have hx1 : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis :=
          regValue_congr _ _ _ (fun w hw => hs1 w (fun h => hcas (h ▸ hw)))
        have hy1 : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis :=
          regValue_congr _ _ _ (fun w hw => hs1 w (fun h => hcbs' (h ▸ hw)))
        have hc1 : s1.basis c = carryBit A B C := by simp [s1, writeBit]
        change (if (writeBit (writeBit t.basis c false) b (sumBit A B C)) b then 1 else 0) +
            2 * regValue (b' :: bs') (writeBit (writeBit t.basis c false) b (sumBit A B C)) = _
        rw [hbs_t, hsum, hx1, hy1, hc1]
        simp only [writeBit, Function.update_self, List.length_cons]
        have hnum := sum_value_step A B C (regValue (a' :: as') s.basis)
          (regValue (b' :: bs') s.basis) (b' :: bs').length
        simp only [List.length_cons] at hnum
        simpa only [regValue, List.foldr_cons, Bool.toNat, Bool.cond_eq_ite, A, B, C] using hnum


/-- x、cin 保持，y 原地得到低 n 位的和，进位链归零。 -/
theorem addInPlace_spec (x y carry : List Wire) (cin : Wire)
    (hnd : (cin :: (x ++ y ++ carry)).Nodup) (hx : x.length = y.length)
    (hc : carry.length + 1 = y.length) (X Y : Nat) (C : Bool) :
    (Triple (fun st => ((Holds.holds st x X ∧ Holds.holds st y Y) ∧ Holds.holds st cin C) ∧ Holds.holds st carry 0) (addInPlace x y carry cin)
      (fun st => ((Holds.holds st x X ∧ Holds.holds st y ((X + Y + C.toNat) % 2^y.length)) ∧ Holds.holds st cin C) ∧ Holds.holds st carry 0)) := by
  intro s m hP
  simp only [Holds.holds] at hP ⊢
  obtain ⟨⟨⟨hxv, hyv⟩, hcv⟩, hkv⟩ := hP
  have hclean : ∀ w ∈ carry, s.basis w = false := fun w hw => (regValue_zero _ _).mp hkv w hw
  obtain ⟨hp, hsame, hsum⟩ := addInPlace_correct x y carry cin hnd hx hc s m hclean
  have hn := List.nodup_cons.mp hnd
  have hn2 := List.nodup_append'.mp (by simpa only [List.append_assoc] using hn.2 : (x ++ (y ++ carry)).Nodup)
  have hyc := List.nodup_append'.mp hn2.2.1
  have hxy : ∀ w ∈ x, w ∉ y := fun w hw hy => List.disjoint_left.mp hn2.2.2 hw (List.mem_append_left _ hy)
  have hky : ∀ w ∈ carry, w ∉ y := fun w hw hy => List.disjoint_left.mp hyc.2.2 hy hw
  have hciny : cin ∉ y := fun h => hn.1 (by simp [h])
  refine ⟨hp, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (regValue_congr _ _ _ (fun w hw => hsame w (hxy w hw))).trans hxv
  · rw [hsum, hxv, hyv, hcv]
  · exact (hsame cin hciny).trans hcv
  · exact (regValue_congr _ _ _ (fun w hw => hsame w (hky w hw))).trans hkv

/-- y ← (y − x) mod 2^n：按位取反、加 x、再取反，¬(¬y + x) = y − x；两层 X 门不计资源。 -/
def subInPlace (x y carry : List Wire) (cin : Wire) : Program :=
  notRegister y ++ addInPlace x y carry cin ++ notRegister y

theorem addInPlace_counts (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    toffoliCount (addInPlace x y carry cin) = y.length - 1 ∧
    measurementCount (addInPlace x y carry cin) = y.length - 1 := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have hx0 : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      subst hx0
      simp [addInPlace, toffoliCount, measurementCount]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc)
      simp only [addInPlace, toffoliCount_append, measurementCount_append, this.1, this.2,
        eraseCarry, majority, toffoliCount, measurementCount, List.length_cons]
      omega

theorem subInPlace_counts (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    toffoliCount (subInPlace x y carry cin) = y.length - 1 ∧
    measurementCount (subInPlace x y carry cin) = y.length - 1 := by
  have h := addInPlace_counts x y carry cin hx hc
  simp only [subInPlace, toffoliCount_append, measurementCount_append,
    (notRegister_counts y).1, (notRegister_counts y).2, h.1, h.2, Nat.zero_add, Nat.add_zero, and_self]

/-- 非空寄存器时，程序恰好触及 cin、x、y 与进位链。 -/
theorem addInPlace_wires (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    wires (addInPlace x y carry cin) = (cin :: (x ++ y ++ carry)).toFinset := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases bs with
    | nil =>
      have hx0 : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
      have hc0 : carry = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
      subst hx0 hc0
      ext w
      simp [addInPlace, wires, Instr.wires]
    | cons b' bs' =>
      cases as with
      | nil => simp at hx
      | cons a' as' =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
      have := ih (a' :: as') cs c (by simpa using hx) (by simpa using hc)
      have hm : wires (majority a b cin c) = {a, b, cin, c} := by
        ext w; simp [majority, wires, Instr.wires]; tauto
      simp only [addInPlace, wires_append, this, hm, eraseCarry_wires]
      ext w
      simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        List.mem_toFinset, List.mem_cons, List.mem_append, Finset.notMem_empty, or_false]
      tauto

theorem subInPlace_wires (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    wires (subInPlace x y carry cin) = (cin :: (x ++ y ++ carry)).toFinset := by
  rw [subInPlace, wires_append, wires_append, addInPlace_wires x y carry cin hx hc, notRegister_wires]
  ext w
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, List.mem_append]
  tauto



/-- 受控常数加：T 是零寄存器，受 c 控制装入 K，原地加到 y，再同样受控清 T；不增加 Toffoli。 -/
def maskedAddConst (c : Wire) (T y carry : List Wire) (cin : Wire) (K : Nat) : Program :=
  maskedConstant c T K ++ addInPlace T y carry cin ++ maskedConstant c T K

def maskedSubConst (c : Wire) (T y carry : List Wire) (cin : Wire) (K : Nat) : Program :=
  maskedConstant c T K ++ subInPlace T y carry cin ++ maskedConstant c T K



private theorem masked_load (c cin : Wire) (T y carry : List Wire)
    (hnd : (c :: cin :: (T ++ y ++ carry)).Nodup) (K : Nat) (hK : K < 2^T.length)
    (C : Bool) (V Y : Nat) :
    (Triple (fun st => (((Holds.holds st c C ∧ Holds.holds st T V) ∧ Holds.holds st y Y) ∧ Holds.holds st cin false) ∧ Holds.holds st carry 0) (maskedConstant c T K)
      (fun st => (((Holds.holds st c C ∧ Holds.holds st T (V ^^^ (if C then K else 0))) ∧ Holds.holds st y Y) ∧ Holds.holds st cin false) ∧ Holds.holds st carry 0)) := by
  intro s m h
  simp only [Holds.holds] at h ⊢
  have hc := List.nodup_cons.mp hnd
  have hcin := List.nodup_cons.mp hc.2
  have hn2 := List.nodup_append'.mp (by simpa only [List.append_assoc] using hcin.2 : (T ++ (y ++ carry)).Nodup)
  have hcT : c ∉ T := fun hh => hc.1 (by simp [hh])
  have hcinT : cin ∉ T := fun hh => hcin.1 (by simp [hh])
  have hyT : ∀ w ∈ y, w ∉ T := fun w hw hT => List.disjoint_left.mp hn2.2.2 hT (List.mem_append_left _ hw)
  have hkT : ∀ w ∈ carry, w ∉ T := fun w hw hT => List.disjoint_left.mp hn2.2.2 hT (List.mem_append_right _ hw)
  obtain ⟨hp, he, hv⟩ := maskedConstant_correct c T K hn2.1 hcT hK s m
  refine ⟨hp, ⟨⟨⟨(he c hcT).trans h.1.1.1.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hv, h.1.1.1.2, h.1.1.1.1]
  · exact (regValue_congr _ _ _ (fun w hw => he w (hyT w hw))).trans h.1.1.2
  · exact (he cin hcinT).trans h.1.2
  · exact (regValue_congr _ _ _ (fun w hw => he w (hkT w hw))).trans h.2

private theorem masked_add (c cin : Wire) (T y carry : List Wire)
    (hnd : (c :: cin :: (T ++ y ++ carry)).Nodup) (hT : T.length = y.length)
    (hc : carry.length + 1 = y.length) (C : Bool) (V Y : Nat) :
    (Triple (fun st => (((Holds.holds st c C ∧ Holds.holds st T V) ∧ Holds.holds st y Y) ∧ Holds.holds st cin false) ∧ Holds.holds st carry 0) (addInPlace T y carry cin)
      (fun st => (((Holds.holds st c C ∧ Holds.holds st T V) ∧ Holds.holds st y ((Y + V) % 2^y.length)) ∧ Holds.holds st cin false) ∧ Holds.holds st carry 0)) := by
  intro s m h
  simp only [Holds.holds] at h ⊢
  have hn := List.nodup_cons.mp hnd
  obtain ⟨hp, hpost⟩ := addInPlace_spec T y carry cin hn.2 hT hc V Y false s m
    ⟨⟨⟨h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩
  simp only [Holds.holds, Bool.toNat_false, Nat.add_zero, Nat.add_comm V Y] at hpost
  have hcw : c ∉ wires (addInPlace T y carry cin) := by
    rw [addInPlace_wires T y carry cin hT hc]
    exact fun hh => hn.1 (List.mem_toFinset.mp hh)
  exact ⟨hp, ⟨⟨⟨(run_preserves_outside _ m s c hcw).trans h.1.1.1.1, hpost.1.1.1⟩, hpost.1.1.2⟩,
    hpost.1.2⟩, hpost.2⟩

/-- 控制为真时 y 加上常数 K，为假时不变；T 与进位链回零。 -/
theorem maskedAddConst_spec (c cin : Wire) (T y carry : List Wire)
    (hnd : (c :: cin :: (T ++ y ++ carry)).Nodup) (hT : T.length = y.length)
    (hc : carry.length + 1 = y.length) (K : Nat) (hK : K < 2^T.length) (C : Bool) (Y : Nat) :
    (Triple (fun st => (((Holds.holds st c C ∧ Holds.holds st T 0) ∧ Holds.holds st y Y) ∧ Holds.holds st cin false) ∧ Holds.holds st carry 0) (maskedAddConst c T y carry cin K)
      (fun st => (((Holds.holds st c C ∧ Holds.holds st T 0) ∧ Holds.holds st y ((Y + (if C then K else 0)) % 2^y.length)) ∧ Holds.holds st cin false) ∧ Holds.holds st carry 0)) := by
  have h1 := masked_load c cin T y carry hnd K hK C 0 Y
  have h2 := masked_add c cin T y carry hnd hT hc C (if C then K else 0) Y
  have h3 := masked_load c cin T y carry hnd K hK C (if C then K else 0)
    ((Y + (if C then K else 0)) % 2^y.length)
  simp only [Nat.zero_xor, Nat.xor_self] at h1 h3
  simpa only [maskedAddConst, List.append_assoc] using h1.seq (h2.seq h3)

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SignedWord.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Clifford source complement controlled by a live sign/control bit. -/
def signComplement (q : Wire) (x : List Wire) : Program := x.map (Instr.CX q)

private theorem signComplement_run (q : Wire) (x : List Wire) (hq : q∉x)
    (s : State) (m : List Bool) :
    run (signComplement q x) m s = if s.basis q then run (notRegister x) m s else s := by
  induction x generalizing s with
  | nil => cases s.basis q <;> rfl
  | cons a x ih =>
    have hqa : q≠a := fun h => hq (by simp [h])
    have hqt : q∉x := fun h => hq (List.mem_cons_of_mem _ h)
    simp only [signComplement,List.map_cons,run]
    change run (signComplement q x) m
      ⟨s.phase,writeBit s.basis a (s.basis a ^^ s.basis q)⟩ = _
    rw [ih hqt]
    cases hs : s.basis q <;> simp [hs,writeBit,hqa,notRegister,run]

/-- Exact source complement, with every outside bit and sign restored. -/
theorem signComplement_correct (q : Wire) (x : List Wire) (hn : x.Nodup)
    (hq : q∉x) (s : State) (m : List Bool) :
    (run (signComplement q x) m s).phase=s.phase ∧
      (∀ a,a∉x → (run (signComplement q x) m s).basis a=s.basis a) ∧
      regValue x (run (signComplement q x) m s).basis=
        if s.basis q then 2^x.length-1-regValue x s.basis else regValue x s.basis := by
  rw [signComplement_run q x hq]
  cases hs : s.basis q with
  | false => simp
  | true =>
    rw [notRegister_correct x hn]
    refine ⟨rfl,?_,?_⟩
    · intro a ha
      simp [ha]
    · change regValue x (fun a => if a∈x then !s.basis a else s.basis a)=_
      rw [regValue_congr x _ (fun a => !s.basis a) (by intro a ha; simp [ha]),
        regValue_complement]
      simp

theorem signComplement_counts (q : Wire) (x : List Wire) :
    toffoliCount (signComplement q x)=0 ∧ measurementCount (signComplement q x)=0 := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a x ih => simpa [signComplement,toffoliCount,measurementCount] using ih

theorem signComplement_wires_subset (q : Wire) (x : List Wire) :
    wires (signComplement q x)⊆(q::x).toFinset := by
  induction x with
  | nil => simp [signComplement,wires]
  | cons a x ih =>
    intro b hb
    simp only [signComplement,List.map_cons,wires,Instr.wires,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with (rfl|rfl)|hb
    · simp
    · simp
    · have hh := ih hb
      simp only [List.mem_toFinset,List.mem_cons] at hh ⊢
      tauto

def signSourceValue (w : Nat) (Q : Bool) (X : Nat) : Nat :=
  if Q then 2^w-1-X else X

def signedWordValue (w : Nat) (Q : Bool) (X Y : Nat) : Nat :=
  if Q then (Y+2^w-X)%2^w else (Y+X)%2^w

private theorem signSource_twice (w : Nat) (Q : Bool) (X : Nat) (hX : X<2^w) :
    signSourceValue w Q (signSourceValue w Q X)=X := by
  cases Q with
  | false => rfl
  | true =>
    change 2^w-1-(2^w-1-X)=X
    omega

private theorem signSource_add (w : Nat) (Q : Bool) (X Y : Nat) (hX : X<2^w) :
    (signSourceValue w Q X+Y+Q.toNat)%2^w=signedWordValue w Q X Y := by
  cases Q with
  | false => simp [signSourceValue,signedWordValue,Nat.add_comm]
  | true =>
    change (2^w-1-X+Y+1)%2^w=(Y+2^w-X)%2^w
    congr 1
    omega

private theorem complementSource_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (Q : Bool) (X Y : Nat) :
    (Triple (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0) (signComplement q x)
      (fun st => ((Holds.holds st q Q ∧ Holds.holds st x (signSourceValue x.length Q X)) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0)) := by
  intro s m h
  simp only [Holds.holds] at h ⊢
  have hl := List.nodup_cons.mp hn
  have hx := (List.nodup_append'.mp (List.nodup_append'.mp hl.2).1).1
  have hq : q∉x := fun hm => hl.1 (by simp [hm])
  have hy : ∀ a∈y,a∉x := by
    intro a ha hm
    exact List.disjoint_left.mp (List.nodup_append'.mp
      (List.nodup_append'.mp hl.2).1).2.2 hm ha
  have hc : ∀ a∈carry,a∉x := by
    intro a ha hm
    exact List.disjoint_left.mp (List.nodup_append'.mp hl.2).2.2
      (List.mem_append_left _ hm) ha
  obtain ⟨hp,he,hv⟩ := signComplement_correct q x hx hq s m
  refine ⟨hp,⟨⟨⟨(he q hq).trans h.1.1.1,?_⟩,?_⟩,?_⟩⟩
  · simpa only [h.1.1.1,h.1.1.2,signSourceValue] using hv
  · exact (regValue_congr _ _ _ (fun a ha => he a (hy a ha))).trans h.1.2
  · exact (regValue_congr _ _ _ (fun a ha => he a (hc a ha))).trans h.2

private theorem signCore_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (hx : x.length=y.length)
    (hc : carry.length+1=y.length) (Q : Bool) (X Y : Nat) :
    (Triple (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0) (addInPlace x y carry q)
      (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y ((X+Y+Q.toNat)%2^y.length)) ∧ Holds.holds st carry 0)) := by
  intro s m h
  obtain ⟨hp,ho⟩ := addInPlace_spec x y carry q hn hx hc X Y Q s m
    ⟨⟨⟨h.1.1.2,h.1.2⟩,h.1.1.1⟩,h.2⟩
  exact ⟨hp,⟨⟨⟨ho.1.2,ho.1.1.1⟩,ho.1.1.2⟩,ho.2⟩⟩

/-- q=false adds source x; q=true subtracts x. Control q doubles as carry-in.
The source mask is never materialized. -/
def signedAdd (q : Wire) (x y carry : List Wire) : Program :=
  signComplement q x ++ addInPlace x y carry q ++ signComplement q x

/-- All-value modular signed add/sub with source/control/work and sign restored
for every measurement record. Bounds follow from the physical words. -/
theorem signedAdd_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (hx : x.length=y.length)
    (hc : carry.length+1=y.length) (Q : Bool) (X Y : Nat) :
    (Triple (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0) (signedAdd q x y carry)
      (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y (signedWordValue y.length Q X Y)) ∧ Holds.holds st carry 0)) := by
  intro s m h
  have hX : X<2^y.length := by
    have hh := regValue_lt x s.basis
    rw [show regValue x s.basis=X from h.1.1.2,hx] at hh
    exact hh
  let V := signSourceValue y.length Q X
  have h1 := complementSource_spec q x y carry hn Q X Y
  rw [hx] at h1
  have h2 := signCore_spec q x y carry hn hx hc Q V Y
  have h3 := complementSource_spec q x y carry hn Q V ((V+Y+Q.toNat)%2^y.length)
  dsimp only [V] at h3
  rw [hx,signSource_twice y.length Q X hX] at h3
  have hall := (h1.seq h2).seq h3
  rw [signSource_add y.length Q X Y hX] at hall
  simpa only [signedAdd,List.append_assoc] using hall s m h

private theorem complementTarget_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (Q : Bool) (X Y : Nat) :
    (Triple (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0) (notRegister y)
      (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y (2^y.length-1-Y)) ∧ Holds.holds st carry 0)) := by
  intro s m h
  simp only [Holds.holds] at h ⊢
  have hl := List.nodup_cons.mp hn
  have hxy := List.nodup_append'.mp (List.nodup_append'.mp hl.2).1
  have hyc := List.nodup_append'.mp hl.2
  have hqy : q∉y := fun hm => hl.1 (by simp [hm])
  have hcx : ∀ a∈x,a∉y := fun a ha hm => List.disjoint_left.mp hxy.2.2 ha hm
  have hcy : ∀ a∈carry,a∉y := fun a ha hm =>
    List.disjoint_left.mp hyc.2.2 (List.mem_append_right _ hm) ha
  rw [notRegister_correct y hxy.2.1]
  refine ⟨rfl,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
  · simp [hqy,h.1.1.1]
  · exact (regValue_congr _ _ _ (fun a ha => by simp [hcx a ha])).trans h.1.1.2
  · rw [regValue_congr y _ (fun a => !s.basis a) (by intro a ha; simp [ha]),
      regValue_complement,h.1.2]
  · exact (regValue_congr _ _ _ (fun a ha => by simp [hcy a ha])).trans h.2

private theorem complement_add_sub (N X Y : Nat) (hN : 0<N) (hX : X<N) (hY : Y<N) :
    N-1-((X+(N-1-Y))%N)=(Y+N-X)%N := by
  by_cases h : X≤Y
  · rw [Nat.mod_eq_of_lt (show X+(N-1-Y)<N by omega),
      show Y+N-X=(Y-X)+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show X+(N-1-Y)=(X-1-Y)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show X-1-Y<N by omega),
      Nat.mod_eq_of_lt (show Y+N-X<N by omega)]
    omega

private theorem complement_sub_add (N X Y : Nat) (hN : 0<N) (hX : X<N) (hY : Y<N) :
    N-1-((N-1-Y+N-X)%N)=(Y+X)%N := by
  by_cases hs : Y+X<N
  · rw [show N-1-Y+N-X=(N-1-(Y+X))+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show N-1-(Y+X)<N by omega),Nat.mod_eq_of_lt hs]
    omega
  · rw [Nat.mod_eq_of_lt (show N-1-Y+N-X<N by omega),
      show Y+X=(Y+X-N)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show Y+X-N<N by omega)]
    omega

private theorem signed_complement_inverse (w : Nat) (Q : Bool) (X Y : Nat)
    (hX : X<2^w) (hY : Y<2^w) :
    2^w-1-signedWordValue w Q X (2^w-1-Y)=signedWordValue w (!Q) X Y := by
  cases Q with
  | false =>
    simpa [signedWordValue,Nat.add_comm] using complement_add_sub (2^w) X Y
      (by positivity) hX hY
  | true =>
    simpa [signedWordValue] using complement_sub_add (2^w) X Y (by positivity) hX hY

/-- The inverse uses the identical signed core conjugated by target X gates.
This avoids assuming an unavailable arbitrary-cin subInPlace specification. -/
def signedSub (q : Wire) (x y carry : List Wire) : Program :=
  notRegister y ++ signedAdd q x y carry ++ notRegister y

theorem signedSub_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (hx : x.length=y.length)
    (hc : carry.length+1=y.length) (Q : Bool) (X Y : Nat) :
    (Triple (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0) (signedSub q x y carry)
      (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y (signedWordValue y.length (!Q) X Y)) ∧ Holds.holds st carry 0)) := by
  intro s m h
  have hX : X<2^y.length := by
    have hh := regValue_lt x s.basis
    rw [show regValue x s.basis=X from h.1.1.2,hx] at hh
    exact hh
  have hY : Y<2^y.length := by
    have hh := regValue_lt y s.basis
    rw [show regValue y s.basis=Y from h.1.2] at hh
    exact hh
  have h1 := complementTarget_spec q x y carry hn Q X Y
  have h2 := signedAdd_spec q x y carry hn hx hc Q X (2^y.length-1-Y)
  have h3 := complementTarget_spec q x y carry hn Q X
    (signedWordValue y.length Q X (2^y.length-1-Y))
  rw [signed_complement_inverse y.length Q X Y hX hY] at h3
  have hall := (h1.seq h2).seq h3
  simpa only [signedSub,List.append_assoc] using hall s m h

/-- Full-support identities include all measurement correction wires. -/
theorem signedWord_wires (q : Wire) (x y carry : List Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    wires (signedAdd q x y carry)=(q::(x++y++carry)).toFinset ∧
      wires (signedSub q x y carry)=(q::(x++y++carry)).toFinset := by
  have ha := addInPlace_wires x y carry q hx hc
  have hs := signComplement_wires_subset q x
  have hfull : wires (signedAdd q x y carry)=(q::(x++y++carry)).toFinset := by
    simp only [signedAdd,wires_append,ha]
    ext a
    have ht : a∈wires (signComplement q x) → a∈(q::(x++y++carry)).toFinset := by
      intro hm
      have hh := hs hm
      simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at hh ⊢
      tauto
    simp only [Finset.mem_union]
    tauto
  refine ⟨hfull,?_⟩
  simp only [signedSub,wires_append,hfull,notRegister_wires]
  ext a
  simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons,List.mem_append]
  tauto

theorem signedWord_counts (q : Wire) (x y carry : List Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    toffoliCount (signedAdd q x y carry)=y.length-1 ∧
      measurementCount (signedAdd q x y carry)=y.length-1 ∧
      toffoliCount (signedSub q x y carry)=y.length-1 ∧
      measurementCount (signedSub q x y carry)=y.length-1 := by
  have hs := signComplement_counts q x
  have ha := addInPlace_counts x y carry q hx hc
  have hn := notRegister_counts y
  simp [signedAdd,signedSub,toffoliCount_append,measurementCount_append,
    hs.1,hs.2,ha.1,ha.2,hn.1,hn.2]

/-- Standard two's-complement interpretation of a canonical unsigned word. -/
def signedDecode (w X : Nat) : Int :=
  if X<2^(w-1) then (X:Int) else (X:Int)-(2^w:Nat)

/-- Integer operation implemented by the same live control q. -/
def signedIntegerValue (Q : Bool) (A B : Int) : Int := if Q then B-A else B+A

private theorem word_modulus_double (w : Nat) (hw : 0<w) :
    2^w=2*2^(w-1) := by
  calc
    2^w = 2^((w-1)+1) := by congr 1; omega
    _ = 2^(w-1)*2 := pow_succ _ _
    _ = 2*2^(w-1) := Nat.mul_comm _ _

/-- Decode is a different representative of exactly the same modular word. -/
theorem signedDecode_emod (w X : Nat) :
    signedDecode w X % (2^w:Nat)=(X:Int)%(2^w:Nat) := by
  unfold signedDecode
  split_ifs with h
  · rfl
  · rw [Int.sub_emod]
    simp

/-- The decode interval is half-open, including the most negative value. -/
theorem signedDecode_range (w X : Nat) (hw : 0<w) (hX : X<2^w) :
    -((2^(w-1):Nat):Int)≤signedDecode w X ∧
      signedDecode w X<((2^(w-1):Nat):Int) := by
  have hp := word_modulus_double w hw
  unfold signedDecode
  split_ifs with h
  · omega
  · omega

/-- All canonical words satisfy the integer modular relation, without a
no-overflow hypothesis. Overflow is handled by the full physical word. -/
theorem signedWordValue_emod (w : Nat) (Q : Bool) (X Y : Nat) (hX : X<2^w) :
    (signedWordValue w Q X Y : Int)%(2^w:Nat)=
      signedIntegerValue Q (X:Int) (Y:Int)%(2^w:Nat) := by
  cases Q with
  | false =>
    simp only [signedWordValue,signedIntegerValue,Bool.false_eq_true,if_false]
    rw [Int.natCast_emod]
    simp only [Nat.cast_add,Int.emod_emod]
  | true =>
    simp only [signedWordValue,signedIntegerValue,if_true]
    rw [Int.natCast_emod,Int.emod_emod,
      Nat.cast_sub (show X≤Y+2^w by omega),Nat.cast_add]
    rw [show (Y:Int)+(2^w:Nat)-(X:Int)=((Y:Int)-(X:Int))+(2^w:Nat) by ring]
    rw [Int.add_emod]
    simp

/-- The same modular relation for signed source and target representatives. -/
theorem signedWordValue_decode_emod (w : Nat) (Q : Bool) (X Y : Nat)
    (hX : X<2^w) :
    signedDecode w (signedWordValue w Q X Y)%(2^w:Nat)=
      signedIntegerValue Q (signedDecode w X) (signedDecode w Y)%(2^w:Nat) := by
  rw [signedDecode_emod,signedWordValue_emod w Q X Y hX]
  cases Q with
  | false =>
    simp only [signedIntegerValue,Bool.false_eq_true,if_false]
    calc
      ((Y:Int)+(X:Int))%(2^w:Nat) =
          ((Y:Int)%(2^w:Nat)+(X:Int)%(2^w:Nat))%(2^w:Nat) := Int.add_emod _ _ _
      _ = (signedDecode w Y%(2^w:Nat)+signedDecode w X%(2^w:Nat))%(2^w:Nat) := by
        rw [signedDecode_emod,signedDecode_emod]
      _ = (signedDecode w Y+signedDecode w X)%(2^w:Nat) := (Int.add_emod _ _ _).symm
  | true =>
    simp only [signedIntegerValue,if_true]
    calc
      ((Y:Int)-(X:Int))%(2^w:Nat) =
          ((Y:Int)%(2^w:Nat)-(X:Int)%(2^w:Nat))%(2^w:Nat) := Int.sub_emod _ _ _
      _ = (signedDecode w Y%(2^w:Nat)-signedDecode w X%(2^w:Nat))%(2^w:Nat) := by
        rw [signedDecode_emod,signedDecode_emod]
      _ = (signedDecode w Y-signedDecode w X)%(2^w:Nat) := (Int.sub_emod _ _ _).symm

/-- A proved integer range converts modular gate correctness into exact signed
arithmetic. This internal range is to be discharged by the rail invariant. -/
theorem signedWordValue_lift (w : Nat) (Q : Bool) (X Y : Nat)
    (hw : 0<w) (hX : X<2^w)
    (hlo : -((2^(w-1):Nat):Int)≤
      signedIntegerValue Q (signedDecode w X) (signedDecode w Y))
    (hhi : signedIntegerValue Q (signedDecode w X) (signedDecode w Y)<
      ((2^(w-1):Nat):Int)) :
    signedDecode w (signedWordValue w Q X Y)=
      signedIntegerValue Q (signedDecode w X) (signedDecode w Y) := by
  let H : Int := (2^(w-1):Nat)
  let M : Int := (2^w:Nat)
  let D := signedDecode w (signedWordValue w Q X Y)
  let R := signedIntegerValue Q (signedDecode w X) (signedDecode w Y)
  have hZ : signedWordValue w Q X Y<2^w := by
    unfold signedWordValue
    split <;> exact Nat.mod_lt _ (by positivity)
  have hd := signedDecode_range w (signedWordValue w Q X Y) hw hZ
  have hm : D%M=R%M := signedWordValue_decode_emod w Q X Y hX
  have hpow := congrArg (fun a : Nat => (a:Int)) (word_modulus_double w hw)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hpow
  change -H≤D ∧ D<H at hd
  change -H≤R at hlo
  change R<H at hhi
  change M=2*H at hpow
  have hshift : (D+H)%M=(R+H)%M := by
    calc
      (D+H)%M = (D%M+H%M)%M := Int.add_emod _ _ _
      _ = (R%M+H%M)%M := congrArg (fun a => (a+H%M)%M) hm
      _ = (R+H)%M := (Int.add_emod _ _ _).symm
  have hd0 : 0≤D+H := by omega
  have hdlt : D+H<M := by omega
  have hr0 : 0≤R+H := by omega
  have hrlt : R+H<M := by omega
  rw [Int.emod_eq_of_lt hd0 hdlt,Int.emod_eq_of_lt hr0 hrlt] at hshift
  change D=R
  omega

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/BitcoinPrimes.lean
noncomputable section

namespace ECDSAAdd
namespace Secp256k1

private theorem lucasFromFactors (n a : Nat) (factors : List Nat)
    (ha : (a : ZMod n) ^ (n - 1) = 1)
    (hn1 : n - 1 ≠ 0)
    (hprod : factors.prod = n - 1)
    (hprime : ∀ q ∈ factors, Nat.Prime q)
    (hpow : ∀ q ∈ factors, (a : ZMod n) ^ ((n - 1) / q) ≠ 1) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) ha
  intro q hq hqdiv
  have hmemPF : q ∈ Nat.primeFactorsList (n - 1) :=
    (Nat.mem_primeFactorsList_iff_dvd hn1 hq).mpr hqdiv
  have hperm : List.Perm factors (Nat.primeFactorsList (n - 1)) :=
    Nat.primeFactorsList_unique hprod hprime
  exact hpow q (hperm.symm.mem_iff.mp hmemPF)

private theorem prime_cert_01 : Nat.Prime 13 := by
  apply lucasFromFactors 13 2 [2, 2, 3]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · intro q hq
    have hcases : q = 2 ∨ q = 3 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_02 : Nat.Prime 17 := by
  apply lucasFromFactors 17 3 [2, 2, 2, 2]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 := by simpa using hq
    rcases hcases with rfl
    · exact Nat.prime_two
  · intro q hq
    have hcases : q = 2 := by simpa using hq
    rcases hcases with rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_03 : Nat.Prime 19 := by
  apply lucasFromFactors 19 2 [2, 3, 3]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · intro q hq
    have hcases : q = 2 ∨ q = 3 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_05 : Nat.Prime 29 := by
  apply lucasFromFactors 29 2 [2, 2, 7]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 7 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_seven
  · intro q hq
    have hcases : q = 2 ∨ q = 7 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_06 : Nat.Prime 31 := by
  apply lucasFromFactors 31 3 [2, 3, 5]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_08 : Nat.Prime 41 := by
  apply lucasFromFactors 41 6 [2, 2, 2, 5]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
  · intro q hq
    have hcases : q = 2 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_09 : Nat.Prime 53 := by
  apply lucasFromFactors 53 2 [2, 2, 13]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 13 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact prime_cert_01
  · intro q hq
    have hcases : q = 2 ∨ q = 13 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_11 : Nat.Prime 67 := by
  apply lucasFromFactors 67 2 [2, 3, 11]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 11 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_eleven
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 11 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_13 : Nat.Prime 83 := by
  apply lucasFromFactors 83 2 [2, 41]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 41 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact prime_cert_08
  · intro q hq
    have hcases : q = 2 ∨ q = 41 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_14 : Nat.Prime 97 := by
  apply lucasFromFactors 97 5 [2, 2, 2, 2, 2, 3]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · intro q hq
    have hcases : q = 2 ∨ q = 3 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_15 : Nat.Prime 101 := by
  apply lucasFromFactors 101 2 [2, 2, 5, 5]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
  · intro q hq
    have hcases : q = 2 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_16 : Nat.Prime 103 := by
  apply lucasFromFactors 103 5 [2, 3, 17]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 17 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_02
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 17 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_19 : Nat.Prime 131 := by
  apply lucasFromFactors 131 2 [2, 5, 13]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 13 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact prime_cert_01
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 13 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_22 : Nat.Prime 239 := by
  apply lucasFromFactors 239 7 [2, 7, 17]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 7 ∨ q = 17 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_seven
    · exact prime_cert_02
  · intro q hq
    have hcases : q = 2 ∨ q = 7 ∨ q = 17 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_23 : Nat.Prime 271 := by
  apply lucasFromFactors 271 6 [2, 3, 3, 3, 5]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_25 : Nat.Prime 419 := by
  apply lucasFromFactors 419 2 [2, 11, 19]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 11 ∨ q = 19 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_eleven
    · exact prime_cert_03
  · intro q hq
    have hcases : q = 2 ∨ q = 11 ∨ q = 19 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_26 : Nat.Prime 443 := by
  apply lucasFromFactors 443 2 [2, 13, 17]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 13 ∨ q = 17 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact prime_cert_01
    · exact prime_cert_02
  · intro q hq
    have hcases : q = 2 ∨ q = 13 ∨ q = 17 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_30 : Nat.Prime 887 := by
  apply lucasFromFactors 887 5 [2, 443]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 443 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact prime_cert_26
  · intro q hq
    have hcases : q = 2 ∨ q = 443 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_31 : Nat.Prime 971 := by
  apply lucasFromFactors 971 6 [2, 5, 97]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 97 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact prime_cert_14
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 97 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_32 : Nat.Prime 1373 := by
  apply lucasFromFactors 1373 2 [2, 2, 7, 7, 7]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 7 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_seven
  · intro q hq
    have hcases : q = 2 ∨ q = 7 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_34 : Nat.Prime 1627 := by
  apply lucasFromFactors 1627 3 [2, 3, 271]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 271 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_23
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 271 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_37 : Nat.Prime 2621 := by
  apply lucasFromFactors 2621 2 [2, 2, 5, 131]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 131 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact prime_cert_19
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 131 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_38 : Nat.Prime 2657 := by
  apply lucasFromFactors 2657 3 [2, 2, 2, 2, 2, 83]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 83 := by simpa using hq
    rcases hcases with rfl | rfl
    · exact Nat.prime_two
    · exact prime_cert_13
  · intro q hq
    have hcases : q = 2 ∨ q = 83 := by simpa using hq
    rcases hcases with rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_42 : Nat.Prime 4423 := by
  apply lucasFromFactors 4423 3 [2, 3, 11, 67]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 67 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_eleven
    · exact prime_cert_11
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 67 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_43 : Nat.Prime 5323 := by
  apply lucasFromFactors 5323 5 [2, 3, 887]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 887 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_30
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 887 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_44 : Nat.Prime 7723 := by
  apply lucasFromFactors 7723 3 [2, 3, 3, 3, 11, 13]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 13 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_eleven
    · exact prime_cert_01
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 13 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_46 : Nat.Prime 13441 := by
  apply lucasFromFactors 13441 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
    · exact Nat.prime_seven
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_48 : Nat.Prime 20113 := by
  apply lucasFromFactors 20113 10 [2, 2, 2, 2, 3, 419]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 419 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_25
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 419 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_49 : Nat.Prime 24809 := by
  apply lucasFromFactors 24809 6 [2, 2, 2, 7, 443]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 7 ∨ q = 443 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_seven
    · exact prime_cert_26
  · intro q hq
    have hcases : q = 2 ∨ q = 7 ∨ q = 443 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_51 : Nat.Prime 41201 := by
  apply lucasFromFactors 41201 3 [2, 2, 2, 2, 5, 5, 103]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 103 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact prime_cert_16
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 103 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_53 : Nat.Prime 96557 := by
  apply lucasFromFactors 96557 2 [2, 2, 101, 239]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 101 ∨ q = 239 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact prime_cert_15
    · exact prime_cert_22
  · intro q hq
    have hcases : q = 2 ∨ q = 101 ∨ q = 239 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_56 : Nat.Prime 1206781 := by
  apply lucasFromFactors 1206781 10 [2, 2, 3, 5, 20113]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 20113 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
    · exact prime_cert_48
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 20113 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_59 : Nat.Prime 7240687 := by
  apply lucasFromFactors 7240687 3 [2, 3, 1206781]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 1206781 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_56
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 1206781 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_60 : Nat.Prime 13331831 := by
  apply lucasFromFactors 13331831 13 [2, 5, 971, 1373]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 971 ∨ q = 1373 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact prime_cert_31
    · exact prime_cert_32
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 971 ∨ q = 1373 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_62 : Nat.Prime 107590001 := by
  apply lucasFromFactors 107590001 3 [2, 2, 2, 2, 5, 5, 5, 5, 7, 29, 53]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 29 ∨ q = 53 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact Nat.prime_seven
    · exact prime_cert_05
    · exact prime_cert_09
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 29 ∨ q = 53 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_66 : Nat.Prime 173378833005251801 := by
  apply lucasFromFactors 173378833005251801 6 [2, 2, 2, 5, 5, 2621, 24809, 13331831]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 2621 ∨ q = 24809 ∨ q = 13331831 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_five
    · exact prime_cert_37
    · exact prime_cert_49
    · exact prime_cert_60
  · intro q hq
    have hcases : q = 2 ∨ q = 5 ∨ q = 2621 ∨ q = 24809 ∨ q = 13331831 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_68 : Nat.Prime 22149492674086928081353 := by
  apply lucasFromFactors 22149492674086928081353 5 [2, 2, 2, 3, 5323, 173378833005251801]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5323 ∨ q = 173378833005251801 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_43
    · exact prime_cert_66
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5323 ∨ q = 173378833005251801 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_69 : Nat.Prime 132896956044521568488119 := by
  apply lucasFromFactors 132896956044521568488119 6 [2, 3, 22149492674086928081353]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 22149492674086928081353 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact prime_cert_68
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 22149492674086928081353 := by simpa using hq
    rcases hcases with rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_72 : Nat.Prime 255515944373312847190720520512484175977 := by
  apply lucasFromFactors 255515944373312847190720520512484175977 3 [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557, 7240687, 107590001]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 1627 ∨ q = 2657 ∨ q = 4423 ∨ q = 41201 ∨ q = 96557 ∨ q = 7240687 ∨ q = 107590001 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_seven
    · exact Nat.prime_eleven
    · exact prime_cert_34
    · exact prime_cert_38
    · exact prime_cert_42
    · exact prime_cert_51
    · exact prime_cert_53
    · exact prime_cert_59
    · exact prime_cert_62
  · intro q hq
    have hcases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 1627 ∨ q = 2657 ∨ q = 4423 ∨ q = 41201 ∨ q = 96557 ∨ q = 7240687 ∨ q = 107590001 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


private theorem prime_cert_73 : Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  apply lucasFromFactors 205115282021455665897114700593932402728804164701536103180137503955397371 10 [2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977]
  · reduce_mod_char
  · norm_num
  · norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 29 ∨ q = 31 ∨ q = 7723 ∨ q = 132896956044521568488119 ∨ q = 255515944373312847190720520512484175977 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
    · exact prime_cert_05
    · exact prime_cert_06
    · exact prime_cert_44
    · exact prime_cert_69
    · exact prime_cert_72
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 29 ∨ q = 31 ∨ q = 7723 ∨ q = 132896956044521568488119 ∨ q = 255515944373312847190720520512484175977 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      reduce_mod_char
      decide


theorem p_prime : Nat.Prime p := by
  apply lucasFromFactors p 3 [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371]
  · unfold p
    reduce_mod_char
  · unfold p
    norm_num
  · unfold p
    norm_num
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13441 ∨ q = 205115282021455665897114700593932402728804164701536103180137503955397371 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_seven
    · exact prime_cert_46
    · exact prime_cert_73
  · intro q hq
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13441 ∨ q = 205115282021455665897114700593932402728804164701536103180137503955397371 := by simpa using hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold p
      reduce_mod_char
      decide

/-- The fixed secp256k1 base field, derived without exporting the raw primality `Fact`. -/
instance certifiedFpField : Field Fp := by
  letI : Fact (Nat.Prime p) := ⟨p_prime⟩
  infer_instance


end Secp256k1
end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/Compare.lean
noncomputable section

namespace ECDSAAdd.Arithmetic
open Instr

/-- 读出最高进位：无控制时 target ^= ¬top；有控制时 target ^= control ∧ ¬top。 -/
def flipBelow : Option Wire → Wire → Wire → Program
  | none, top, t => [.X t, .CX top t]
  | some c, top, t => [.CX c t, .CCX c top t]

/-- Gidney 比较链：每位用 majority 算进位、递归到最高位，递归到底时 cin 就是最高进位，
读出后按相反顺序用现有 eraseCarry 擦除。三个输入寄存器全程不变。 -/
def compareChain (control : Option Wire) : List Wire → List Wire → List Wire → Wire → Wire → Program
  | a :: as, b :: bs, c :: cs, cin, target =>
      majority a b cin c ++ compareChain control as bs cs c target ++ eraseCarry a b cin c
  | [], [], [], cin, target => flipBelow control cin target
  | _, _, _, _, _ => []

/-- target ^= [x < y]（有 control 时为 control ∧ [x < y]）：y 按位取反、cin 置 1，
进位链算的是 x + ¬y + 1，最高进位 = [x ≥ y]；读出后擦除并还原 y、cin。 -/
def compareLt (control : Option Wire) (x y carry : List Wire) (cin target : Wire) : Program :=
  notRegister (cin :: y) ++ compareChain control x y carry cin target ++ notRegister (cin :: y)

/-- 与经典常量比较：常量装进零寄存器 T，比较后再卸载。 -/
def compareLtConst (control : Option Wire) (x T carry : List Wire) (cin target : Wire) (K : Nat) : Program :=
  xorConstant T K ++ compareLt control x T carry cin target ++ xorConstant T K

/-- 控制位的值：无控制视为真。 -/
def controlValue : Option Wire → BasisState → Bool
  | none, _ => true
  | some c, st => st c

theorem flipBelow_correct (control : Option Wire) (top t : Wire) (hnt : t ≠ top)
    (hc : ∀ c ∈ control, c ≠ t) (s : State) (m : List Bool) :
    run (flipBelow control top t) m s =
      ⟨s.phase, writeBit s.basis t (s.basis t ^^ (controlValue control s.basis && !s.basis top))⟩ := by
  cases control with
  | none =>
    simp only [flipBelow, run, controlValue]
    apply congrArg (State.mk s.phase)
    funext w
    by_cases hw : w = t
    · subst hw
      simp [writeBit, Ne.symm hnt]
    · simp [writeBit, hw]
  | some c =>
    have hct : c ≠ t := hc c (by simp)
    simp only [flipBelow, run, controlValue]
    apply congrArg (State.mk s.phase)
    funext w
    by_cases hw : w = t
    · subst hw
      simp [writeBit, Ne.symm hnt, hct]
      cases s.basis w <;> cases s.basis c <;> cases s.basis top <;> rfl
    · simp [writeBit, hw]

/-- 进位与和的分解：2^(n+1) ≤ 三输入之和 ⇔ 2^n ≤ 高位之和加进位。 -/
private theorem carry_threshold (A B C : Bool) (X Y n : Nat) :
    (2^(n+1) ≤ (A.toNat + 2*X) + (B.toNat + 2*Y) + C.toNat) ↔
      (2^n ≤ X + Y + (carryBit A B C).toNat) := by
  have hv := fullAdder_bit_value A B C
  have hs : (sumBit A B C).toNat ≤ 1 := by cases sumBit A B C <;> decide
  rw [pow_succ]
  omega

/-- 进位链只改 target：进位辅助位算完又擦回零，x、y、cin 与控制位保持，相位对所有测量记录恢复。 -/
theorem compareChain_correct (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hnd : (target :: cin :: (x ++ y ++ carry)).Nodup)
    (hctl : ∀ c ∈ control, c ∉ target :: cin :: (x ++ y ++ carry))
    (hx : x.length = y.length) (hc : carry.length = y.length) (s : State) (m : List Bool)
    (hclean : ∀ w ∈ carry, s.basis w = false) :
    (run (compareChain control x y carry cin target) m s).phase = s.phase ∧
    (∀ w, w ≠ target → (run (compareChain control x y carry cin target) m s).basis w = s.basis w) ∧
    (run (compareChain control x y carry cin target) m s).basis target =
      (s.basis target ^^ (controlValue control s.basis &&
        !decide (2^y.length ≤ regValue x s.basis + regValue y s.basis + (s.basis cin).toNat))) := by
  induction y generalizing x carry cin s m with
  | nil =>
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
    have hc0 : carry = [] := List.eq_nil_of_length_eq_zero hc
    subst hx0 hc0
    have hnt : target ≠ cin := by
      have := (List.nodup_cons.mp hnd).1; simpa using this
    have hct : ∀ c ∈ control, c ≠ target := fun c hc' hh => hctl c hc' (by simp [hh])
    simp only [compareChain]
    rw [flipBelow_correct control cin target hnt hct]
    refine ⟨rfl, ?_, ?_⟩
    · intro w hw; simp [writeBit, hw]
    · simp only [writeBit, Function.update_self, regValue, List.foldr_nil, Nat.zero_add,
        List.length_nil, pow_zero]
      cases s.basis cin <;> simp
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases carry with
    | nil => simp at hc
    | cons c cs =>
    have hx' : as.length = bs.length := by simpa using hx
    have hc' : cs.length = bs.length := by simpa using hc
    -- 互异
    have hcnt := List.nodup_iff_count.mp hnd
    have hnd' : (target :: c :: (as ++ bs ++ cs)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hctl' : ∀ d ∈ control, d ∉ target :: c :: (as ++ bs ++ cs) := by
      intro d hd hm
      apply hctl d hd
      simp only [List.mem_cons, List.mem_append] at hm ⊢
      tauto
    have h4 : [a, b, cin, c].Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w
      simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
    have hta : target ≠ a := fun h => by
      have := hcnt a; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have htb : target ≠ b := fun h => by
      have := hcnt b; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have htcin : target ≠ cin := fun h => by
      have := hcnt cin; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have htc : target ≠ c := fun h => by
      have := hcnt c; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hac : a ≠ c := fun h => by
      have := hcnt c; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hbc : b ≠ c := fun h => by
      have := hcnt c; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hcc : cin ≠ c := fun h => by
      have := hcnt c; subst h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hccs : c ∉ cs := fun h => by
      have h1 := hcnt c; have h2 := List.count_pos_iff.mpr h
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    let A := s.basis a
    let B := s.basis b
    let C := s.basis cin
    have hzero : s.basis c = false := hclean c (by simp)
    let s1 : State := ⟨s.phase, writeBit s.basis c (carryBit A B C)⟩
    have hfirst (record : List Bool) : run (majority a b cin c) record s = s1 := by
      rw [majority_correct _ _ _ _ h4]; simp [s1, hzero, A, B, C]
    have hs1 (w : Wire) (hw : w ≠ c) : s1.basis w = s.basis w := by simp [s1, writeBit, hw]
    have hclean' : ∀ d ∈ cs, s1.basis d = false := by
      intro d hd; rw [hs1 d (fun h => hccs (h ▸ hd))]; exact hclean d (by simp [hd])
    obtain ⟨hp, hsame, hval⟩ := ih as cs c hnd' hctl' hx' hc' s1 m hclean'
    set t := run (compareChain control as bs cs c target) m s1 with ht
    have htA : t.basis a = A := by rw [hsame a hta.symm, hs1 a hac]
    have htB : t.basis b = B := by rw [hsame b htb.symm, hs1 b hbc]
    have htC : t.basis cin = C := by rw [hsame cin htcin.symm, hs1 cin hcc]
    have htK : t.basis c = carryBit A B C := by rw [hsame c htc.symm]; simp [s1, writeBit]
    have herase (record : List Bool) : run (eraseCarry a b cin c) record t =
        ⟨t.phase, writeBit t.basis c false⟩ :=
      eraseCarry_correct _ _ _ _ hac hbc hcc t (by rw [htA, htB, htC, htK]) record
    have hm0 : measurementCount (majority a b cin c) = 0 := rfl
    simp only [compareChain, List.append_assoc, run_append, run_take, hm0, List.take_zero, List.drop_zero]
    rw [hfirst, ← ht, herase]
    refine ⟨hp, ?_, ?_⟩
    · intro w hw
      by_cases hwc : w = c
      · subst hwc; simp [writeBit, hzero]
      · simp only [writeBit, Function.update_of_ne hwc]
        rw [hsame w hw, hs1 w hwc]
    · simp only [writeBit, Function.update_of_ne htc]
      rw [hval]
      have hctlv : controlValue control s1.basis = controlValue control s.basis := by
        cases control with
        | none => rfl
        | some d =>
          have hdc : d ≠ c := fun h => hctl d (by simp) (by simp [h])
          simp [controlValue, s1, writeBit, hdc]
      have hxs : regValue as s1.basis = regValue as s.basis :=
        regValue_congr _ _ _ (fun w hw => hs1 w (fun h => by
          have h1 := hcnt c; have h2 := List.count_pos_iff.mpr (h ▸ hw : c ∈ as)
          simp [List.count_cons] at h1; omega))
      have hys : regValue bs s1.basis = regValue bs s.basis :=
        regValue_congr _ _ _ (fun w hw => hs1 w (fun h => by
          have h1 := hcnt c; have h2 := List.count_pos_iff.mpr (h ▸ hw : c ∈ bs)
          simp [List.count_cons] at h1; omega))
      have hts : s1.basis target = s.basis target := hs1 target htc
      have hc1 : s1.basis c = carryBit A B C := by simp [s1, writeBit]
      rw [hctlv, hxs, hys, hts, hc1]
      have hthr := carry_threshold A B C (regValue as s.basis) (regValue bs s.basis) bs.length
      simp only [regValue, List.foldr_cons, Bool.toNat, Bool.cond_eq_ite, List.length_cons, A, B, C] at hthr ⊢
      simp only [hthr]


/-- 比较器整体：只改 target，x、y、cin、进位链与控制位保持，相位对所有测量记录恢复。 -/
theorem compareLt_correct (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hnd : (target :: cin :: (x ++ y ++ carry)).Nodup)
    (hctl : ∀ c ∈ control, c ∉ target :: cin :: (x ++ y ++ carry))
    (hx : x.length = y.length) (hc : carry.length = y.length) (s : State) (m : List Bool)
    (hcin : s.basis cin = false) (hclean : ∀ w ∈ carry, s.basis w = false) :
    (run (compareLt control x y carry cin target) m s).phase = s.phase ∧
    (∀ w, w ≠ target → (run (compareLt control x y carry cin target) m s).basis w = s.basis w) ∧
    (run (compareLt control x y carry cin target) m s).basis target =
      (s.basis target ^^ (controlValue control s.basis &&
        decide (regValue x s.basis < regValue y s.basis))) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hny : (cin :: y).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have htcy : target ∉ cin :: y := fun h => by
    have h1 := hcnt target; have h2 := List.count_pos_iff.mpr h
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hxcy : ∀ w ∈ x, w ∉ cin :: y := fun w hw h => by
    have h1 := hcnt w; have h2 := List.count_pos_iff.mpr h; have h3 := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at h1 h2; omega
  have hkcy : ∀ w ∈ carry, w ∉ cin :: y := fun w hw h => by
    have h1 := hcnt w; have h2 := List.count_pos_iff.mpr h; have h3 := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at h1 h2; omega
  have hctlcy : ∀ c ∈ control, c ∉ cin :: y := fun c hc' h => hctl c hc' (by
    simp only [List.mem_cons, List.mem_append] at h ⊢; tauto)
  let s1 : State := ⟨s.phase, fun w => if w ∈ cin :: y then !s.basis w else s.basis w⟩
  have hfirst (record : List Bool) : run (notRegister (cin :: y)) record s = s1 :=
    notRegister_correct _ hny s record
  have hclean1 : ∀ w ∈ carry, s1.basis w = false := fun w hw => by
    simp [s1, hkcy w hw, hclean w hw]
  obtain ⟨hp, hsame, hval⟩ := compareChain_correct control x y carry cin target hnd hctl hx hc s1 m hclean1
  set t := run (compareChain control x y carry cin target) m s1 with ht
  have hX : regValue x s.basis < 2^y.length := by
    have := regValue_lt x s.basis; rwa [hx] at this
  have hY : regValue y s.basis < 2^y.length := regValue_lt y s.basis
  have hx1 : regValue x s1.basis = regValue x s.basis :=
    regValue_congr _ _ _ (fun w hw => by simp [s1, hxcy w hw])
  have hy1 : regValue y s1.basis = 2^y.length - 1 - regValue y s.basis := by
    rw [regValue_congr y _ (fun w => !s.basis w) (by intro w hw; simp [s1, hw]), regValue_complement]
  have hcin1 : s1.basis cin = true := by simp [s1, hcin]
  have htgt1 : s1.basis target = s.basis target := by simp [s1, htcy]
  have hctl1 : controlValue control s1.basis = controlValue control s.basis := by
    cases control with
    | none => rfl
    | some c => simp [controlValue, s1, hctlcy c (by simp)]
  have hm0 : measurementCount (notRegister (cin :: y)) = 0 := (notRegister_counts _).2
  simp only [compareLt, List.append_assoc, run_append, run_take, hm0, List.take_zero, List.drop_zero]
  rw [hfirst, ← ht, notRegister_correct _ hny]
  refine ⟨hp, ?_, ?_⟩
  · intro w hw
    by_cases hm : w ∈ cin :: y
    · simp only [hm, if_true]
      rw [hsame w hw]
      simp [s1, hm]
    · simp only [hm, if_false]
      rw [hsame w hw]
      simp [s1, hm]
  · simp only [htcy, if_false]
    rw [hval, hx1, hy1, hcin1, htgt1, hctl1]
    have hiff : (2^y.length ≤ regValue x s.basis + (2^y.length - 1 - regValue y s.basis) + true.toNat) ↔
        regValue y s.basis ≤ regValue x s.basis := by
      simp only [Bool.toNat_true]; omega
    have hd : (!decide (regValue y s.basis ≤ regValue x s.basis)) =
        decide (regValue x s.basis < regValue y s.basis) := by
      rw [← decide_not]; exact decide_eq_decide.mpr Nat.not_le
    simp only [hiff, hd]

theorem flipBelow_counts (control : Option Wire) (top t : Wire) :
    toffoliCount (flipBelow control top t) = (if control.isSome then 1 else 0) ∧
    measurementCount (flipBelow control top t) = 0 := by
  cases control <;> simp [flipBelow, toffoliCount, measurementCount]

theorem compareChain_counts (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hx : x.length = y.length) (hc : carry.length = y.length) :
    toffoliCount (compareChain control x y carry cin target) = y.length + (if control.isSome then 1 else 0) ∧
    measurementCount (compareChain control x y carry cin target) = y.length := by
  induction y generalizing x carry cin with
  | nil =>
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
    have hc0 : carry = [] := List.eq_nil_of_length_eq_zero hc
    subst hx0 hc0
    simpa [compareChain] using flipBelow_counts control cin target
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases carry with
    | nil => simp at hc
    | cons c cs =>
    have := ih as cs c (by simpa using hx) (by simpa using hc)
    simp only [compareChain, toffoliCount_append, measurementCount_append, this.1, this.2,
      majority, eraseCarry, toffoliCount, measurementCount, List.length_cons]
    omega

/-- 比较器 Toffoli = 位宽（受控版 +1），测量 = 位宽。 -/
theorem compareLt_counts (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hx : x.length = y.length) (hc : carry.length = y.length) :
    toffoliCount (compareLt control x y carry cin target) = y.length + (if control.isSome then 1 else 0) ∧
    measurementCount (compareLt control x y carry cin target) = y.length ∧
    ∀ K, toffoliCount (compareLtConst control x y carry cin target K) =
        y.length + (if control.isSome then 1 else 0) ∧
      measurementCount (compareLtConst control x y carry cin target K) = y.length := by
  have h := compareChain_counts control x y carry cin target hx hc
  have hn := notRegister_counts (cin :: y)
  refine ⟨?_, ?_, fun K => ⟨?_, ?_⟩⟩ <;>
    simp only [compareLt, compareLtConst, toffoliCount_append, measurementCount_append,
      h.1, h.2, hn.1, hn.2, (xorConstant_counts _ _).1, (xorConstant_counts _ _).2] <;> omega

theorem flipBelow_wires (control : Option Wire) (top t : Wire) :
    wires (flipBelow control top t) = (control.toList ++ [top, t]).toFinset := by
  cases control with
  | none => ext w; simp [flipBelow, wires, Instr.wires]
  | some c => ext w; simp [flipBelow, wires, Instr.wires]; tauto

theorem compareChain_wires (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hx : x.length = y.length) (hc : carry.length = y.length) :
    wires (compareChain control x y carry cin target) =
      (control.toList ++ target :: cin :: (x ++ y ++ carry)).toFinset := by
  induction y generalizing x carry cin with
  | nil =>
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
    have hc0 : carry = [] := List.eq_nil_of_length_eq_zero hc
    subst hx0 hc0
    rw [compareChain, flipBelow_wires]
    ext w; simp; tauto
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
    cases carry with
    | nil => simp at hc
    | cons c cs =>
    have := ih as cs c (by simpa using hx) (by simpa using hc)
    have hm : wires (majority a b cin c) = {a, b, cin, c} := by
      ext w; simp [majority, wires, Instr.wires]; tauto
    simp only [compareChain, wires_append, this, hm, eraseCarry_wires]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
      List.mem_cons, List.mem_append]
    tauto

theorem compareLt_wires (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hx : x.length = y.length) (hc : carry.length = y.length) :
    wires (compareLt control x y carry cin target) =
      (control.toList ++ target :: cin :: (x ++ y ++ carry)).toFinset ∧
    ∀ K, wires (compareLtConst control x y carry cin target K) =
      (control.toList ++ target :: cin :: (x ++ y ++ carry)).toFinset := by
  have hchain := compareChain_wires control x y carry cin target hx hc
  have hsub : (cin :: y).toFinset ⊆ (control.toList ++ target :: cin :: (x ++ y ++ carry)).toFinset := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    tauto
  have h1 : wires (compareLt control x y carry cin target) =
      (control.toList ++ target :: cin :: (x ++ y ++ carry)).toFinset := by
    rw [compareLt, wires_append, wires_append, notRegister_wires, hchain,
      Finset.union_eq_right.mpr hsub, Finset.union_eq_left.mpr hsub]
  refine ⟨h1, fun K => ?_⟩
  have hK : wires (xorConstant y K) ⊆ (control.toList ++ target :: cin :: (x ++ y ++ carry)).toFinset := by
    intro w hw
    have := List.mem_toFinset.mp (xorConstant_wires_subset y K hw)
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    tauto
  rw [compareLtConst, wires_append, wires_append, h1, Finset.union_eq_right.mpr hK,
    Finset.union_eq_left.mpr hK]


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/ExactBorrowErase.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Borrow-prefix carry without changing either data bit. -/
def borrowMajority (x y cin target : Wire) : Program :=
  [.X x]++majority x y cin target++[.X x]

/-- Immediate Clifford correction for a known borrow. The predicate prefix
is prepared before measuring the target, so no later arithmetic depends on a
saved measurement outcome. -/
def eraseBorrow (x y cin target : Wire) : Program :=
  [.X x]++eraseCarry x y cin target++[.X x]

theorem borrowMajority_correct (x y cin target : Wire)
    (hn : [x,y,cin,target].Nodup) (s : State) (m : List Bool) :
    run (borrowMajority x y cin target) m s=
      ⟨s.phase,writeBit s.basis target
        (s.basis target ^^ carryBit (!s.basis x) (s.basis y) (s.basis cin))⟩ := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  obtain ⟨⟨hxy,hxc,hxt⟩,⟨hyc,hyt⟩,hct⟩ := hn
  have hyx := Ne.symm hxy
  have hcx := Ne.symm hxc
  have hcy := Ne.symm hyc
  simp only [borrowMajority,majority,List.cons_append,List.nil_append,run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases hwx : w=x <;> by_cases hwy : w=y <;>
    by_cases hwc : w=cin <;> by_cases hwt : w=target <;>
    simp_all [writeBit,Function.update,carryBit]
  all_goals cases s.basis x <;> cases s.basis y <;> cases s.basis cin <;>
    cases s.basis target <;> simp_all

theorem eraseBorrow_correct (x y cin target : Wire)
    (hx : x≠target) (hy : y≠target) (hc : cin≠target)
    (hxy : x≠y) (hxc : x≠cin)
    (s : State) (m : List Bool)
    (h : s.basis target=carryBit (!s.basis x) (s.basis y) (s.basis cin)) :
    run (eraseBorrow x y cin target) m s=
      ⟨s.phase,writeBit s.basis target false⟩ := by
  let t : State := ⟨s.phase,writeBit s.basis x (!s.basis x)⟩
  have known : t.basis target=carryBit (t.basis x) (t.basis y) (t.basis cin) := by
    simpa [t,writeBit,Ne.symm hx,Ne.symm hxy,Ne.symm hxc] using h
  have clear := eraseCarry_correct x y cin target hx hy hc t known m
  simp only [eraseBorrow,List.cons_append,List.nil_append,run]
  change run (eraseCarry x y cin target++[.X x]) m t=_
  rw [run_append,run_take,clear]
  simp only [run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases hwt : w=target <;> by_cases hwx : w=x <;>
    simp_all [t,writeBit,Function.update]

/-- Low-to-high borrow preparation, target measurement at the top, then
high-to-low independent measured cleanup. Carries never outlive this block. -/
def eraseLtChain : List Wire → List Wire → List Wire → Wire → Wire → Program
  | a::a'::as,b::b'::bs,c::cs,cin,target =>
      borrowMajority a b cin c++eraseLtChain (a'::as) (b'::bs) cs c target++
        eraseBorrow a b cin c
  | [a],[b],_,cin,target => eraseBorrow a b cin target
  | _,_,_,_,_ => []

theorem borrowMajority_counts (x y cin target : Wire) :
    toffoliCount (borrowMajority x y cin target)=1 ∧
    measurementCount (borrowMajority x y cin target)=0 := by constructor <;> rfl

theorem eraseBorrow_counts (x y cin target : Wire) :
    toffoliCount (eraseBorrow x y cin target)=0 ∧
    measurementCount (eraseBorrow x y cin target)=1 := by constructor <;> rfl

theorem eraseLtChain_counts (x y carry : List Wire) (cin target : Wire)
    (hxy : x.length=y.length) (hc : carry.length+1=y.length) :
    toffoliCount (eraseLtChain x y carry cin target)=y.length-1 ∧
    measurementCount (eraseLtChain x y carry cin target)=y.length := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hxy
    | cons a as =>
      cases bs with
      | nil =>
        have ha : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hxy)
        subst ha
        simp [eraseLtChain,eraseBorrow_counts]
      | cons b' bs =>
        cases as with
        | nil => simp at hxy
        | cons a' as =>
          cases carry with
          | nil => simp at hc
          | cons c cs =>
            have h := ih (a'::as) cs c (by simpa using hxy) (by simpa using hc)
            rw [eraseLtChain]
            constructor
            · simp only [toffoliCount_append,(borrowMajority_counts _ _ _ _).1,
                (eraseBorrow_counts _ _ _ _).1]
              rw [h.1]
              simp [Nat.add_comm]
            · simp only [measurementCount_append,(borrowMajority_counts _ _ _ _).2,
                (eraseBorrow_counts _ _ _ _).2]
              rw [h.2]
              simp

/-- A borrow out of the low bit is the carry-in for the higher comparison. -/
theorem borrow_threshold (A B C : Bool) (X Y : Nat) :
    (A.toNat+2*X<B.toNat+2*Y+C.toNat) ↔
      X<Y+(carryBit (!A) B C).toNat := by
  cases A <;> cases B <;> cases C <;> simp [carryBit] <;> omega

/-- Exact full-register erasure of a known comparison predicate. The data,
incoming borrow and all other sites are restored; every measurement record
has the same final phase. Only n-1 Toffolis are needed. -/
theorem eraseLtChain_correct (x y carry : List Wire) (cin target : Wire)
    (hnd : (target::cin::(x++y++carry)).Nodup)
    (hxy : x.length=y.length) (hc : carry.length+1=y.length)
    (s : State) (m : List Bool)
    (hclean : ∀q∈carry,s.basis q=false)
    (hpred : s.basis target=decide (regValue x s.basis<
      regValue y s.basis+(s.basis cin).toNat)) :
    run (eraseLtChain x y carry cin target) m s=
      ⟨s.phase,writeBit s.basis target false⟩ := by
  induction y generalizing x carry cin s m with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hxy
    | cons a as =>
      have cnt := List.nodup_iff_count.mp hnd
      have hta : target≠a := by
        intro bad; have h := cnt target; subst a
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      have htb : target≠b := by
        intro bad; have h := cnt target; subst b
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      have htcin : target≠cin := by
        intro bad; have h := cnt target; subst cin
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      have hab : a≠b := by
        intro bad; have h := cnt b; subst a
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      have hacin : a≠cin := by
        intro bad; have h := cnt cin; subst a
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      cases bs with
      | nil =>
        have ha : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hxy)
        subst ha
        have known : s.basis target=carryBit (!s.basis a) (s.basis b) (s.basis cin) := by
          cases ha : s.basis a <;> cases hb : s.basis b <;> cases hi : s.basis cin <;>
            simpa [regValue,carryBit,ha,hb,hi] using hpred
        exact eraseBorrow_correct a b cin target hta.symm htb.symm htcin.symm
          hab hacin s m known
      | cons b' bs =>
        cases as with
        | nil => simp at hxy
        | cons a' as =>
          cases carry with
          | nil => simp at hc
          | cons c cs =>
            have htc : target≠c := by
              intro bad; have h := cnt target; subst c
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hac : a≠c := by
              intro bad; have h := cnt c; subst a
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hbc : b≠c := by
              intro bad; have h := cnt c; subst b
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hcc : cin≠c := by
              intro bad; have h := cnt c; subst cin
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hccs : c∉cs := by
              intro bad; have h := cnt c
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hcas : c∉a'::as := by
              intro bad; have h := cnt c
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
              omega
            have hcbs : c∉b'::bs := by
              intro bad; have h := cnt c
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
              omega
            have h4 : [a,b,cin,c].Nodup := by
              apply List.nodup_iff_count.mpr
              intro q; have h := cnt q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
              omega
            have hnd' : (target::c::((a'::as)++(b'::bs)++cs)).Nodup := by
              apply List.nodup_iff_count.mpr
              intro q; have h := cnt q
              simp only [List.count_cons,List.count_append] at h ⊢
              omega
            let K := carryBit (!s.basis a) (s.basis b) (s.basis cin)
            let s1 : State := ⟨s.phase,writeBit s.basis c K⟩
            have keep (q : Wire) (hq : q≠c) : s1.basis q=s.basis q := by
              simp [s1,writeBit,hq]
            have hzero := hclean c (by simp)
            have first (record : List Bool) : run (borrowMajority a b cin c) record s=s1 := by
              rw [borrowMajority_correct _ _ _ _ h4]
              simp [s1,K,hzero]
            have clean' : ∀q∈cs,s1.basis q=false := by
              intro q hq
              rw [keep q (fun bad => hccs (bad ▸ hq))]
              exact hclean q (by simp [hq])
            have vx : regValue (a'::as) s1.basis=regValue (a'::as) s.basis :=
              regValue_congr _ _ _ (fun q hq => keep q (fun bad => hcas (bad ▸ hq)))
            have vy : regValue (b'::bs) s1.basis=regValue (b'::bs) s.basis :=
              regValue_congr _ _ _ (fun q hq => keep q (fun bad => hcbs (bad ▸ hq)))
            have pred' : s1.basis target=decide (regValue (a'::as) s1.basis<
                regValue (b'::bs) s1.basis+(s1.basis c).toNat) := by
              rw [keep target htc,vx,vy]
              have hk : s1.basis c=K := by simp [s1,writeBit]
              rw [hk]
              have thr := borrow_threshold (s.basis a) (s.basis b) (s.basis cin)
                (regValue (a'::as) s.basis) (regValue (b'::bs) s.basis)
              have eq : decide (regValue (a::a'::as) s.basis<
                  regValue (b::b'::bs) s.basis+(s.basis cin).toNat)=
                  decide (regValue (a'::as) s.basis<regValue (b'::bs) s.basis+K.toNat) := by
                apply decide_eq_decide.mpr
                simpa only [regValue,List.foldr_cons,Bool.toNat,Bool.cond_eq_ite,K] using thr
              exact hpred.trans eq
            let t : State := ⟨s.phase,writeBit s1.basis target false⟩
            have tail (record : List Bool) :
                run (eraseLtChain (a'::as) (b'::bs) cs c target) record s1=t :=
              ih (a'::as) cs c hnd' (by simpa using hxy) (by simpa using hc)
                s1 record clean' pred'
            have kt (q : Wire) (hqt : q≠target) (hqc : q≠c) : t.basis q=s.basis q := by
              simp [t,writeBit,hqt,keep q hqc]
            have kvalue : t.basis c=K := by simp [t,s1,writeBit,htc.symm]
            have clear (record : List Bool) : run (eraseBorrow a b cin c) record t=
                ⟨s.phase,writeBit t.basis c false⟩ := by
              apply eraseBorrow_correct a b cin c hac hbc hcc hab hacin t record
              rw [kt a hta.symm hac,kt b htb.symm hbc,kt cin htcin.symm hcc,kvalue]
            rw [eraseLtChain]
            simp only [List.append_assoc,run_append,run_take,
              (borrowMajority_counts _ _ _ _).2,List.take_zero,List.drop_zero]
            rw [first,tail,clear]
            apply congrArg (State.mk s.phase)
            funext q
            by_cases hqc : q=c <;> by_cases hqt : q=target <;>
              simp_all [t,s1,writeBit,Function.update]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MappedAdder.lean
noncomputable section

set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic

/-- A literal or immutable source bit, optionally complemented. Source wires
may recur in several positions; no source register is materialized. -/
structure MappedBit where
  wire : Option Wire
  flip : Bool

def MappedBit.value (b : MappedBit) (s : BasisState) : Bool :=
  b.flip ^^ (b.wire.map s).getD false

def mappedValue : List MappedBit → BasisState → Nat
  | [],_ => 0
  | b::bs,s => (b.value s).toNat+2*mappedValue bs s

def mappedWires (bits : List MappedBit) : List Wire :=
  bits.flatMap (fun b => b.wire.toList)

/-- One exact carry; inputs return to their entry values before recursion. -/
def mappedMajority (b : MappedBit) (y cin target : Wire) : Program :=
  match b.wire with
  | none => if b.flip then [.CX y target,.CX cin target,.CCX y cin target]
      else [.CCX y cin target]
  | some a => if b.flip then borrowMajority a y cin target
      else majority a y cin target

def mappedEraseCarry (b : MappedBit) (y cin target : Wire) : Program :=
  match b.wire with
  | none => [.measureX target []
      (if b.flip then [.Z y,.Z cin,.CZ y cin] else [.CZ y cin])]
  | some a => if b.flip then eraseBorrow a y cin target
      else eraseCarry a y cin target

def mappedSum (b : MappedBit) (y cin : Wire) : Program :=
  (match b.wire with | none => [] | some a => [.CX a y])++
    (if b.flip then [.X y] else [])++[.CX cin y]

def mappedAdd : List MappedBit → List Wire → List Wire → Wire → Program
  | b::b'::bits,y::y'::ys,c::cs,cin =>
      mappedMajority b y cin c++mappedAdd (b'::bits) (y'::ys) cs c++
        mappedEraseCarry b y cin c++mappedSum b y cin
  | [b],[y],_,cin => mappedSum b y cin
  | _,_,_,_ => []

private theorem mapped_four_nodup (b : MappedBit) (y cin target : Wire)
    (hn : [y,cin,target].Nodup)
    (ha : ∀q∈b.wire,q∉[y,cin,target]) (a : Wire) (hw : b.wire=some a) :
    [a,y,cin,target].Nodup := by
  apply List.nodup_cons.mpr
  exact ⟨ha a (by simp [hw]),hn⟩

theorem mappedMajority_correct (b : MappedBit) (y cin target : Wire)
    (hn : [y,cin,target].Nodup) (ha : ∀q∈b.wire,q∉[y,cin,target])
    (s : State) (m : List Bool) :
    run (mappedMajority b y cin target) m s=
      ⟨s.phase,writeBit s.basis target
        (s.basis target ^^ carryBit (b.value s.basis) (s.basis y) (s.basis cin))⟩ := by
  cases hw : b.wire with
  | some a =>
    have h4 := mapped_four_nodup b y cin target hn ha a hw
    cases hf : b.flip
    · simpa [mappedMajority,hw,hf,MappedBit.value] using majority_correct a y cin target h4 s m
    · simpa [mappedMajority,hw,hf,MappedBit.value] using borrowMajority_correct a y cin target h4 s m
  | none =>
    have hyt : y≠target := fun bad => (List.nodup_cons.mp hn).1 (by simp [bad])
    have hct : cin≠target := fun bad => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [bad])
    cases hf : b.flip <;>
      simp only [mappedMajority,hw,hf,Bool.false_eq_true,if_false,if_true,run]
    all_goals
      apply congrArg (State.mk s.phase)
      funext q
      by_cases hq : q=target <;>
        simp [MappedBit.value,hw,hf,writeBit,Function.update,hq,hyt,hct,carryBit]

theorem mappedEraseCarry_correct (b : MappedBit) (y cin target : Wire)
    (hn : [y,cin,target].Nodup) (ha : ∀q∈b.wire,q∉[y,cin,target])
    (s : State) (m : List Bool)
    (hk : s.basis target=carryBit (b.value s.basis) (s.basis y) (s.basis cin)) :
    run (mappedEraseCarry b y cin target) m s=
      ⟨s.phase,writeBit s.basis target false⟩ := by
  have hyt : y≠target := fun bad => (List.nodup_cons.mp hn).1 (by simp [bad])
  have hct : cin≠target := fun bad => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [bad])
  cases hw : b.wire with
  | some a =>
    have h4 := mapped_four_nodup b y cin target hn ha a hw
    have hx : a≠target := fun bad => (List.nodup_cons.mp h4).1 (by simp [bad])
    have hxy : a≠y := fun bad => (List.nodup_cons.mp h4).1 (by simp [bad])
    have hxc : a≠cin := fun bad => (List.nodup_cons.mp h4).1 (by simp [bad])
    cases hf : b.flip
    · simpa [mappedEraseCarry,hw,hf] using eraseCarry_correct a y cin target hx hyt hct s
        (by simpa [MappedBit.value,hw,hf] using hk) m
    · simpa [mappedEraseCarry,hw,hf] using eraseBorrow_correct a y cin target hx hyt hct
        hxy hxc s m (by simpa [MappedBit.value,hw,hf] using hk)
  | none =>
    cases hf : b.flip <;> cases hm : m.head?.getD false <;>
      simp [mappedEraseCarry,hw,hf,run,measureAndCorrect,correct,writeBit,
        hyt,hct,hk,MappedBit.value,carryBit,hm]
    all_goals cases s.basis y <;> cases s.basis cin <;> simp

theorem mappedSum_correct (b : MappedBit) (y cin : Wire)
    (hc : cin≠y) (ha : ∀q∈b.wire,q≠y) (s : State) (m : List Bool) :
    run (mappedSum b y cin) m s=
      ⟨s.phase,writeBit s.basis y (sumBit (b.value s.basis) (s.basis y) (s.basis cin))⟩ := by
  cases hw : b.wire with
  | none =>
    cases hf : b.flip <;> simp only [mappedSum,hw,hf,Bool.false_eq_true,if_false,
      if_true,List.nil_append,List.cons_append,run]
    all_goals
      apply congrArg (State.mk s.phase)
      funext q
      by_cases hq : q=y <;> simp [MappedBit.value,hw,hf,writeBit,Function.update,hq,hc,sumBit]
  | some a =>
    have hay : a≠y := ha a (by simp [hw])
    cases hf : b.flip <;> simp only [mappedSum,hw,hf,Bool.false_eq_true,if_false,
      if_true,List.nil_append,List.cons_append,run]
    all_goals
      apply congrArg (State.mk s.phase)
      funext q
      by_cases hq : q=y <;> simp [MappedBit.value,hw,hf,writeBit,Function.update,hq,hc,hay,sumBit]
    all_goals cases s.basis a <;> cases s.basis y <;> cases s.basis cin <;> simp

theorem mappedValue_congr (bits : List MappedBit) (s t : BasisState)
    (h : ∀q∈mappedWires bits,s q=t q) : mappedValue bits s=mappedValue bits t := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.value s=b.value t := by
      cases hw : b.wire
      · simp [MappedBit.value,hw]
      · rename_i q
        simp [MappedBit.value,hw,h q (by simp [mappedWires,hw])]
    rw [mappedValue,mappedValue,hb,ih]
    intro q hq
    exact h q (by simp [mappedWires] at hq ⊢; tauto)

theorem mappedBit_counts (b : MappedBit) (y cin target : Wire) :
    toffoliCount (mappedMajority b y cin target)=1 ∧
    measurementCount (mappedMajority b y cin target)=0 ∧
    toffoliCount (mappedEraseCarry b y cin target)=0 ∧
    measurementCount (mappedEraseCarry b y cin target)=1 ∧
    toffoliCount (mappedSum b y cin)=0 ∧ measurementCount (mappedSum b y cin)=0 := by
  cases hw : b.wire <;> cases hf : b.flip <;>
    simp [mappedMajority,mappedEraseCarry,mappedSum,hw,hf,borrowMajority,eraseBorrow,
      majority,eraseCarry,toffoliCount,measurementCount]

theorem mappedBit_value_congr (b : MappedBit) (s t : BasisState)
    (h : ∀q∈b.wire,s q=t q) : b.value s=b.value t := by
  cases hw : b.wire
  · simp [MappedBit.value,hw]
  · rename_i q
    simp [MappedBit.value,hw,h q (by simp [hw])]

private theorem mapped_head_mem (b : MappedBit) (bits : List MappedBit)
    (q : Wire) (h : q∈b.wire) : q∈mappedWires (b::bits) := by
  cases hw : b.wire with
  | none => simp [hw] at h
  | some a =>
    have eq : a=q := by simpa [hw] using h
    subst a
    simp [mappedWires,hw]

private theorem mapped_tail_mem (b : MappedBit) (bits : List MappedBit)
    (q : Wire) (h : q∈mappedWires bits) : q∈mappedWires (b::bits) := by
  exact List.mem_append_right _ h

/-- Complete measured-adder semantics, allowing repeated immutable source
wires. The whole carry bank is cleaned and all measurement phases restored. -/
theorem mappedAdd_correct (bits : List MappedBit) (ys carry : List Wire) (cin : Wire)
    (hn : (cin::(ys++carry)).Nodup)
    (hs : ∀q∈mappedWires bits,q∉cin::(ys++carry))
    (hl : bits.length=ys.length) (hc : carry.length+1=ys.length)
    (s : State) (m : List Bool) (hclean : ∀q∈carry,s.basis q=false) :
    (run (mappedAdd bits ys carry cin) m s).phase=s.phase ∧
    (∀q,q∉ys → (run (mappedAdd bits ys carry cin) m s).basis q=s.basis q) ∧
    regValue ys (run (mappedAdd bits ys carry cin) m s).basis=
      (mappedValue bits s.basis+regValue ys s.basis+(s.basis cin).toNat)%2^ys.length := by
  induction ys generalizing bits carry cin s m with
  | nil => simp at hc
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bits =>
      have cnt := List.nodup_iff_count.mp hn
      have hcy : cin≠y := by
        intro bad; have h := cnt y; subst cin
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      have bitAway (q : Wire) (hq : q∈b.wire) : q∉cin::((y::ys)++carry) :=
        hs q (mapped_head_mem b bits q hq)
      cases ys with
      | nil =>
        have hb : bits=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst hb
        have ha : ∀q∈b.wire,q≠y := by
          intro q hq bad
          exact bitAway q hq (by simp [bad])
        rw [mappedAdd,mappedSum_correct b y cin hcy ha]
        refine ⟨rfl,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          simp [writeBit,hq]
        · simp only [regValue,List.foldr_cons,List.foldr_nil,writeBit,
            Function.update_self,List.length_cons,List.length_nil,mappedValue]
          cases b.value s.basis <;> cases s.basis y <;> cases s.basis cin <;>
            simp [sumBit,Bool.toNat]
      | cons y' ys =>
        cases bits with
        | nil => simp at hl
        | cons b' bits =>
          cases carry with
          | nil => simp at hc
          | cons c cs =>
            have hyc : y≠c := by
              intro bad; have h := cnt c; subst y
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hcc : cin≠c := by
              intro bad; have h := cnt c; subst cin
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have hcytail : c∉y'::ys := by
              intro bad; have h := cnt c
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
              omega
            have hyytail : y∉y'::ys := by
              intro bad; have h := cnt y
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
              omega
            have hcintail : cin∉y'::ys := by
              intro bad; have h := cnt cin
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
              omega
            have hccs : c∉cs := by
              intro bad; have h := cnt c
              have pos := List.count_pos_iff.mpr bad
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
              omega
            have h3 : [y,cin,c].Nodup := by
              apply List.nodup_iff_count.mpr
              intro q; have h := cnt q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
              omega
            have hbaway : ∀q∈b.wire,q∉[y,cin,c] := by
              intro q hq bad
              exact bitAway q hq (by simp only [List.mem_cons,List.mem_append] at bad ⊢; tauto)
            have nd' : (c::((y'::ys)++cs)).Nodup := by
              apply List.nodup_iff_count.mpr
              intro q; have h := cnt q
              simp only [List.count_cons,List.count_append] at h ⊢
              omega
            have src' : ∀q∈mappedWires (b'::bits),q∉c::((y'::ys)++cs) := by
              intro q hq bad
              exact hs q (mapped_tail_mem b (b'::bits) q hq)
                (by simp only [List.mem_cons,List.mem_append] at bad ⊢; tauto)
            have sourceAwayC (q : Wire) (hq : q∈mappedWires (b::b'::bits)) : q≠c := by
              intro bad
              exact hs q hq (by simp [bad])
            let A := b.value s.basis
            let B := s.basis y
            let C := s.basis cin
            let K := carryBit A B C
            let s1 : State := ⟨s.phase,writeBit s.basis c K⟩
            have keep (q : Wire) (hq : q≠c) : s1.basis q=s.basis q := by
              simp [s1,writeBit,hq]
            have hzero := hclean c (by simp)
            have first (record : List Bool) : run (mappedMajority b y cin c) record s=s1 := by
              rw [mappedMajority_correct b y cin c h3 hbaway]
              simp [s1,K,A,B,C,hzero]
            have clean' : ∀q∈cs,s1.basis q=false := by
              intro q hq
              rw [keep q (fun bad => hccs (bad ▸ hq))]
              exact hclean q (by simp [hq])
            obtain ⟨hp,he,hv⟩ := ih (b'::bits) cs c nd' src'
              (by simpa using hl) (by simpa using hc) s1 m clean'
            let t := run (mappedAdd (b'::bits) (y'::ys) cs c) m s1
            have ht : t.phase=s.phase := hp
            have ty : t.basis y=B := (he y hyytail).trans (keep y hyc)
            have ti : t.basis cin=C := (he cin hcintail).trans (keep cin hcc)
            have tk : t.basis c=K := by rw [he c hcytail]; simp [s1,writeBit]
            have ta : b.value t.basis=A := by
              apply mappedBit_value_congr b t.basis s.basis
              intro q hq
              have away := bitAway q hq
              have yt : q∉y'::ys := fun bad => away
                (List.mem_cons_of_mem cin (List.mem_append_left _ (List.mem_cons_of_mem y bad)))
              exact (he q yt).trans (keep q (sourceAwayC q (mapped_head_mem b (b'::bits) q hq)))
            have clear (record : List Bool) : run (mappedEraseCarry b y cin c) record t=
                ⟨t.phase,writeBit t.basis c false⟩ := by
              apply mappedEraseCarry_correct b y cin c h3 hbaway t record
              rw [ta,ty,ti,tk]
            let u : State := ⟨t.phase,writeBit t.basis c false⟩
            have uy : u.basis y=B := by simp [u,writeBit,hyc,ty]
            have ui : u.basis cin=C := by simp [u,writeBit,hcc,ti]
            have ua : b.value u.basis=A := by
              apply Eq.trans (mappedBit_value_congr b u.basis t.basis ?_) ta
              intro q hq
              simp [u,writeBit,sourceAwayC q (mapped_head_mem b (b'::bits) q hq)]
            have finish (record : List Bool) : run (mappedSum b y cin) record u=
                ⟨t.phase,writeBit u.basis y (sumBit A B C)⟩ := by
              rw [mappedSum_correct b y cin hcy (by
                intro q hq bad; exact bitAway q hq (by simp [bad])),ua,uy,ui]
            have mh := mappedBit_counts b y cin c
            rw [mappedAdd]
            simp only [List.append_assoc,run_append,run_take,mh.2.1,List.take_zero,List.drop_zero]
            rw [first]
            change (run (mappedSum b y cin) _ (run (mappedEraseCarry b y cin c) _ t)).phase=_ ∧ _
            rw [clear,finish]
            refine ⟨ht,?_,?_⟩
            · intro q hq
              have hq' : q≠y ∧ q∉y'::ys := by simpa using hq
              by_cases hqc : q=c
              · subst q; simp [u,writeBit,hyc.symm,hzero]
              · simp only [u,writeBit,Function.update_of_ne hq'.1,Function.update_of_ne hqc]
                exact (he q hq'.2).trans (keep q hqc)
            · have tailValue : regValue (y'::ys) (writeBit u.basis y (sumBit A B C))=
                  regValue (y'::ys) t.basis := by
                apply regValue_congr
                intro q hq
                have hqy : q≠y := fun bad => hyytail (bad ▸ hq)
                have hqc : q≠c := fun bad => hcytail (bad ▸ hq)
                simp [u,writeBit,hqy,hqc]
              have sourceValue : mappedValue (b'::bits) s1.basis=mappedValue (b'::bits) s.basis := by
                apply mappedValue_congr
                intro q hq
                exact keep q (sourceAwayC q (mapped_tail_mem b (b'::bits) q hq))
              have yValue : regValue (y'::ys) s1.basis=regValue (y'::ys) s.basis :=
                regValue_congr _ _ _ (fun q hq => keep q (fun bad => hcytail (bad ▸ hq)))
              have kc : s1.basis c=K := by simp [s1,writeBit]
              change (if (writeBit u.basis y (sumBit A B C)) y then 1 else 0)+
                  2*regValue (y'::ys) (writeBit u.basis y (sumBit A B C))=_
              rw [show (writeBit u.basis y (sumBit A B C)) y=sumBit A B C by simp [writeBit],
                tailValue,hv,sourceValue,yValue,kc]
              have num := sum_value_step A B C (mappedValue (b'::bits) s.basis)
                (regValue (y'::ys) s.basis) (y'::ys).length
              simpa only [regValue,List.foldr_cons,mappedValue,List.length_cons,
                Bool.toNat,Bool.cond_eq_ite,A,B,C,K] using num

theorem mappedAdd_counts (bits : List MappedBit) (ys carry : List Wire) (cin : Wire)
    (hl : bits.length=ys.length) (hc : carry.length+1=ys.length) :
    toffoliCount (mappedAdd bits ys carry cin)=ys.length-1 ∧
    measurementCount (mappedAdd bits ys carry cin)=ys.length-1 := by
  induction ys generalizing bits carry cin with
  | nil => simp at hc
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bits =>
      cases ys with
      | nil =>
        have hb : bits=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst hb
        simpa [mappedAdd] using
          And.intro (mappedBit_counts b y cin cin).2.2.2.2.1
            (mappedBit_counts b y cin cin).2.2.2.2.2
      | cons y' ys =>
        cases bits with
        | nil => simp at hl
        | cons b' bits =>
          cases carry with
          | nil => simp at hc
          | cons c cs =>
            have h := ih (b'::bits) cs c (by simpa using hl) (by simpa using hc)
            have head := mappedBit_counts b y cin c
            rw [mappedAdd]
            constructor
            · simp only [toffoliCount_append,head.1,head.2.2.1,head.2.2.2.2.1]
              rw [h.1]
              simp [Nat.add_comm]
            · simp only [measurementCount_append,head.2.1,head.2.2.2.1,head.2.2.2.2.2]
              rw [h.2]
              simp

theorem mappedBit_wires (b : MappedBit) (y cin target : Wire) :
    wires (mappedMajority b y cin target)⊆(b.wire.toList++[y,cin,target]).toFinset ∧
    wires (mappedEraseCarry b y cin target)⊆(b.wire.toList++[y,cin,target]).toFinset ∧
    wires (mappedSum b y cin)⊆(b.wire.toList++[y,cin]).toFinset := by
  cases hw : b.wire <;> cases hf : b.flip
  all_goals
    constructor
    · intro q hq
      simp [mappedMajority,hw,hf,borrowMajority,majority,wires,Instr.wires] at hq ⊢
      tauto
    · constructor
      · intro q hq
        simp [mappedEraseCarry,hw,hf,eraseBorrow,eraseCarry,wires,Instr.wires,correctionWires] at hq ⊢
        tauto
      · intro q hq
        simp [mappedSum,hw,hf,wires,Instr.wires] at hq ⊢
        tauto

theorem mappedAdd_wires_subset (bits : List MappedBit) (ys carry : List Wire) (cin : Wire) :
    wires (mappedAdd bits ys carry cin)⊆(mappedWires bits++ys++carry++[cin]).toFinset := by
  induction ys generalizing bits carry cin with
  | nil => cases bits <;> simp [mappedAdd,wires]
  | cons y ys ih =>
    cases bits with
    | nil => simp [mappedAdd,wires]
    | cons b bits =>
      cases ys with
      | nil =>
        cases bits with
        | nil =>
          rw [mappedAdd]
          apply Finset.Subset.trans (mappedBit_wires b y cin cin).2.2
          intro q hq
          simp [mappedWires] at hq ⊢
          tauto
        | cons b' bits => simp [mappedAdd,wires]
      | cons y' ys =>
        cases bits with
        | nil => simp [mappedAdd,wires]
        | cons b' bits =>
          cases carry with
          | nil => simp [mappedAdd,wires]
          | cons c cs =>
            let pool := (mappedWires (b::b'::bits)++(y::y'::ys)++(c::cs)++[cin]).toFinset
            have localPool : (b.wire.toList++[y,cin,c]).toFinset⊆pool := by
              intro q hq
              simp [pool,mappedWires] at hq ⊢
              tauto
            have tail : (mappedWires (b'::bits)++(y'::ys)++cs++[c]).toFinset⊆pool := by
              intro q hq
              simp [pool,mappedWires] at hq ⊢
              aesop
            have sum : (b.wire.toList++[y,cin]).toFinset⊆pool := by
              intro q hq
              simp [pool,mappedWires] at hq ⊢
              tauto
            have bit := mappedBit_wires b y cin c
            have headSupport := Finset.Subset.trans bit.1 localPool
            have tailSupport := Finset.Subset.trans (ih (b'::bits) cs c) tail
            have eraseSupport := Finset.Subset.trans bit.2.1 localPool
            have sumSupport := Finset.Subset.trans bit.2.2 sum
            rw [mappedAdd]
            intro q hq
            simp only [wires_append,Finset.mem_union] at hq
            exact by tauto

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Framework/WireRename.lean
noncomputable section

namespace ECDSAAdd

/-- Relabel every gate and every measurement correction together. -/
def renameCorrection (f : Wire → Wire) : Correction → Correction
  | .Z q => .Z (f q)
  | .CZ a b => .CZ (f a) (f b)

def renameInstr (f : Wire → Wire) : Instr → Instr
  | .X q => .X (f q)
  | .CX a q => .CX (f a) (f q)
  | .CCX a b q => .CCX (f a) (f b) (f q)
  | .measureX q c0 c1 =>
      .measureX (f q) (c0.map (renameCorrection f)) (c1.map (renameCorrection f))

def renameProgram (f : Wire → Wire) (p : Program) : Program := p.map (renameInstr f)

def pullState (f : Wire → Wire) (s : State) : State :=
  ⟨s.phase,fun q => s.basis (f q)⟩

theorem State.extensionality (s t : State) (hp : s.phase=t.phase)
    (hb : s.basis=t.basis) : s=t := by
  cases s
  cases t
  simp_all

theorem pullState_write (f : Wire → Wire) (hf : Function.Injective f)
    (ph : Bool) (bits : BasisState) (q : Wire) (v : Bool) :
    pullState f ⟨ph,writeBit bits (f q) v⟩ =
      ⟨ph,writeBit (fun j => bits (f j)) q v⟩ := by
  unfold pullState
  congr 1
  funext j
  simp [writeBit,Function.update,hf.eq_iff]

theorem pullState_correct (f : Wire → Wire) (cs : List Correction) (s : State) :
    pullState f (correct (cs.map (renameCorrection f)) s) =
      correct cs (pullState f s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [List.map_cons,renameCorrection,correct] <;>
      rw [ih] <;> rfl

theorem pullState_measure (f : Wire → Wire) (hf : Function.Injective f)
    (q : Wire) (c0 c1 : List Correction) (m : Bool) (s : State) :
    pullState f (measureAndCorrect (f q)
      (c0.map (renameCorrection f)) (c1.map (renameCorrection f)) m s) =
      measureAndCorrect q c0 c1 m (pullState f s) := by
  cases m <;> simp only [measureAndCorrect,Bool.false_eq_true,if_false,if_true]
  all_goals
    rw [pullState_correct,pullState_write f hf]
    rfl

/-- Renaming preserves basis behavior and phase on all measurement records.
The injectivity premise forbids aliasing distinct circuit wires. -/
theorem run_rename (f : Wire → Wire) (hf : Function.Injective f)
    (p : Program) (m : List Bool) (s : State) :
    pullState f (run (renameProgram f p) m s) = run p m (pullState f s) := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp only [renameProgram,List.map_cons,renameInstr,run]
    all_goals change pullState f (run (renameProgram f p) _ _) = _
    all_goals rw [ih]
    all_goals first
      | rw [pullState_write f hf]; rfl
      | rw [pullState_measure f hf]

theorem renameProgram_counts (f : Wire → Wire) (p : Program) :
    toffoliCount (renameProgram f p) = toffoliCount p ∧
      measurementCount (renameProgram f p) = measurementCount p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons i p ih =>
    simp only [renameProgram] at ih
    cases i <;> simp [renameProgram,renameInstr,toffoliCount,measurementCount,ih]

theorem renameCorrection_support (f : Wire → Wire) (cs : List Correction) :
    correctionWires (cs.map (renameCorrection f)) = (correctionWires cs).image f := by
  induction cs with
  | nil => simp [correctionWires]
  | cons c cs ih =>
    cases c <;> simp [renameCorrection,correctionWires,ih]

theorem renameInstr_support (f : Wire → Wire) (i : Instr) :
    (renameInstr f i).wires=i.wires.image f := by
  cases i <;> simp [renameInstr,Instr.wires,renameCorrection_support,Finset.image_union]

theorem renameProgram_support (f : Wire → Wire) (p : Program) :
    wires (renameProgram f p)=(wires p).image f := by
  induction p with
  | nil => simp [renameProgram,wires]
  | cons i p ih =>
    simp only [renameProgram] at ih
    simp [renameProgram,wires,renameInstr_support,ih,Finset.image_union]

end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/LiteralConstAddCells.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic

def literalConstSum (bit : Bool) (x cin : Wire) : Program :=
  (if bit then [.X x] else [])++[.CX cin x]

/-- Updated-X carry predicates, exactly matching the direct interval adder. -/
def literalConstCarry (bit : Bool) (x cin cout : Wire) : Program :=
  if bit then [.X cout,.X cin,.CCX cin x cout,.X cin]
  else [.X x,.CCX cin x cout,.X x]

def literalConstStep (bit : Bool) (x cin cout : Wire) : Program :=
  literalConstSum bit x cin++literalConstCarry bit x cin cout

def literalConstErase (bit : Bool) (x cin cout one : Wire) : Program :=
  if bit then [.X one,.measureX cout [] [.Z one,.Z x,.CZ x cin],.X one]
  else [.measureX cout [] [.Z cin,.CZ x cin]]

def literalCarryPredicate (bit x cin : Bool) : Bool :=
  if bit then !x || cin else !x && cin

theorem literalConstSum_correct (bit : Bool) (x cin : Wire) (hn : x≠cin)
    (s : State) (m : List Bool) :
    run (literalConstSum bit x cin) m s=
      ⟨s.phase,writeBit s.basis x (sumBit (s.basis x) bit (s.basis cin))⟩ := by
  cases bit <;> simp only [literalConstSum,Bool.false_eq_true,if_false,if_true,
    List.nil_append,List.singleton_append,run]
  all_goals
    apply congrArg (State.mk s.phase)
    funext q
    by_cases hq : q=x <;> simp [writeBit,Function.update,hq,Ne.symm hn,sumBit]

theorem literalConstStep_correct (bit : Bool) (x cin cout : Wire)
    (hn : [x,cin,cout].Nodup) (s : State) (m : List Bool) (hc : s.basis cout=false) :
    run (literalConstStep bit x cin cout) m s=
      ⟨s.phase,writeBit (writeBit s.basis x (sumBit (s.basis x) bit (s.basis cin)))
        cout (carryBit (s.basis x) bit (s.basis cin))⟩ := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  obtain ⟨⟨hxi,hxc⟩,hic⟩ := hn
  have hix := Ne.symm hxi
  have hcx := Ne.symm hxc
  have hci := Ne.symm hic
  cases bit <;> cases hx : s.basis x <;> cases hi : s.basis cin
  all_goals
    simp only [literalConstStep,literalConstSum,literalConstCarry,
      Bool.false_eq_true,if_false,if_true,List.cons_append,List.nil_append,run]
    apply congrArg (State.mk s.phase)
    funext q
    by_cases hqx : q=x <;> by_cases hqi : q=cin <;> by_cases hqc : q=cout <;>
      simp_all [writeBit,Function.update,sumBit,carryBit]

theorem literalCarryPredicate_sum (A B C : Bool) :
    literalCarryPredicate B (sumBit A B C) C=carryBit A B C := by
  cases A <;> cases B <;> cases C <;> rfl

/-- One supplies the literal phase correction only during the measurement.
Every record, including outcome one, restores phase and the clean One wire. -/
theorem literalConstErase_correct (bit : Bool) (x cin cout one : Wire)
    (hn : [one,x,cin,cout].Nodup) (s : State) (m : List Bool)
    (ho : s.basis one=false)
    (hc : s.basis cout=literalCarryPredicate bit (s.basis x) (s.basis cin)) :
    run (literalConstErase bit x cin cout one) m s=
      ⟨s.phase,writeBit s.basis cout false⟩ := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  obtain ⟨⟨hox,hoi,hoc⟩,⟨hxi,hxc⟩,hic⟩ := hn
  have hxo := Ne.symm hox
  have hio := Ne.symm hoi
  have hco := Ne.symm hoc
  cases bit <;> cases hm : m.headD false <;> cases hx : s.basis x <;> cases hi : s.basis cin
  all_goals
    simp only [literalCarryPredicate,Bool.false_eq_true,if_false,if_true,
      Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or] at hc
    apply State.extensionality
    · simp_all [literalConstErase,run,measureAndCorrect,correct,writeBit,Function.update]
    · funext q
      by_cases hqo : q=one <;> by_cases hqc : q=cout <;>
        simp_all [literalConstErase,run,measureAndCorrect,correct,writeBit,Function.update]

theorem literalConstCell_counts (bit : Bool) (x cin cout one : Wire) :
    toffoliCount (literalConstStep bit x cin cout)=1 ∧
    measurementCount (literalConstStep bit x cin cout)=0 ∧
    toffoliCount (literalConstErase bit x cin cout one)=0 ∧
    measurementCount (literalConstErase bit x cin cout one)=1 ∧
    toffoliCount (literalConstSum bit x cin)=0 ∧
    measurementCount (literalConstSum bit x cin)=0 := by
  cases bit <;> simp [literalConstStep,literalConstSum,literalConstCarry,literalConstErase,
    toffoliCount,measurementCount]

theorem literalConstCell_wires (bit : Bool) (x cin cout one : Wire) :
    wires (literalConstStep bit x cin cout)⊆[one,cin,x,cout].toFinset ∧
    wires (literalConstErase bit x cin cout one)⊆[one,cin,x,cout].toFinset ∧
    wires (literalConstSum bit x cin)⊆[one,cin,x,cout].toFinset := by
  cases bit <;> simp [literalConstStep,literalConstSum,literalConstCarry,literalConstErase,
    wires,Instr.wires,correctionWires,Finset.subset_iff]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralConstAdd.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic

/-- In-place literal addition with arbitrary quantum carry-in. Carries are
computed from updated low bits, then independently measured in reverse order.
One is a single clean flag, not a materialized constant register. -/
def literalConstAdd : List Wire → List Wire → Wire → Wire → Nat → Program
  | x::x'::xs,c::cs,cin,one,k =>
      literalConstStep (decide (k%2=1)) x cin c ++
        literalConstAdd (x'::xs) cs c one (k/2) ++
        literalConstErase (decide (k%2=1)) x cin c one
  | [x],_,cin,_,k => literalConstSum (decide (k%2=1)) x cin
  | _,_,_,_,_ => []

theorem literalConstAdd_counts (xs carry : List Wire) (cin one : Wire) (k : Nat)
    (hc : carry.length+1=xs.length) :
    toffoliCount (literalConstAdd xs carry cin one k)=xs.length-1 ∧
    measurementCount (literalConstAdd xs carry cin one k)=xs.length-1 := by
  induction xs generalizing carry cin k with
  | nil => simp at hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h := literalConstCell_counts (decide (k%2=1)) x cin cin one
      simpa [literalConstAdd] using And.intro h.2.2.2.2.1 h.2.2.2.2.2
    | cons x' xs =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
        have h := literalConstCell_counts (decide (k%2=1)) x cin c one
        have hh := ih cs c (k/2) (by simpa using hc)
        simp [literalConstAdd,toffoliCount_append,measurementCount_append,
          h.1,h.2.1,h.2.2.1,h.2.2.2.1,hh.1,hh.2,Nat.add_comm]

theorem literalConstAdd_wires (xs carry : List Wire) (cin one : Wire) (k : Nat) :
    wires (literalConstAdd xs carry cin one k)⊆(one::cin::(xs++carry)).toFinset := by
  induction xs generalizing carry cin k with
  | nil => simp [literalConstAdd,wires]
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro q hq
      have h := (literalConstCell_wires (decide (k%2=1)) x cin cin one).2.2 hq
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
      simp only [List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
      tauto
    | cons x' xs =>
      cases carry with
      | nil => simp [literalConstAdd,wires]
      | cons c cs =>
        intro q hq
        simp only [literalConstAdd,wires_append,Finset.mem_union] at hq
        have hh := literalConstCell_wires (decide (k%2=1)) x cin c one
        rcases hq with (hq|hq)|hq
        · have h := hh.1 hq
          simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
          simp only [List.mem_toFinset,List.mem_cons,List.mem_append]; tauto
        · have h := ih cs c (k/2) hq
          simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at h ⊢; tauto
        · have h := hh.2.1 hq
          simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
          simp only [List.mem_toFinset,List.mem_cons,List.mem_append]; tauto


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralConstAddProof.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic

private theorem literal_split (k : Nat) : (decide (k%2=1)).toNat+2*(k/2)=k := by
  have h := Nat.mod_add_div k 2
  have hm := Nat.mod_lt k (by decide : 0<2)
  by_cases ho : k%2=1 <;> simp [ho] <;> omega

/-- Exact arbitrary-word addition for every literal k, with unrestricted
incoming phase and carry-in, and independent arbitrary measurement records.
No canonical-input bound or literal-size restriction is imposed. -/
theorem literalConstAdd_correct (xs carry : List Wire) (cin one : Wire) (k : Nat)
    (hn : (one::cin::(xs++carry)).Nodup) (hc : carry.length+1=xs.length)
    (s : State) (m : List Bool) (ho : s.basis one=false)
    (hclean : ∀ q∈carry,s.basis q=false) :
    (run (literalConstAdd xs carry cin one k) m s).phase=s.phase ∧
    (∀ q,q∉xs → (run (literalConstAdd xs carry cin one k) m s).basis q=s.basis q) ∧
    regValue xs (run (literalConstAdd xs carry cin one k) m s).basis=
      (regValue xs s.basis+k+(s.basis cin).toNat)%2^xs.length := by
  induction xs generalizing carry cin k s m with
  | nil => simp at hc
  | cons x xs ih =>
    have hd := List.nodup_cons.mp hn
    have hi := List.nodup_cons.mp hd.2
    have words := List.nodup_append'.mp hi.2
    have hxi : x≠cin := by intro h; exact hi.1 (by simp [h])
    cases xs with
    | nil =>
      rw [literalConstAdd,literalConstSum_correct _ _ _ hxi]
      refine ⟨rfl,?_,?_⟩
      · intro q hq
        have hqx : q≠x := by simpa using hq
        simp [writeBit,hqx]
      · have hcol := sum_value_step (s.basis x) (decide (k%2=1)) (s.basis cin) 0 (k/2) 0
        rw [literal_split] at hcol
        simpa [regValue,writeBit,Bool.toNat,Bool.cond_eq_ite,Nat.mod_one] using hcol
    | cons x' xs =>
      cases carry with
      | nil => simp at hc
      | cons c cs =>
        have count := List.nodup_iff_count.mp hn
        have nd : [one,x,cin,c].Nodup := by
          apply List.nodup_iff_count.mpr
          intro q; have hh := count q
          simp only [List.count_cons,List.count_append,List.count_nil] at hh ⊢
          omega
        have tailND : (one::c::((x'::xs)++cs)).Nodup := by
          apply List.nodup_iff_count.mpr
          intro q; have hh := count q
          simp only [List.count_cons,List.count_append] at hh ⊢
          omega
        have stepND : [x,cin,c].Nodup := (List.nodup_cons.mp nd).2
        have nd' := nd
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
          not_or,not_false_eq_true,and_true] at nd'
        obtain ⟨⟨hox,hoi,hoc⟩,⟨hxi,hxc⟩,hic⟩ := nd'
        have xTail : x∉x'::xs := (List.nodup_cons.mp words.1).1
        have cTail : c∉x'::xs := by
          intro h; exact List.disjoint_left.mp words.2.2 (List.mem_cons_of_mem x h) List.mem_cons_self
        have iTail : cin∉x'::xs := fun h => hi.1
          (List.mem_append_left _ (List.mem_cons_of_mem x h))
        have oTail : one∉x'::xs := fun h => hd.1
          (List.mem_cons_of_mem cin (List.mem_append_left _ (List.mem_cons_of_mem x h)))
        have cScratch : c∉cs := (List.nodup_cons.mp words.2.1).1
        have xScratch : x∉cs := by
          intro h; exact List.disjoint_left.mp words.2.2
            (show x∈x::x'::xs from List.mem_cons_self) (List.mem_cons_of_mem c h)
        let bit := decide (k%2=1)
        let S := sumBit (s.basis x) bit (s.basis cin)
        let K := carryBit (s.basis x) bit (s.basis cin)
        let s1 : State := ⟨s.phase,writeBit (writeBit s.basis x S) c K⟩
        have keep (q : Wire) (hqx : q≠x) (hqc : q≠c) : s1.basis q=s.basis q := by
          simp [s1,writeBit,hqx,hqc]
        have first (record : List Bool) : run (literalConstStep bit x cin c) record s=s1 := by
          exact literalConstStep_correct bit x cin c stepND s record (hclean c (by simp))
        have one1 : s1.basis one=false := (keep one hox hoc).trans ho
        have clean1 : ∀ q∈cs,s1.basis q=false := by
          intro q hq
          exact (keep q (fun h => xScratch (h ▸ hq))
            (fun h => cScratch (h ▸ hq))).trans (hclean q (by simp [hq]))
        have high := ih cs c (k/2) tailND (by simpa using hc) s1 m one1 clean1
        let t := run (literalConstAdd (x'::xs) cs c one (k/2)) m s1
        have tx : t.basis x=S := by rw [high.2.1 x xTail]; simp [s1,writeBit,hxc]
        have ti : t.basis cin=s.basis cin :=
          (high.2.1 cin iTail).trans (keep cin (Ne.symm hxi) hic)
        have tc : t.basis c=K := by rw [high.2.1 c cTail]; simp [s1,writeBit]
        have ton : t.basis one=false := (high.2.1 one oTail).trans one1
        have erase (record : List Bool) : run (literalConstErase bit x cin c one) record t=
            ⟨t.phase,writeBit t.basis c false⟩ := by
          apply literalConstErase_correct bit x cin c one nd t record ton
          rw [tx,ti,tc]
          exact (literalCarryPredicate_sum (s.basis x) bit (s.basis cin)).symm
        have counts := literalConstCell_counts (decide (k%2=1)) x cin c one
        rw [literalConstAdd]
        simp only [List.append_assoc,run_append,run_take,counts.2.1,List.drop_zero]
        rw [first]
        change (run (literalConstErase bit x cin c one) _ t).phase=s.phase ∧ _
        rw [erase]
        refine ⟨high.1,?_,?_⟩
        · intro q hq
          have hxq : q≠x := fun h => hq (by simp [h])
          have htq : q∉x'::xs := fun h => hq (by simp [h])
          by_cases hqc : q=c
          · subst q; simp [writeBit,hclean c (by simp)]
          · simp only [writeBit,Function.update_of_ne hqc]
            exact (high.2.1 q htq).trans (keep q hxq hqc)
        · have tailKeep : regValue (x'::xs) (writeBit t.basis c false)=regValue (x'::xs) t.basis :=
            regValue_congr _ _ _ (fun q hq => by
              simp [writeBit,show q≠c from fun h => cTail (h ▸ hq)])
          have tailIn : regValue (x'::xs) s1.basis=regValue (x'::xs) s.basis :=
            regValue_congr _ _ _ (fun q hq => keep q
              (fun h => xTail (h ▸ hq)) (fun h => cTail (h ▸ hq)))
          have kc : s1.basis c=K := by simp [s1,writeBit]
          change (if (writeBit t.basis c false) x then 1 else 0)+
            2*regValue (x'::xs) (writeBit t.basis c false)=_
          rw [tailKeep,high.2.2,tailIn,kc]
          simp only [writeBit,Function.update_of_ne hxc,tx]
          have col := sum_value_step (s.basis x) bit (s.basis cin)
            (regValue (x'::xs) s.basis) (k/2) (x'::xs).length
          have split : bit.toNat+2*(k/2)=k := literal_split k
          rw [split] at col
          simpa only [regValue,List.foldr_cons,Bool.toNat,Bool.cond_eq_ite,List.length_cons,S,K] using col


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/Rotate.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 无控制物理交换：三个 CX，不消耗 Toffoli 或测量。 -/
def swapBits (a b : Wire) : Program := [.CX b a,.CX a b,.CX b a]

private theorem swapBits_correct (a b : Wire) (hab : a≠b) (s : State) (m : List Bool) :
    (run (swapBits a b) m s).phase=s.phase ∧
    (∀ q, q≠a → q≠b → (run (swapBits a b) m s).basis q=s.basis q) ∧
    (run (swapBits a b) m s).basis a=s.basis b ∧
    (run (swapBits a b) m s).basis b=s.basis a := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro q ha hb; simp [swapBits,run,writeBit,ha,hb]
  all_goals cases ha : s.basis a <;> cases hb : s.basis b <;>
    simp [swapBits,run,writeBit,hab,Ne.symm hab,ha,hb]

private theorem swapBits_twice (a b : Wire) (hab : a≠b) (s : State) (m : List Bool) :
    run (swapBits a b) m (run (swapBits a b) m s)=s := by
  obtain ⟨p1,e1,a1,b1⟩ := swapBits_correct a b hab s m
  obtain ⟨p2,e2,a2,b2⟩ := swapBits_correct a b hab (run (swapBits a b) m s) m
  apply congrArg₂ State.mk
  · exact p2.trans p1
  · funext q
    by_cases ha : q=a
    · subst q; exact a2.trans b1
    by_cases hb : q=b
    · subst q; exact b2.trans a1
    exact (e2 q ha hb).trans (e1 q ha hb)

/-- 小端寄存器右旋：原最低位经相邻交换移动到最高位。 -/
def rotateRight : List Wire → Program
  | a::b::bs => swapBits a b ++ rotateRight (b::bs)
  | _ => []

/-- 左旋按逆序执行无测量的相邻交换；固定物理寄存器不换视图。 -/
def rotateLeft : List Wire → Program
  | a::b::bs => rotateLeft (b::bs) ++ swapBits a b
  | _ => []

theorem rotate_counts (r : List Wire) :
    toffoliCount (rotateRight r)=0 ∧ measurementCount (rotateRight r)=0 ∧
    toffoliCount (rotateLeft r)=0 ∧ measurementCount (rotateLeft r)=0 := by
  induction r with
  | nil => simp [rotateRight,rotateLeft,toffoliCount,measurementCount]
  | cons a r ih =>
    cases r with
    | nil => simp [rotateRight,rotateLeft,toffoliCount,measurementCount]
    | cons b bs => simp [rotateRight,rotateLeft,toffoliCount_append,measurementCount_append,
        swapBits,toffoliCount,measurementCount,ih]

theorem rotate_frame (r : List Wire) (s : State) (m : List Bool) :
    (run (rotateRight r) m s).phase=s.phase ∧
    (∀ q, q∉r → (run (rotateRight r) m s).basis q=s.basis q) ∧
    (run (rotateLeft r) m s).phase=s.phase ∧
    (∀ q, q∉r → (run (rotateLeft r) m s).basis q=s.basis q) := by
  induction r generalizing s with
  | nil => simp [rotateRight,rotateLeft,run]
  | cons a r ih =>
    cases r with
    | nil => simp [rotateRight,rotateLeft,run]
    | cons b bs =>
      simp only [rotateRight,rotateLeft]
      rw [run_append,run_append,run_take,run_take,
        show measurementCount (swapBits a b)=0 from rfl,(rotate_counts (b::bs)).2.2.2,List.drop_zero]
      have hR := ih (run (swapBits a b) m s)
      have hL := ih s
      refine ⟨hR.1,?_,hL.2.2.1,?_⟩
      · intro q hq
        have hn : q≠a ∧ q≠b ∧ q∉bs := by simpa only [List.mem_cons,not_or] using hq
        rw [hR.2.1 q (by simp [hn.2.1,hn.2.2])]
        simp [swapBits,run,writeBit,hn.1,hn.2.1]
      · intro q hq
        have hn : q≠a ∧ q≠b ∧ q∉bs := by simpa only [List.mem_cons,not_or] using hq
        simpa [swapBits,run,writeBit,hn.1,hn.2.1] using hL.2.2.2 q (by simp [hn.2.1,hn.2.2])

private theorem rotateRight_value (a : Wire) (bs : List Wire) (hnd : (a::bs).Nodup)
    (s : State) (m : List Bool) :
    regValue (a::bs) (run (rotateRight (a::bs)) m s).basis=
      regValue bs s.basis+2^bs.length*(s.basis a).toNat := by
  induction bs generalizing a s with
  | nil => simp [rotateRight,run,regValue,Bool.toNat]
  | cons b bs ih =>
    have ha := (List.nodup_cons.mp hnd).1
    have ht := (List.nodup_cons.mp hnd).2
    have hab : a≠b := fun hh => ha (by simp [hh])
    let s1 := run (swapBits a b) m s
    have hv := ih b ht s1
    obtain ⟨_,he,hA,hB⟩ := swapBits_correct a b hab s m
    have hbs : regValue bs s1.basis=regValue bs s.basis := regValue_congr _ _ _ (by
      intro q hq
      apply he q
      · intro hh; subst q; exact ha (List.mem_cons_of_mem _ hq)
      · intro hh; subst q; exact (List.nodup_cons.mp ht).1 hq)
    have hk := (rotate_frame (b::bs) s1 m).2.1 a ha
    change regValue (a::b::bs) (run (swapBits a b ++ rotateRight (b::bs)) m s).basis=_
    rw [run_append,run_take]
    change (if (run (rotateRight (b::bs)) m s1).basis a then 1 else 0)+
      2*regValue (b::bs) (run (rotateRight (b::bs)) m s1).basis=_
    rw [hk,hv,hbs,hA,hB]
    simp only [regValue,List.foldr_cons,Bool.toNat,Bool.cond_eq_ite,List.length_cons,pow_succ]
    ring

/-- 仅无测量的旋转互逆，不用于反转算术测量门列。 -/
theorem rotateRight_left_cancel (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    run (rotateRight r) m (run (rotateLeft r) m s)=s := by
  induction r generalizing s with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b bs =>
      have ht := (List.nodup_cons.mp hnd).2
      have hab : a≠b := fun hh => (List.nodup_cons.mp hnd).1 (by simp [hh])
      change run (swapBits a b ++ rotateRight (b::bs)) m
        (run (rotateLeft (b::bs) ++ swapBits a b) m s)=s
      rw [run_append,run_take,run_append,run_take,(rotate_counts (b::bs)).2.2.2,
        show measurementCount (swapBits a b)=0 from rfl,List.drop_zero,swapBits_twice a b hab]
      exact ih ht s

/-- 输入为偶数时，右旋恰好除以二，移入最高位为零。 -/
theorem rotateRight_spec (r : List Wire) (hnd : r.Nodup) (X : Nat) (heven : X%2=0) :
    (Triple (fun st => Holds.holds st r X) (rotateRight r)
      (fun st => Holds.holds st r (X/2))) := by
  intro s m h
  refine ⟨(rotate_frame r s m).1,?_⟩
  cases r with
  | nil =>
    change 0=X at h
    change 0=X/2
    omega
  | cons a bs =>
    have hv := rotateRight_value a bs hnd s m
    have hx : (s.basis a).toNat+2*regValue bs s.basis=X := by
      simpa only [regValue,List.foldr_cons,Bool.toNat,Bool.cond_eq_ite] using h
    change regValue (a::bs) _=X/2
    cases ha : s.basis a <;> simp [ha,Bool.toNat] at hx hv <;> omega

/-- 无溢出时，左旋恰好乘二。 -/
theorem rotateLeft_spec (r : List Wire) (hnd : r.Nodup) (X : Nat) (hfit : 2*X<2^r.length) :
    (Triple (fun st => Holds.holds st r X) (rotateLeft r)
      (fun st => Holds.holds st r (2*X))) := by
  intro s m h
  let t := run (rotateLeft r) m s
  have hcancel := rotateRight_left_cancel r hnd s m
  refine ⟨(rotate_frame r s m).2.2.1,?_⟩
  cases r with
  | nil =>
    change 0=X at h
    change 0=2*X
    omega
  | cons a bs =>
    have hv := rotateRight_value a bs hnd t m
    rw [hcancel,h] at hv
    simp only [List.length_cons,pow_succ] at hfit
    change regValue (a::bs) t.basis=_
    change (if t.basis a then 1 else 0)+2*regValue bs t.basis=_
    cases ha : t.basis a <;> simp [ha,Bool.toNat] at hv ⊢ <;> omega

theorem rotate_wires (r : List Wire) :
    wires (rotateRight r)=(if r.length<2 then ∅ else r.toFinset) ∧
    wires (rotateLeft r)=(if r.length<2 then ∅ else r.toFinset) := by
  induction r with
  | nil => simp [rotateRight,rotateLeft,wires]
  | cons a r ih =>
    cases r with
    | nil => simp [rotateRight,rotateLeft,wires]
    | cons b bs =>
      simp only [rotateRight,rotateLeft,wires_append,ih.1,ih.2]
      cases bs with
      | nil => simp [swapBits,wires,Instr.wires,Finset.union_comm]
      | cons d ds =>
        simp only [show ¬(b::d::ds).length<2 by simp,show ¬(a::b::d::ds).length<2 by simp,if_false]
        constructor <;> ext q <;> simp [swapBits,wires,Instr.wires] <;> tauto

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Framework/GateInverse.lean
noncomputable section

namespace ECDSAAdd

/-- The instruction is a basis-state permutation whose target is distinct
from every control.  Measurement instructions are deliberately excluded. -/
def ProperGate : Instr → Prop
  | .X _ => True
  | .CX c t => c ≠ t
  | .CCX a b t => a ≠ t ∧ b ≠ t
  | .measureX _ _ _ => False

def ProperProgram (p : Program) : Prop := ∀i∈p,ProperGate i

theorem properProgram_append (p q : Program) :
    ProperProgram (p++q) ↔ ProperProgram p ∧ ProperProgram q := by
  constructor
  · intro h
    constructor
    · intro i hi; exact h i (List.mem_append_left q hi)
    · intro i hi; exact h i (List.mem_append_right p hi)
  · rintro ⟨hp,hq⟩ i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hp i hi
    · exact hq i hi

theorem properGate_involution (i : Instr) (h : ProperGate i)
    (s : State) (m₁ m₂ : List Bool) :
    run [i] m₂ (run [i] m₁ s)=s := by
  cases i with
  | X t =>
      cases s with
      | mk phase basis =>
        apply congrArg (State.mk phase)
        funext q
        by_cases hq : q=t <;> simp [run,writeBit,hq]
  | CX c t =>
      change c≠t at h
      cases s with
      | mk phase basis =>
        apply congrArg (State.mk phase)
        funext q
        by_cases hq : q=t
        · subst q
          cases hc : basis c <;> cases ht : basis t <;>
            simp [run,writeBit,h,hc,ht]
        · simp [run,writeBit,hq]
  | CCX a b t =>
      cases s with
      | mk phase basis =>
        apply congrArg (State.mk phase)
        funext q
        by_cases hq : q=t
        · subst q
          cases ha : basis a <;> cases hb : basis b <;> cases ht : basis t <;>
            simp [ProperGate] at h
          all_goals simp [run,writeBit,h.1,h.2,ha,hb,ht]
        · simp [run,writeBit,hq]
  | measureX t c₀ c₁ => contradiction

theorem properProgram_measurementCount (p : Program)
    (h : ∀i∈p,ProperGate i) : measurementCount p=0 := by
  induction p with
  | nil => rfl
  | cons i p ih =>
      have hi := h i (by simp)
      have hp : ∀j∈p,ProperGate j := by intro j hj; exact h j (by simp [hj])
      cases i <;> simp_all [ProperGate,measurementCount]

theorem measurementCount_reverse (p : Program) :
    measurementCount p.reverse=measurementCount p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
      cases i <;> simp [measurementCount,ih,Nat.add_comm]

theorem wires_reverse (p : Program) : wires p.reverse=wires p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
      simp [wires,ih,Finset.union_comm]

/-- Reversing a proper gate-only stream gives its exact inverse on the whole
state, including phase.  Since the stream has no measurements, the two record
lists are completely independent. -/
theorem run_reverse_proper (p : Program) (h : ∀i∈p,ProperGate i)
    (s : State) (m₁ m₂ : List Bool) :
    run p.reverse m₂ (run p m₁ s)=s := by
  induction p generalizing s m₁ m₂ with
  | nil => rfl
  | cons i p ih =>
      have hi : ProperGate i := h i (by simp)
      have hp : ∀j∈p,ProperGate j := by intro j hj; exact h j (by simp [hj])
      have pm : measurementCount p=0 := properProgram_measurementCount p hp
      have prm : measurementCount p.reverse=0 := by
        rw [measurementCount_reverse]
        exact pm
      have runCons : run (i::p) m₁ s=run p m₁ (run [i] [] s) := by
        cases i <;> simp_all [ProperGate,run]
      simp only [List.reverse_cons,run_append,prm,List.take_zero,List.drop_zero,runCons]
      rw [ih hp]
      exact properGate_involution i hi s [] m₂

end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/SignedHalf.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Once the even low bit is zero, its wire becomes the new sign extension
bit. The new little-endian view is the old high tail followed by that wire. -/
def skywalkHalfView (low : Wire) (tail : List Wire) : List Wire := tail ++ [low]

def skywalkSignedHalf (sign low : Wire) : Program := [.CX sign low]

theorem skywalkSignedHalf_correct (sign low : Wire) (_hsl : sign ≠ low)
    (s : State) (m : List Bool) (he : s.basis low = false) :
    run (skywalkSignedHalf sign low) m s =
      ⟨s.phase, writeBit s.basis low (s.basis sign)⟩ := by
  simp [skywalkSignedHalf, run, he]

theorem skywalkSignedHalf_value (sign low : Wire) (tail : List Wire)
    (hsl : sign ≠ low) (hlo : low ∉ tail)
    (s : State) (m : List Bool) (he : s.basis low = false) :
    regValue (skywalkHalfView low tail) (run (skywalkSignedHalf sign low) m s).basis =
      regValue tail s.basis + 2 ^ tail.length * (s.basis sign).toNat := by
  rw [skywalkSignedHalf_correct sign low hsl s m he]
  have ht : regValue tail (writeBit s.basis low (s.basis sign)) = regValue tail s.basis := by
    apply regValue_congr
    intro q hq
    have hn : q ≠ low := fun h => hlo (h ▸ hq)
    simp [writeBit, hn]
  change regValue (tail ++ [low]) (writeBit s.basis low (s.basis sign)) = _
  rw [regValue_append, ht]
  cases s.basis sign <;> simp [regValue, writeBit, Bool.toNat]

theorem skywalkSignedHalf_frame (sign low : Wire) (s : State) (m : List Bool) :
    (run (skywalkSignedHalf sign low) m s).phase = s.phase ∧
    (∀ q, q ≠ low → (run (skywalkSignedHalf sign low) m s).basis q = s.basis q) := by
  constructor
  · rfl
  · intro q hq
    simp [skywalkSignedHalf, run, writeBit, hq]

/-- Clearing the sign extension is the same CX before restoring the old view.
This is a genuine gate inverse, valid for every initial basis state. -/
theorem skywalkSignedHalf_twice (sign low : Wire) (hsl : sign ≠ low)
    (s : State) (m : List Bool) :
    run (skywalkSignedHalf sign low) m (run (skywalkSignedHalf sign low) m s) = s := by
  apply congrArg (State.mk s.phase)
  funext q
  by_cases hq : q = low
  · subst q
    cases hs : s.basis sign <;> cases hl : s.basis low <;>
      simp [skywalkSignedHalf, run, writeBit, hsl, hs, hl]
  · simp [skywalkSignedHalf, run, writeBit, hq]

theorem skywalkSignedHalf_counts (sign low : Wire) :
    toffoliCount (skywalkSignedHalf sign low) = 0 ∧
    measurementCount (skywalkSignedHalf sign low) = 0 := by
  simp [skywalkSignedHalf, toffoliCount, measurementCount]

theorem skywalkSignedHalf_wires (sign low : Wire) :
    wires (skywalkSignedHalf sign low) = [sign, low].toFinset := by
  ext q
  simp [skywalkSignedHalf, wires, Instr.wires]

/-- Explicit sign-bit interpretation; connecting the actual most significant
bit to the canonical signed-word decoder is a separate layout obligation. -/
def signedHalfDecode (n : Nat) (sign : Bool) (raw : Nat) : Int :=
  (raw : Int) - if sign then (2 : Int) ^ n else 0

theorem signedHalfDecode_half (n X : Nat) (S : Bool) :
    signedHalfDecode (n + 1) S (X + 2 ^ n * S.toNat) =
      signedHalfDecode (n + 1) S (2 * X) / 2 := by
  cases S
  · simp [signedHalfDecode, Bool.toNat]
  · simp [signedHalfDecode, pow_succ]
    omega

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/SkywalkRails.lean
noncomputable section

namespace ECDSAAdd.SkywalkRails

/-- Arithmetic sign, including the unique nonnegative encoding of zero. -/
def neg (x : Int) : Bool := decide (x<0)

def odd (x : Int) : Bool := decide (x%2≠0)

def sameSign (x y : Int) : Bool := decide (neg x=neg y)

@[ext] structure State where
  a : Int
  b : Int
  g : Bool
  deriving DecidableEq

@[ext] structure Tick where
  h : Int
  k : Int
  g : Bool
  s : Bool
  deriving DecidableEq

/-- Exactly one rail is even. The parity of the first rail chooses it. -/
def route (a b : Int) : Int×Int := if odd a then (b,a) else (a,b)

/-- Signed Skywalk tick. Arithmetic remains over unbounded exact integers;
word-width bounds are separate obligations for the circuit implementation. -/
def step (z : State) : Tick :=
  let eo := route z.a z.b
  let h := eo.1/2
  let k := if sameSign eo.1 eo.2 then eo.2-h else eo.2+h
  ⟨h,k,z.g ^^ odd z.a,neg eo.2 ^^ neg k⟩


theorem route_even (a b : Int) (hp : (a+b)%2=1) : (route a b).1%2=0 := by
  by_cases ha : a%2=0
  · simp [route,odd,ha]
  · have hb : b%2=0 := by omega
    simp [route,odd,ha,hb]

/-- Arithmetic right shift preserves sign on even integers, including zero. -/
theorem neg_half (e : Int) (he : e%2=0) : neg (e/2)=neg e := by
  by_cases hn : e<0
  · have hh : e/2<0 := by omega
    simp [neg,hn,hh]
  · have hh : ¬e/2<0 := by omega
    simp [neg,hn,hh]








def signed (s : Bool) (u : Int) : Int := if s then -u else u

/-- g=true means that the first rail is the smaller one. The larger rail
is positive; a zero smaller rail has the unique value zero for either s. -/
def encode (g s : Bool) (u v : Int) : State :=
  if g then ⟨signed s u,u+v,g⟩ else ⟨u+v,signed s u,g⟩

theorem encode_odd_sum (g s : Bool) (u v : Int) (hv : v%2=1) :
    ((encode g s u v).a+(encode g s u v).b)%2=1 := by
  cases g <;> cases s <;> simp only [encode,signed,if_true,if_false,
    Bool.false_eq_true]
  all_goals omega


/-- Terminal states are retained exactly: one tick changes (v,0) to (0,v),
and all following ticks keep (0,v), without a fabricated negative zero. -/
theorem terminal_step (g s : Bool) (v : Int) (hv : 0<v) (hodd : v%2=1) :
    step (encode g s 0 v)=⟨0,v,true,false⟩ := by
  have hvn : ¬v<0 := by omega
  have hvodd : v%2≠0 := by omega
  cases g <;> cases s <;>
    simp [step,encode,signed,route,odd,sameSign,neg,hvn,hvodd]

theorem zero_sign (s : Bool) : signed s 0=0 := by cases s <;> simp [signed]

/-- The new orientation identifies the even-u branch, independently of the
old orientation and the smaller rail's sign. -/
theorem step_orientation (g s : Bool) (u v : Int) (hv : v%2=1) :
    (step (encode g s u v)).g=decide (u%2=0) := by
  by_cases hu : u%2=0
  · have hl : (u+v)%2≠0 := by omega
    have hs : (-u)%2=0 := by omega
    cases g <;> cases s <;> simp [step,encode,signed,odd,hu,hl,hs]
  · have hl : (u+v)%2=0 := by omega
    cases g <;> cases s <;> simp [step,encode,signed,odd,hu,hl]

theorem step_encode_even (g s : Bool) (u v : Int)
    (hu : 0≤u) (hv : 0<v) (hvo : v%2=1) (hue : u%2=0) :
    step (encode g s u v)=⟨signed s (u/2),u/2+v,true,false⟩ := by
  by_cases hz : u=0
  · subst u
    simpa [signed] using terminal_step g s v hv hvo
  · have hup : 0<u := by omega
    have hLodd : (u+v)%2≠0 := by omega
    have hnue : (-u)%2=0 := by omega
    have hLp : ¬u+v<0 := by omega
    have hun : ¬u<0 := by omega
    have hdiv : (-u)/2=-(u/2) := by omega
    have hdiff : u+v-u/2=u/2+v := by omega
    have hsum : u+v+-(u/2)=u/2+v := by omega
    have hkn : ¬u/2+v<0 := by omega
    cases g <;> cases s <;>
      simp [step,encode,signed,route,odd,sameSign,neg,hue,hLodd,hnue,
        hLp,hun,hup,hdiv,hdiff,hsum,hkn]

/-- At equality the positive small rail records no flip, and the negative
small rail records a flip. Both produce the identical zero-valued rail. -/
theorem step_encode_odd (g s : Bool) (u v : Int)
    (hu : 0≤u) (hv : 0<v) (hvo : v%2=1) (huo : u%2≠0) :
    step (encode g s u v)=
      ⟨(u+v)/2,if s then (v-u)/2 else (u-v)/2,false,
        decide (if s then u≤v else u<v)⟩ := by
  have hup : 0<u := by omega
  have hLe : (u+v)%2=0 := by omega
  have hLp : ¬u+v<0 := by omega
  have hun : ¬u<0 := by omega
  have hdiff : u-(u+v)/2=(u-v)/2 := by omega
  have hsum : -u+(u+v)/2=(v-u)/2 := by omega
  have hsmall : ((u-v)/2<0) ↔ u<v := by omega
  have hflip : (!decide ((v-u)/2<0))=decide (u≤v) := by
    by_cases hle : u≤v
    · have hn : ¬(v-u)/2<0 := by omega
      simp [hle,hn]
    · have hn : (v-u)/2<0 := by omega
      simp [hle,hn]
  cases g <;> cases s <;>
    simp [step,encode,signed,route,odd,sameSign,neg,huo,hLe,
      hLp,hun,hup,hdiff,hsum,hsmall,hflip]


theorem odd_flip_order (g s : Bool) (u v : Int)
    (hu : 0≤u) (hv : 0<v) (hvo : v%2=1) (huo : u%2≠0) :
    ((step (encode g s u v)).s=false → v≤u) ∧
    ((step (encode g s u v)).s=true → u≤v) := by
  rw [step_encode_odd g s u v hu hv hvo huo]
  cases s <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    constructor <;> intro h <;> simp_all; omega

/-- The orientation points to a strictly smaller magnitude, and the other
rail is positive. This includes a zero small rail after an equality step. -/
def Frame (t : Tick) : Prop :=
  if t.g then 0<t.k ∧ |t.h|<t.k else 0<t.h ∧ |t.k|<t.h

theorem step_frame (g s : Bool) (u v : Int)
    (hu : 0≤u) (hv : 0<v) (hvo : v%2=1) :
    Frame (step (encode g s u v)) := by
  by_cases he : u%2=0
  · rw [step_encode_even g s u v hu hv hvo he]
    simp only [Frame,if_true]
    constructor
    · omega
    · cases s <;> simp only [signed,Bool.false_eq_true,if_false,if_true]
      all_goals apply abs_lt.mpr; constructor <;> omega
  · rw [step_encode_odd g s u v hu hv hvo he]
    simp only [Frame,Bool.false_eq_true,if_false]
    constructor
    · omega
    · cases s <;> simp only [Bool.false_eq_true,if_false,if_true]
      all_goals apply abs_lt.mpr; constructor <;> omega


end ECDSAAdd.SkywalkRails
end

-- source: ECDSAAdd/Arithmetic/SignedWordBits.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Signed interpretation of a physical little-endian word. -/
def signedRegValue (r : List Wire) (s : BasisState) : Int :=
  signedDecode r.length (regValue r s)

/-- The physical MSB supplies the exact two's-complement sign correction. -/
theorem signedRegValue_msb (lo : List Wire) (sign : Wire) (s : BasisState) :
    signedRegValue (lo++[sign]) s=(regValue (lo++[sign]) s:Int)-
      if s sign then ((2^(lo.length+1):Nat):Int) else 0 := by
  have hh := regValue_highBit lo sign s
  unfold signedRegValue signedDecode
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  cases hs : s sign with
  | false =>
    have hb : regValue (lo++[sign]) s<2^lo.length := by
      have hn : ¬2^lo.length≤regValue (lo++[sign]) s := by
        intro h
        have ht := hh.mpr h
        rw [hs] at ht
        contradiction
      omega
    simp [hb]
  | true =>
    have hb : 2^lo.length≤regValue (lo++[sign]) s := hh.mp hs
    simp [Nat.not_lt.mpr hb]

/-- Negative signed value is equivalent to an asserted physical most significant bit. -/
theorem signedRegValue_neg_iff (lo : List Wire) (sign : Wire) (s : BasisState) :
    signedRegValue (lo++[sign]) s<0 ↔ s sign=true := by
  have hh := regValue_highBit lo sign s
  have hb := regValue_lt (lo++[sign]) s
  simp only [List.length_append,List.length_singleton] at hb
  unfold signedRegValue signedDecode
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  cases hs : s sign with
  | false =>
    have hlow : regValue (lo++[sign]) s<2^lo.length := by
      have hn : ¬2^lo.length≤regValue (lo++[sign]) s := by
        intro h
        have ht := hh.mpr h
        rw [hs] at ht
        contradiction
      omega
    rw [if_pos hlow]
    simp
  | true =>
    have hhigh : 2^lo.length≤regValue (lo++[sign]) s := hh.mp hs
    rw [if_neg (Nat.not_lt.mpr hhigh)]
    have hi : (regValue (lo++[sign]) s:Int)<((2^(lo.length+1):Nat):Int) :=
      Int.ofNat_lt.mpr hb
    have hneg : (regValue (lo++[sign]) s:Int)-((2^(lo.length+1):Nat):Int)<0 := by
      omega
    simpa using hneg

/-- Boolean arithmetic sign used by SkywalkRails is exactly the physical MSB. -/
theorem signedRegValue_sign (lo : List Wire) (sign : Wire) (s : BasisState) :
    s sign=SkywalkRails.neg (signedRegValue (lo++[sign]) s) := by
  have hh := signedRegValue_neg_iff lo sign s
  cases hs : s sign with
  | false =>
    have hn : ¬signedRegValue (lo++[sign]) s<0 := by
      intro h
      have ht := hh.mp h
      rw [hs] at ht
      contradiction
    simp [SkywalkRails.neg,hn]
  | true =>
    have hn : signedRegValue (lo++[sign]) s<0 := hh.mpr hs
    simp [SkywalkRails.neg,hn]

/-- Connect the same register convention to the independent Clifford half helper. -/
theorem signedRegValue_halfDecode (lo : List Wire) (sign : Wire) (s : BasisState) :
    signedRegValue (lo++[sign]) s=
      signedHalfDecode (lo.length+1) (s sign) (regValue (lo++[sign]) s) := by
  rw [signedRegValue_msb]
  simp only [signedHalfDecode,Nat.cast_pow,Nat.cast_ofNat]

/-- Subtracting a whole even word modulus cannot change parity. -/
theorem signedDecode_mod_two (w X : Nat) (hw : 0<w) :
    signedDecode w X%2=(X:Int)%2 := by
  have hp : 2^w=2*2^(w-1) := by
    calc
      2^w = 2^((w-1)+1) := by congr 1; omega
      _ = 2^(w-1)*2 := pow_succ _ _
      _ = 2*2^(w-1) := Nat.mul_comm _ _
  have hc := congrArg (fun a : Nat => (a:Int)) hp
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hc
  have hm : ((2^w:Nat):Int)%2=0 := by rw [hc]; omega
  unfold signedDecode
  split_ifs with h
  · rfl
  · rw [Int.sub_emod,hm]
    simp

/-- Exact logical evenness forces the physical low bit to zero before relabelled half. -/
theorem signedRegValue_even_iff (low : Wire) (tail : List Wire) (s : BasisState) :
    signedRegValue (low::tail) s%2=0 ↔ s low=false := by
  unfold signedRegValue
  rw [signedDecode_mod_two (low::tail).length (regValue (low::tail) s) (by simp)]
  cases hs : s low <;> simp [regValue,hs]

private theorem signed_int_spec_of_raw (q : Wire) (x y carry : List Wire) (p : Program)
    (hx : x.length=y.length) (hc : carry.length+1=y.length)
    (Q D : Bool) (A B : Int)
    (hlo : -((2^(y.length-1):Nat):Int)≤signedIntegerValue D A B)
    (hhi : signedIntegerValue D A B<((2^(y.length-1):Nat):Int))
    (hraw : ∀ X Y : Nat,
      (Triple (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y Y) ∧ Holds.holds st carry 0) p
      (fun st => ((Holds.holds st q Q ∧ Holds.holds st x X) ∧ Holds.holds st y (signedWordValue y.length D X Y)) ∧ Holds.holds st carry 0))) :
    Triple (fun s => s q=Q ∧ signedRegValue x s=A ∧ signedRegValue y s=B ∧ regValue carry s=0)
      p (fun s => s q=Q ∧ signedRegValue x s=A ∧
        signedRegValue y s=signedIntegerValue D A B ∧ regValue carry s=0) := by
  intro s m hin
  let X := regValue x s.basis
  let Y := regValue y s.basis
  have hX : X<2^y.length := by simpa only [X,hx] using regValue_lt x s.basis
  have hA : signedDecode y.length X=A := by
    have hh := hin.2.1
    change signedDecode x.length X=A at hh
    rw [hx] at hh
    exact hh
  have hB : signedDecode y.length Y=B := hin.2.2.1
  obtain ⟨hp,ho⟩ := hraw X Y s m ⟨⟨⟨hin.1,rfl⟩,rfl⟩,hin.2.2.2⟩
  have hw : 0<y.length := by omega
  have hv := signedWordValue_lift y.length D X Y hw hX
    (by rw [hA,hB]; exact hlo) (by rw [hA,hB]; exact hhi)
  rw [hA,hB] at hv
  refine ⟨hp,ho.1.1.1,?_,?_,ho.2⟩
  · unfold signedRegValue
    rw [ho.1.1.2]
    exact hin.2.1
  · unfold signedRegValue
    rw [ho.1.2]
    exact hv

/-- Native signed-add gate lifts to the exact unbounded integer rail operation,
provided the separately proved output bound fits the chosen signed word. -/
theorem signedAdd_int_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (hx : x.length=y.length)
    (hc : carry.length+1=y.length) (Q : Bool) (A B : Int)
    (hlo : -((2^(y.length-1):Nat):Int)≤signedIntegerValue Q A B)
    (hhi : signedIntegerValue Q A B<((2^(y.length-1):Nat):Int)) :
    Triple (fun s => s q=Q ∧ signedRegValue x s=A ∧ signedRegValue y s=B ∧ regValue carry s=0)
      (signedAdd q x y carry) (fun s => s q=Q ∧ signedRegValue x s=A ∧
        signedRegValue y s=signedIntegerValue Q A B ∧ regValue carry s=0) :=
  signed_int_spec_of_raw q x y carry _ hx hc Q Q A B hlo hhi
    (fun X Y => signedAdd_spec q x y carry hn hx hc Q X Y)

/-- The inverse gate preserves the same physical control and reverses its signed direction. -/
theorem signedSub_int_spec (q : Wire) (x y carry : List Wire)
    (hn : (q::(x++y++carry)).Nodup) (hx : x.length=y.length)
    (hc : carry.length+1=y.length) (Q : Bool) (A B : Int)
    (hlo : -((2^(y.length-1):Nat):Int)≤signedIntegerValue (!Q) A B)
    (hhi : signedIntegerValue (!Q) A B<((2^(y.length-1):Nat):Int)) :
    Triple (fun s => s q=Q ∧ signedRegValue x s=A ∧ signedRegValue y s=B ∧ regValue carry s=0)
      (signedSub q x y carry) (fun s => s q=Q ∧ signedRegValue x s=A ∧
        signedRegValue y s=signedIntegerValue (!Q) A B ∧ regValue carry s=0) :=
  signed_int_spec_of_raw q x y carry _ hx hc Q (!Q) A B hlo hhi
    (fun X Y => signedSub_spec q x y carry hn hx hc Q X Y)

/-- Physical Clifford half and its relabelled view implement the exact signed
integer half. The physical low-bit premise follows from logical evenness. -/
theorem skywalkSignedHalf_int (low sign : Wire) (mid : List Wire)
    (hsl : sign≠low) (hlo : low∉mid++[sign]) (s : State) (m : List Bool)
    (he : signedRegValue (low::(mid++[sign])) s.basis%2=0) :
    signedRegValue (skywalkHalfView low (mid++[sign]))
      (run (skywalkSignedHalf sign low) m s).basis =
      signedRegValue (low::(mid++[sign])) s.basis/2 := by
  let tail := mid++[sign]
  let t := run (skywalkSignedHalf sign low) m s
  have hbit : s.basis low=false := (signedRegValue_even_iff low tail s.basis).mp he
  have hsign : t.basis low=s.basis sign := by
    change (run (skywalkSignedHalf sign low) m s).basis low=s.basis sign
    rw [skywalkSignedHalf_correct sign low hsl s m hbit]
    simp [writeBit]
  have hraw : regValue (low::tail) s.basis=2*regValue tail s.basis := by
    simp [regValue,hbit]
  have hwidth : (low::mid).length+1=tail.length+1 := by simp [tail]
  have hin := signedRegValue_halfDecode (low::mid) sign s.basis
  change signedRegValue (low::tail) s.basis=
    signedHalfDecode ((low::mid).length+1) (s.basis sign) (regValue (low::tail) s.basis) at hin
  rw [hwidth,hraw] at hin
  have hout := signedRegValue_halfDecode tail low t.basis
  have hv := skywalkSignedHalf_value sign low tail hsl hlo s m hbit
  change regValue (tail++[low]) t.basis=
    regValue tail s.basis+2^tail.length*(s.basis sign).toNat at hv
  rw [hsign,hv,signedHalfDecode_half] at hout
  change signedRegValue (tail++[low]) t.basis=signedRegValue (low::tail) s.basis/2
  rw [hout,hin]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MeasuredMaskedAdder.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 清除已知等于控制与来源逐位AND的掩码；每位只依赖本次测量记录。 -/
def eraseMask (c : Wire) : List Wire → List Wire → Program
  | a::src, b::dst => .measureX b [] [.CZ c a] :: eraseMask c src dst
  | _, _ => []

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/ModularHalving.lean
noncomputable section

namespace ECDSAAdd

/-- 奇模数下的标准代表元减半；奇数先加 p，避免非整数除法。 -/
def halveMod (p r : Nat) : Nat := if r%2 = 0 then r/2 else (r+p)/2

/-- 不依赖 p 为素数：两倍减半结果与原数模 p 相等。 -/
theorem halve_mod_correct (p r : Nat) (hp : p%2 = 1) :
    (2 : ZMod p)*(halveMod p r : Nat) = r := by
  unfold halveMod
  split_ifs with h
  · have he : 2*(r/2) = r := by omega
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : Nat => (n : ZMod p)) he
  · have he : 2*((r+p)/2) = r+p := by omega
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, add_zero] using
      congrArg (fun n : Nat => (n : ZMod p)) he

end ECDSAAdd

namespace ECDSAAdd

end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/ModInPlace.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 模加核的固定线路：最高位借作约减标志；mask/flag 属于外层，不放入核工作区。 -/
structure ModAddCoreLayout where
  a : List Wire
  low : List Wire
  high : Wire
  constant : List Wire
  carry : List Wire
  cin : Wire

namespace ModAddCoreLayout

def z (L : ModAddCoreLayout) : List Wire := L.low ++ [L.high]
def work (L : ModAddCoreLayout) : List Wire := L.constant ++ L.carry ++ [L.cin]
end ModAddCoreLayout

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/ModInPlaceWrappers.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 外层模算术布局：核工作区之外的 mask 用于受控源，flag 留给单目半倍。
子视图只借用线路，不把 mask 重复加入核工作区。 -/
structure ModInPlaceLayout extends ModAddCoreLayout where
  mask : List Wire
  flag : Wire

namespace ModInPlaceLayout

def z (L : ModInPlaceLayout) : List Wire := L.toModAddCoreLayout.z
def work (L : ModInPlaceLayout) : List Wire := L.toModAddCoreLayout.work ++ L.mask ++ [L.flag]
def wires (L : ModInPlaceLayout) : List Wire := L.a ++ L.z ++ L.work

end ModInPlaceLayout

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/PoolLayout.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 工作池的连续切片。w 把池内偏移映射到调用方线路。 -/
def wireBlock (w : Nat → Wire) (start count : Nat) : List Wire :=
  (List.range' start count).map w

theorem wireBlock_append (w : Nat → Wire) (start a b : Nat) :
    wireBlock w start a++wireBlock w (start+a) b=wireBlock w start (a+b) := by
  simp only [wireBlock,← List.map_append,← List.range'_append,Nat.one_mul]

theorem wireBlock_length (w : Nat → Wire) (start count : Nat) :
    (wireBlock w start count).length=count := by simp [wireBlock]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SwapRegisters.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- 向量形式 Fredkin 分解；每对位使用两次 CX 和一次 CCX。 -/
def swapRegisters (c : Wire) (a b : List Wire) : Program :=
  copyRegister none b a ++ copyRegister (some c) a b ++ copyRegister none b a

private theorem copy_back (c : Wire) (a b : List Wire) (hlen : a.length=b.length)
    (hnd : (c::(a++b)).Nodup) (C : Bool) (A B : Nat) :
    (Triple (fun st => (Holds.holds st c C ∧ Holds.holds st a A) ∧ Holds.holds st b B) (copyRegister none b a)
      (fun st => (Holds.holds st c C ∧ Holds.holds st a (A ^^^ B)) ∧ Holds.holds st b B)) := by
  intro s m h
  have hh := List.nodup_cons.mp hnd
  have hc : c ∉ a := fun h => hh.1 (List.mem_append_left _ h)
  have hba : (b++a).Nodup := by simpa only [List.nodup_append_comm] using hh.2
  have hb := (List.nodup_append'.mp hba).2.2
  obtain ⟨hp, he, hv⟩ := copyRegister_correct none b a hlen.symm hba (by simp) s m
  refine ⟨hp, ⟨(he c hc).trans h.1.1, ?_⟩, ?_⟩
  · simpa only [copyValue, show regValue a s.basis=A from h.1.2,
      show regValue b s.basis=B from h.2] using hv
  · exact (regValue_congr _ _ _ (fun w hw => he w (List.disjoint_left.mp hb hw))).trans h.2

/-- 寄存器长度相同且全部互异；控制为真时交换，否则保持两者。 -/
theorem swapRegisters_spec (c : Wire) (a b : List Wire) (hlen : a.length=b.length)
    (hnd : (c::(a++b)).Nodup) (C : Bool) (A B : Nat) :
    (Triple (fun st => (Holds.holds st c C ∧ Holds.holds st a A) ∧ Holds.holds st b B) (swapRegisters c a b)
      (fun st => (Holds.holds st c C ∧ Holds.holds st a (if C then B else A)) ∧ Holds.holds st b (if C then A else B))) := by
  have h1 := copy_back c a b hlen hnd C A B
  have h2 := maskedCopy_spec c a b hlen hnd C (A ^^^ B) B
  have h3 := copy_back c a b hlen hnd C (A ^^^ B) (B ^^^ (if C then A ^^^ B else 0))
  have h := h1.seq (h2.seq h3)
  have he : B ^^^ (if C then A ^^^ B else 0) = if C then A else B := by
    cases C <;> simp [Nat.xor_left_comm]
  have hf : (A ^^^ B) ^^^ (B ^^^ (if C then A ^^^ B else 0)) = if C then B else A := by
    rw [he]
    cases C <;> simp [Nat.xor_right_comm]
  rw [hf] at h
  simpa only [swapRegisters, List.append_assoc, he] using h

theorem swapRegisters_resources (c : Wire) (a b : List Wire) (hlen : a.length=b.length)
    (hnd : (c::(a++b)).Nodup) :
    toffoliCount (swapRegisters c a b) = a.length ∧
    measurementCount (swapRegisters c a b) = 0 ∧
    qubitCount (swapRegisters c a b) = (if a.isEmpty then 0 else 2*a.length+1) := by
  have h1 := copyRegister_counts none b a hlen.symm
  have h2 := copyRegister_counts (some c) a b hlen
  have hwa := copyRegister_wires (some c) a b hlen
  have hwb := copyRegister_wires none b a hlen.symm
  have he : b.isEmpty = a.isEmpty := by
    cases a <;> cases b <;> simp_all
  refine ⟨by simp [swapRegisters, toffoliCount_append, h1.1, h2.1],
    by simp [swapRegisters, measurementCount_append, h1.2, h2.2], ?_⟩
  rw [qubitCount, swapRegisters, wires_append, wires_append, hwa, hwb, he]
  split_ifs
  · simp
  · have hw : (none.toList ++ b ++ a).toFinset ∪ ((some c).toList ++ a ++ b).toFinset ∪
        (none.toList ++ b ++ a).toFinset = (c::(a++b)).toFinset := by
      ext w; simp; tauto
    rw [hw, List.toFinset_card_of_nodup hnd]
    simp [← hlen]; omega

theorem swapRegisters_wires (c : Wire) (a b : List Wire) (hlen : a.length=b.length) :
    wires (swapRegisters c a b) ⊆ (c::(a++b)).toFinset := by
  have wa := copyRegister_wires (some c) a b hlen
  have wb := copyRegister_wires none b a hlen.symm
  intro w hw
  simp only [swapRegisters, wires_append, Finset.mem_union] at hw
  have ha : w∈wires (copyRegister (some c) a b) → w∈(c::(a++b)).toFinset := by
    rw [wa]; split_ifs <;> simp_all
  have hb : w∈wires (copyRegister none b a) → w∈(c::(a++b)).toFinset := by
    rw [wb]; split_ifs <;> simp_all [or_comm]
  tauto


/-- 两个目标寄存器以外逐线保持，包括控制线。 -/
theorem swapRegisters_correct (c : Wire) (a b : List Wire) (hlen : a.length=b.length)
    (hnd : (c::(a++b)).Nodup) (s : State) (m : List Bool) :
    (run (swapRegisters c a b) m s).phase=s.phase ∧
    (∀ w, w∉a → w∉b → (run (swapRegisters c a b) m s).basis w=s.basis w) ∧
    regValue a (run (swapRegisters c a b) m s).basis =
      (if s.basis c then regValue b s.basis else regValue a s.basis) ∧
    regValue b (run (swapRegisters c a b) m s).basis =
      (if s.basis c then regValue a s.basis else regValue b s.basis) := by
  obtain ⟨hp,hv⟩ := swapRegisters_spec c a b hlen hnd (s.basis c)
    (regValue a s.basis) (regValue b s.basis) s m ⟨⟨rfl,rfl⟩,rfl⟩
  refine ⟨hp,?_,hv.1.2,hv.2⟩
  intro w ha hb
  by_cases hc : w=c
  · subst w; exact hv.1.1
  · apply run_preserves_outside
    intro hm
    have ht := swapRegisters_wires c a b hlen hm
    simp [ha,hb,hc] at ht

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkRoute.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Extract first-rail parity as history, swap only high rail bits, and make
the retained odd rail's low bit one. The even low bit is represented by zero
in the mathematical source word rather than physically swapping the history. -/
def skywalkRoute (a0 b0 : Wire) (ah bh : List Wire) : Program :=
  swapRegisters a0 ah bh ++ [.CX a0 b0]

theorem skywalkRoute_correct (a0 b0 : Wire) (ah bh : List Wire)
    (hlen : ah.length=bh.length) (hnd : (a0::b0::(ah++bh)).Nodup)
    (s : State) (m : List Bool) (hp : s.basis b0=(!s.basis a0)) :
    (run (skywalkRoute a0 b0 ah bh) m s).phase=s.phase ∧
    (∀ q, q∉ah → q∉bh → q≠b0 →
      (run (skywalkRoute a0 b0 ah bh) m s).basis q=s.basis q) ∧
    (run (skywalkRoute a0 b0 ah bh) m s).basis a0=s.basis a0 ∧
    (run (skywalkRoute a0 b0 ah bh) m s).basis b0=true ∧
    regValue ah (run (skywalkRoute a0 b0 ah bh) m s).basis=
      (if s.basis a0 then regValue bh s.basis else regValue ah s.basis) ∧
    regValue bh (run (skywalkRoute a0 b0 ah bh) m s).basis=
      (if s.basis a0 then regValue ah s.basis else regValue bh s.basis) := by
  have hn : (a0::(ah++bh)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have hh := List.nodup_iff_count.mp hnd q
    simp only [List.count_cons] at hh ⊢
    omega
  have hab0 : a0≠b0 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have haa : a0∉ah := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have hab : a0∉bh := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have hba : b0∉ah := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
  have hbb : b0∉bh := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
  let t := run (swapRegisters a0 ah bh) m s
  let out : State := ⟨t.phase,writeBit t.basis b0 (t.basis b0 ^^ t.basis a0)⟩
  have hm := (swapRegisters_resources a0 ah bh hlen hn).2.1
  have hr := run_take (swapRegisters a0 ah bh) m s
  rw [hm,List.take_zero] at hr
  have hout : run (skywalkRoute a0 b0 ah bh) m s=out := by
    rw [skywalkRoute,run_append,hm,List.take_zero,List.drop_zero,hr]
    rfl
  obtain ⟨ht,he,ha,hb⟩ := swapRegisters_correct a0 ah bh hlen hn s m
  have hc : t.basis a0=s.basis a0 := he a0 haa hab
  have hlo : t.basis b0=(!s.basis a0) := (he b0 hba hbb).trans hp
  have hav : regValue ah out.basis=regValue ah t.basis := by
    apply regValue_congr
    intro q hq
    have hqb : q≠b0 := fun h => hba (h ▸ hq)
    simp [out,writeBit,hqb]
  have hbv : regValue bh out.basis=regValue bh t.basis := by
    apply regValue_congr
    intro q hq
    have hqb : q≠b0 := fun h => hbb (h ▸ hq)
    simp [out,writeBit,hqb]
  rw [hout]
  refine ⟨ht,?_,?_,?_,hav.trans ha,hbv.trans hb⟩
  · intro q hqa hqb hq0
    simpa [out,writeBit,hq0] using he q hqa hqb
  · simpa [out,writeBit,hab0] using hc
  · simp [out,writeBit,hlo,hc]


theorem skywalkRoute_counts (a0 b0 : Wire) (ah bh : List Wire)
    (hlen : ah.length=bh.length) (hnd : (a0::b0::(ah++bh)).Nodup) :
    toffoliCount (skywalkRoute a0 b0 ah bh)=ah.length ∧
    measurementCount (skywalkRoute a0 b0 ah bh)=0 := by
  have hn : (a0::(ah++bh)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have hh := List.nodup_iff_count.mp hnd q
    simp only [List.count_cons] at hh ⊢
    omega
  have h := swapRegisters_resources a0 ah bh hlen hn
  simp [skywalkRoute,toffoliCount_append,measurementCount_append,
    toffoliCount,measurementCount,h.1,h.2.1]

theorem skywalkRoute_wires_subset (a0 b0 : Wire) (ah bh : List Wire)
    (hlen : ah.length=bh.length) :
    wires (skywalkRoute a0 b0 ah bh)⊆(a0::b0::(ah++bh)).toFinset := by
  have hs := swapRegisters_wires a0 ah bh hlen
  intro q hq
  have h : q∈wires (swapRegisters a0 ah bh) → q∈a0::(ah++bh) :=
    fun hh => List.mem_toFinset.mp (hs hh)
  simp only [skywalkRoute,wires_append,wires,Instr.wires,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,or_false] at hq
  simp only [List.mem_cons,List.mem_append] at h
  simp only [List.mem_toFinset,List.mem_cons,List.mem_append]
  tauto

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkIntegerLayout.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- The retired first low bit stores orientation history. A distinct clean
extension avoids duplicating the old MSB in the full-width source view. -/
structure SkywalkIntegerLayout where
  a0 : Wire
  b0 : Wire
  ext : Wire
  history : Wire
  previous : Wire
  aSign : Wire
  bSign : Wire
  aMid : List Wire
  bMid : List Wire
  carry : List Wire

namespace SkywalkIntegerLayout

def ah (L : SkywalkIntegerLayout) : List Wire := L.aMid++[L.aSign]
def bh (L : SkywalkIntegerLayout) : List Wire := L.bMid++[L.bSign]
def a (L : SkywalkIntegerLayout) : List Wire := L.a0::L.ah
def b (L : SkywalkIntegerLayout) : List Wire := L.b0::L.bh
def half (L : SkywalkIntegerLayout) : List Wire := L.ah++[L.ext]
def wires (L : SkywalkIntegerLayout) : List Wire :=
  L.previous::L.history::L.ext::L.a0::L.b0::(L.ah++L.bh++L.carry)

structure Valid (L : SkywalkIntegerLayout) : Prop where
  mids : L.aMid.length=L.bMid.length
  carry : L.carry.length=L.ah.length
  nodup : L.wires.Nodup

theorem route_nodup (L : SkywalkIntegerLayout) (hv : L.Valid) :
    (L.a0::L.b0::(L.ah++L.bh)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have hh := List.nodup_iff_count.mp hv.nodup q
  simp only [wires,List.count_cons,List.count_append] at hh ⊢
  omega

theorem record_nodup (L : SkywalkIntegerLayout) (hv : L.Valid) :
    (L.history::(L.half++L.b++L.carry)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have hh := List.nodup_iff_count.mp hv.nodup q
  simp only [wires,half,b,List.count_cons,List.count_append,List.count_nil] at hh ⊢
  omega

theorem high_lengths (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.ah.length=L.bh.length := by simp [ah,bh,hv.mids]

theorem record_lengths (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.half.length=L.b.length ∧ L.carry.length+1=L.b.length := by
  have hh := L.high_lengths hv
  simp only [half,b,List.length_append,List.length_cons,List.length_nil,hv.carry]
  omega

end SkywalkIntegerLayout

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkPool.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Fixed exact campaign: 258-bit signed words and all 512 logical rounds. -/
def skywalkPoolWires (w : Nat → Wire) : List Wire := wireBlock w 0 1798

def skywalkPoolPreviousId (i : Nat) : Nat := if i=0 then 1797 else i-1

def skywalkPoolTick (w : Nat → Wire) (i : Nat) : SkywalkIntegerLayout :=
  { a0:=w i,b0:=w 770,ext:=w (i+258),history:=w (1028+i),
    previous:=w (skywalkPoolPreviousId i),aSign:=w (i+257),bSign:=w 1027,
    aMid:=wireBlock w (i+1) 256,bMid:=wireBlock w 771 256,
    carry:=wireBlock w 1540 257 }

def skywalkPoolA (w : Nat → Wire) (i : Nat) : List Wire := wireBlock w i 258
def skywalkPoolB (w : Nat → Wire) : List Wire := wireBlock w 770 258

/-- Pool Nodup supplies precisely the needed local injectivity; the caller's
wire map need not be globally injective outside these 1798 indices. -/
theorem skywalkPool_index_inj (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (i j : Nat) (hi : i<1798) (hj : j<1798) (he : w i=w j) : i=j := by
  change ((List.range' 0 1798).map w).Nodup at hn
  exact List.inj_on_of_nodup_map hn
    (by simp only [List.mem_range'_1]; omega)
    (by simp only [List.mem_range'_1]; omega) he

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkSign.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Clifford-only sign workspace update, used both to seed the signed
arithmetic control and to turn it into the reversible sign-flip history. -/
def skywalkSignToggle (a b t : Wire) : Program := [.X t,.CX a t,.CX b t]

theorem skywalkSignToggle_correct (a b t : Wire) (ha : a≠t) (hb : b≠t)
    (s : State) (m : List Bool) :
    run (skywalkSignToggle a b t) m s=
      ⟨s.phase,writeBit s.basis t ((!s.basis t) ^^ s.basis a ^^ s.basis b)⟩ := by
  simp only [skywalkSignToggle,run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases hw : w=t
  · subst w
    simp only [writeBit,Function.update_self,Function.update_of_ne ha,
      Function.update_of_ne hb]
  · simp [writeBit,Function.update,hw]


theorem skywalkSignToggle_counts (a b t : Wire) :
    toffoliCount (skywalkSignToggle a b t)=0 ∧
    measurementCount (skywalkSignToggle a b t)=0 := by
  simp [skywalkSignToggle,toffoliCount,measurementCount]

theorem skywalkSignToggle_wires (a b t : Wire) :
    wires (skywalkSignToggle a b t)=[a,b,t].toFinset := by
  ext q
  simp [skywalkSignToggle,wires,Instr.wires]
  tauto

/-- Equality/zero signs require no exceptional correction: these identities
hold for every Boolean combination of source, old target and new target signs. -/
theorem skywalkSignToggle_seed (H O : Bool) :
    ((!false) ^^ H ^^ O)=(!(H ^^ O)) := by cases H <;> cases O <;> rfl

theorem skywalkSignToggle_finish (H O N : Bool) :
    ((!(!(H ^^ O))) ^^ H ^^ N)=(O ^^ N) := by
  cases H <;> cases O <;> cases N <;> rfl

theorem skywalkSignToggle_recover (H O N : Bool) :
    ((!(O ^^ N)) ^^ H ^^ N)=(!(H ^^ O)) := by
  cases H <;> cases O <;> cases N <;> rfl

theorem skywalkSignToggle_clear (H O : Bool) :
    ((!(!(H ^^ O))) ^^ H ^^ O)=false := by cases H <;> cases O <;> rfl

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SignedRecordProgram.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Source, target and sign-history interface. The history flag is the temporary
arithmetic control between seed/finish; all carries are restored. -/
def SignedRecordValues (q : Wire) (x y carry : List Wire) (A B : Int) (T : Bool)
    (s : BasisState) : Prop :=
  s q=T ∧ signedRegValue x s=A ∧ signedRegValue y s=B ∧ regValue carry s=0

def signedRecordControl (A B : Int) : Bool := !(SkywalkRails.neg A ^^ SkywalkRails.neg B)
def signedRecordValue (A B : Int) : Int := signedIntegerValue (signedRecordControl A B) A B

/-- Executable record: seed same-sign control, update the target, then retain
only its actual old/new sign flip. No orientation bit is used or modified. -/
def signedRecord (sx sy q : Wire) (x y carry : List Wire) : Program :=
  skywalkSignToggle sx sy q ++ signedAdd q x y carry ++ skywalkSignToggle sx sy q

/-- Executable forward cleanup: recover the old arithmetic control from history,
undo the signed target update, and clear the history flag. -/
def signedUnrecord (sx sy q : Wire) (x y carry : List Wire) : Program :=
  skywalkSignToggle sx sy q ++ signedSub q x y carry ++ skywalkSignToggle sx sy q

private theorem signToggle_record_spec (xlo ylo : List Wire) (sx sy q : Wire)
    (carry : List Wire) (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (A B : Int) (T : Bool) :
    Triple (SignedRecordValues q (xlo++[sx]) (ylo++[sy]) carry A B T)
      (skywalkSignToggle sx sy q)
      (SignedRecordValues q (xlo++[sx]) (ylo++[sy]) carry A B
        ((!T) ^^ SkywalkRails.neg A ^^ SkywalkRails.neg B)) := by
  intro s m hin
  have hq := (List.nodup_cons.mp hn).1
  have hqx : q∉xlo++[sx] := fun hm => hq
    (List.mem_append_left carry (List.mem_append_left (ylo++[sy]) hm))
  have hqy : q∉ylo++[sy] := fun hm => hq
    (List.mem_append_left carry (List.mem_append_right (xlo++[sx]) hm))
  have hqc : q∉carry := fun hm => hq
    (List.mem_append_right ((xlo++[sx])++(ylo++[sy])) hm)
  have hsx : sx≠q := by
    intro h
    exact hqx (by simp [← h])
  have hsy : sy≠q := by
    intro h
    exact hqy (by simp [← h])
  have hA : s.basis sx=SkywalkRails.neg A := by
    have hh := signedRegValue_sign xlo sx s.basis
    rw [hin.2.1] at hh
    exact hh
  have hB : s.basis sy=SkywalkRails.neg B := by
    have hh := signedRegValue_sign ylo sy s.basis
    rw [hin.2.2.1] at hh
    exact hh
  rw [skywalkSignToggle_correct sx sy q hsx hsy s m]
  have keep (r : List Wire) (hr : q∉r) :
      regValue r (writeBit s.basis q ((!s.basis q) ^^ s.basis sx ^^ s.basis sy))=
        regValue r s.basis := by
    apply regValue_congr
    intro a ha
    have he : a≠q := fun h => hr (h ▸ ha)
    simp [writeBit,he]
  have keepSigned (r : List Wire) (hr : q∉r) :
      signedRegValue r (writeBit s.basis q ((!s.basis q) ^^ s.basis sx ^^ s.basis sy))=
        signedRegValue r s.basis := by
    unfold signedRegValue
    rw [keep r hr]
  refine ⟨rfl,?_,(keepSigned _ hqx).trans hin.2.1,
    (keepSigned _ hqy).trans hin.2.2.1,(keep _ hqc).trans hin.2.2.2⟩
  simp [writeBit,hin.1,hA,hB]

/-- Same-sign subtraction and opposite-sign addition cancel magnitudes and
cannot overflow when both input signed representatives fit the word. -/
private theorem signedRecord_range (H : Int) (A B : Int)
    (ha0 : -H≤A) (ha1 : A<H) (hb0 : -H≤B) (hb1 : B<H) :
    -H≤signedRecordValue A B ∧ signedRecordValue A B<H := by
  by_cases ha : A<0
  · by_cases hb : B<0
    · simp [signedRecordValue,signedRecordControl,SkywalkRails.neg,
        signedIntegerValue,ha,hb]
      omega
    · simp [signedRecordValue,signedRecordControl,SkywalkRails.neg,
        signedIntegerValue,ha,hb]
      omega
  · by_cases hb : B<0
    · simp [signedRecordValue,signedRecordControl,SkywalkRails.neg,
        signedIntegerValue,ha,hb]
      omega
    · simp [signedRecordValue,signedRecordControl,SkywalkRails.neg,
        signedIntegerValue,ha,hb]
      omega

private theorem signedIntegerValue_undo (Q : Bool) (A B : Int) :
    signedIntegerValue (!Q) A (signedIntegerValue Q A B)=B := by
  cases Q <;> simp [signedIntegerValue]

/-- Native forward record works for every physically representable input pair.
No additional range assumption or sampled history support is required. -/
theorem signedRecord_spec (xlo ylo : List Wire) (sx sy q : Wire) (carry : List Wire)
    (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) (A B : Int) :
    Triple (SignedRecordValues q (xlo++[sx]) (ylo++[sy]) carry A B false)
      (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry)
      (SignedRecordValues q (xlo++[sx]) (ylo++[sy]) carry A (signedRecordValue A B)
        (SkywalkRails.neg B ^^ SkywalkRails.neg (signedRecordValue A B))) := by
  intro s m hin
  let x := xlo++[sx]
  let y := ylo++[sy]
  let Q := signedRecordControl A B
  let R := signedRecordValue A B
  have hw : 0<y.length := by simp [y]
  have hA := signedDecode_range x.length (regValue x s.basis)
    (by simp [x]) (regValue_lt x s.basis)
  change -((2^(x.length-1):Nat):Int)≤signedRegValue x s.basis ∧
    signedRegValue x s.basis<((2^(x.length-1):Nat):Int) at hA
  rw [hin.2.1,hx] at hA
  have hB := signedDecode_range y.length (regValue y s.basis) hw (regValue_lt y s.basis)
  change -((2^(y.length-1):Nat):Int)≤signedRegValue y s.basis ∧
    signedRegValue y s.basis<((2^(y.length-1):Nat):Int) at hB
  rw [hin.2.2.1] at hB
  have hR := signedRecord_range ((2^(y.length-1):Nat):Int) A B
    hA.1 hA.2 hB.1 hB.2
  have h1 := signToggle_record_spec xlo ylo sx sy q carry hn A B false
  rw [skywalkSignToggle_seed] at h1
  have h2 := signedAdd_int_spec q x y carry hn hx hc Q A B hR.1 hR.2
  have h3 := signToggle_record_spec xlo ylo sx sy q carry hn A R Q
  dsimp only [Q,signedRecordControl] at h3
  rw [skywalkSignToggle_finish] at h3
  have hall := (h1.seq h2).seq h3
  simpa only [signedRecord,List.append_assoc] using hall s m hin

/-- Inverse expects a valid recorded image and the original target's signed
range. The latter is automatic for every forward physical input word. -/
theorem signedUnrecord_spec (xlo ylo : List Wire) (sx sy q : Wire) (carry : List Wire)
    (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) (A B : Int)
    (hb0 : -((2^((ylo++[sy]).length-1):Nat):Int)≤B)
    (hb1 : B<((2^((ylo++[sy]).length-1):Nat):Int)) :
    Triple (SignedRecordValues q (xlo++[sx]) (ylo++[sy]) carry A (signedRecordValue A B)
        (SkywalkRails.neg B ^^ SkywalkRails.neg (signedRecordValue A B)))
      (signedUnrecord sx sy q (xlo++[sx]) (ylo++[sy]) carry)
      (SignedRecordValues q (xlo++[sx]) (ylo++[sy]) carry A B false) := by
  let x := xlo++[sx]
  let y := ylo++[sy]
  let Q := signedRecordControl A B
  let R := signedRecordValue A B
  have h1 := signToggle_record_spec xlo ylo sx sy q carry hn A R
    (SkywalkRails.neg B ^^ SkywalkRails.neg R)
  rw [skywalkSignToggle_recover] at h1
  have hundo : signedIntegerValue (!Q) A R=B := signedIntegerValue_undo Q A B
  have h2 := signedSub_int_spec q x y carry hn hx hc Q A R
    (by rw [hundo]; exact hb0) (by rw [hundo]; exact hb1)
  rw [hundo] at h2
  have h3 := signToggle_record_spec xlo ylo sx sy q carry hn A B Q
  dsimp only [Q,signedRecordControl] at h3
  rw [skywalkSignToggle_clear] at h3
  simpa only [signedUnrecord,List.append_assoc] using (h1.seq h2).seq h3

/-- The retained history is literally the XOR of old and new physical target MSBs. -/
theorem signedRecord_history (xlo ylo : List Wire) (sx sy q : Wire) (carry : List Wire)
    (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) (s : State) (m : List Bool)
    (hq : s.basis q=false) (hcarry : regValue carry s.basis=0) :
    (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m s).basis q=
      (s.basis sy ^^ (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m s).basis sy) := by
  let A := signedRegValue (xlo++[sx]) s.basis
  let B := signedRegValue (ylo++[sy]) s.basis
  obtain ⟨_,ho⟩ := signedRecord_spec xlo ylo sx sy q carry hn hx hc A B s m
    ⟨hq,rfl,rfl,hcarry⟩
  have hi := signedRegValue_sign ylo sy s.basis
  have hout := signedRegValue_sign ylo sy
    (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m s).basis
  rw [ho.2.2.1] at hout
  rw [ho.1,hi,hout]

/-- Signed representatives are injective on the physical word encodings.
Thus preserving a signed source value preserves every source bit. -/
theorem signedRegValue_eq_iff (r : List Wire) (s t : BasisState) :
    signedRegValue r s=signedRegValue r t ↔ ∀ a∈r,s a=t a := by
  constructor
  · intro h
    let w := r.length
    let X := regValue r s
    let Y := regValue r t
    let M : Int := (2^w:Nat)
    change signedDecode w X=signedDecode w Y at h
    have hm : (X:Int)%M=(Y:Int)%M := by
      calc
        (X:Int)%M = signedDecode w X%M := (signedDecode_emod w X).symm
        _ = signedDecode w Y%M := congrArg (fun a : Int => a%M) h
        _ = (Y:Int)%M := signedDecode_emod w Y
    have hx : (X:Int)<M := Int.ofNat_lt.mpr (regValue_lt r s)
    have hy : (Y:Int)<M := Int.ofNat_lt.mpr (regValue_lt r t)
    rw [Int.emod_eq_of_lt (by omega) hx,Int.emod_eq_of_lt (by omega) hy] at hm
    have he : X=Y := by omega
    exact (regValue_eq_iff r s t).mp he
  · intro h
    unfold signedRegValue
    rw [(regValue_eq_iff r s t).mpr h]

theorem signedRecord_source_restored (xlo ylo : List Wire) (sx sy q : Wire)
    (carry : List Wire) (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) (s : State) (m : List Bool)
    (hq : s.basis q=false) (hcarry : regValue carry s.basis=0) :
    ∀ a∈xlo++[sx],
      (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m s).basis a=s.basis a := by
  obtain ⟨_,ho⟩ := signedRecord_spec xlo ylo sx sy q carry hn hx hc
    (signedRegValue (xlo++[sx]) s.basis) (signedRegValue (ylo++[sy]) s.basis)
    s m ⟨hq,rfl,rfl,hcarry⟩
  exact (signedRegValue_eq_iff _ _ _).mp ho.2.1


private theorem signedDecode_bit (n V : Nat) (b : Bool) (hn : 0<n) :
    signedDecode (n+1) (b.toNat+2*V)=2*signedDecode n V+(b.toNat:Nat) := by
  have hp : 2^n=2*2^(n-1) := by
    calc
      2^n = 2^((n-1)+1) := by congr 1; omega
      _ = 2^(n-1)*2 := pow_succ _ _
      _ = 2*2^(n-1) := Nat.mul_comm _ _
  have hb : b.toNat≤1 := by cases b <;> decide
  have hm : ((2^(n+1):Nat):Int)=2*((2^n:Nat):Int) := by
    have hh := congrArg (fun k : Nat => (k:Int)) (pow_succ (2:Nat) n)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh
    omega
  by_cases hv : V<2^(n-1)
  · have hf : b.toNat+2*V<2^n := by omega
    unfold signedDecode
    simp only [Nat.add_sub_cancel,if_pos hf,if_pos hv,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  · have hf : ¬b.toNat+2*V<2^n := by omega
    unfold signedDecode
    simp only [Nat.add_sub_cancel,if_neg hf,if_neg hv,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    omega

/-- Exact low-bit/high-word signed decomposition used by high-only Skywalk routing. -/
theorem signedRegValue_cons (low : Wire) (tail : List Wire) (s : BasisState)
    (ht : tail≠[]) :
    signedRegValue (low::tail) s=2*signedRegValue tail s+((s low).toNat:Nat) := by
  have hn : 0<tail.length := by cases tail <;> simp_all
  have hr : regValue (low::tail) s=(s low).toNat+2*regValue tail s := by
    cases hs : s low <;> simp [regValue,Bool.toNat,hs]
  unfold signedRegValue
  rw [List.length_cons,hr]
  exact signedDecode_bit tail.length (regValue tail s) (s low) hn

/-- The integer operation is exactly the post-half signed Skywalk rail update. -/
theorem signedRecordValue_rails (A B : Int) :
    signedRecordValue A B=(if SkywalkRails.sameSign A B then B-A else B+A) := by
  have he : signedRecordControl A B=SkywalkRails.sameSign A B := by
    unfold signedRecordControl SkywalkRails.sameSign
    cases SkywalkRails.neg A <;> cases SkywalkRails.neg B <;> rfl
  rw [signedRecordValue,he]
  rfl

theorem signedRecord_counts (sx sy q : Wire) (x y carry : List Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    toffoliCount (signedRecord sx sy q x y carry)=y.length-1 ∧
      measurementCount (signedRecord sx sy q x y carry)=y.length-1 ∧
      toffoliCount (signedUnrecord sx sy q x y carry)=y.length-1 ∧
      measurementCount (signedUnrecord sx sy q x y carry)=y.length-1 := by
  have ht := skywalkSignToggle_counts sx sy q
  have hw := signedWord_counts q x y carry hx hc
  simp [signedRecord,signedUnrecord,toffoliCount_append,measurementCount_append,
    ht.1,ht.2,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]

/-- Sign rails are part of their words; the wrapper introduces no new support
beyond the record flag, source, target and carry workspace. -/
theorem signedRecord_wires (xlo ylo : List Wire) (sx sy q : Wire) (carry : List Wire)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) :
    wires (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry)=
      (q::((xlo++[sx])++(ylo++[sy])++carry)).toFinset ∧
    wires (signedUnrecord sx sy q (xlo++[sx]) (ylo++[sy]) carry)=
      (q::((xlo++[sx])++(ylo++[sy])++carry)).toFinset := by
  have ht := skywalkSignToggle_wires sx sy q
  have hw := signedWord_wires q (xlo++[sx]) (ylo++[sy]) carry hx hc
  constructor
  · simp only [signedRecord,wires_append,ht,hw.1]
    ext a
    simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false]
    tauto
  · simp only [signedUnrecord,wires_append,ht,hw.2]
    ext a
    simp only [Finset.mem_union,List.mem_toFinset,List.mem_cons,List.mem_append,
      List.not_mem_nil,or_false]
    tauto

/-- Previous orientation and any other caller wire outside the actual support
remain unchanged in both directions, for every record. -/
theorem signedRecord_frame (xlo ylo : List Wire) (sx sy q : Wire) (carry : List Wire)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) (s : State) (m : List Bool)
    (a : Wire) (ha : a∉q::((xlo++[sx])++(ylo++[sy])++carry)) :
    (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m s).basis a=s.basis a ∧
      (run (signedUnrecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m s).basis a=s.basis a := by
  have hw := signedRecord_wires xlo ylo sx sy q carry hx hc
  constructor
  · apply run_preserves_outside
    rw [hw.1]
    simpa only [List.mem_toFinset] using ha
  · apply run_preserves_outside
    rw [hw.2]
    simpa only [List.mem_toFinset] using ha

/-- Strong gate inverse on the valid clean-history image. Measurement records
of the two directions are independent; phase and every physical bit restore. -/
theorem signedRecord_roundtrip (xlo ylo : List Wire) (sx sy q : Wire) (carry : List Wire)
    (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) (s : State) (m1 m2 : List Bool)
    (hq : s.basis q=false) (hcarry : regValue carry s.basis=0) :
    run (signedUnrecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m2
      (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m1 s)=s := by
  let x := xlo++[sx]
  let y := ylo++[sy]
  let A := signedRegValue x s.basis
  let B := signedRegValue y s.basis
  let t := run (signedRecord sx sy q x y carry) m1 s
  let u := run (signedUnrecord sx sy q x y carry) m2 t
  obtain ⟨hp,ht⟩ := signedRecord_spec xlo ylo sx sy q carry hn hx hc A B s m1
    ⟨hq,rfl,rfl,hcarry⟩
  have hb := signedDecode_range y.length (regValue y s.basis)
    (by simp [y]) (regValue_lt y s.basis)
  change -((2^(y.length-1):Nat):Int)≤B ∧ B<((2^(y.length-1):Nat):Int) at hb
  obtain ⟨hp',hu⟩ := signedUnrecord_spec xlo ylo sx sy q carry hn hx hc A B
    hb.1 hb.2 t m2 ht
  have hxs : ∀ a∈x,u.basis a=s.basis a := (signedRegValue_eq_iff _ _ _).mp hu.2.1
  have hys : ∀ a∈y,u.basis a=s.basis a := (signedRegValue_eq_iff _ _ _).mp hu.2.2.1
  have hcs : ∀ a∈carry,u.basis a=s.basis a :=
    (regValue_eq_iff _ _ _).mp (hu.2.2.2.trans hcarry.symm)
  change u=s
  apply congrArg₂ State.mk
  · exact hp'.trans hp
  · funext a
    by_cases haq : a=q
    · subst a
      exact hu.1.trans hq.symm
    by_cases hax : a∈x
    · exact hxs a hax
    by_cases hay : a∈y
    · exact hys a hay
    by_cases hac : a∈carry
    · exact hcs a hac
    have hout : a∉q::(x++y++carry) := by
      simp only [List.mem_cons,List.mem_append]
      tauto
    have hbefore := (signedRecord_frame xlo ylo sx sy q carry hx hc s m1 a hout).1
    have hafter := (signedRecord_frame xlo ylo sx sy q carry hx hc t m2 a hout).2
    exact hafter.trans hbefore

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/SkywalkNat.lean
noncomputable section

namespace ECDSAAdd.SkywalkNat

/-- Logical unsigned Stein state. The second rail remains odd and positive. -/
@[ext] structure State where
  u : Nat
  v : Nat
  deriving DecidableEq

def init (x p : Nat) : State := ⟨x,p⟩

/-- Min-source Stein recurrence. The order split expresses absolute difference
without any signed overflow or truncated arithmetic. -/
def step (z : State) : State :=
  if z.u=0 then z
  else if z.u%2=0 then ⟨z.u/2,z.v⟩
  else if z.v≤z.u then ⟨(z.u-z.v)/2,z.v⟩
  else ⟨(z.v-z.u)/2,z.u⟩



theorem step_v_odd_pos (z : State) (hv0 : 0<z.v) (hvodd : z.v%2=1) :
    0<(step z).v ∧ (step z).v%2=1 := by
  unfold step
  split_ifs with hz he hle <;> (try dsimp) <;> omega

private theorem gcd_half_of_odd (a b : Nat) (ha : a%2=0) (hb : b%2=1) :
    (a/2).gcd b=a.gcd b := by
  have hh : 2*(a/2)=a := by omega
  have htwo : (2:Nat).Coprime b :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hb)
  have h := Nat.Coprime.gcd_mul_left_cancel (a/2) htwo
  rw [hh] at h
  exact h.symm

/-- General gcd preservation, without assuming the gcd is one. -/
theorem step_gcd (z : State) (hvodd : z.v%2=1) :
    (step z).u.gcd (step z).v=z.u.gcd z.v := by
  unfold step
  split_ifs with hz he hle
  · rfl
  · exact gcd_half_of_odd z.u z.v he hvodd
  · have hdiff : (z.u-z.v)%2=0 := by omega
    change ((z.u-z.v)/2).gcd z.v=z.u.gcd z.v
    rw [gcd_half_of_odd _ _ hdiff hvodd,Nat.gcd_sub_self_left hle]
  · have huodd : z.u%2=1 := by omega
    have hdiff : (z.v-z.u)%2=0 := by omega
    change ((z.v-z.u)/2).gcd z.u=z.u.gcd z.v
    rw [gcd_half_of_odd _ _ hdiff huodd,
      Nat.gcd_sub_self_left (show z.u≤z.v by omega),Nat.gcd_comm z.v z.u]

/-- The nonnegative product contracts even across the identity terminal suffix. -/
theorem step_product_halves (z : State) :
    2*((step z).u*(step z).v)≤z.u*z.v := by
  unfold step
  split_ifs with hz he hle
  · simp [hz]
  · dsimp
    have hh : 2*(z.u/2)≤z.u := by omega
    nlinarith
  · dsimp
    have hh : 2*((z.u-z.v)/2)≤z.u := by omega
    nlinarith
  · dsimp
    have hh : 2*((z.v-z.u)/2)≤z.v := by omega
    nlinarith

theorem iter_product_bound (i : Nat) (z : State) :
    2^i*((step^[i] z).u*(step^[i] z).v)≤z.u*z.v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have hh := Nat.mul_le_mul_left (2^i) (step_product_halves (step^[i] z))
    nlinarith

/-- Validity and gcd propagate through any number of rounds. -/
theorem iter_valid (i : Nat) (z : State) (hv0 : 0<z.v) (hvodd : z.v%2=1) :
    0<(step^[i] z).v ∧ (step^[i] z).v%2=1 ∧
      (step^[i] z).u.gcd (step^[i] z).v=z.u.gcd z.v := by
  induction i with
  | zero => exact ⟨hv0,hvodd,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hh := step_v_odd_pos (step^[i] z) ih.1 ih.2.1
    exact ⟨hh.1,hh.2,(step_gcd _ ih.2.1).trans ih.2.2⟩

/-- Universal conservative termination: no sampled 393-round envelope. -/
theorem terminates_2n (p x n : Nat) (hp0 : 0<p) (hx0 : 0<x)
    (hpodd : p%2=1) (hp : p<2^n) (hx : x<2^n) (hc : x.Coprime p) :
    (step^[2*n] (init x p)).u=0 ∧ (step^[2*n] (init x p)).v=1 := by
  let z := step^[2*n] (init x p)
  have hi := iter_valid (2*n) (init x p) hp0 hpodd
  have hb := iter_product_bound (2*n) (init x p)
  change 2^(2*n)*(z.u*z.v)≤x*p at hb
  have hxp : x*p<2^(2*n) := by
    rw [two_mul,pow_add]
    calc
      x*p < x*2^n := Nat.mul_lt_mul_of_pos_left hp hx0
      _ < 2^n*2^n := Nat.mul_lt_mul_of_pos_right hx (by positivity)
  have hu : z.u=0 := by
    by_contra h
    have hprod : 1≤z.u*z.v := Nat.mul_pos (Nat.pos_of_ne_zero h) hi.1
    have hm := Nat.mul_le_mul_left (2^(2*n)) hprod
    omega
  have hg : z.u.gcd z.v=1 := hi.2.2.trans hc
  rw [hu,Nat.gcd_zero_left] at hg
  exact ⟨hu,hg⟩




theorem step_sum_nonincrease (z : State) : (step z).u+(step z).v≤z.u+z.v := by
  unfold step
  split_ifs <;> (try dsimp) <;> omega

theorem iter_sum_nonincrease (i : Nat) (z : State) :
    (step^[i] z).u+(step^[i] z).v≤z.u+z.v := by
  induction i with
  | zero => exact le_refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step_sum_nonincrease _).trans ih


end ECDSAAdd.SkywalkNat
end

-- source: ECDSAAdd/Arithmetic/SkywalkSeed.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

structure SkywalkSeedLayout where
  a : List Wire
  b : List Wire
  constant : List Wire
  carry : List Wire
  cin : Wire
  orientation : Wire

namespace SkywalkSeedLayout

def wires (L : SkywalkSeedLayout) : List Wire :=
  L.cin::L.orientation::(L.a++L.b++L.constant++L.carry)

def usedWires (L : SkywalkSeedLayout) : List Wire := L.cin::(L.a++L.b++L.constant++L.carry)

structure Widths (L : SkywalkSeedLayout) (w : Nat) : Prop where
  a : L.a.length=w
  b : L.b.length=w
  constant : L.constant.length=w
  carry : L.carry.length+1=w

theorem core_nodup (L : SkywalkSeedLayout) (hn : L.wires.Nodup) :
    (L.cin::(L.constant++L.a++L.carry)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have hh := List.nodup_iff_count.mp hn q
  simp only [wires,List.count_cons,List.count_append] at hh ⊢
  omega

private theorem constant_nodup (L : SkywalkSeedLayout) (hn : L.wires.Nodup) :
    L.constant.Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have hh := List.nodup_iff_count.mp hn q
  simp only [wires,List.count_cons,List.count_append] at hh
  omega

private theorem copy_nodup (L : SkywalkSeedLayout) (hn : L.wires.Nodup) :
    (L.b++L.a).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have hh := List.nodup_iff_count.mp hn q
  simp only [wires,List.count_cons,List.count_append] at hh ⊢
  omega

private theorem outside_constant (L : SkywalkSeedLayout) (hn : L.wires.Nodup)
    (q : Wire) (hq : q∈[L.cin,L.orientation]++L.a++L.b++L.carry) : q∉L.constant := by
  intro hc
  have hh := List.nodup_iff_count.mp hn q
  have ho := List.count_pos_iff.mpr hq
  have hd := List.count_pos_iff.mpr hc
  simp only [wires,List.count_cons,List.count_append,List.count_nil] at hh ho
  omega

private theorem outside_a (L : SkywalkSeedLayout) (hn : L.wires.Nodup)
    (q : Wire) (hq : q∈[L.cin,L.orientation]++L.b++L.constant++L.carry) : q∉L.a := by
  intro ha
  have hh := List.nodup_iff_count.mp hn q
  have ho := List.count_pos_iff.mpr hq
  have hd := List.count_pos_iff.mpr ha
  simp only [wires,List.count_cons,List.count_append,List.count_nil] at hh ho
  omega

end SkywalkSeedLayout

structure SkywalkSeedValues (L : SkywalkSeedLayout) (A B C : Nat) (s : BasisState) : Prop where
  a : regValue L.a s=A
  b : regValue L.b s=B
  constant : regValue L.constant s=C
  carry : regValue L.carry s=0
  cin : s L.cin=false
  orientation : s L.orientation=false

def skywalkSeed (L : SkywalkSeedLayout) (p : Nat) : Program :=
  copyRegister none L.b L.a ++ xorConstant L.constant p ++
    addInPlace L.constant L.a L.carry L.cin ++ xorConstant L.constant p

def skywalkUnseed (L : SkywalkSeedLayout) (p : Nat) : Program :=
  xorConstant L.constant p ++ subInPlace L.constant L.a L.carry L.cin ++
    xorConstant L.constant p ++ copyRegister none L.b L.a

private theorem seed_constant_stage (L : SkywalkSeedLayout) (hn : L.wires.Nodup)
    (p A B C : Nat) (hp : p<2^L.constant.length) :
    Triple (SkywalkSeedValues L A B C) (xorConstant L.constant p)
      (SkywalkSeedValues L A B (C ^^^ p)) := by
  intro s m hin
  obtain ⟨hphase,he,hv⟩ := xorConstant_correct L.constant (L.constant_nodup hn) p hp s m
  have keep (r : List Wire) (hr : r⊆[L.cin,L.orientation]++L.a++L.b++L.carry) :
      regValue r (run (xorConstant L.constant p) m s).basis=regValue r s.basis := by
    apply regValue_congr
    intro q hq
    exact he q (L.outside_constant hn q (hr hq))
  refine ⟨hphase,(keep _ (by intro q hq; simp [hq])).trans hin.a,
    (keep _ (by intro q hq; simp [hq])).trans hin.b,?_,
    (keep _ (by intro q hq; simp [hq])).trans hin.carry,
    (he _ (L.outside_constant hn _ (by simp))).trans hin.cin,
    (he _ (L.outside_constant hn _ (by simp))).trans hin.orientation⟩
  simpa only [hin.constant] using hv

private theorem seed_copy_stage (L : SkywalkSeedLayout) (hn : L.wires.Nodup)
    (hw : L.b.length=L.a.length) (A B C : Nat) :
    Triple (SkywalkSeedValues L A B C) (copyRegister none L.b L.a)
      (SkywalkSeedValues L (A ^^^ B) B C) := by
  intro s m hin
  obtain ⟨hphase,he,hv⟩ := copyRegister_correct none L.b L.a hw (L.copy_nodup hn)
    (by simp) s m
  have keep (r : List Wire) (hr : r⊆[L.cin,L.orientation]++L.b++L.constant++L.carry) :
      regValue r (run (copyRegister none L.b L.a) m s).basis=regValue r s.basis := by
    apply regValue_congr
    intro q hq
    exact he q (L.outside_a hn q (hr hq))
  refine ⟨hphase,?_,(keep _ (by intro q hq; simp [hq])).trans hin.b,
    (keep _ (by intro q hq; simp [hq])).trans hin.constant,
    (keep _ (by intro q hq; simp [hq])).trans hin.carry,
    (he _ (L.outside_a hn _ (by simp))).trans hin.cin,
    (he _ (L.outside_a hn _ (by simp))).trans hin.orientation⟩
  simpa only [hin.a,hin.b,copyValue] using hv

private theorem seed_add_stage (L : SkywalkSeedLayout) (hn : L.wires.Nodup)
    (hx : L.constant.length=L.a.length) (hc : L.carry.length+1=L.a.length)
    (A B C : Nat) :
    Triple (SkywalkSeedValues L A B C) (addInPlace L.constant L.a L.carry L.cin)
      (SkywalkSeedValues L ((C+A)%2^L.a.length) B C) := by
  intro s m hin
  obtain ⟨hp,he,hv⟩ := addInPlace_correct L.constant L.a L.carry L.cin
    (L.core_nodup hn) hx hc s m ((regValue_zero _ _).mp hin.carry)
  have keep (r : List Wire) (hr : r⊆[L.cin,L.orientation]++L.b++L.constant++L.carry) :
      regValue r (run (addInPlace L.constant L.a L.carry L.cin) m s).basis=regValue r s.basis := by
    apply regValue_congr
    intro q hq
    exact he q (L.outside_a hn q (hr hq))
  refine ⟨hp,?_,(keep _ (by intro q hq; simp [hq])).trans hin.b,
    (keep _ (by intro q hq; simp [hq])).trans hin.constant,
    (keep _ (by intro q hq; simp [hq])).trans hin.carry,
    (he _ (L.outside_a hn _ (by simp))).trans hin.cin,
    (he _ (L.outside_a hn _ (by simp))).trans hin.orientation⟩
  simpa only [hin.constant,hin.a,hin.cin,Bool.toNat_false,Nat.add_zero] using hv


private theorem seed_small_bounds (w p x : Nat) (hw : 2≤w)
    (hp : p<2^(w-2)) (hx : x<2^(w-2)) :
    p<2^w ∧ x<2^w ∧ p+x<2^(w-1) ∧ p+x<2^w := by
  have hpow : 2^(w-1)=2^(w-2)*2 := by
    rw [show w-1=(w-2)+1 by omega,pow_succ]
  have hmono : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : p+x<2^(w-1) := by rw [hpow]; omega
  exact ⟨by omega,by omega,hs,hs.trans_le hmono⟩

/-- Exact positive seed, including all work/control restoration and arbitrary records. -/
theorem skywalkSeed_spec (L : SkywalkSeedLayout) (w p x : Nat) (h : L.Widths w)
    (hn : L.wires.Nodup) (hw : 2≤w) (hp : p<2^(w-2)) (hx : x<2^(w-2)) :
    Triple (SkywalkSeedValues L 0 x 0) (skywalkSeed L p)
      (SkywalkSeedValues L (p+x) x 0) := by
  have hb := seed_small_bounds w p x hw hp hx
  have h1 := seed_copy_stage L hn (h.b.trans h.a.symm) 0 x 0
  simp only [Nat.zero_xor] at h1
  have h2 := seed_constant_stage L hn p x x 0 (by rw [h.constant]; exact hb.1)
  simp only [Nat.zero_xor] at h2
  have h3 := seed_add_stage L hn (h.constant.trans h.a.symm)
    (h.carry.trans h.a.symm) x x p
  rw [h.a,Nat.mod_eq_of_lt hb.2.2.2] at h3
  have h4 := seed_constant_stage L hn p (p+x) x p (by rw [h.constant]; exact hb.1)
  simp only [Nat.xor_self] at h4
  simpa only [skywalkSeed,List.append_assoc] using ((h1.seq h2).seq h3).seq h4






theorem skywalkSeed_wires (L : SkywalkSeedLayout) (w p : Nat) (h : L.Widths w) :
    wires (skywalkSeed L p)=L.usedWires.toFinset ∧
      wires (skywalkUnseed L p)=L.usedWires.toFinset := by
  have hpos : 0<w := by have hh := h.carry; omega
  have hne : L.b.isEmpty=false := by
    cases hb : L.b with
    | nil => have hh := h.b; rw [hb] at hh; simp at hh; omega
    | cons b bs => rfl
  have hcopy := copyRegister_wires none L.b L.a (h.b.trans h.a.symm)
  rw [hne] at hcopy
  simp only [Bool.false_eq_true,if_false,Option.toList_none,List.nil_append] at hcopy
  have ha := addInPlace_wires L.constant L.a L.carry L.cin
    (h.constant.trans h.a.symm) (h.carry.trans h.a.symm)
  have hs := subInPlace_wires L.constant L.a L.carry L.cin
    (h.constant.trans h.a.symm) (h.carry.trans h.a.symm)
  have hc := xorConstant_wires_subset L.constant p
  constructor
  · simp only [skywalkSeed,wires_append,hcopy,ha]
    ext q
    have hq : q∈wires (xorConstant L.constant p) → q∈L.constant :=
      fun hh => List.mem_toFinset.mp (hc hh)
    simp only [SkywalkSeedLayout.usedWires,Finset.mem_union,List.mem_toFinset,
      List.mem_cons,List.mem_append]
    tauto
  · simp only [skywalkUnseed,wires_append,hcopy,hs]
    ext q
    have hq : q∈wires (xorConstant L.constant p) → q∈L.constant :=
      fun hh => List.mem_toFinset.mp (hc hh)
    simp only [SkywalkSeedLayout.usedWires,Finset.mem_union,List.mem_toFinset,
      List.mem_cons,List.mem_append]
    tauto

theorem skywalkSeed_frame (L : SkywalkSeedLayout) (w p : Nat) (h : L.Widths w)
    (s : State) (m : List Bool) (q : Wire) (hq : q∉L.usedWires) :
    (run (skywalkSeed L p) m s).basis q=s.basis q ∧
      (run (skywalkUnseed L p) m s).basis q=s.basis q := by
  have hs := skywalkSeed_wires L w p h
  constructor
  · apply run_preserves_outside
    rw [hs.1]
    simpa only [List.mem_toFinset] using hq
  · apply run_preserves_outside
    rw [hs.2]
    simpa only [List.mem_toFinset] using hq


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkShared.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Integer memory plus a 258-bit seed constant, 257-bit numerator and auxiliary flag. -/
def skywalkSharedWires (w : Nat → Wire) : List Wire := wireBlock w 0 2314

def skywalkSharedSeed (w : Nat → Wire) : SkywalkSeedLayout :=
  { a:=wireBlock w 0 258,b:=wireBlock w 770 258,constant:=wireBlock w 1798 258,
    carry:=wireBlock w 1540 257,cin:=w 2313,orientation:=w 1797 }

/-- Field arithmetic borrows cleared terminal rails and restored integer/seed scratch. -/
def skywalkSharedField (w : Nat → Wire) : ModInPlaceLayout :=
  { a:=wireBlock w 770 257,low:=wireBlock w 2056 256,high:=w 2312,
    constant:=wireBlock w 1540 257,carry:=wireBlock w 1798 256,cin:=w 1797,
    mask:=wireBlock w 512 257,flag:=w 2313 }

def skywalkSharedTape (w : Nat → Wire) : List (Wire × Wire) :=
  (List.range 512).map (fun i => (w i,w (1028+i)))

def skywalkSharedUnused (w : Nat → Wire) : List Wire := [w 769,w 1027,w 2054,w 2055]

private def sharedSeedIds : List Nat :=
  2313::1797::(List.range' 0 258++List.range' 770 258++
    List.range' 1798 258++List.range' 1540 257)

private def sharedFieldIds : List Nat :=
  List.range' 770 257++List.range' 2056 257++List.range' 1540 257++
    List.range' 1798 256++[1797]++List.range' 512 257++[2313]

private theorem shared_block_one (w : Nat → Wire) (s : Nat) : wireBlock w s 1=[w s] := by
  simp [wireBlock,List.range']

private theorem shared_append_region (ls : List Nat) (hd : ls.Nodup) (s n : Nat)
    (hsep : ∀ j∈ls,j<s ∨ s+n≤j) : (ls++List.range' s n).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨hd,List.nodup_range',?_⟩
  apply List.disjoint_left.mpr
  intro j hj hk
  have hh := hsep j hj
  simp only [List.mem_range'_1] at hk
  omega

private theorem shared_seedIds_nodup : sharedSeedIds.Nodup := by
  have h1 := shared_append_region (List.range' 0 258) List.nodup_range' 770 258 (by
    intro j hj; simp only [List.mem_range'_1] at hj; omega)
  have h2 := shared_append_region _ h1 1798 258 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  have h3 := shared_append_region _ h2 1540 257 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  have h4 : (1797::(List.range' 0 258++List.range' 770 258++
      List.range' 1798 258++List.range' 1540 257)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,h3⟩
    intro hm
    simp only [List.mem_append,List.mem_range'_1] at hm
    omega
  apply List.nodup_cons.mpr
  refine ⟨?_,h4⟩
  intro hm
  simp only [List.mem_cons,List.mem_append,List.mem_range'_1] at hm
  omega

private theorem shared_fieldIds_nodup : sharedFieldIds.Nodup := by
  have h1 := shared_append_region (List.range' 770 257) List.nodup_range' 2056 257 (by
    intro j hj; simp only [List.mem_range'_1] at hj; omega)
  have h2 := shared_append_region _ h1 1540 257 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  have h3 := shared_append_region _ h2 1798 256 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  have h4 := shared_append_region _ h3 1797 1 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  have h5 := shared_append_region _ h4 512 257 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  have h6 := shared_append_region _ h5 2313 1 (by
    intro j hj; simp only [List.mem_append,List.mem_range'_1] at hj; omega)
  simpa only [show List.range' 1797 1=[1797] from rfl,
    show List.range' 2313 1=[2313] from rfl] using h6

private theorem shared_seedIds_bound (j : Nat) (hj : j∈sharedSeedIds) : j<2314 := by
  simp only [sharedSeedIds,List.mem_cons,List.mem_append,List.mem_range'_1] at hj
  omega

private theorem shared_fieldIds_bound (j : Nat) (hj : j∈sharedFieldIds) : j<2314 := by
  simp only [sharedFieldIds,List.mem_cons,List.mem_append,List.mem_range'_1,List.not_mem_nil,or_false] at hj
  omega

theorem skywalkShared_index_inj (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (i j : Nat) (hi : i<2314) (hj : j<2314) (he : w i=w j) : i=j := by
  change ((List.range' 0 2314).map w).Nodup at hn
  exact List.inj_on_of_nodup_map hn
    (by simp only [List.mem_range'_1]; omega)
    (by simp only [List.mem_range'_1]; omega) he

private theorem shared_map_nodup (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (ls : List Nat) (hd : ls.Nodup) (hb : ∀ j∈ls,j<2314) : (ls.map w).Nodup := by
  apply List.Nodup.map_on
  · intro j hj k hk he
    exact skywalkShared_index_inj w hn j k (hb j hj) (hb k hk) he
  · exact hd

private theorem shared_not_mem_map (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (i : Nat) (hi : i<2314) (ls : List Nat) (hb : ∀ j∈ls,j<2314) (he : i∉ls) : w i∉ls.map w := by
  intro hm
  obtain ⟨j,hj,hji⟩ := List.mem_map.mp hm
  have hh := skywalkShared_index_inj w hn j i (hb j hj) hi hji
  subst j
  exact he hj

theorem skywalkShared_integer_nodup (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup) :
    (skywalkPoolWires w).Nodup := by
  have he := wireBlock_append w 0 1798 516
  change (wireBlock w 0 1798).Nodup
  apply (List.sublist_append_left (wireBlock w 0 1798) (wireBlock w 1798 516)).nodup
  simpa only [he,Nat.zero_add,Nat.reduceAdd,skywalkSharedWires] using hn

theorem skywalkShared_seed_widths (w : Nat → Wire) : (skywalkSharedSeed w).Widths 258 := by
  constructor <;> simp [skywalkSharedSeed,wireBlock_length]

theorem skywalkShared_seed_nodup (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup) :
    (skywalkSharedSeed w).wires.Nodup := by
  have he : (skywalkSharedSeed w).wires=sharedSeedIds.map w := by
    simp only [skywalkSharedSeed,SkywalkSeedLayout.wires,sharedSeedIds,
      wireBlock,List.map_cons,List.map_append]
  rw [he]
  exact shared_map_nodup w hn _ shared_seedIds_nodup shared_seedIds_bound

theorem skywalkShared_field_z (w : Nat → Wire) :
    (skywalkSharedField w).z=wireBlock w 2056 257 := by
  change wireBlock w 2056 256++[w 2312]=_
  have he := wireBlock_append w 2056 256 1
  simp only [shared_block_one,Nat.reduceAdd] at he
  exact he

private theorem shared_field_wires (w : Nat → Wire) :
    (skywalkSharedField w).wires=sharedFieldIds.map w := by
  unfold ModInPlaceLayout.wires
  rw [skywalkShared_field_z]
  simp only [skywalkSharedField,ModInPlaceLayout.work,ModAddCoreLayout.work,
    sharedFieldIds,wireBlock,List.map_append,List.map_cons,List.map_nil]
  simp only [List.append_assoc]

theorem skywalkShared_field_nodup (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup) :
    (skywalkSharedField w).wires.Nodup := by
  rw [shared_field_wires]
  exact shared_map_nodup w hn _ shared_fieldIds_nodup shared_fieldIds_bound

theorem skywalkShared_tape_length (w : Nat → Wire) : (skywalkSharedTape w).length=512 := by
  simp [skywalkSharedTape]

/-- Every real record pair is disjoint from all field data/scratch. An existing
caller control outside the universe may serve as the proof-only active wire. -/
theorem skywalkShared_tape_layout (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (active : Wire) (ha : active∉skywalkSharedWires w) :
    ∀ r∈skywalkSharedTape w,(active::r.2::r.1::(skywalkSharedField w).wires).Nodup := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hib : i<512 := List.mem_range.mp hi
  have hfield := skywalkShared_field_nodup w hn
  have hgi : w i∉(skywalkSharedField w).wires := by
    rw [shared_field_wires]
    apply shared_not_mem_map w hn i (by omega) _ shared_fieldIds_bound
    simp only [sharedFieldIds,List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,or_false]
    omega
  have hsi : w (1028+i)∉(skywalkSharedField w).wires := by
    rw [shared_field_wires]
    apply shared_not_mem_map w hn (1028+i) (by omega) _ shared_fieldIds_bound
    simp only [sharedFieldIds,List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,or_false]
    omega
  have hsg : w (1028+i)≠w i := by
    intro he
    have hh := skywalkShared_index_inj w hn (1028+i) i (by omega) (by omega) he
    omega
  have hbase : (w i::(skywalkSharedField w).wires).Nodup := List.nodup_cons.mpr ⟨hgi,hfield⟩
  have hpair : (w (1028+i)::w i::(skywalkSharedField w).wires).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,hbase⟩
    intro hm
    rcases List.mem_cons.mp hm with hm|hm
    · exact hsg hm
    · exact hsi hm
  apply List.nodup_cons.mpr
  refine ⟨?_,hpair⟩
  intro hm
  have hpool : ∀ j<2314,w j∈skywalkSharedWires w := by
    intro j hj
    apply List.mem_map.mpr
    refine ⟨j,?_,rfl⟩
    simp only [List.mem_range'_1]
    omega
  simp only [List.mem_cons] at hm
  rcases hm with rfl|rfl|hm
  · exact ha (hpool _ (by omega))
  · exact ha (hpool _ (by omega))
  · rw [shared_field_wires] at hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact ha (hpool _ (shared_fieldIds_bound j hj))

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/FusedSharedIds.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Full signed words, shared carry frame and threshold workspace for the
exact fused kernel. The retired integer transcript is excluded. -/
def fusedSharedIds : List Nat :=
  1797::(List.range' 770 258++(List.range' 2056 257++[769])++
    (List.range' 1540 257++[2055])++(List.range' 1798 257++[2313])++List.range' 512 256)



theorem fusedSharedIds_bound (i : Nat) (hi : i∈fusedSharedIds) : i < 2314 := by
  simp only [fusedSharedIds,List.mem_cons,List.mem_append,List.mem_range'_1,
    List.not_mem_nil,or_false] at hi
  omega


theorem fusedSharedSites_subset (w : Nat → Wire) :
    fusedSharedIds.map w ⊆ skywalkSharedWires w := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  apply List.mem_map.mpr
  exact ⟨i,by simp only [List.mem_range'_1]; exact ⟨Nat.zero_le i,fusedSharedIds_bound i hi⟩,rfl⟩


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/Shift.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- Fredkin 门分解为两次 CX 与一次 CCX；控制与两个目标必须互异。 -/
def cswap (c a b : Wire) : Program := [.CX b a, .CCX c a b, .CX b a]

theorem cswap_correct (c a b : Wire) (hnd : [c,a,b].Nodup) (s : State) (m : List Bool) :
    (run (cswap c a b) m s).phase = s.phase ∧
    (∀ w, w ≠ a → w ≠ b → (run (cswap c a b) m s).basis w = s.basis w) ∧
    (run (cswap c a b) m s).basis a = (if s.basis c then s.basis b else s.basis a) ∧
    (run (cswap c a b) m s).basis b = (if s.basis c then s.basis a else s.basis b) := by
  have hn : c ≠ a ∧ c ≠ b ∧ a ≠ b := by simpa [and_assoc] using hnd
  obtain ⟨hca, hcb, hab⟩ := hn
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro w ha hb
    simp [cswap, run, writeBit, ha, hb]
  all_goals cases hc : s.basis c <;> cases ha : s.basis a <;> cases hb : s.basis b <;>
    simp [cswap, run, writeBit, hca, hab, Ne.symm hab, hc, ha, hb]


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/SkywalkPayload.lean
noncomputable section

namespace ECDSAAdd
open Secp256k1

/-- The butterfly payload corresponding to logical Stein rails (u,v).
The common scale κ is unchanged by every exact replay cell. -/
def skywalkPayloadFor (u v : Nat) (κ : Fp) : Fp × Fp :=
  ((2*(u : Fp)+(v : Fp))*κ,(v : Fp)*κ)

/-- Forward division replay: signed half-add, then the recorded swap.
The payload never participates in selecting g or s. -/
def skywalkPayloadCell (g s : Bool) (q : Fp × Fp) : Fp × Fp :=
  let t := (q.1+(if g then q.2 else -q.2))/2
  if s then (q.2,t) else (t,q.2)

/-- Multiplication replay: undo the recorded swap, then double and signed add. -/
def skywalkPayloadUncell (g s : Bool) (q : Fp × Fp) : Fp × Fp :=
  let t := if s then (q.2,q.1) else q
  (2*t.1+(if g then -t.2 else t.2),t.2)

private theorem skywalk_two_ne_zero : (2 : Fp)≠0 := by
  change (2 : ZMod p)≠0
  decide

/-- Exact inverse on every field pair and every Boolean record. -/
theorem skywalkPayloadUncell_cell (g s : Bool) (q : Fp × Fp) :
    skywalkPayloadUncell g s (skywalkPayloadCell g s q)=q := by
  cases g <;> cases s <;> apply Prod.ext <;>
    simp [skywalkPayloadCell,skywalkPayloadUncell] <;>
    field_simp [skywalk_two_ne_zero] <;> ring


private theorem skywalk_cast_half (n : Nat) (he : n%2=0) :
    ((n/2 : Nat) : Fp)=(n : Fp)/2 := by
  apply (eq_div_iff skywalk_two_ne_zero).2
  norm_cast
  exact congrArg (fun k : Nat => (k : Fp))
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he))

/-- The even-rail branch; zero is included, so terminal padding is exact. -/
theorem skywalkPayload_even (u v : Nat) (κ : Fp) (he : u%2=0) :
    skywalkPayloadCell true false (skywalkPayloadFor u v κ)=skywalkPayloadFor (u/2) v κ := by
  apply Prod.ext
  · change ((2*(u : Fp)+(v : Fp))*κ+(v : Fp)*κ)/2=
      (2*((u/2 : Nat) : Fp)+(v : Fp))*κ
    rw [skywalk_cast_half u he]
    field_simp [skywalk_two_ne_zero]
    ring
  · rfl

/-- Odd rails with u≤v: use the recorded swap, including the equality case. -/
theorem skywalkPayload_odd_le (u v : Nat) (κ : Fp)
    (hu : u%2=1) (hv : v%2=1) (hle : u≤v) :
    skywalkPayloadCell false true (skywalkPayloadFor u v κ)=skywalkPayloadFor ((v-u)/2) u κ := by
  have he : (v-u)%2=0 := by omega
  apply Prod.ext
  · change (v : Fp)*κ=(2*(((v-u)/2 : Nat) : Fp)+(u : Fp))*κ
    rw [skywalk_cast_half (v-u) he,Nat.cast_sub hle]
    field_simp [skywalk_two_ne_zero]
    ring
  · change ((2*(u : Fp)+(v : Fp))*κ+(-((v : Fp)*κ)))/2=(u : Fp)*κ
    field_simp [skywalk_two_ne_zero]
    ring

/-- Odd rails with v≤u: retain order, also including equality. -/
theorem skywalkPayload_odd_ge (u v : Nat) (κ : Fp)
    (hu : u%2=1) (hv : v%2=1) (hle : v≤u) :
    skywalkPayloadCell false false (skywalkPayloadFor u v κ)=skywalkPayloadFor ((u-v)/2) v κ := by
  have he : (u-v)%2=0 := by omega
  apply Prod.ext
  · change ((2*(u : Fp)+(v : Fp))*κ+(-((v : Fp)*κ)))/2=
      (2*(((u-v)/2 : Nat) : Fp)+(v : Fp))*κ
    rw [skywalk_cast_half (u-v) he,Nat.cast_sub hle]
    field_simp [skywalk_two_ne_zero]
    ring
  · rfl

/-- Equality accepts either sign record, and both logical updates are (0,u). -/
theorem skywalkPayload_equal (u : Nat) (κ : Fp) (s : Bool) (hu : u%2=1) :
    skywalkPayloadCell false s (skywalkPayloadFor u u κ)=skywalkPayloadFor 0 u κ := by
  cases s
  · simpa using skywalkPayload_odd_ge u u κ hu hu (Nat.le_refl u)
  · simpa using skywalkPayload_odd_le u u κ hu hu (Nat.le_refl u)

/-- At the exact coprime terminal rails, both payload registers contain κ. -/
theorem skywalkPayload_terminal (κ : Fp) : skywalkPayloadFor 0 1 κ=(κ,κ) := by
  simp [skywalkPayloadFor]

/-- Any correctly classified physical record preserves the logical invariant.
Only odd rails use sign/order constraints; equality may choose either record. -/
theorem skywalkPayload_step_record (z : SkywalkNat.State) (κ : Fp) (g s : Bool)
    (hv : z.v%2=1) (hg : g=decide (z.u%2=0))
    (hsEven : z.u%2=0 → s=false)
    (hsLe : z.u%2≠0 → s=true → z.u≤z.v)
    (hsGe : z.u%2≠0 → s=false → z.v≤z.u) :
    skywalkPayloadCell g s (skywalkPayloadFor z.u z.v κ)=
      skywalkPayloadFor (SkywalkNat.step z).u (SkywalkNat.step z).v κ := by
  by_cases he : z.u%2=0
  · have hgt : g=true := by simpa [he] using hg
    have hsf : s=false := hsEven he
    have hstep : SkywalkNat.step z=⟨z.u/2,z.v⟩ := by
      by_cases hz : z.u=0
      · apply SkywalkNat.State.ext <;> simp [SkywalkNat.step,hz]
      · simp [SkywalkNat.step,hz,he]
    rw [hgt,hsf,hstep]
    exact skywalkPayload_even z.u z.v κ he
  · have hgf : g=false := by simpa [he] using hg
    have hu : z.u%2=1 := by omega
    have hz : z.u≠0 := by omega
    rw [hgf]
    cases hs : s
    · have hle := hsGe he hs
      simpa [SkywalkNat.step,hz,he,hle] using skywalkPayload_odd_ge z.u z.v κ hu hv hle
    · have hle := hsLe he hs
      by_cases hge : z.v≤z.u
      · have heq : z.u=z.v := by omega
        have hv0 : z.v≠0 := by omega
        have heV : z.v%2≠0 := by omega
        simpa [SkywalkNat.step,heq,hv0,heV] using skywalkPayload_equal z.v κ true hv
      · simpa [SkywalkNat.step,hz,he,hge] using skywalkPayload_odd_le z.u z.v κ hu hv hle



end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/SkywalkPayloadProgram.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

def skywalkSignedNat (p : Nat) (G : Bool) (X Y : Nat) : Nat :=
  if G then (X+Y)%p else (X+p-Y)%p

def skywalkFieldNat (p : Nat) (G S : Bool) (X Y : Nat) : Nat × Nat :=
  let T := halveMod p (skywalkSignedNat p G X Y)
  if S then (Y,T) else (T,Y)

private theorem skywalk_cast_halfMod (X : Nat) : (halveMod p X : Fp)=(X : Fp)/2 := by
  have h := halve_mod_correct p X (by decide : p%2=1)
  have ht : (2 : Fp)≠0 := by decide
  apply (eq_div_iff ht).mpr
  simpa [mul_comm] using h

private theorem skywalk_cast_signed (G : Bool) (X Y : Nat) (hY : Y<p) :
    (skywalkSignedNat p G X Y : Fp)=(X : Fp)+(if G then (Y : Fp) else -(Y : Fp)) := by
  cases G
  · rw [skywalkSignedNat,if_neg Bool.false_ne_true,ZMod.natCast_mod,
      Nat.cast_sub (by omega : Y≤X+p),Nat.cast_add]
    simp [sub_eq_add_neg]
  · simp [skywalkSignedNat,Nat.cast_add]

/-- Canonical natural gate outputs agree exactly with the field-level butterfly. -/
theorem skywalkFieldNat_field (G S : Bool) (X Y : Nat) (hY : Y<p) :
    (((skywalkFieldNat p G S X Y).1 : Fp),((skywalkFieldNat p G S X Y).2 : Fp))=
      skywalkPayloadCell G S ((X : Fp),(Y : Fp)) := by
  cases S <;> simp [skywalkFieldNat,skywalkPayloadCell,skywalk_cast_halfMod,skywalk_cast_signed G X Y hY]
end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/SkywalkRailsBridge.lean
noncomputable section

namespace ECDSAAdd.SkywalkRails

/-- Decode the unsigned smaller magnitude and the gap to the positive larger
rail. The orientation determines which physical rail is smaller. -/
def decode (t : Tick) : SkywalkNat.State :=
  let small := if t.g then t.h.natAbs else t.k.natAbs
  let large := if t.g then t.k else t.h
  ⟨small,(large-(small : Int)).toNat⟩

def railsOf (t : Tick) : State := ⟨t.h,t.k,t.g⟩

def smallerSign (t : Tick) : Bool := if t.g then neg t.h else neg t.k

private theorem signed_neg_abs (x : Int) : signed (neg x) |x|=x := by
  by_cases hn : x<0
  · simp [signed,neg,hn,abs_of_neg hn]
  · have hp : 0≤x := by omega
    simp [signed,neg,hn,abs_of_nonneg hp]

/-- Decoding loses no rail information when the smaller sign is retained.
The retained sign is the actual smaller-rail sign, not the sign-flip tape. -/
theorem frame_reencode (t : Tick) (hf : Frame t) :
    railsOf t=encode t.g (smallerSign t) ((decode t).u : Int) ((decode t).v : Int) := by
  cases hg : t.g
  · have hs : signed (neg t.k) (t.k.natAbs : Int)=t.k := by
      rw [Int.natCast_natAbs]
      exact signed_neg_abs t.k
    have hnonneg : 0≤t.h-(t.k.natAbs : Int) := by
      rw [Int.natCast_natAbs]
      simp only [Frame,hg,Bool.false_eq_true,if_false] at hf
      omega
    have hgap := Int.toNat_of_nonneg hnonneg
    have hsum : (t.k.natAbs : Int)+(t.h-(t.k.natAbs : Int)).toNat=t.h := by
      rw [hgap]
      omega
    simp only [railsOf,encode,smallerSign,decode,hg,Bool.false_eq_true,if_false]
    apply State.ext
    · exact hsum.symm
    · exact hs.symm
    · rfl
  · have hs : signed (neg t.h) (t.h.natAbs : Int)=t.h := by
      rw [Int.natCast_natAbs]
      exact signed_neg_abs t.h
    have hnonneg : 0≤t.k-(t.h.natAbs : Int) := by
      rw [Int.natCast_natAbs]
      simp only [Frame,hg,if_true] at hf
      omega
    have hgap := Int.toNat_of_nonneg hnonneg
    have hsum : (t.h.natAbs : Int)+(t.k-(t.h.natAbs : Int)).toNat=t.k := by
      rw [hgap]
      omega
    simp only [railsOf,encode,smallerSign,decode,hg,if_true]
    apply State.ext
    · exact hs.symm
    · exact hsum.symm
    · rfl

/-- Exact representation bridge to the all-input min-source Stein recurrence.
Signs are retained by the signed tick and only projected out by this theorem. -/
theorem decode_step_encode (g s : Bool) (z : SkywalkNat.State)
    (hv : 0<z.v) (hvo : z.v%2=1) :
    decode (step (encode g s (z.u : Int) (z.v : Int)))=SkywalkNat.step z := by
  have hun : (0:Int)≤z.u := by omega
  have hvp : (0:Int)<z.v := by omega
  have hvi : (z.v : Int)%2=1 := by omega
  by_cases he : z.u%2=0
  · have hei : (z.u : Int)%2=0 := by omega
    have hhalf : ((z.u/2 : Nat) : Int)=(z.u : Int)/2 := by omega
    have hs : (signed s ((z.u : Int)/2)).natAbs=z.u/2 := by
      have hbase : (((z.u/2 : Nat) : Int)).natAbs=z.u/2 := rfl
      rw [←hhalf]
      cases s with
      | false => exact hbase
      | true => exact (Int.natAbs_neg _).trans hbase
    have hgap : (z.u : Int)/2+(z.v : Int)-((z.u/2 : Nat) : Int)=(z.v : Int) := by
      rw [←hhalf]
      omega
    rw [step_encode_even g s _ _ hun hvp hvi hei]
    simp only [decode,if_true,hs,hgap]
    by_cases hz : z.u=0
    · simp only [SkywalkNat.step,hz,if_true]
      cases z
      simp_all
    · simp [SkywalkNat.step,hz,he]
  · have hei : (z.u : Int)%2≠0 := by omega
    have hzero : z.u≠0 := by omega
    rw [step_encode_odd g s _ _ hun hvp hvi hei]
    by_cases hle : z.v≤z.u
    · let d := (z.u-z.v)/2
      have hd : ((z.u : Int)-(z.v : Int))/2=(d : Int) := by dsimp [d]; omega
      have hn : ((z.v : Int)-(z.u : Int))/2=-(d : Int) := by dsimp [d]; omega
      have hk : (if s then ((z.v : Int)-(z.u : Int))/2 else
          ((z.u : Int)-(z.v : Int))/2).natAbs=d := by
        cases s <;> simp [hd,hn]
      have hgap : ((z.u : Int)+(z.v : Int))/2-(d : Int)=(z.v : Int) := by
        dsimp [d]
        omega
      simp only [decode,Bool.false_eq_true,if_false,hk,hgap]
      simp [SkywalkNat.step,hzero,he,hle,d]
    · let d := (z.v-z.u)/2
      have hd : ((z.v : Int)-(z.u : Int))/2=(d : Int) := by dsimp [d]; omega
      have hn : ((z.u : Int)-(z.v : Int))/2=-(d : Int) := by dsimp [d]; omega
      have hk : (if s then ((z.v : Int)-(z.u : Int))/2 else
          ((z.u : Int)-(z.v : Int))/2).natAbs=d := by
        cases s <;> simp [hd,hn]
      have hgap : ((z.u : Int)+(z.v : Int))/2-(d : Int)=(z.u : Int) := by
        dsimp [d]
        omega
      simp only [decode,Bool.false_eq_true,if_false,hk,hgap]
      simp [SkywalkNat.step,hzero,he,hle,d]

/-- A complete one-step reachability statement, sufficient to reapply the
encoded-rail invariants at every later step. -/
theorem step_reencode (g s : Bool) (z : SkywalkNat.State)
    (hv : 0<z.v) (hvo : z.v%2=1) :
    let t := step (encode g s (z.u : Int) (z.v : Int))
    railsOf t=encode t.g (smallerSign t)
      ((SkywalkNat.step z).u : Int) ((SkywalkNat.step z).v : Int) := by
  dsimp only
  have hf := step_frame g s (z.u : Int) (z.v : Int)
    (by omega) (by omega) (by omega)
  simpa only [decode_step_encode g s z hv hvo] using frame_reencode _ hf

end ECDSAAdd.SkywalkRails
end

-- source: ECDSAAdd/Math/SkywalkTrace.lean
noncomputable section

namespace ECDSAAdd.SkywalkTrace
open SkywalkRails Secp256k1

def next (r : SkywalkRails.State) : SkywalkRails.State := railsOf (SkywalkRails.step r)

/-- The transcript records the actual signed tick, including its zero/tie sign. -/
def code (r : SkywalkRails.State) : Bool×Bool :=
  let t := SkywalkRails.step r
  (t.g,t.s)

def trace : Nat → SkywalkRails.State → List (Bool×Bool)
  | 0, _ => []
  | n+1, r => code r::trace n (next r)

theorem trace_length (n : Nat) (r : SkywalkRails.State) : (trace n r).length=n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [trace,ih]

/-- Full physical signed representation is preserved at every iteration.
Orientation and the actual smaller sign are retained rather than projected away. -/
theorem iter_encoded (i : Nat) (g s : Bool) (z : SkywalkNat.State)
    (hv : 0<z.v) (hvo : z.v%2=1) :
    ∃ G S : Bool, (next^[i] (encode g s (z.u : Int) (z.v : Int)))=
      encode G S ((SkywalkNat.step^[i] z).u : Int) ((SkywalkNat.step^[i] z).v : Int) := by
  induction i with
  | zero => exact ⟨g,s,rfl⟩
  | succ i ih =>
    obtain ⟨G,S,henc⟩ := ih
    let zi := SkywalkNat.step^[i] z
    have hvalid := SkywalkNat.iter_valid i z hv hvo
    let t := SkywalkRails.step (encode G S (zi.u : Int) (zi.v : Int))
    refine ⟨t.g,smallerSign t,?_⟩
    rw [Function.iterate_succ_apply',henc]
    have hr := step_reencode G S zi hvalid.1 hvalid.2.1
    simpa only [next,zi,Function.iterate_succ_apply'] using hr

/-- All premises of the field trajectory are supplied by the actual integer
record. Weak order is intentional: either sign is valid at u=v. -/
theorem code_classified (g s : Bool) (z : SkywalkNat.State)
    (hv : 0<z.v) (hvo : z.v%2=1) :
    let c := code (encode g s (z.u : Int) (z.v : Int))
    c.1=decide (z.u%2=0) ∧
    (z.u%2=0 → c.2=false) ∧
    (z.u%2≠0 → c.2=true → z.u≤z.v) ∧
    (z.u%2≠0 → c.2=false → z.v≤z.u) := by
  dsimp only
  have hvi : (z.v : Int)%2=1 := by omega
  have hpar : ((z.u : Int)%2=0) ↔ z.u%2=0 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [code,hpar] using step_orientation g s (z.u : Int) (z.v : Int) hvi
  · intro he
    change (SkywalkRails.step (encode g s (z.u : Int) (z.v : Int))).s=false
    rw [step_encode_even g s _ _ (by omega) (by omega) hvi (by omega)]
  · intro he hs
    change (SkywalkRails.step (encode g s (z.u : Int) (z.v : Int))).s=true at hs
    have horder := odd_flip_order g s (z.u : Int) (z.v : Int)
      (by omega) (by omega) hvi (by omega)
    have hle := horder.2 hs
    omega
  · intro he hs
    change (SkywalkRails.step (encode g s (z.u : Int) (z.v : Int))).s=false at hs
    have horder := odd_flip_order g s (z.u : Int) (z.v : Int)
      (by omega) (by omega) hvi (by omega)
    have hle := horder.1 hs
    omega

theorem iter_code_classified (i : Nat) (g s : Bool) (z : SkywalkNat.State)
    (hv : 0<z.v) (hvo : z.v%2=1) :
    let zi := SkywalkNat.step^[i] z
    let c := code (next^[i] (encode g s (z.u : Int) (z.v : Int)))
    c.1=decide (zi.u%2=0) ∧
    (zi.u%2=0 → c.2=false) ∧
    (zi.u%2≠0 → c.2=true → zi.u≤zi.v) ∧
    (zi.u%2≠0 → c.2=false → zi.v≤zi.u) := by
  dsimp only
  obtain ⟨G,S,henc⟩ := iter_encoded i g s z hv hvo
  rw [henc]
  have hvalid := SkywalkNat.iter_valid i z hv hvo
  exact code_classified G S _ hvalid.1 hvalid.2.1


end ECDSAAdd.SkywalkTrace
end

-- source: ECDSAAdd/Arithmetic/SkywalkIntegerTick.lean
noncomputable section

namespace ECDSAAdd.Arithmetic



/-- Executable exact parity-route, signed relabelled half, native signed
record, and orientation history update. The two history bits remain coherent. -/
def skywalkIntegerTick (L : SkywalkIntegerLayout) : Program :=
  skywalkRoute L.a0 L.b0 L.ah L.bh ++
  skywalkSignedHalf L.aSign L.ext ++
  signedRecord L.ext L.bSign L.history L.half L.b L.carry ++
  [.CX L.previous L.a0]

def SkywalkIntegerInput (L : SkywalkIntegerLayout) (A B : Int) (G : Bool)
    (s : BasisState) : Prop :=
  signedRegValue L.a s=A ∧ signedRegValue L.b s=B ∧ s L.previous=G ∧
  s L.ext=false ∧ s L.history=false ∧ regValue L.carry s=0

def SkywalkIntegerOutput (L : SkywalkIntegerLayout) (A B : Int) (G : Bool)
    (s : BasisState) : Prop :=
  let t := SkywalkRails.step ⟨A,B,G⟩
  signedRegValue L.half s=t.h ∧ signedRegValue L.b s=t.k ∧
  s L.a0=t.g ∧ s L.history=t.s ∧ s L.previous=G ∧ regValue L.carry s=0


private theorem prefix_no_measure (p q : Program) (hp : measurementCount p=0)
    (s : State) (m : List Bool) : run (p++q) m s=run q m (run p m s) := by
  have hr := run_take p m s
  rw [hp,List.take_zero] at hr
  rw [run_append,hp,List.take_zero,List.drop_zero,hr]

private theorem suffix_no_measure (p q : Program) (hq : measurementCount q=0)
    (s : State) (m : List Bool) : run (p++q) m s=run q m (run p m s) := by
  rw [run_append,run_take]
  have h1 := run_take q (m.drop (measurementCount p)) (run p m s)
  have h2 := run_take q m (run p m s)
  rw [hq,List.take_zero] at h1 h2
  exact h1.symm.trans h2

private theorem tick_run (L : SkywalkIntegerLayout) (hv : L.Valid) (s : State) (m : List Bool) :
    run (skywalkIntegerTick L) m s=
      run [.CX L.previous L.a0] m
        (run (signedRecord L.ext L.bSign L.history L.half L.b L.carry) m
          (run (skywalkSignedHalf L.aSign L.ext) m
            (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s))) := by
  have hr := (skywalkRoute_counts L.a0 L.b0 L.ah L.bh
    (L.high_lengths hv) (L.route_nodup hv)).2
  have hh := (skywalkSignedHalf_counts L.aSign L.ext).2
  simp only [skywalkIntegerTick,List.append_assoc]
  rw [prefix_no_measure _ _ hr,prefix_no_measure _ _ hh,
    suffix_no_measure _ _ (by rfl : measurementCount [.CX L.previous L.a0]=0)]

private theorem route_aux_frame (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire)
    (hq : q∈L.previous::L.history::L.ext::L.carry) :
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis q=s.basis q := by
  have hn : ((L.previous::L.history::L.ext::L.carry)++
      (L.a0::L.b0::(L.ah++L.bh))).Nodup := by
    apply List.nodup_iff_count.mpr
    intro w
    have hh := List.nodup_iff_count.mp hv.nodup w
    simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh ⊢
    omega
  have hd := (List.nodup_append'.mp hn).2.2
  apply run_preserves_outside
  intro hm
  have hh := skywalkRoute_wires_subset L.a0 L.b0 L.ah L.bh (L.high_lengths hv) hm
  exact List.disjoint_left.mp hd hq (List.mem_toFinset.mp hh)

private theorem half_aux_frame (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire)
    (hq : q∈L.previous::L.history::L.a0::(L.b++L.carry)) :
    (run (skywalkSignedHalf L.aSign L.ext) m s).basis q=s.basis q := by
  have hne : q≠L.ext := by
    intro he
    subst q
    have hh := List.nodup_iff_count.mp hv.nodup L.ext
    have hp := List.count_pos_iff.mpr hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.b,
      List.count_cons,List.count_append] at hh hp
    simp only [beq_self_eq_true,if_true] at hh
    omega
  exact (skywalkSignedHalf_frame L.aSign L.ext s m).2 q hne

private theorem record_aux_frame (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire) (hq : q∈[L.previous,L.a0]) :
    (run (signedRecord L.ext L.bSign L.history L.half L.b L.carry) m s).basis q=s.basis q := by
  have hn : ([L.previous,L.a0]++(L.history::(L.half++L.b++L.carry))).Nodup := by
    apply List.nodup_iff_count.mpr
    intro w
    have hh := List.nodup_iff_count.mp hv.nodup w
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.half,SkywalkIntegerLayout.b,
      List.count_cons,List.count_append,List.count_nil] at hh ⊢
    omega
  have hd := (List.nodup_append'.mp hn).2.2
  have hc := L.record_lengths hv
  exact (signedRecord_frame L.ah (L.b0::L.bMid) L.ext L.bSign L.history L.carry
    hc.1 hc.2 s m q (fun hm => List.disjoint_left.mp hd hq hm)).1

private theorem ext_outside_high (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.ext∉L.ah := by
  intro hm
  have hh := List.nodup_iff_count.mp hv.nodup L.ext
  have hp := List.count_pos_iff.mpr hm
  simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh
  simp only [beq_self_eq_true,if_true] at hh
  omega

private theorem ext_sign_ne (L : SkywalkIntegerLayout) (hv : L.Valid) : L.aSign≠L.ext := by
  intro he
  exact ext_outside_high L hv (by simp [SkywalkIntegerLayout.ah,←he])

private theorem previous_low_ne (L : SkywalkIntegerLayout) (hv : L.Valid) : L.previous≠L.a0 := by
  intro he
  have hh := List.nodup_iff_count.mp hv.nodup L.previous
  simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh
  simp [he] at hh

private theorem route_int_values (L : SkywalkIntegerLayout) (hv : L.Valid) (A B : Int)
    (hp : (A+B)%2=1) (s : State) (m : List Bool)
    (ha : signedRegValue L.a s.basis=A) (hb : signedRegValue L.b s.basis=B)
    (hext : s.basis L.ext=false) :
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).phase=s.phase ∧
    signedRegValue (L.ext::L.ah) (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis=
      (SkywalkRails.route A B).1 ∧
    signedRegValue L.b (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis=
      (SkywalkRails.route A B).2 ∧
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis L.a0=SkywalkRails.odd A := by
  have hna : L.ah≠[] := by simp [SkywalkIntegerLayout.ah]
  have hnb : L.bh≠[] := by simp [SkywalkIntegerLayout.bh]
  have hA := ha.symm.trans (signedRegValue_cons L.a0 L.ah s.basis hna)
  have hB := hb.symm.trans (signedRegValue_cons L.b0 L.bh s.basis hnb)
  have hpar : s.basis L.b0=(!s.basis L.a0) := by
    cases hca : s.basis L.a0 with
    | false =>
      cases hcb : s.basis L.b0 with
      | false =>
        simp [hca,hcb] at hA hB
        omega
      | true => rfl
    | true =>
      cases hcb : s.basis L.b0 with
      | false => rfl
      | true =>
        simp [hca,hcb] at hA hB
        omega
  have hctrl : s.basis L.a0=SkywalkRails.odd A := by
    cases hc : s.basis L.a0 with
    | false =>
      have he : A%2=0 := by simp [hc] at hA; omega
      simp [SkywalkRails.odd,he]
    | true =>
      have he : A%2≠0 := by simp [hc] at hA; omega
      simp [SkywalkRails.odd,he]
  let t := run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s
  obtain ⟨hf,_,hctl,hlo,hrawA,hrawB⟩ := skywalkRoute_correct L.a0 L.b0 L.ah L.bh
    (L.high_lengths hv) (L.route_nodup hv) s m hpar
  have he0 : t.basis L.ext=false :=
    (route_aux_frame L hv s m L.ext (by simp)).trans hext
  have hsa : signedRegValue L.ah t.basis=
      if s.basis L.a0 then signedRegValue L.bh s.basis else signedRegValue L.ah s.basis := by
    have hh := congrArg (signedDecode L.ah.length) hrawA
    cases hc : s.basis L.a0 <;>
      simpa [signedRegValue,hc,L.high_lengths hv] using hh
  have hsb : signedRegValue L.bh t.basis=
      if s.basis L.a0 then signedRegValue L.ah s.basis else signedRegValue L.bh s.basis := by
    have hh := congrArg (signedDecode L.bh.length) hrawB
    cases hc : s.basis L.a0 <;>
      simpa [signedRegValue,hc,L.high_lengths hv] using hh
  refine ⟨hf,?_,?_,hctl.trans hctrl⟩
  · rw [signedRegValue_cons L.ext L.ah t.basis hna,he0,hsa]
    rw [hpar] at hB
    cases hc : s.basis L.a0 <;> simp [hc] at hA hB
    all_goals simp [SkywalkRails.route,←hctrl,hc]; omega

  · change signedRegValue (L.b0::L.bh) t.basis=_
    rw [signedRegValue_cons L.b0 L.bh t.basis hnb,hlo,hsb]
    rw [hpar] at hB
    cases hc : s.basis L.a0 <;> simp [hc] at hA hB
    all_goals simp [SkywalkRails.route,←hctrl,hc]; omega

private theorem low_outside_record (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.a0∉L.history::(L.half++L.b++L.carry) := by
  intro hm
  have hh := List.nodup_iff_count.mp hv.nodup L.a0
  have hp := List.count_pos_iff.mpr hm
  simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.half,SkywalkIntegerLayout.b,
    List.count_cons,List.count_append,List.count_nil] at hh hp
  simp only [beq_self_eq_true,if_true] at hh
  omega

/-- Actual routed, sign-extended and recorded bits implement the unbounded
signed tick exactly, including zero rails and both equality sign histories. -/
theorem skywalkIntegerTick_spec (L : SkywalkIntegerLayout) (hv : L.Valid)
    (A B : Int) (G : Bool) (hp : (A+B)%2=1) :
    Triple (SkywalkIntegerInput L A B G) (skywalkIntegerTick L)
      (SkywalkIntegerOutput L A B G) := by
  intro s m hin
  let E := (SkywalkRails.route A B).1
  let O := (SkywalkRails.route A B).2
  let H := E/2
  let K := signedRecordValue H O
  let t := run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s
  let u := run (skywalkSignedHalf L.aSign L.ext) m t
  let v := run (signedRecord L.ext L.bSign L.history L.half L.b L.carry) m u
  have he : E%2=0 := SkywalkRails.route_even A B hp
  obtain ⟨htp,hE,hO,hC⟩ := route_int_values L hv A B hp s m hin.1 hin.2.1 hin.2.2.2.1
  change signedRegValue (L.ext::(L.aMid++[L.aSign])) t.basis=E at hE
  have tq : t.basis L.history=false :=
    (route_aux_frame L hv s m L.history (by simp)).trans hin.2.2.2.2.1
  have tp : t.basis L.previous=G :=
    (route_aux_frame L hv s m L.previous (by simp)).trans hin.2.2.1
  have tk : regValue L.carry t.basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) hin.2.2.2.2.2
    intro q hq
    exact route_aux_frame L hv s m q (by simp [hq])
  have uH : signedRegValue L.half u.basis=H := by
    have hh := skywalkSignedHalf_int L.ext L.aSign L.aMid (ext_sign_ne L hv)
      (ext_outside_high L hv) t m (by rw [hE]; exact he)
    change signedRegValue L.half u.basis=
      signedRegValue (L.ext::(L.aMid++[L.aSign])) t.basis/2 at hh
    rw [hE] at hh
    exact hh
  have uO : signedRegValue L.b u.basis=O := by
    apply Eq.trans ((signedRegValue_eq_iff _ _ _).mpr ?_) hO
    intro q hq
    exact half_aux_frame L hv t m q (by simp [hq])
  have uq : u.basis L.history=false :=
    (half_aux_frame L hv t m L.history (by simp)).trans tq
  have up : u.basis L.previous=G :=
    (half_aux_frame L hv t m L.previous (by simp)).trans tp
  have uc : u.basis L.a0=SkywalkRails.odd A :=
    (half_aux_frame L hv t m L.a0 (by simp)).trans hC
  have uk : regValue L.carry u.basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) tk
    intro q hq
    exact half_aux_frame L hv t m q (by simp [hq])
  have hl := L.record_lengths hv
  obtain ⟨hvp,hval⟩ := signedRecord_spec L.ah (L.b0::L.bMid) L.ext L.bSign L.history
    L.carry (L.record_nodup hv) hl.1 hl.2 H O u m ⟨uq,uH,uO,uk⟩
  have vp : v.basis L.previous=G :=
    (record_aux_frame L hv u m L.previous (by simp)).trans up
  have vc : v.basis L.a0=SkywalkRails.odd A :=
    (record_aux_frame L hv u m L.a0 (by simp)).trans uc
  have hsame : SkywalkRails.sameSign H O=SkywalkRails.sameSign E O := by
    unfold SkywalkRails.sameSign
    rw [SkywalkRails.neg_half E he]
  have hK : K=(if SkywalkRails.sameSign E O then O-H else O+H) := by
    change signedRecordValue H O=_
    rw [signedRecordValue_rails,hsame]
  rw [tick_run L hv s m]
  have keep (q : Wire) (hq : q∈L.history::(L.half++L.b++L.carry)) :
      (run [.CX L.previous L.a0] m v).basis q=v.basis q := by
    have hne : q≠L.a0 := fun he => low_outside_record L hv (he ▸ hq)
    simp [run,writeBit,hne]
  have hHfinal : signedRegValue L.half (run [.CX L.previous L.a0] m v).basis=H := by
    apply Eq.trans ((signedRegValue_eq_iff _ _ _).mpr ?_) hval.2.1
    intro q hq
    change q∈L.half at hq
    exact keep q (by simp [hq])
  have hOfinal : signedRegValue L.b (run [.CX L.previous L.a0] m v).basis=K := by
    apply Eq.trans ((signedRegValue_eq_iff _ _ _).mpr ?_) hval.2.2.1
    intro q hq
    change q∈L.b at hq
    exact keep q (by simp [hq])
  have hqfinal : (run [.CX L.previous L.a0] m v).basis L.history=
      (SkywalkRails.neg O ^^ SkywalkRails.neg K) :=
    (keep L.history (by simp)).trans hval.1
  have hpfinal : (run [.CX L.previous L.a0] m v).basis L.previous=G := by
    simpa [run,writeBit,previous_low_ne L hv] using vp
  have hkfinal : regValue L.carry (run [.CX L.previous L.a0] m v).basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) hval.2.2.2
    intro q hq
    exact keep q (by simp [hq])
  have hcfinal : (run [.CX L.previous L.a0] m v).basis L.a0=
      (G ^^ SkywalkRails.odd A) := by
    simp only [run,writeBit,Function.update_self,vc,vp]
    exact Bool.xor_comm _ _
  refine ⟨hvp.trans ((skywalkSignedHalf_frame L.aSign L.ext t m).1.trans htp),?_⟩
  dsimp only [SkywalkIntegerOutput,SkywalkRails.step]
  simpa only [E,O,H,←hK] using
    (show signedRegValue L.half (run [.CX L.previous L.a0] m v).basis=H ∧
      signedRegValue L.b (run [.CX L.previous L.a0] m v).basis=K ∧
      (run [.CX L.previous L.a0] m v).basis L.a0=(G ^^ SkywalkRails.odd A) ∧
      (run [.CX L.previous L.a0] m v).basis L.history=(SkywalkRails.neg O ^^ SkywalkRails.neg K) ∧
      (run [.CX L.previous L.a0] m v).basis L.previous=G ∧
      regValue L.carry (run [.CX L.previous L.a0] m v).basis=0 from
      ⟨hHfinal,hOfinal,hcfinal,hqfinal,hpfinal,hkfinal⟩)








end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkIntegerLoopCore.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 200000

namespace ECDSAAdd.Arithmetic

attribute [local irreducible] skywalkIntegerTick
attribute [local irreducible] run

/-- Complete concrete-pool stage: current rails and orientation, actual past
records, all future fresh sites, reused carry, and the seed orientation. -/
def SkywalkIntegerStage (w : Nat → Wire) (r : SkywalkRails.State) (i : Nat)
    (s : BasisState) : Prop :=
  let ri := SkywalkTrace.next^[i] r
  signedRegValue (skywalkPoolA w i) s=ri.a ∧
  signedRegValue (skywalkPoolB w) s=ri.b ∧
  s (w (skywalkPoolPreviousId i))=ri.g ∧
  (∀ j,j < i → s (w j)=(SkywalkTrace.code (SkywalkTrace.next^[j] r)).1 ∧
    s (w (1028+j))=(SkywalkTrace.code (SkywalkTrace.next^[j] r)).2) ∧
  (∀ j,i≤j → j<512 → s (w (j+258))=false ∧ s (w (1028+j))=false) ∧
  regValue (wireBlock w 1540 257) s=0 ∧ s (w 1797)=false

attribute [local irreducible] SkywalkTrace.next Nat.iterate

section LoopSpec
attribute [local irreducible] SkywalkIntegerStage


end LoopSpec

private theorem pool_write_agrees (W : Finset Wire) (s t : BasisState) (q : Wire) (v : Bool)
    (h : ∀ w∈W, s w=t w) :
    ∀ w∈W, writeBit s q v w=writeBit t q v w := by
  intro w hw
  by_cases he : w=q
  · subst w; simp [writeBit]
  · simp [writeBit,Function.update,he,h w hw]

private theorem pool_correct_agrees (cs : List Correction) (W : Finset Wire)
    (hc : correctionWires cs ⊆ W) (s t : State) (hp : s.phase=t.phase)
    (hb : ∀ w∈W, s.basis w=t.basis w) :
    (correct cs s).phase=(correct cs t).phase ∧
    ∀ w∈W, (correct cs s).basis w=(correct cs t).basis w := by
  induction cs generalizing s t with
  | nil => exact ⟨hp,hb⟩
  | cons c cs ih =>
    have ht : correctionWires cs ⊆ W := by
      intro w h
      apply hc
      cases c <;> exact Finset.mem_union_right _ h
    cases c with
    | Z q =>
      apply ih ht
      · simp only [hp,hb q (hc (by simp [correctionWires]))]
      · exact hb
    | CZ a b =>
      apply ih ht
      · simp only [hp,hb a (hc (by simp [correctionWires])),hb b (hc (by simp [correctionWires]))]
      · exact hb

theorem pool_run_agrees (p : Program) (W : Finset Wire) (hw : wires p ⊆ W)
    (m : List Bool) (s t : State) (hp : s.phase=t.phase)
    (hb : ∀ w∈W, s.basis w=t.basis w) :
    (run p m s).phase=(run p m t).phase ∧
    ∀ w∈W, (run p m s).basis w=(run p m t).basis w := by
  induction p generalizing m s t with
  | nil => simpa only [run] using (And.intro hp hb)
  | cons c p ih =>
    have ht : wires p ⊆ W := fun _ h => hw (Finset.mem_union_right _ h)
    have hi : c.wires ⊆ W := fun _ h => hw (Finset.mem_union_left _ h)
    cases c with
    | X q =>
      simp only [run]
      refine ih ht _ _ _ ?_ ?_
      · exact hp
      · rw [hb q (hi (by simp [Instr.wires]))]
        exact pool_write_agrees W s.basis t.basis q _ hb
    | CX a q =>
      simp only [run]
      refine ih ht _ _ _ ?_ ?_
      · exact hp
      · rw [hb q (hi (by simp [Instr.wires])),hb a (hi (by simp [Instr.wires]))]
        exact pool_write_agrees W s.basis t.basis q _ hb
    | CCX a b q =>
      simp only [run]
      refine ih ht _ _ _ ?_ ?_
      · exact hp
      · rw [hb q (hi (by simp [Instr.wires])),hb a (hi (by simp [Instr.wires])),
          hb b (hi (by simp [Instr.wires]))]
        exact pool_write_agrees W s.basis t.basis q _ hb
    | measureX q c0 c1 =>
      simp only [run]
      have hc : correctionWires (if m.headD false then c1 else c0) ⊆ W := by
        split <;> intro w hw <;> apply hi <;> simp_all [Instr.wires]
      have he := pool_correct_agrees _ W hc
        ⟨s.phase ^^ (m.headD false && s.basis q),writeBit s.basis q false⟩
        ⟨t.phase ^^ (m.headD false && t.basis q),writeBit t.basis q false⟩
        (by simp only [hp,hb q (hi (by simp [Instr.wires]))])
        (pool_write_agrees W s.basis t.basis q false hb)
      exact ih ht _ _ _ he.1 he.2

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/FusedSharedRetainedSupport.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace ECDSAAdd.Arithmetic



attribute [local irreducible] wireBlock swapRegisters copyRegister

private theorem retained_block_subset_shared (w : Nat → Wire) (s n : Nat)
    (hb : s+n≤2314) : wireBlock w s n ⊆ skywalkSharedWires w := by
  intro q hq
  rw [wireBlock] at hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  rw [skywalkSharedWires,wireBlock]
  apply List.mem_map.mpr
  have hi' := List.mem_range'_1.mp hi
  exact ⟨i,by simp only [List.mem_range'_1]; omega,rfl⟩

theorem retained_field_subset_shared (w : Nat → Wire) :
    (skywalkSharedField w).wires⊆skywalkSharedWires w := by
  intro q hq
  unfold ModInPlaceLayout.wires at hq
  rw [skywalkShared_field_z] at hq
  change q∈wireBlock w 770 257++wireBlock w 2056 257++
    (wireBlock w 1540 257++wireBlock w 1798 256++[w 1797]++
      wireBlock w 512 257++[w 2313]) at hq
  simp only [List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hq|hq|hq|hq|hq|hq|hq
  · exact retained_block_subset_shared w 770 257 (by omega) hq
  · exact retained_block_subset_shared w 2056 257 (by omega) hq
  · exact retained_block_subset_shared w 1540 257 (by omega) hq
  · exact retained_block_subset_shared w 1798 256 (by omega) hq
  · subst q
    exact retained_block_subset_shared w 1797 1 (by omega) (by simp [wireBlock])
  · exact retained_block_subset_shared w 512 257 (by omega) hq
  · subst q
    exact retained_block_subset_shared w 2313 1 (by omega) (by simp [wireBlock])

theorem retained_tape_subset_shared (w : Nat → Wire) :
    ∀ r∈skywalkSharedTape w,r.1∈skywalkSharedWires w ∧
      r.2∈skywalkSharedWires w := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hib : i<512 := List.mem_range.mp hi
  constructor
  · exact retained_block_subset_shared w i 1 (by omega) (by simp [wireBlock])
  · exact retained_block_subset_shared w (1028+i) 1 (by omega) (by simp [wireBlock])






end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/NarrowSignedRecord.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace ECDSAAdd.Arithmetic

/-- A full word with an explicit retained MSB and discarded sign-padding tail.
The executable streams below still use take/drop of the full words. -/
structure NarrowSignedRecordLayout where
  xlo : List Wire
  ylo : List Wire
  sx : Wire
  sy : Wire
  q : Wire
  xhigh : List Wire
  yhigh : List Wire
  carryLow : List Wire
  carryHigh : List Wire

namespace NarrowSignedRecordLayout

def xp (L : NarrowSignedRecordLayout) := L.xlo++[L.sx]
def yp (L : NarrowSignedRecordLayout) := L.ylo++[L.sy]
def x (L : NarrowSignedRecordLayout) := L.xp++L.xhigh
def y (L : NarrowSignedRecordLayout) := L.yp++L.yhigh
def carry (L : NarrowSignedRecordLayout) := L.carryLow++L.carryHigh
def wires (L : NarrowSignedRecordLayout) := L.q::(L.x++L.y++L.carry)

structure Widths (L : NarrowSignedRecordLayout) (n : Nat) : Prop where
  x : L.xp.length=n
  y : L.yp.length=n
  carry : L.carryLow.length+1=n

theorem views (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    L.x.take n=L.xp ∧ L.y.take n=L.yp ∧
    L.carry.take (n-1)=L.carryLow ∧ L.y.drop n=L.yhigh := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [←hw.x,x,List.take_left]
  · rw [←hw.y,y,List.take_left]
  · rw [←hw.carry,Nat.add_sub_cancel,carry,List.take_left]
  · rw [←hw.y,y,List.drop_left]

theorem short_nodup (L : NarrowSignedRecordLayout) (hn : L.wires.Nodup) :
    (L.q::(L.xp++L.yp++L.carryLow)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro a
  have h := List.nodup_iff_count.mp hn a
  simp only [wires,x,y,carry,List.count_cons,List.count_append] at h ⊢
  omega

theorem high_nodup (L : NarrowSignedRecordLayout) (hn : L.wires.Nodup) : L.yhigh.Nodup := by
  apply List.nodup_iff_count.mpr
  intro a
  have h := List.nodup_iff_count.mp hn a
  simp only [wires,x,y,carry,List.count_cons,List.count_append] at h
  omega

theorem q_high (L : NarrowSignedRecordLayout) (hn : L.wires.Nodup) : L.q∉L.yhigh := by
  intro hm
  have h := List.nodup_iff_count.mp hn L.q
  have hp := List.count_pos_iff.mpr hm
  simp only [wires,x,y,carry,List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
  omega


theorem rest_away_short (L : NarrowSignedRecordLayout) (hn : L.wires.Nodup)
    (a : Wire) (ha : a∈L.xhigh++L.yhigh++L.carryHigh) :
    a∉L.q::(L.xp++L.yp++L.carryLow) := by
  intro hm
  have h := List.nodup_iff_count.mp hn a
  have hp := List.count_pos_iff.mpr ha
  have hs := List.count_pos_iff.mpr hm
  simp only [wires,x,y,carry,List.count_cons,List.count_append] at h hs hp
  omega

theorem other_away_high (L : NarrowSignedRecordLayout) (hn : L.wires.Nodup)
    (a : Wire) (ha : a∈L.x++L.yp++L.carry) : a∉L.yhigh := by
  intro hm
  have h := List.nodup_iff_count.mp hn a
  have hp := List.count_pos_iff.mpr ha
  have hs := List.count_pos_iff.mpr hm
  simp only [wires,x,y,carry,List.count_cons,List.count_append] at h hp
  omega

end NarrowSignedRecordLayout

/-- Prefix arithmetic followed by Clifford extension of the retained sign flip. -/
def narrowSignedRecord (L : NarrowSignedRecordLayout) (n : Nat) : Program :=
  signedRecord L.sx L.sy L.q (L.x.take n) (L.y.take n) (L.carry.take (n-1)) ++
    signComplement L.q (L.y.drop n)

/-- A new forward inverse stream, with its own measurement list. -/
def narrowSignedUnrecord (L : NarrowSignedRecordLayout) (n : Nat) : Program :=
  signComplement L.q (L.y.drop n) ++
    signedUnrecord L.sx L.sy L.q (L.x.take n) (L.y.take n) (L.carry.take (n-1))

attribute [local irreducible] signedRecord signedUnrecord run

private theorem narrow_fanout_run (q : Wire) (r : List Wire) (hq : q∉r)
    (s : State) (m : List Bool) :
    run (signComplement q r) m s=if s.basis q then run (notRegister r) m s else s := by
  induction r generalizing s with
  | nil => cases s.basis q <;> simp [signComplement,run,notRegister]
  | cons a r ih =>
    have hqa : q≠a := fun h => hq (by simp [h])
    have hqr : q∉r := fun h => hq (List.mem_cons_of_mem _ h)
    simp only [signComplement,List.map_cons,run]
    change run (signComplement q r) m
      ⟨s.phase,writeBit s.basis a (s.basis a ^^ s.basis q)⟩=_
    rw [ih hqr]
    cases hs : s.basis q <;> simp [hs,writeBit,hqa,notRegister,run]

/-- Literal bit-level fanout, including its live control, outside frame and phase. -/
theorem narrow_fanout_correct (q : Wire) (r : List Wire) (hn : r.Nodup) (hq : q∉r)
    (s : State) (m : List Bool) :
    run (signComplement q r) m s=
      ⟨s.phase,fun a => if a∈r then s.basis a ^^ s.basis q else s.basis a⟩ := by
  rw [narrow_fanout_run q r hq]
  cases hs : s.basis q
  · apply congrArg (State.mk s.phase)
    funext a
    simp
  · rw [notRegister_correct r hn]
    simp

/-- Fanout reversal is Clifford and independent of both record lists. -/
theorem narrow_fanout_twice (q : Wire) (r : List Wire) (hn : r.Nodup) (hq : q∉r)
    (s : State) (m1 m2 : List Bool) :
    run (signComplement q r) m2 (run (signComplement q r) m1 s)=s := by
  rw [narrow_fanout_correct q r hn hq,narrow_fanout_correct q r hn hq]
  apply congrArg (State.mk s.phase)
  funext a
  by_cases ha : a∈r
  · simp only [ha,if_true,hq,if_false]
    cases s.basis a <;> cases s.basis q <;> rfl
  · simp [ha]

/-- Signed value of an appended nonempty high word. -/
theorem narrow_signed_append (lo hi : List Wire) (s : BasisState) (hh : hi≠[]) :
    signedRegValue (lo++hi) s=(regValue lo s:Int)+
      ((2^lo.length:Nat):Int)*signedRegValue hi s := by
  induction lo with
  | nil => simp [regValue]
  | cons a lo ih =>
    have ht : lo++hi≠[] := by simp [hh]
    rw [List.cons_append,signedRegValue_cons a (lo++hi) s ht,ih]
    cases ha : s a <;>
      simp [regValue,ha,List.length_cons,pow_succ,Nat.cast_add,Nat.cast_mul] <;> ring

private theorem narrow_false_value (r : List Wire) : signedRegValue r (fun _ => false)=0 := by
  have hz : regValue r (fun _ => false)=0 := (regValue_zero _ _).mpr (fun _ _ => rfl)
  unfold signedRegValue signedDecode
  rw [hz,if_pos (by positivity)]
  rfl

private theorem narrow_true_value (r : List Wire) (hr : r≠[]) :
    signedRegValue r (fun _ => true)= -1 := by
  induction r with
  | nil => contradiction
  | cons a r ih =>
    cases r with
    | nil => norm_num [signedRegValue,signedDecode,regValue]
    | cons b r =>
      rw [signedRegValue_cons a (b::r) _ (by simp),ih (by simp)]
      norm_num

/-- Exact prefix read and every discarded high bit, for a value that fits the
retained signed interval. The positive endpoint is deliberately strict. -/
theorem narrow_signed_prefix (lo hi : List Wire) (s : BasisState) (A : Int)
    (hn : 0 < lo.length) (hv : signedRegValue (lo++hi) s=A)
    (ha0 : -((2^(lo.length-1):Nat):Int) ≤ A)
    (ha1 : A < ((2^(lo.length-1):Nat):Int)) :
    signedRegValue lo s=A ∧ ∀ a∈hi,s a=SkywalkRails.neg A := by
  by_cases he : hi=[]
  · subst hi
    simp only [List.append_nil] at hv
    exact ⟨hv,by simp⟩
  let R : Int := regValue lo s
  let M : Int := (2^lo.length:Nat)
  let H : Int := (2^(lo.length-1):Nat)
  let T := signedRegValue hi s
  have hm : M=2*H := by
    have hp : 2^lo.length=2^(lo.length-1)*2 := by
      calc
        2^lo.length = 2^((lo.length-1)+1) := by congr 1; omega
        _ = 2^(lo.length-1)*2 := pow_succ _ _
    change ((2^lo.length:Nat):Int)=2*((2^(lo.length-1):Nat):Int)
    rw [hp,Nat.cast_mul]
    ring
  have hH : 0 < H := by dsimp [H]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R < M := Int.ofNat_lt.mpr (regValue_lt lo s)
  have hA0 : -H ≤ A := ha0
  have hA1 : A < H := ha1
  have hs := narrow_signed_append lo hi s he
  rw [hv] at hs
  change A=R+M*T at hs
  have hT0 : T ≤ 0 := by
    by_contra hnot
    have hp : 1 ≤ T := by omega
    nlinarith
  have hT1 : -1 ≤ T := by
    by_contra hnot
    have hp : T ≤ -2 := by omega
    nlinarith
  have hcases : T=0 ∨ T= -1 := by omega
  rcases hcases with ht|ht
  · have hA : A=R := by rw [ht] at hs; omega
    have hraw : regValue lo s < 2^(lo.length-1) := by
      have hh : (regValue lo s:Int) < ((2^(lo.length-1):Nat):Int) := by change R < H; omega
      exact_mod_cast hh
    have hsg : SkywalkRails.neg A=false := by simp [SkywalkRails.neg]; omega
    refine ⟨?_,?_⟩
    · unfold signedRegValue signedDecode
      rw [if_pos hraw]
      exact hA.symm
    · have ht' : signedRegValue hi s=signedRegValue hi (fun _ => false) := by
        rw [narrow_false_value]
        exact ht
      intro a ha
      rw [hsg]
      exact (signedRegValue_eq_iff hi _ _).mp ht' a ha
  · have hA : A=R-M := by rw [ht] at hs; nlinarith
    have hraw : ¬regValue lo s < 2^(lo.length-1) := by
      have hh : ¬(regValue lo s:Int) < ((2^(lo.length-1):Nat):Int) := by change ¬R < H; omega
      exact_mod_cast hh
    have hsg : SkywalkRails.neg A=true := by simp [SkywalkRails.neg]; omega
    refine ⟨?_,?_⟩
    · unfold signedRegValue signedDecode
      rw [if_neg hraw]
      exact hA.symm
    · have ht' : signedRegValue hi s=signedRegValue hi (fun _ => true) := by
        rw [narrow_true_value hi he]
        exact ht
      intro a ha
      rw [hsg]
      exact (signedRegValue_eq_iff hi _ _).mp ht' a ha

/-- Uniform high sign padding preserves the signed value of the prefix. -/
theorem narrow_signed_extend (lo hi : List Wire) (s : BasisState) (A : Int)
    (hn : 0 < lo.length) (hv : signedRegValue lo s=A)
    (hh : ∀ a∈hi,s a=SkywalkRails.neg A) : signedRegValue (lo++hi) s=A := by
  by_cases he : hi=[]
  · subst hi; simpa using hv
  have hp := signedDecode_range lo.length (regValue lo s) hn (regValue_lt lo s)
  change -((2^(lo.length-1):Nat):Int) ≤ signedRegValue lo s ∧
    signedRegValue lo s < ((2^(lo.length-1):Nat):Int) at hp
  have ha := narrow_signed_append lo hi s he
  by_cases hs : A < 0
  · have hb : signedRegValue hi s= -1 := by
      apply Eq.trans ((signedRegValue_eq_iff hi s (fun _ => true)).mpr ?_)
        (narrow_true_value hi he)
      intro a hmem
      rw [hh a hmem]
      simp [SkywalkRails.neg,hs]
    have hsig : ¬regValue lo s < 2^(lo.length-1) := by
      intro ht
      have hv' := hv
      unfold signedRegValue signedDecode at hv'
      rw [if_pos ht] at hv'
      omega
    rw [hb] at ha
    unfold signedRegValue signedDecode at hv
    rw [if_neg hsig] at hv
    nlinarith
  · have hb : signedRegValue hi s=0 := by
      apply Eq.trans ((signedRegValue_eq_iff hi s (fun _ => false)).mpr ?_)
        (narrow_false_value hi)
      intro a hmem
      rw [hh a hmem]
      simp [SkywalkRails.neg,hs]
    have hsig : regValue lo s < 2^(lo.length-1) := by
      by_contra ht
      have hv' := hv
      unfold signedRegValue signedDecode at hv'
      rw [if_neg ht] at hv'
      have hraw := regValue_lt lo s
      omega
    rw [hb] at ha
    unfold signedRegValue signedDecode at hv
    rw [if_pos hsig] at hv
    nlinarith

private theorem narrow_short_full (L : NarrowSignedRecordLayout) (A B : Int) (T : Bool)
    (s : BasisState) (h : SignedRecordValues L.q L.xp L.yp L.carryLow A B T s)
    (hx : ∀ a∈L.xhigh,s a=SkywalkRails.neg A)
    (hy : ∀ a∈L.yhigh,s a=SkywalkRails.neg B) (hc : regValue L.carryHigh s=0) :
    SignedRecordValues L.q L.x L.y L.carry A B T s := by
  refine ⟨h.1,?_,?_,?_⟩
  · exact narrow_signed_extend L.xp L.xhigh s A (by simp [NarrowSignedRecordLayout.xp]) h.2.1 hx
  · exact narrow_signed_extend L.yp L.yhigh s B (by simp [NarrowSignedRecordLayout.yp]) h.2.2.1 hy
  · simp only [NarrowSignedRecordLayout.carry,regValue_append,h.2.2.2,hc,Nat.mul_zero,Nat.add_zero]

private theorem narrow_full_to_short (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n)
    (A B : Int) (T : Bool) (s : BasisState)
    (h : SignedRecordValues L.q L.x L.y L.carry A B T s)
    (ha0 : -((2^(n-1):Nat):Int) ≤ A) (ha1 : A < ((2^(n-1):Nat):Int))
    (hb0 : -((2^(n-1):Nat):Int) ≤ B) (hb1 : B < ((2^(n-1):Nat):Int)) :
    SignedRecordValues L.q L.xp L.yp L.carryLow A B T s ∧
      (∀ a∈L.xhigh,s a=SkywalkRails.neg A) ∧
      (∀ a∈L.yhigh,s a=SkywalkRails.neg B) ∧ regValue L.carryHigh s=0 := by
  have hx := narrow_signed_prefix L.xp L.xhigh s A (by simp [NarrowSignedRecordLayout.xp])
    h.2.1 (by rw [hw.x]; exact ha0) (by rw [hw.x]; exact ha1)
  have hy := narrow_signed_prefix L.yp L.yhigh s B (by simp [NarrowSignedRecordLayout.yp])
    h.2.2.1 (by rw [hw.y]; exact hb0) (by rw [hw.y]; exact hb1)
  have hcl : regValue L.carryLow s=0 := by
    apply (regValue_zero _ _).mpr
    intro a ha
    exact (regValue_zero _ _).mp h.2.2.2 a (List.mem_append_left _ ha)
  have hch : regValue L.carryHigh s=0 := by
    apply (regValue_zero _ _).mpr
    intro a ha
    exact (regValue_zero _ _).mp h.2.2.2 a (List.mem_append_right _ ha)
  exact ⟨⟨h.1,hx.1,hy.1,hcl⟩,hx.2,hy.2,hch⟩

/-- Full-value semantics: both original inputs fit the retained signed interval;
all discarded bits are repaired to the new sign, not assumed zero. -/
theorem narrowSignedRecord_spec (L : NarrowSignedRecordLayout) (n : Nat)
    (hw : L.Widths n) (hn : L.wires.Nodup) (A B : Int)
    (ha0 : -((2^(n-1):Nat):Int) ≤ A) (ha1 : A < ((2^(n-1):Nat):Int))
    (hb0 : -((2^(n-1):Nat):Int) ≤ B) (hb1 : B < ((2^(n-1):Nat):Int)) :
    Triple (SignedRecordValues L.q L.x L.y L.carry A B false) (narrowSignedRecord L n)
      (SignedRecordValues L.q L.x L.y L.carry A (signedRecordValue A B)
        (SkywalkRails.neg B ^^ SkywalkRails.neg (signedRecordValue A B))) := by
  intro s m hin
  let R := signedRecordValue A B
  let T := SkywalkRails.neg B ^^ SkywalkRails.neg R
  have hv := L.views n hw
  simp only [narrowSignedRecord,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]
  rw [run_append]
  generalize hr : run (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow)
    (m.take (measurementCount (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow))) s=mid
  generalize hf : run (signComplement L.q L.yhigh)
    (m.drop (measurementCount (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow))) mid=out
  have hi := narrow_full_to_short L n hw A B false s.basis hin ha0 ha1 hb0 hb1
  have hh := signedRecord_spec L.xlo L.ylo L.sx L.sy L.q L.carryLow (L.short_nodup hn)
    (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm) A B s
    (m.take (measurementCount (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow))) hi.1
  change (run (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow) _ s).phase=s.phase ∧
    SignedRecordValues L.q L.xp L.yp L.carryLow A R T
      (run (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow) _ s).basis at hh
  rw [hr] at hh
  have hfan := narrow_fanout_correct L.q L.yhigh (L.high_nodup hn) (L.q_high hn) mid
    (m.drop (measurementCount (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow)))
  rw [hf] at hfan
  have fanbit (a : Wire) : out.basis a=(if a∈L.yhigh then mid.basis a ^^ mid.basis L.q else mid.basis a) :=
    congrArg (fun t : State => t.basis a) hfan
  have keep (a : Wire) (ha : a∈L.x++L.yp++L.carry) : out.basis a=mid.basis a := by
    rw [fanbit,if_neg (L.other_away_high hn a ha)]
  have keepRead (r : List Wire) (hsub : r⊆L.x++L.yp++L.carry) :
      regValue r out.basis=regValue r mid.basis :=
    regValue_congr _ _ _ (fun a ha => keep a (hsub ha))
  have keepSigned (r : List Wire) (hsub : r⊆L.x++L.yp++L.carry) :
      signedRegValue r out.basis=signedRegValue r mid.basis := by
    unfold signedRegValue
    rw [keepRead r hsub]
  have tailOld (a : Wire) (ha : a∈L.xhigh++L.yhigh++L.carryHigh) : mid.basis a=s.basis a := by
    have hb := (signedRecord_frame L.xlo L.ylo L.sx L.sy L.q L.carryLow
      (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm) s
      (m.take (measurementCount (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow))) a
      (L.rest_away_short hn a ha)).1
    change (run (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow) _ s).basis a=s.basis a at hb
    rw [hr] at hb
    exact hb
  have hqOut : out.basis L.q=T := by
    rw [fanbit,if_neg (L.q_high hn)]
    exact hh.2.1
  have hxOut : signedRegValue L.xp out.basis=A := by
    rw [keepSigned L.xp (by intro a ha; simp [NarrowSignedRecordLayout.x,ha])]
    exact hh.2.2.1
  have hyOut : signedRegValue L.yp out.basis=R := by
    rw [keepSigned L.yp (by intro a ha; simp [ha])]
    exact hh.2.2.2.1
  have hcOut : regValue L.carryLow out.basis=0 := by
    rw [keepRead L.carryLow (by intro a ha; simp [NarrowSignedRecordLayout.carry,ha])]
    exact hh.2.2.2.2
  refine ⟨(congrArg State.phase hfan).trans hh.1,narrow_short_full L A R T out.basis
    ⟨hqOut,hxOut,hyOut,hcOut⟩ ?_ ?_ ?_⟩
  · intro a ha
    rw [keep a (by simp [NarrowSignedRecordLayout.x,ha]),tailOld a (by simp [ha])]
    exact hi.2.1 a ha
  · intro a ha
    rw [fanbit,if_pos ha,hh.2.1,tailOld a (by simp [ha]),hi.2.2.1 a ha]
    dsimp only [T]
    cases SkywalkRails.neg B <;> cases SkywalkRails.neg R <;> rfl
  · apply Eq.trans (keepRead L.carryHigh (by intro a ha; simp [NarrowSignedRecordLayout.carry,ha]))
    apply Eq.trans (regValue_congr _ _ _ (fun a ha => tailOld a (by simp [ha]))) hi.2.2.2



/-- Actual gate counts: discarded high-bit repair uses only CX. -/
theorem narrowSignedRecord_counts (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    toffoliCount (narrowSignedRecord L n)=n-1 ∧ measurementCount (narrowSignedRecord L n)=n-1 ∧
    toffoliCount (narrowSignedUnrecord L n)=n-1 ∧ measurementCount (narrowSignedUnrecord L n)=n-1 := by
  have h := L.views n hw
  have hs := signedRecord_counts L.sx L.sy L.q L.xp L.yp L.carryLow
    (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm)
  have hf := signComplement_counts L.q L.yhigh
  simp only [narrowSignedRecord,narrowSignedUnrecord,h.1,h.2.1,h.2.2.1,h.2.2.2,
    toffoliCount_append,measurementCount_append,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hf.1,hf.2,hw.y,
    Nat.add_zero,Nat.zero_add]
  simp

/-- Complete actual support, including every repaired high target bit. -/
theorem narrowSignedRecord_support (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    wires (narrowSignedRecord L n)⊆L.wires.toFinset ∧
    wires (narrowSignedUnrecord L n)⊆L.wires.toFinset := by
  have hv := L.views n hw
  have hs := signedRecord_wires L.xlo L.ylo L.sx L.sy L.q L.carryLow
    (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm)
  change wires (signedRecord L.sx L.sy L.q L.xp L.yp L.carryLow)=
      (L.q::(L.xp++L.yp++L.carryLow)).toFinset ∧
    wires (signedUnrecord L.sx L.sy L.q L.xp L.yp L.carryLow)=
      (L.q::(L.xp++L.yp++L.carryLow)).toFinset at hs
  have hf := signComplement_wires_subset L.q L.yhigh
  have small : (L.q::(L.xp++L.yp++L.carryLow)).toFinset⊆L.wires.toFinset := by
    intro a ha
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,NarrowSignedRecordLayout.wires,
      NarrowSignedRecordLayout.x,NarrowSignedRecordLayout.y,NarrowSignedRecordLayout.carry] at ha ⊢
    tauto
  have high : (L.q::L.yhigh).toFinset⊆L.wires.toFinset := by
    intro a ha
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,NarrowSignedRecordLayout.wires,
      NarrowSignedRecordLayout.x,NarrowSignedRecordLayout.y,NarrowSignedRecordLayout.carry] at ha ⊢
    tauto
  simp only [narrowSignedRecord,narrowSignedUnrecord,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,
    wires_append,Finset.union_subset_iff,hs.1,hs.2]
  exact ⟨⟨small,hf.trans high⟩,⟨hf.trans high,small⟩⟩

/-- Previous orientation and every external control/caller site frame in both
forward and independently measured inverse streams. -/
theorem narrowSignedRecord_frame (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n)
    (s : State) (m : List Bool) (a : Wire) (ha : a∉L.wires) :
    (run (narrowSignedRecord L n) m s).basis a=s.basis a ∧
    (run (narrowSignedUnrecord L n) m s).basis a=s.basis a := by
  have hp := narrowSignedRecord_support L n hw
  constructor
  · exact run_preserves_outside _ m s a (fun h => ha (List.mem_toFinset.mp (hp.1 h)))
  · exact run_preserves_outside _ m s a (fun h => ha (List.mem_toFinset.mp (hp.2 h)))

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Math/SkywalkSumWidth.lean
noncomputable section

namespace ECDSAAdd.SkywalkNat

/-- The product controls the sum on the complete coprime trajectory, including
terminal(0,1). The terminal case cannot be inferred from positivity alone. -/
theorem coprime_sum_le_product_succ (z : State) (hv : 0 < z.v) (hg : z.u.gcd z.v=1) :
    z.u+z.v ≤ z.u*z.v+1 := by
  by_cases hu : z.u=0
  · rw [hu,Nat.gcd_zero_left] at hg
    rw [hu,hg]
  · have hu0 : 0 < z.u := Nat.pos_of_ne_zero hu
    have hp : 1 ≤ (z.u-1)*(z.v-1)+1 := by omega
    have he : z.u*z.v+1=z.u+z.v+(z.u-1)*(z.v-1) := by
      have hu' : z.u=(z.u-1)+1 := by omega
      have hv' : z.v=(z.v-1)+1 := by omega
      nth_rw 1 [hu',hv']
      ring_nf
      omega
    omega

/-- Inclusive sum envelope from the exact product bound. No sampled width
profile or early-termination schedule is used. -/
theorem iter_sum_product_width (p x n i : Nat) (hp0 : 0 < p) (hx0 : 0 < x)
    (hpo : p%2=1) (hp : p < 2^n) (hx : x < p) (hc : x.Coprime p)
    (hi : i ≤ 2*n) :
    let z := step^[i] (init x p)
    z.u+z.v ≤ 2^(2*n-i) := by
  let z := step^[i] (init x p)
  have hvalid := iter_valid i (init x p) hp0 hpo
  have hg : z.u.gcd z.v=1 := hvalid.2.2.trans hc
  have hsum := coprime_sum_le_product_succ z hvalid.1 hg
  have hb := iter_product_bound i (init x p)
  change 2^i*(z.u*z.v) ≤ x*p at hb
  have hxp : x*p < 2^(2*n) := by
    rw [two_mul,pow_add]
    calc
      x*p < x*2^n := Nat.mul_lt_mul_of_pos_left hp hx0
      _ < 2^n*2^n := Nat.mul_lt_mul_of_pos_right (hx.trans hp) (by positivity)
  have he : 2^(2*n)=2^i*2^(2*n-i) := by
    rw [←pow_add]
    congr 1
    omega
  rw [he] at hxp
  have hprod : z.u*z.v < 2^(2*n-i) := by
    by_contra hnot
    have hm := Nat.mul_le_mul_left (2^i) (Nat.le_of_not_gt hnot)
    omega
  change z.u+z.v ≤ 2^(2*n-i)
  omega

/-- Initial common cap from monotone sum, independent of the product cap. -/
theorem iter_sum_initial_width (p x n i : Nat) (hp : p < 2^n) (hx : x < p) :
    let z := step^[i] (init x p)
    z.u+z.v < 2^(n+1) := by
  have hsum := iter_sum_nonincrease i (init x p)
  change (step^[i] (init x p)).u+(step^[i] (init x p)).v ≤ x+p at hsum
  have hx' : x < 2^n := hx.trans hp
  dsimp only
  rw [pow_succ]
  omega

end ECDSAAdd.SkywalkNat

namespace ECDSAAdd.SkywalkRails

private theorem sumwidth_signed_abs (s : Bool) (u : Nat) : |signed s (u:Int)|=(u:Int) := by
  cases s with
  | false => exact Int.abs_natCast u
  | true =>
    change |-(u:Int)|=(u:Int)
    rw [abs_neg]
    exact Int.abs_natCast u

/-- Whole input rails have an inclusive envelope. Equality at the positive
upper endpoint must not be mistaken for a narrower signed decoding theorem. -/
theorem encode_abs_sum_bound (g s : Bool) (u v B : Nat) (hs : u+v ≤ B) :
    |(encode g s (u:Int) (v:Int)).a| ≤ (B:Int) ∧
    |(encode g s (u:Int) (v:Int)).b| ≤ (B:Int) := by
  have hu : (u:Int) ≤ B := by omega
  have hlarge : |(u:Int)+(v:Int)| ≤ (B:Int) := by
    rw [abs_of_nonneg (show 0 ≤ (u:Int)+(v:Int) by omega)]
    omega
  have hsmall : |signed s (u:Int)| ≤ (B:Int) := by
    rw [sumwidth_signed_abs]
    exact hu
  cases g
  · exact ⟨hlarge,hsmall⟩
  · exact ⟨hsmall,hlarge⟩

private theorem even_power (k : Nat) (hk : 0 < k) :
    ((2^k:Nat):Int)=2*((2^(k-1):Nat):Int) := by
  have he : (2^k:Nat)=2^(k-1)*2 := by
    calc
      2^k = 2^((k-1)+1) := by congr 1; omega
      _ = 2^(k-1)*2 := pow_succ 2 (k-1)
  rw [he,Nat.cast_mul]
  ring

/-- An odd rail cannot attain an even power-of-two endpoint. -/
private theorem odd_abs_strict (o : Int) (k : Nat) (hk : 0 < k)
    (ho : o%2=1) (hb : |o| ≤ ((2^k:Nat):Int)) : |o| < ((2^k:Nat):Int) := by
  have he := even_power k hk
  have hm : ((2^k:Nat):Int)%2=0 := by omega
  by_contra hnot
  have hx : |o|=((2^k:Nat):Int) := le_antisymm hb (le_of_not_gt hnot)
  by_cases hz : 0 ≤ o
  · rw [abs_of_nonneg hz] at hx
    omega
  · rw [abs_of_neg (by omega)] at hx
    omega

/-- The routed arithmetic operands allow one fewer sign-padding bit than a
naive sum-of-individual-widths bound: oddO is strictly below2^k, while evenE
is below2^k after halving. Keep the original full sign for the half operation.
This theorem does not change any circuit or the complete512-round schedule. -/
theorem route_half_width (a b : Int) (k : Nat) (hk : 0 < k)
    (hp : (a+b)%2=1) (ha : |a| ≤ ((2^k:Nat):Int)) (hb : |b| ≤ ((2^k:Nat):Int)) :
    |(route a b).2| < ((2^k:Nat):Int) ∧
    |(route a b).1/2| ≤ ((2^(k-1):Nat):Int) := by
  have hroute : |(route a b).1| ≤ ((2^k:Nat):Int) ∧
      |(route a b).2| ≤ ((2^k:Nat):Int) ∧ (route a b).2%2=1 := by
    by_cases he : a%2=0
    · have ho : odd a=false := by simp [odd,he]
      rw [route,ho]
      refine ⟨ha,hb,?_⟩
      change b%2=1
      omega
    · have ho : odd a=true := by simp [odd,he]
      rw [route,ho]
      refine ⟨hb,ha,?_⟩
      change a%2=1
      omega
  refine ⟨odd_abs_strict _ k hk hroute.2.2 hroute.2.1,?_⟩
  have he := even_power k hk
  have hr := abs_le.mp hroute.1
  apply abs_le.mpr
  omega

end ECDSAAdd.SkywalkRails
end

-- source: ECDSAAdd/Arithmetic/NarrowSkywalkTick.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

namespace ECDSAAdd.Arithmetic

private theorem narrow_take_msb (r : List Wire) (n : Nat) (hn : 0 < n) (hle : n ≤ r.length) :
    r.take (n-1)++[r.getD (n-1) 0]=r.take n := by
  have hidx : n-1 < r.length := by omega
  have he : n=(n-1)+1 := by omega
  conv_rhs => rw [he]
  rw [List.getD_eq_getElem _ _ hidx,List.take_add_one,List.getElem?_eq_getElem hidx]
  rfl

/-- The full258-bit route and half remain unchanged. Only post-half arithmetic
uses the retained signed prefix and Clifford high-sign restoration. -/
def narrowSkywalkRecordLayout (L : SkywalkIntegerLayout) (n : Nat) : NarrowSignedRecordLayout :=
  { xlo:=L.half.take (n-1),ylo:=L.b.take (n-1),
    sx:=L.half.getD (n-1) 0,sy:=L.b.getD (n-1) 0,q:=L.history,
    xhigh:=L.half.drop n,yhigh:=L.b.drop n,
    carryLow:=L.carry.take (n-1),carryHigh:=L.carry.drop (n-1) }

theorem narrowSkywalkRecord_views (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) :
    (narrowSkywalkRecordLayout L n).x=L.half ∧
    (narrowSkywalkRecordLayout L n).y=L.b ∧
    (narrowSkywalkRecordLayout L n).carry=L.carry := by
  have hl := L.record_lengths hv
  have hx := narrow_take_msb L.half n hn hle
  have hy := narrow_take_msb L.b n hn (by omega)
  simp only [narrowSkywalkRecordLayout,NarrowSignedRecordLayout.x,NarrowSignedRecordLayout.y,
    NarrowSignedRecordLayout.carry,NarrowSignedRecordLayout.xp,NarrowSignedRecordLayout.yp]
  rw [hx,hy,List.take_append_drop,List.take_append_drop,List.take_append_drop]
  exact ⟨rfl,rfl,rfl⟩

theorem narrowSkywalkRecord_widths (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) : (narrowSkywalkRecordLayout L n).Widths n := by
  have hl := L.record_lengths hv
  constructor
  · simp only [narrowSkywalkRecordLayout,NarrowSignedRecordLayout.xp,List.length_append,
      List.length_singleton,List.length_take]
    omega
  · simp only [narrowSkywalkRecordLayout,NarrowSignedRecordLayout.yp,List.length_append,
      List.length_singleton,List.length_take]
    omega
  · simp only [narrowSkywalkRecordLayout,List.length_take]
    omega

theorem narrowSkywalkRecord_nodup (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) : (narrowSkywalkRecordLayout L n).wires.Nodup := by
  have hf := narrowSkywalkRecord_views L hv n hn hle
  simp only [NarrowSignedRecordLayout.wires,hf.1,hf.2.1,hf.2.2]
  exact L.record_nodup hv

def narrowSkywalkTick (L : SkywalkIntegerLayout) (n : Nat) : Program :=
  skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext ++
    narrowSignedRecord (narrowSkywalkRecordLayout L n) n ++ [.CX L.previous L.a0]

def narrowSkywalkUntick (L : SkywalkIntegerLayout) (n : Nat) : Program :=
  [.CX L.previous L.a0] ++ narrowSignedUnrecord (narrowSkywalkRecordLayout L n) n ++
    skywalkSignedHalf L.aSign L.ext ++ [.CX L.a0 L.b0] ++ swapRegisters L.a0 L.ah L.bh

private theorem prefix_no_measure_NarrowSkywalkTick (p q : Program) (hp : measurementCount p=0)
    (s : State) (m : List Bool) : run (p++q) m s=run q m (run p m s) := by
  have hr := run_take p m s
  rw [hp,List.take_zero] at hr
  rw [run_append,hp,List.take_zero,List.drop_zero,hr]

private theorem suffix_no_measure_NarrowSkywalkTick (p q : Program) (hq : measurementCount q=0)
    (s : State) (m : List Bool) : run (p++q) m s=run q m (run p m s) := by
  rw [run_append,run_take]
  have h1 := run_take q (m.drop (measurementCount p)) (run p m s)
  have h2 := run_take q m (run p m s)
  rw [hq,List.take_zero] at h1 h2
  exact h1.symm.trans h2

private theorem route_aux_frame_NarrowSkywalkTick (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire)
    (hq : q∈L.previous::L.history::L.ext::L.carry) :
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis q=s.basis q := by
  have hn : ((L.previous::L.history::L.ext::L.carry)++
      (L.a0::L.b0::(L.ah++L.bh))).Nodup := by
    apply List.nodup_iff_count.mpr
    intro w
    have hh := List.nodup_iff_count.mp hv.nodup w
    simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh ⊢
    omega
  have hd := (List.nodup_append'.mp hn).2.2
  apply run_preserves_outside
  intro hm
  have hh := skywalkRoute_wires_subset L.a0 L.b0 L.ah L.bh (L.high_lengths hv) hm
  exact List.disjoint_left.mp hd hq (List.mem_toFinset.mp hh)

private theorem half_aux_frame_NarrowSkywalkTick (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire)
    (hq : q∈L.previous::L.history::L.a0::(L.b++L.carry)) :
    (run (skywalkSignedHalf L.aSign L.ext) m s).basis q=s.basis q := by
  have hne : q≠L.ext := by
    intro he
    subst q
    have hh := List.nodup_iff_count.mp hv.nodup L.ext
    have hp := List.count_pos_iff.mpr hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.b,
      List.count_cons,List.count_append] at hh hp
    simp only [beq_self_eq_true,if_true] at hh
    omega
  exact (skywalkSignedHalf_frame L.aSign L.ext s m).2 q hne

private theorem ext_outside_high_NarrowSkywalkTick (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.ext∉L.ah := by
  intro hm
  have hh := List.nodup_iff_count.mp hv.nodup L.ext
  have hp := List.count_pos_iff.mpr hm
  simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh
  simp only [beq_self_eq_true,if_true] at hh
  omega

private theorem ext_sign_ne_NarrowSkywalkTick (L : SkywalkIntegerLayout) (hv : L.Valid) : L.aSign≠L.ext := by
  intro he
  exact ext_outside_high_NarrowSkywalkTick L hv (by simp [SkywalkIntegerLayout.ah,←he])

private theorem route_int_values_NarrowSkywalkTick (L : SkywalkIntegerLayout) (hv : L.Valid) (A B : Int)
    (hp : (A+B)%2=1) (s : State) (m : List Bool)
    (ha : signedRegValue L.a s.basis=A) (hb : signedRegValue L.b s.basis=B)
    (hext : s.basis L.ext=false) :
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).phase=s.phase ∧
    signedRegValue (L.ext::L.ah) (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis=
      (SkywalkRails.route A B).1 ∧
    signedRegValue L.b (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis=
      (SkywalkRails.route A B).2 ∧
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis L.a0=SkywalkRails.odd A := by
  have hna : L.ah≠[] := by simp [SkywalkIntegerLayout.ah]
  have hnb : L.bh≠[] := by simp [SkywalkIntegerLayout.bh]
  have hA := ha.symm.trans (signedRegValue_cons L.a0 L.ah s.basis hna)
  have hB := hb.symm.trans (signedRegValue_cons L.b0 L.bh s.basis hnb)
  have hpar : s.basis L.b0=(!s.basis L.a0) := by
    cases hca : s.basis L.a0 with
    | false =>
      cases hcb : s.basis L.b0 with
      | false =>
        simp [hca,hcb] at hA hB
        omega
      | true => rfl
    | true =>
      cases hcb : s.basis L.b0 with
      | false => rfl
      | true =>
        simp [hca,hcb] at hA hB
        omega
  have hctrl : s.basis L.a0=SkywalkRails.odd A := by
    cases hc : s.basis L.a0 with
    | false =>
      have he : A%2=0 := by simp [hc] at hA; omega
      simp [SkywalkRails.odd,he]
    | true =>
      have he : A%2≠0 := by simp [hc] at hA; omega
      simp [SkywalkRails.odd,he]
  let t := run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s
  obtain ⟨hf,_,hctl,hlo,hrawA,hrawB⟩ := skywalkRoute_correct L.a0 L.b0 L.ah L.bh
    (L.high_lengths hv) (L.route_nodup hv) s m hpar
  have he0 : t.basis L.ext=false :=
    (route_aux_frame_NarrowSkywalkTick L hv s m L.ext (by simp)).trans hext
  have hsa : signedRegValue L.ah t.basis=
      if s.basis L.a0 then signedRegValue L.bh s.basis else signedRegValue L.ah s.basis := by
    have hh := congrArg (signedDecode L.ah.length) hrawA
    cases hc : s.basis L.a0 <;>
      simpa [signedRegValue,hc,L.high_lengths hv] using hh
  have hsb : signedRegValue L.bh t.basis=
      if s.basis L.a0 then signedRegValue L.ah s.basis else signedRegValue L.bh s.basis := by
    have hh := congrArg (signedDecode L.bh.length) hrawB
    cases hc : s.basis L.a0 <;>
      simpa [signedRegValue,hc,L.high_lengths hv] using hh
  refine ⟨hf,?_,?_,hctl.trans hctrl⟩
  · rw [signedRegValue_cons L.ext L.ah t.basis hna,he0,hsa]
    rw [hpar] at hB
    cases hc : s.basis L.a0 <;> simp [hc] at hA hB
    all_goals simp [SkywalkRails.route,←hctrl,hc]; omega

  · change signedRegValue (L.b0::L.bh) t.basis=_
    rw [signedRegValue_cons L.b0 L.bh t.basis hnb,hlo,hsb]
    rw [hpar] at hB
    cases hc : s.basis L.a0 <;> simp [hc] at hA hB
    all_goals simp [SkywalkRails.route,←hctrl,hc]; omega

private theorem tick_run_NarrowSkywalkTick (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat) (s : State) (m : List Bool) :
    run (narrowSkywalkTick L n) m s=
      run [.CX L.previous L.a0] m
        (run (narrowSignedRecord (narrowSkywalkRecordLayout L n) n) m
          (run (skywalkSignedHalf L.aSign L.ext) m
            (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s))) := by
  have hr := (skywalkRoute_counts L.a0 L.b0 L.ah L.bh
    (L.high_lengths hv) (L.route_nodup hv)).2
  have hh := (skywalkSignedHalf_counts L.aSign L.ext).2
  simp only [narrowSkywalkTick,List.append_assoc]
  rw [prefix_no_measure_NarrowSkywalkTick _ _ hr,prefix_no_measure_NarrowSkywalkTick _ _ hh,
    suffix_no_measure_NarrowSkywalkTick _ _ (by rfl : measurementCount [.CX L.previous L.a0]=0)]


/-- Full-State equality of independently measured wide and retained-prefix
records. High target sign extension is an actual Clifford fanout. -/
theorem narrowSkywalkRecord_eq (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) (A B : Int)
    (ha0 : -((2^(n-1):Nat):Int) ≤ A) (ha1 : A < ((2^(n-1):Nat):Int))
    (hb0 : -((2^(n-1):Nat):Int) ≤ B) (hb1 : B < ((2^(n-1):Nat):Int))
    (s : State) (m₁ m₂ : List Bool)
    (hi : SignedRecordValues L.history L.half L.b L.carry A B false s.basis) :
    run (narrowSignedRecord (narrowSkywalkRecordLayout L n) n) m₁ s=
      run (signedRecord L.ext L.bSign L.history L.half L.b L.carry) m₂ s := by
  have hw := narrowSkywalkRecord_widths L hv n hn hle
  have hd := narrowSkywalkRecord_nodup L hv n hn hle
  have vv := narrowSkywalkRecord_views L hv n hn hle
  have hl := L.record_lengths hv
  have hs := narrowSignedRecord_spec (narrowSkywalkRecordLayout L n) n hw hd A B
    ha0 ha1 hb0 hb1 s m₁
  simp only [vv.1,vv.2.1,vv.2.2] at hs
  obtain ⟨ps,vs⟩ := hs hi
  obtain ⟨pw,vw⟩ := signedRecord_spec L.ah (L.b0::L.bMid) L.ext L.bSign L.history
    L.carry (L.record_nodup hv) hl.1 hl.2 A B s m₂ hi
  apply congrArg₂ State.mk
  · exact ps.trans pw.symm
  · funext a
    by_cases hq : a=L.history
    · subst a
      exact vs.1.trans vw.1.symm
    by_cases hx : a∈L.half
    · exact (signedRegValue_eq_iff _ _ _).mp (vs.2.1.trans vw.2.1.symm) a hx
    by_cases hy : a∈L.b
    · exact (signedRegValue_eq_iff _ _ _).mp (vs.2.2.1.trans vw.2.2.1.symm) a hy
    by_cases hc : a∈L.carry
    · exact (regValue_eq_iff _ _ _).mp (vs.2.2.2.trans vw.2.2.2.symm) a hc
    have hsframe := (narrowSignedRecord_frame (narrowSkywalkRecordLayout L n) n hw s m₁ a)
    have hnot : a∉(narrowSkywalkRecordLayout L n).wires := by
      simp only [NarrowSignedRecordLayout.wires,vv.1,vv.2.1,vv.2.2,
        List.mem_cons,List.mem_append]
      tauto
    have hwframe := signedRecord_frame L.ah (L.b0::L.bMid) L.ext L.bSign L.history
      L.carry hl.1 hl.2 s m₂ a
    exact (hsframe hnot).1.trans ((hwframe (by
      change a∉L.history::(L.half++L.b++L.carry)
      simp only [List.mem_cons,List.mem_append]
      tauto)).1.symm)

/-- The unchanged route/half prefix presents bounded H/O to the narrow adder. -/
theorem narrowSkywalkTick_eq (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) (A B : Int) (G : Bool)
    (hp : (A+B)%2=1)
    (ha0 : -((2^(n-1):Nat):Int) ≤ (SkywalkRails.route A B).1/2)
    (ha1 : (SkywalkRails.route A B).1/2 < ((2^(n-1):Nat):Int))
    (hb0 : -((2^(n-1):Nat):Int) ≤ (SkywalkRails.route A B).2)
    (hb1 : (SkywalkRails.route A B).2 < ((2^(n-1):Nat):Int))
    (s : State) (m : List Bool) (hin : SkywalkIntegerInput L A B G s.basis) :
    run (narrowSkywalkTick L n) m s=run (skywalkIntegerTick L) m s := by
  let E := (SkywalkRails.route A B).1
  let O := (SkywalkRails.route A B).2
  let H := E/2
  let t := run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s
  let u := run (skywalkSignedHalf L.aSign L.ext) m t
  have he : E%2=0 := SkywalkRails.route_even A B hp
  obtain ⟨_,hE,hO,_⟩ := route_int_values_NarrowSkywalkTick L hv A B hp s m hin.1 hin.2.1 hin.2.2.2.1
  change signedRegValue (L.ext::(L.aMid++[L.aSign])) t.basis=E at hE
  have tq : t.basis L.history=false :=
    (route_aux_frame_NarrowSkywalkTick L hv s m L.history (by simp)).trans hin.2.2.2.2.1
  have tk : regValue L.carry t.basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) hin.2.2.2.2.2
    intro q hq
    exact route_aux_frame_NarrowSkywalkTick L hv s m q (by simp [hq])
  have uH : signedRegValue L.half u.basis=H := by
    have hh := skywalkSignedHalf_int L.ext L.aSign L.aMid (ext_sign_ne_NarrowSkywalkTick L hv)
      (ext_outside_high_NarrowSkywalkTick L hv) t m (by rw [hE]; exact he)
    change signedRegValue L.half u.basis=
      signedRegValue (L.ext::(L.aMid++[L.aSign])) t.basis/2 at hh
    rw [hE] at hh
    exact hh
  have uO : signedRegValue L.b u.basis=O := by
    apply Eq.trans ((signedRegValue_eq_iff _ _ _).mpr ?_) hO
    intro q hq
    exact half_aux_frame_NarrowSkywalkTick L hv t m q (by simp [hq])
  have uq : u.basis L.history=false :=
    (half_aux_frame_NarrowSkywalkTick L hv t m L.history (by simp)).trans tq
  have uk : regValue L.carry u.basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) tk
    intro q hq
    exact half_aux_frame_NarrowSkywalkTick L hv t m q (by simp [hq])
  have hr := narrowSkywalkRecord_eq L hv n hn hle H O ha0 ha1 hb0 hb1 u m m ⟨uq,uH,uO,uk⟩
  rw [tick_run_NarrowSkywalkTick L hv n s m,hr]
  have hmR := (skywalkRoute_counts L.a0 L.b0 L.ah L.bh
    (L.high_lengths hv) (L.route_nodup hv)).2
  have hmH := (skywalkSignedHalf_counts L.aSign L.ext).2
  simp only [skywalkIntegerTick,List.append_assoc]
  rw [prefix_no_measure_NarrowSkywalkTick _ _ hmR,prefix_no_measure_NarrowSkywalkTick _ _ hmH,
    suffix_no_measure_NarrowSkywalkTick _ _ (by rfl : measurementCount [.CX L.previous L.a0]=0)]

/-- Same public mathematical output and arbitrary-record phase as the accepted
wide tick, with explicit post-half signed fit assumptions. -/
theorem narrowSkywalkTick_spec (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) (A B : Int) (G : Bool)
    (hp : (A+B)%2=1)
    (ha0 : -((2^(n-1):Nat):Int) ≤ (SkywalkRails.route A B).1/2)
    (ha1 : (SkywalkRails.route A B).1/2 < ((2^(n-1):Nat):Int))
    (hb0 : -((2^(n-1):Nat):Int) ≤ (SkywalkRails.route A B).2)
    (hb1 : (SkywalkRails.route A B).2 < ((2^(n-1):Nat):Int)) :
    Triple (SkywalkIntegerInput L A B G) (narrowSkywalkTick L n)
      (SkywalkIntegerOutput L A B G) := by
  intro s m hin
  rw [narrowSkywalkTick_eq L hv n hn hle A B G hp ha0 ha1 hb0 hb1 s m hin]
  exact skywalkIntegerTick_spec L hv A B G hp s m hin

/-- The actual narrow adder stream has n-1 T/M; the route remains full width. -/
theorem narrowSkywalkTick_counts (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) :
    toffoliCount (narrowSkywalkTick L n)=L.ah.length+(n-1) ∧
    measurementCount (narrowSkywalkTick L n)=n-1 ∧
    toffoliCount (narrowSkywalkUntick L n)=L.ah.length+(n-1) ∧
    measurementCount (narrowSkywalkUntick L n)=n-1 := by
  have hl := L.high_lengths hv
  have hr := skywalkRoute_counts L.a0 L.b0 L.ah L.bh hl (L.route_nodup hv)
  have hnd : (L.a0::(L.ah++L.bh)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have hh := List.nodup_iff_count.mp (L.route_nodup hv) q
    simp only [List.count_cons] at hh ⊢
    omega
  have hs := swapRegisters_resources L.a0 L.ah L.bh hl hnd
  have ha := narrowSignedRecord_counts (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle)
  have hh := skywalkSignedHalf_counts L.aSign L.ext
  simp only [narrowSkywalkTick,narrowSkywalkUntick,toffoliCount_append,measurementCount_append,
    hr.1,hr.2,hs.1,hs.2.1,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hh.1,hh.2,
    toffoliCount,measurementCount]
  omega
theorem narrowSkywalkTick_wires_subset (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) :
    wires (narrowSkywalkTick L n)⊆L.wires.toFinset ∧
    wires (narrowSkywalkUntick L n)⊆L.wires.toFinset := by
  have hl := L.high_lengths hv
  have hroute : wires (skywalkRoute L.a0 L.b0 L.ah L.bh)⊆L.wires.toFinset := by
    intro q hq
    have h := skywalkRoute_wires_subset L.a0 L.b0 L.ah L.bh hl hq
    simp only [SkywalkIntegerLayout.wires,List.mem_toFinset,List.mem_cons,List.mem_append] at h ⊢
    tauto
  have hswap : wires (swapRegisters L.a0 L.ah L.bh)⊆L.wires.toFinset := by
    intro q hq
    have h := swapRegisters_wires L.a0 L.ah L.bh hl hq
    simp only [SkywalkIntegerLayout.wires,List.mem_toFinset,List.mem_cons,List.mem_append] at h ⊢
    tauto
  have hhalf : wires (skywalkSignedHalf L.aSign L.ext)⊆L.wires.toFinset := by
    rw [skywalkSignedHalf_wires]
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · simp [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah]
    · simp [SkywalkIntegerLayout.wires]
  have hword := narrowSignedRecord_support (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle)
  have vv := narrowSkywalkRecord_views L hv n hn hle
  have hsigned :
      wires (narrowSignedRecord (narrowSkywalkRecordLayout L n) n) ⊆
        (L.history::(L.half++L.b++L.carry)).toFinset ∧
      wires (narrowSignedUnrecord (narrowSkywalkRecordLayout L n) n) ⊆
        (L.history::(L.half++L.b++L.carry)).toFinset := by
    simpa only [NarrowSignedRecordLayout.wires,vv.1,vv.2.1,vv.2.2,
      ] using hword
  have hown : (L.history::(L.half++L.b++L.carry)).toFinset⊆L.wires.toFinset := by
    intro q hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.half,SkywalkIntegerLayout.b,
      List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
    tauto
  have hrecord : wires (narrowSignedRecord (narrowSkywalkRecordLayout L n) n)⊆L.wires.toFinset := by
    exact hsigned.1.trans hown
  have hunrecord : wires (narrowSignedUnrecord (narrowSkywalkRecordLayout L n) n)⊆L.wires.toFinset := by
    exact hsigned.2.trans hown
  have hprevious : wires [.CX L.previous L.a0]⊆L.wires.toFinset := by
    simp [SkywalkIntegerLayout.wires,wires,Instr.wires]
  have hlow : wires [.CX L.a0 L.b0]⊆L.wires.toFinset := by
    intro q hq
    simp only [wires,Instr.wires,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.notMem_empty,or_false] at hq
    simp only [SkywalkIntegerLayout.wires,List.mem_toFinset,List.mem_cons,List.mem_append]
    tauto
  simp only [narrowSkywalkTick,narrowSkywalkUntick,wires_append,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨hroute,hhalf⟩,hrecord⟩,hprevious⟩,
    ⟨⟨⟨⟨hprevious,hunrecord⟩,hhalf⟩,hlow⟩,hswap⟩⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/NarrowSkywalkLoopCore.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512

namespace ECDSAAdd.Arithmetic

/-- Exact universal retained arithmetic width; all512 ticks remain present. -/
def narrowSkywalkWidth (i : Nat) : Nat := min 258 (513-i)

theorem narrowSkywalkWidth_bounds (i : Nat) (hi : i<512) :
    2≤narrowSkywalkWidth i ∧ narrowSkywalkWidth i≤258 ∧
    narrowSkywalkWidth i-1=min 257 (512-i) := by
  unfold narrowSkywalkWidth
  omega

/-- Derived from the complete coprime logical trajectory, not a sampled
profile. The strict signed operands are O and E/2 after the full-width route. -/
theorem narrowSkywalk_iter_fit (x p i : Nat) (hp0 : 0<p) (hx0 : 0<x)
    (hpo : p%2=1) (hp : p<2^256) (hx : x<p) (hc : x.Coprime p) (hi : i<512) :
    let r := SkywalkTrace.next^[i] (SkywalkRails.encode false false (x:Int) (p:Int))
    let n := narrowSkywalkWidth i
    (r.a+r.b)%2=1 ∧
    -((2^(n-1):Nat):Int) ≤ (SkywalkRails.route r.a r.b).1/2 ∧
    (SkywalkRails.route r.a r.b).1/2 < ((2^(n-1):Nat):Int) ∧
    -((2^(n-1):Nat):Int) ≤ (SkywalkRails.route r.a r.b).2 ∧
    (SkywalkRails.route r.a r.b).2 < ((2^(n-1):Nat):Int) := by
  dsimp only
  let z := SkywalkNat.step^[i] (SkywalkNat.init x p)
  let k := min 257 (512-i)
  have hk : 0<k := by dsimp only [k]; omega
  have hn := (narrowSkywalkWidth_bounds i hi).2.2
  have hsum : z.u+z.v≤2^k := by
    by_cases he : 257≤512-i
    · have hk' : k=257 := by dsimp only [k]; omega
      rw [hk']
      exact Nat.le_of_lt (SkywalkNat.iter_sum_initial_width p x 256 i hp hx)
    · have hk' : k=512-i := by dsimp only [k]; omega
      rw [hk']
      exact SkywalkNat.iter_sum_product_width p x 256 i hp0 hx0 hpo hp hx hc (by omega)
  obtain ⟨G,S,he⟩ := SkywalkTrace.iter_encoded i false false (SkywalkNat.init x p) hp0 hpo
  simp only [SkywalkNat.init] at he
  rw [he]
  have hvalid := SkywalkNat.iter_valid i (SkywalkNat.init x p) hp0 hpo
  have hpar := SkywalkRails.encode_odd_sum G S (z.u:Int) (z.v:Int) (by
    have hodd := hvalid.2.1
    exact_mod_cast hodd)
  have hb := SkywalkRails.encode_abs_sum_bound G S z.u z.v (2^k) hsum
  have hr := SkywalkRails.route_half_width _ _ k hk hpar hb.1 hb.2
  have hpw : (2^k:Nat)=2^(k-1)*2 := by
    calc
      2^k=2^((k-1)+1) := by congr 1; omega
      _=2^(k-1)*2 := pow_succ 2 (k-1)
  have hpw' : ((2^k:Nat):Int)=((2^(k-1):Nat):Int)*2 := by
    exact_mod_cast hpw
  have hpositive : 0<((2^(k-1):Nat):Int) := by positivity
  have hH := abs_le.mp hr.2
  have hO := abs_lt.mp hr.1
  rw [hn]
  change ((SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a+
    (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b)%2=1 ∧
    -((2^k:Nat):Int)≤(SkywalkRails.route (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a
      (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b).1/2 ∧
    (SkywalkRails.route (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a
      (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b).1/2<((2^k:Nat):Int) ∧
    -((2^k:Nat):Int)≤(SkywalkRails.route (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a
      (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b).2 ∧
    (SkywalkRails.route (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a
      (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b).2<((2^k:Nat):Int)
  exact ⟨hpar,by omega,by omega,by omega,hO.2⟩


attribute [local irreducible] narrowSkywalkTick narrowSkywalkUntick
attribute [local irreducible] run
attribute [local irreducible] SkywalkTrace.next Nat.iterate

section LoopSpec
attribute [local irreducible] SkywalkIntegerStage


end LoopSpec





end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/NarrowSkywalkRouteTick.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512

namespace ECDSAAdd.Arithmetic

/-- One extra signed input bit protects the inclusive pre-half product cap. -/
def narrowSkywalkRouteWidth (i : Nat) : Nat := min 258 (514-i)

theorem narrowSkywalkRouteWidth_bounds (i : Nat) (hi : i<512) :
    3≤narrowSkywalkRouteWidth i ∧ narrowSkywalkRouteWidth i≤258 ∧
    narrowSkywalkRouteWidth i-1=min 257 (513-i) := by
  unfold narrowSkywalkRouteWidth
  omega

/-- Complete universal input fit for the route. Early states use the strict
initial sum; late states double the inclusive product/sum cap. -/
theorem narrowSkywalkRoute_iter_fit (x p i : Nat) (hp0 : 0<p) (hx0 : 0<x)
    (hpo : p%2=1) (hp : p<2^256) (hx : x<p) (hc : x.Coprime p) (hi : i<512) :
    let r := SkywalkTrace.next^[i] (SkywalkRails.encode false false (x:Int) (p:Int))
    let n := narrowSkywalkRouteWidth i;
    -((2^(n-1):Nat):Int)≤r.a ∧ r.a<((2^(n-1):Nat):Int) ∧
    -((2^(n-1):Nat):Int)≤r.b ∧ r.b<((2^(n-1):Nat):Int) := by
  dsimp only
  let z := SkywalkNat.step^[i] (SkywalkNat.init x p)
  obtain ⟨G,S,he⟩ := SkywalkTrace.iter_encoded i false false (SkywalkNat.init x p) hp0 hpo
  simp only [SkywalkNat.init] at he
  rw [he]
  have hb := SkywalkRails.encode_abs_sum_bound G S z.u z.v (z.u+z.v) (Nat.le_refl _)
  have hsum : z.u+z.v<2^(narrowSkywalkRouteWidth i-1) := by
    by_cases hi0 : i≤256
    · have hn : narrowSkywalkRouteWidth i=258 := by unfold narrowSkywalkRouteWidth; omega
      rw [hn]
      exact SkywalkNat.iter_sum_initial_width p x 256 i hp hx
    · have hn : narrowSkywalkRouteWidth i-1=(512-i)+1 := by unfold narrowSkywalkRouteWidth; omega
      rw [hn,pow_succ]
      have hc := SkywalkNat.iter_sum_product_width p x 256 i hp0 hx0 hpo hp hx hc (by omega)
      change z.u+z.v≤2^(512-i) at hc
      have hpos : 0<2^(512-i) := by positivity
      omega
  have hsum' : ((z.u+z.v:Nat):Int)<((2^(narrowSkywalkRouteWidth i-1):Nat):Int) := by
    exact_mod_cast hsum
  have ha := abs_le.mp hb.1
  have hb' := abs_le.mp hb.2
  change -((2^(narrowSkywalkRouteWidth i-1):Nat):Int)≤(SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a ∧
    (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).a<((2^(narrowSkywalkRouteWidth i-1):Nat):Int) ∧
    -((2^(narrowSkywalkRouteWidth i-1):Nat):Int)≤(SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b ∧
    (SkywalkRails.encode G S (z.u:Int) (z.v:Int)).b<((2^(narrowSkywalkRouteWidth i-1):Nat):Int)
  exact ⟨by omega,by omega,by omega,by omega⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkTerminal.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- A terminal signed trajectory has rails (0,1) or (1,0), with orientation
stored separately. Clear both low bits so the entire rail workspace can be
borrowed during field replay. The same Clifford program restores the rails. -/
def skywalkTerminalClear (g a b : Wire) : Program := [.CX g a,.X a,.CX g b]

theorem skywalkTerminalClear_correct (g a b : Wire) (hn : [g,a,b].Nodup)
    (s : State) (m : List Bool) :
    (run (skywalkTerminalClear g a b) m s).phase=s.phase ∧
    (∀ q, q≠a → q≠b → (run (skywalkTerminalClear g a b) m s).basis q=s.basis q) ∧
    (run (skywalkTerminalClear g a b) m s).basis a=(!(s.basis a ^^ s.basis g)) ∧
    (run (skywalkTerminalClear g a b) m s).basis b=(s.basis b ^^ s.basis g) := by
  have hd : g≠a ∧ g≠b ∧ a≠b := by simpa [and_assoc] using hn
  refine ⟨rfl,?_,?_,?_⟩
  · intro q hqa hqb
    simp [skywalkTerminalClear,run,writeBit,hqa,hqb]
  · simp [skywalkTerminalClear,run,writeBit,hd.1,hd.2.2]
  · simp [skywalkTerminalClear,run,writeBit,hd.1,Ne.symm hd.2.2]

theorem skywalkTerminalClear_wires (g a b : Wire) :
    wires (skywalkTerminalClear g a b)=[g,a,b].toFinset := by
  ext q
  simp [skywalkTerminalClear,wires,Instr.wires]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/SkywalkArithmeticCore.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 200000

namespace ECDSAAdd.Arithmetic
open Secp256k1

/-- The original public divisor and numerator ports, each exactly 256 bits. -/
def skywalkArithmeticDivisor (w : Nat → Wire) := wireBlock w 770 256
def skywalkArithmeticNumerator (w : Nat → Wire) := wireBlock w 2056 256

def SkywalkArithmeticInput (w : Nat → Wire) (x y : Nat) (s : BasisState) : Prop :=
  regValue (skywalkArithmeticDivisor w) s=x ∧
  regValue (skywalkArithmeticNumerator w) s=y ∧
  ∀ q∈skywalkSharedWires w,q∉skywalkArithmeticDivisor w →
    q∉skywalkArithmeticNumerator w → s q=false

attribute [local irreducible] skywalkSeed skywalkUnseed
attribute [local irreducible] run

attribute [local irreducible] SkywalkTrace.next Nat.iterate
























end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MappedSources.lean
noncomputable section

set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic

/-- An optional external control; an absent control enables the literal. -/
def mappedEnabled (c : Option Wire) (s : BasisState) : Bool := (c.map s).getD true

def mappedConstantBit (c : Option Wire) (b : Bool) : MappedBit :=
  if b then {wire:=c,flip:=c.isNone} else {wire:=none,flip:=false}

def mappedConstant : Option Wire → Nat → Nat → List MappedBit
  | _,0,_ => []
  | c,n+1,k => mappedConstantBit c (decide (k%2=1))::mappedConstant c n (k/2)

def mappedRead (xs : List Wire) (flip : Bool := false) : List MappedBit :=
  xs.map (fun q => {wire:=some q,flip:=flip})

theorem mappedConstantBit_value (c : Option Wire) (b : Bool) (s : BasisState) :
    (mappedConstantBit c b).value s=if b then mappedEnabled c s else false := by
  cases c <;> cases b <;> simp [mappedConstantBit,MappedBit.value,mappedEnabled]

theorem mappedConstant_length (c : Option Wire) (n k : Nat) :
    (mappedConstant c n k).length=n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [mappedConstant,ih]

theorem mappedConstant_value (c : Option Wire) (n k : Nat) (s : BasisState)
    (hk : k<2^n) :
    mappedValue (mappedConstant c n k) s=if mappedEnabled c s then k else 0 := by
  induction n generalizing k with
  | zero =>
    have h : k=0 := by simpa using hk
    simp [mappedConstant,mappedValue,h]
  | succ n ih =>
    have hd : k/2<2^n := by rw [Nat.pow_succ] at hk; omega
    rw [mappedConstant,mappedValue,mappedConstantBit_value,ih _ hd]
    have split := Nat.mod_add_div k 2
    have small := Nat.mod_lt k (by decide : 0<2)
    cases he : mappedEnabled c s <;> by_cases odd : k%2=1 <;>
      simp [he,odd] <;> omega

theorem mappedConstant_wires (c : Option Wire) (n k : Nat) :
    ∀q∈mappedWires (mappedConstant c n k),q∈c := by
  induction n generalizing k with
  | zero => simp [mappedConstant,mappedWires]
  | succ n ih =>
    intro q hq
    simp only [mappedConstant,mappedWires,List.flatMap_cons,List.mem_append] at hq
    rcases hq with head|tail
    · by_cases odd : k%2=1
      · simpa [mappedConstantBit,odd] using head
      · simp [mappedConstantBit,odd] at head
    · exact ih _ q tail

theorem mappedRead_value (xs : List Wire) (s : BasisState) :
    mappedValue (mappedRead xs false) s=regValue xs s := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp [mappedRead,mappedValue,MappedBit.value,regValue,ih,Bool.toNat,Bool.cond_eq_ite]
    simpa [mappedRead,regValue] using ih

theorem mappedRead_wires (xs : List Wire) (flip : Bool) :
    mappedWires (mappedRead xs flip)=xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih => simpa [mappedRead,mappedWires] using congrArg (List.cons q) ih

theorem mappedValue_append (xs ys : List MappedBit) (s : BasisState) :
    mappedValue (xs++ys) s=mappedValue xs s+2^xs.length*mappedValue ys s := by
  induction xs with
  | nil => simp [mappedValue]
  | cons x xs ih => simp [mappedValue,ih,Nat.pow_succ]; ring

theorem mappedRead_length (xs : List Wire) (flip : Bool) :
    (mappedRead xs flip).length=xs.length := by simp [mappedRead]

def mappedConstAdd (c : Option Wire) (ys carry : List Wire) (cin : Wire) (k : Nat) : Program :=
  mappedAdd (mappedConstant c ys.length k) ys carry cin

theorem mappedConstAdd_counts (c : Option Wire) (ys carry : List Wire) (cin : Wire) (k : Nat)
    (hc : carry.length+1=ys.length) :
    toffoliCount (mappedConstAdd c ys carry cin k)=ys.length-1 ∧
    measurementCount (mappedConstAdd c ys carry cin k)=ys.length-1 :=
  mappedAdd_counts _ _ _ _ (mappedConstant_length _ _ _) hc

theorem mappedConstAdd_correct (c : Option Wire) (ys carry : List Wire) (cin : Wire) (k : Nat)
    (hn : (cin::(ys++carry)).Nodup) (ha : ∀q∈c,q∉cin::(ys++carry))
    (hc : carry.length+1=ys.length) (hk : k<2^ys.length)
    (s : State) (m : List Bool) (hclean : ∀q∈carry,s.basis q=false) :
    (run (mappedConstAdd c ys carry cin k) m s).phase=s.phase ∧
    (∀q,q∉ys → (run (mappedConstAdd c ys carry cin k) m s).basis q=s.basis q) ∧
    regValue ys (run (mappedConstAdd c ys carry cin k) m s).basis=
      ((if mappedEnabled c s.basis then k else 0)+regValue ys s.basis+(s.basis cin).toNat)%2^ys.length := by
  obtain ⟨hp,he,hv⟩ := mappedAdd_correct (mappedConstant c ys.length k) ys carry cin hn
    (fun q hq => ha q (mappedConstant_wires _ _ _ q hq)) (mappedConstant_length _ _ _) hc s m hclean
  exact ⟨hp,he,by simpa [mappedConstant_value _ _ _ _ hk] using hv⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Framework/RecordedSyntax.lean
noncomputable section

namespace ECDSAAdd

/-- Deferred corrections refer to a previously consumed measurement ordinal.
They read the classical tape and act only on their declared quantum wires. -/
inductive RecordedInstr where
  | gate (instruction : Instr)
  | phaseFromRecord (measurementOrdinal : Nat) (corrections : List Correction)
  deriving DecidableEq, Repr

end ECDSAAdd
end

-- source: ECDSAAdd/Framework/RecordedQuantum.lean
noncomputable section

/-! Finite coherent semantics with persistent measurement records.
The typed Circuit carries input/output record counts. Its program erasure is
well formed and bounded to n data wires. Every constructor has a concrete
isometry; kernel computes interpreter-derived primitive amplitudes and sums
intermediate configurations for sequencing. Every bounded well-formed stream of physical instructions has such a typing.
A closed full-tape runWithTape formula and a RecordedAgreement-to-budget
corollary are separate obligations.
-/

namespace ECDSAAdd.RecordedQuantum









namespace Circuit

end Circuit
/-- Ordinary gates have no target/control alias. Measurements are admitted. -/
def PhysicalInstr : RecordedInstr → Prop
  | .gate (.measureX _ _ _) => True
  | .gate i => ProperGate i
  | .phaseFromRecord _ _ => True




end ECDSAAdd.RecordedQuantum
end

-- source: ECDSAAdd/Arithmetic/MeasuredArithmeticPhysical.lean
noncomputable section

namespace ECDSAAdd.Arithmetic
open RecordedQuantum

def GatePhysical (p : Program) : Prop := ∀ i ∈ p, PhysicalInstr (.gate i)

@[simp] theorem gatePhysical_append (p q : Program) :
    GatePhysical (p++q) ↔ GatePhysical p ∧ GatePhysical q := by
  simp only [GatePhysical,List.mem_append,or_imp,forall_and]

theorem copyRegister_physical (control : Option Wire) (src dst : List Wire)
    (hnd : (src++dst).Nodup) (hc : ∀ c ∈ control, c ∉ dst) :
    GatePhysical (copyRegister control src dst) := by
  induction src generalizing dst with
  | nil => simp [copyRegister,GatePhysical]
  | cons a src ih =>
    cases dst with
    | nil => simp [copyRegister,GatePhysical]
    | cons b dst =>
      have hab : a ≠ b := by
        intro e; subst b
        have h := List.nodup_iff_count.mp hnd a
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
        omega
      have ht : (src++dst).Nodup := by
        apply List.nodup_iff_count.mpr; intro q
        have h := List.nodup_iff_count.mp hnd q
        simp only [List.count_cons,List.count_append] at h ⊢; omega
      rw [copyRegister,gatePhysical_append]
      constructor
      · cases control with
        | none => simpa [GatePhysical,copyGate,PhysicalInstr,ProperGate] using hab
        | some c =>
          have hcb : c ≠ b := fun e => hc c rfl (by simp [e])
          simpa [GatePhysical,copyGate,PhysicalInstr,ProperGate] using And.intro hcb hab
      · exact ih dst ht (fun c hm hh => hc c hm (List.mem_cons_of_mem _ hh))

theorem majority_physical (a b cin carry : Wire) (hn : [a,b,cin,carry].Nodup) :
    GatePhysical (majority a b cin carry) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  simp_all [GatePhysical,majority,PhysicalInstr,ProperGate]

theorem eraseCarry_physical (a b cin carry : Wire) : GatePhysical (eraseCarry a b cin carry) := by
  simp [GatePhysical,eraseCarry,PhysicalInstr]

theorem addInPlace_physical (x y carry : List Wire) (cin : Wire)
    (hn : (cin :: x ++ y ++ carry).Nodup) : GatePhysical (addInPlace x y carry cin) := by
  induction x generalizing y carry cin with
  | nil => simp [addInPlace,GatePhysical]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases y with
      | nil => simp [addInPlace,GatePhysical]
      | cons b ys =>
        cases ys with
        | cons b' ys => simp [addInPlace,GatePhysical]
        | nil =>
          have hab : a ≠ b := by
            intro e; subst b
            have h := List.nodup_iff_count.mp hn a
            simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h
            omega
          have hcb : cin ≠ b := by
            intro e; subst cin
            have h := List.nodup_iff_count.mp hn b
            simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h
            omega
          simp [addInPlace,GatePhysical,PhysicalInstr,ProperGate,hab,hcb]
    | cons a' xs =>
      cases y with
      | nil => simp [addInPlace,GatePhysical]
      | cons b ys =>
        cases ys with
        | nil => simp [addInPlace,GatePhysical]
        | cons b' ys =>
          cases carry with
          | nil => simp [addInPlace,GatePhysical]
          | cons k ks =>
            have hs : [a,b,cin,k].Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢; omega
            have ht : (k :: (a'::xs) ++ (b'::ys) ++ ks).Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append] at h ⊢; omega
            have htail := ih (b'::ys) ks k ht
            rw [addInPlace]
            simp only [gatePhysical_append]
            refine ⟨⟨⟨majority_physical _ _ _ _ hs,htail⟩,eraseCarry_physical _ _ _ _⟩,?_⟩
            simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
              not_or,not_false_eq_true,and_true] at hs
            have hcb : cin ≠ b := Ne.symm hs.2.1.1
            simp [GatePhysical,PhysicalInstr,ProperGate,hs.1.1,hcb]

theorem notRegister_physical (r : List Wire) : GatePhysical (notRegister r) := by
  simp [GatePhysical,notRegister,PhysicalInstr,ProperGate]

theorem subInPlace_physical (x y carry : List Wire) (cin : Wire)
    (hn : (cin :: x ++ y ++ carry).Nodup) : GatePhysical (subInPlace x y carry cin) := by
  simp only [subInPlace,gatePhysical_append]
  exact ⟨⟨notRegister_physical _,addInPlace_physical _ _ _ _ hn⟩,notRegister_physical _⟩

theorem swapRegisters_physical (c : Wire) (a b : List Wire)
    (hn : (c :: a ++ b).Nodup) : GatePhysical (swapRegisters c a b) := by
  have nd := List.nodup_cons.mp hn
  have ba : (b++a).Nodup := List.nodup_append_comm.mpr nd.2
  have back := copyRegister_physical none b a ba (by simp)
  have mid := copyRegister_physical (some c) a b nd.2
    (by intro q hq h; cases hq; exact nd.1 (List.mem_append_right _ h))
  simp only [swapRegisters,gatePhysical_append]
  exact ⟨⟨back,mid⟩,back⟩


theorem maskedConstant_physical (c : Wire) (r : List Wire) (k : Nat) (hc : c ∉ r) :
    GatePhysical (maskedConstant c r k) := by
  induction r generalizing k with
  | nil => simp [maskedConstant,GatePhysical]
  | cons a r ih =>
    have ha : c ≠ a := fun e => hc (by simp [e])
    have hr : c ∉ r := fun h => hc (List.mem_cons_of_mem _ h)
    rw [maskedConstant,gatePhysical_append]
    refine ⟨?_,ih _ hr⟩
    split <;> simp [GatePhysical,PhysicalInstr,ProperGate,ha]

theorem swapBits_physical (a b : Wire) (h : a ≠ b) : GatePhysical (swapBits a b) := by
  simp [GatePhysical,swapBits,PhysicalInstr,ProperGate,h,Ne.symm h]

theorem rotate_physical (r : List Wire) (hn : r.Nodup) :
    GatePhysical (rotateRight r) ∧ GatePhysical (rotateLeft r) := by
  induction r with
  | nil => simp [rotateRight,rotateLeft,GatePhysical]
  | cons a r ih =>
    cases r with
    | nil => simp [rotateRight,rotateLeft,GatePhysical]
    | cons b r =>
      have ht := ih hn.tail
      have hab : a ≠ b := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
      simp only [rotateRight,rotateLeft,gatePhysical_append]
      exact ⟨⟨swapBits_physical _ _ hab,ht.1⟩,⟨ht.2,swapBits_physical _ _ hab⟩⟩


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MeasuredCanonicalMod.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

/-- The exact canonical add core reuses one carry bank. Its source is already
canonical; normalization and source copy/unload are separate streamed steps. -/
structure MeasuredCanonicalModLayout where
  src : List Wire
  out : List Wire
  carry : List Wire
  high : Wire
  cin : Wire
  flag : Wire

namespace MeasuredCanonicalModLayout

def extended (L : MeasuredCanonicalModLayout) : List Wire := L.out++[L.high]
def wires (L : MeasuredCanonicalModLayout) : List Wire :=
  L.src++L.out++L.carry++[L.high,L.cin,L.flag]

structure Widths (L : MeasuredCanonicalModLayout) (n : Nat) : Prop where
  src : L.src.length=n
  out : L.out.length=n
  carry : L.carry.length=n

def sum (L : MeasuredCanonicalModLayout) : Program :=
  mappedAdd (mappedRead L.src false++[({wire:=none,flip:=false} : MappedBit)])
    L.extended L.carry L.cin

end MeasuredCanonicalModLayout
end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MappedArithmeticPhysical.lean
noncomputable section
namespace ECDSAAdd.Arithmetic
open RecordedQuantum

theorem borrowMajority_physical (x y cin target : Wire) (hn : [x,y,cin,target].Nodup) :
    GatePhysical (borrowMajority x y cin target) := by
  simp only [borrowMajority,gatePhysical_append]
  exact ⟨⟨by simp [GatePhysical,PhysicalInstr,ProperGate],majority_physical x y cin target hn⟩,
    by simp [GatePhysical,PhysicalInstr,ProperGate]⟩

theorem eraseBorrow_physical (x y cin target : Wire) :
    GatePhysical (eraseBorrow x y cin target) := by
  simp [eraseBorrow,GatePhysical,eraseCarry,PhysicalInstr,ProperGate]

theorem mappedMajority_physical (b : MappedBit) (y cin target : Wire)
    (hn : [y,cin,target].Nodup) (ha : ∀ q ∈ b.wire, q ∉ [y,cin,target]) :
    GatePhysical (mappedMajority b y cin target) := by
  cases hw : b.wire with
  | none =>
    cases hf : b.flip <;>
      simp_all [mappedMajority,GatePhysical,PhysicalInstr,ProperGate,List.nodup_cons]
  | some a =>
    have h4 : [a,y,cin,target].Nodup := List.nodup_cons.mpr ⟨ha a (by simp [hw]),hn⟩
    cases hf : b.flip
    · simpa [mappedMajority,hw,hf] using majority_physical a y cin target h4
    · simpa [mappedMajority,hw,hf] using borrowMajority_physical a y cin target h4

theorem mappedEraseCarry_physical (b : MappedBit) (y cin target : Wire) :
    GatePhysical (mappedEraseCarry b y cin target) := by
  cases hw : b.wire with
  | none => simp [mappedEraseCarry,hw,GatePhysical,PhysicalInstr]
  | some a =>
    cases hf : b.flip
    · simpa [mappedEraseCarry,hw,hf] using eraseCarry_physical a y cin target
    · simpa [mappedEraseCarry,hw,hf] using eraseBorrow_physical a y cin target

theorem mappedSum_physical (b : MappedBit) (y cin : Wire)
    (hn : cin ≠ y) (ha : ∀ q ∈ b.wire, q ≠ y) : GatePhysical (mappedSum b y cin) := by
  cases hw : b.wire <;> cases hf : b.flip <;>
    simp_all [mappedSum,GatePhysical,PhysicalInstr,ProperGate]

theorem mappedAdd_physical (bits : List MappedBit) (ys carry : List Wire) (cin : Wire)
    (hn : (cin :: ys ++ carry).Nodup)
    (ha : ∀ b ∈ bits, ∀ q ∈ b.wire, q ∉ cin :: ys ++ carry) :
    GatePhysical (mappedAdd bits ys carry cin) := by
  induction bits generalizing ys carry cin with
  | nil => simp [mappedAdd,GatePhysical]
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases ys with
      | nil => simp [mappedAdd,GatePhysical]
      | cons y rest =>
        cases rest with
        | cons z zs => simp [mappedAdd,GatePhysical]
        | nil =>
          apply mappedSum_physical
          · intro he; subst cin
            exact (List.nodup_cons.mp hn).1 (by simp)
          · intro q hq he; subst q
            exact ha b (by simp) y hq (by simp)
    | cons b' bs =>
      cases ys with
      | nil => simp [mappedAdd,GatePhysical]
      | cons y rest =>
        cases rest with
        | nil => simp [mappedAdd,GatePhysical]
        | cons y' ys =>
          cases carry with
          | nil => simp [mappedAdd,GatePhysical]
          | cons k ks =>
            have hs : [y,cin,k].Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢; omega
            have ht : (k :: (y'::ys) ++ ks).Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append] at h ⊢; omega
            have hb : ∀ q ∈ b.wire, q ∉ [y,cin,k] := by
              intro q hq hmem
              apply ha b (by simp) q hq
              simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at hmem ⊢
              tauto
            have hat : ∀ z ∈ b'::bs, ∀ q ∈ z.wire, q ∉ k :: (y'::ys) ++ ks := by
              intro z hz q hq hm
              apply ha z (by simp [hz]) q hq
              simp only [List.mem_cons,List.mem_append] at hm ⊢
              tauto
            rw [mappedAdd]
            simp only [gatePhysical_append]
            refine ⟨⟨⟨mappedMajority_physical b y cin k hs hb,ih _ _ _ ht hat⟩,
              mappedEraseCarry_physical b y cin k⟩,?_⟩
            apply mappedSum_physical
            · intro he; subst cin
              exact (List.nodup_cons.mp hs).1 (by simp)
            · intro q hq he; subst q; exact hb y hq (by simp)


private theorem mappedConstant_source (c : Option Wire) (n k : Nat) (b : MappedBit)
    (hb : b ∈ mappedConstant c n k) (q : Wire) (hq : q ∈ b.wire) : q ∈ c := by
  induction n generalizing k with
  | zero => simp [mappedConstant] at hb
  | succ n ih =>
    simp only [mappedConstant,List.mem_cons] at hb
    rcases hb with rfl | hb
    · cases h : decide (k%2=1) <;> simp_all [mappedConstantBit]
    · exact ih (k/2) hb

theorem mappedConstAdd_physical (c : Option Wire) (ys carry : List Wire) (cin k : Nat)
    (hn : (cin :: ys ++ carry).Nodup) (hc : ∀ q ∈ c, q ∉ cin :: ys ++ carry) :
    GatePhysical (mappedConstAdd c ys carry cin k) := by
  apply mappedAdd_physical _ _ _ _ hn
  intro b hb q hq
  exact hc q (mappedConstant_source c _ _ b hb q hq)

theorem eraseLtChain_physical (xs ys carry : List Wire) (cin target : Wire)
    (hn : (cin :: xs ++ ys ++ carry).Nodup) :
    GatePhysical (eraseLtChain xs ys carry cin target) := by
  induction xs generalizing ys carry cin with
  | nil => simp [eraseLtChain,GatePhysical]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [eraseLtChain,GatePhysical]
      | cons y rest =>
        cases rest with
        | nil => exact eraseBorrow_physical _ _ _ _
        | cons y' ys => simp [eraseLtChain,GatePhysical]
    | cons x' xs =>
      cases ys with
      | nil => simp [eraseLtChain,GatePhysical]
      | cons y rest =>
        cases rest with
        | nil => simp [eraseLtChain,GatePhysical]
        | cons y' ys =>
          cases carry with
          | nil => simp [eraseLtChain,GatePhysical]
          | cons c cs =>
            have hs : [x,y,cin,c].Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢; omega
            have ht : (c :: (x'::xs) ++ (y'::ys) ++ cs).Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append] at h ⊢; omega
            rw [eraseLtChain]
            simp only [gatePhysical_append]
            exact ⟨⟨borrowMajority_physical _ _ _ _ hs,ih _ _ _ ht⟩,
              eraseBorrow_physical _ _ _ _⟩


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/BalancedFieldInverseArithmetic.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 700000
namespace ECDSAAdd.Arithmetic.BalancedInverse
open Secp256k1

private theorem complement_sub_cin (X Y N C : Nat) (hN : 0<N)
    (hX : X<N) (hY : Y<N) (hC : C≤1) :
    N-1-((X+(N-1-Y)+C)%N)=(Y+N-X-C)%N := by
  by_cases h : X+C≤Y
  · rw [Nat.mod_eq_of_lt (show X+(N-1-Y)+C<N by omega),
      show Y+N-X-C=(Y-X-C)+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show X+(N-1-Y)+C=(X+C-1-Y)+N by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show X+C-1-Y<N by omega),Nat.mod_eq_of_lt (show Y+N-X-C<N by omega)]
    omega

/-- A measured-adder contract lifts through two fresh, measurement-free
complements. The carry-in may be either quantum basis value. -/
theorem complement_sandwich (ys : List Wire) (hn : ys.Nodup) (body : Program)
    (X C : Nat) (s : State) (m : List Bool) (hX : X<2^ys.length) (hC : C≤1)
    (hbody : let u : State := ⟨s.phase,fun q => if q∈ys then !s.basis q else s.basis q⟩
      (run body m u).phase=s.phase ∧
      (∀q,q∉ys → (run body m u).basis q=u.basis q) ∧
      regValue ys (run body m u).basis=(X+(2^ys.length-1-regValue ys s.basis)+C)%2^ys.length) :
    (run (notRegister ys++body++notRegister ys) m s).phase=s.phase ∧
    (∀q,q∉ys → (run (notRegister ys++body++notRegister ys) m s).basis q=s.basis q) ∧
    regValue ys (run (notRegister ys++body++notRegister ys) m s).basis=
      (regValue ys s.basis+2^ys.length-X-C)%2^ys.length := by
  let u : State := ⟨s.phase,fun q => if q∈ys then !s.basis q else s.basis q⟩
  let t := run body m u
  have first (ms : List Bool) : run (notRegister ys) ms s=u := notRegister_correct ys hn s ms
  have value : regValue ys (fun q => if q∈ys then !t.basis q else t.basis q)=
      2^ys.length-1-regValue ys t.basis := by
    rw [regValue_congr ys _ (fun q => !t.basis q) (by intro q hq; simp [hq]),regValue_complement]
  simp only [List.append_assoc,run_append,run_take,(notRegister_counts ys).2,List.drop_zero,first]
  rw [notRegister_correct ys hn]
  refine ⟨hbody.1,?_,?_⟩
  · intro q hq; simp only [hq,if_false]; exact (hbody.2.1 q hq).trans (by simp [hq])
  · rw [value,hbody.2.2]
    exact complement_sub_cin X (regValue ys s.basis) (2^ys.length) C
      (Nat.two_pow_pos _) hX (regValue_lt ys s.basis) hC

/-- The raw subtraction likewise supports its original sign carry-in,
without changing any source/control/workspace wire outside the target. -/
theorem subInPlace_any_correct (xs ys carry : List Wire) (cin : Wire)
    (hn : (cin::(xs++ys++carry)).Nodup) (hl : xs.length=ys.length)
    (hc : carry.length+1=ys.length) (s : State) (m : List Bool)
    (hclean : ∀q∈carry,s.basis q=false) :
    (run (subInPlace xs ys carry cin) m s).phase=s.phase ∧
    (∀q,q∉ys → (run (subInPlace xs ys carry cin) m s).basis q=s.basis q) ∧
    regValue ys (run (subInPlace xs ys carry cin) m s).basis=
      (regValue ys s.basis+2^ys.length-regValue xs s.basis-(s.basis cin).toNat)%2^ys.length := by
  have words := List.nodup_cons.mp hn
  have split := List.nodup_append'.mp (show (xs++(ys++carry)).Nodup from by simpa only [List.append_assoc] using words.2)
  have nd := List.nodup_append'.mp split.2.1
  let u : State := ⟨s.phase,fun q => if q∈ys then !s.basis q else s.basis q⟩
  have ci : cin∉ys := fun h => words.1 (by simp [h])
  have clean : ∀q∈carry,u.basis q=false := by
    intro q hq; have away : q∉ys := fun h => List.disjoint_left.mp nd.2.2 h hq
    simp only [show u.basis q=s.basis q from by simp [u,away],hclean q hq]
  have source : regValue xs u.basis=regValue xs s.basis :=
    regValue_congr _ _ _ (fun q hq => by simp [u,show q∉ys from fun h => List.disjoint_left.mp split.2.2 hq (by simp [h])])
  have input : regValue ys u.basis=2^ys.length-1-regValue ys s.basis := by
    rw [regValue_congr ys _ (fun q => !s.basis q) (by intro q hq; simp [u,hq]),regValue_complement]
  have add := addInPlace_correct xs ys carry cin hn hl hc u m clean
  apply complement_sandwich ys nd.1 (addInPlace xs ys carry cin)
    (regValue xs s.basis) (s.basis cin).toNat s m
    (by simpa only [hl] using regValue_lt xs s.basis) (by cases s.basis cin <;> decide)
  simpa only [source,input,show u.basis cin=s.basis cin from by simp [u,ci]] using add

end ECDSAAdd.Arithmetic.BalancedInverse
end

-- source: ECDSAAdd/Arithmetic/MixedTranscriptFieldCell.lean
noncomputable section
namespace ECDSAAdd.Arithmetic
open Secp256k1

/-- All transcript wires are external to the canonical field layout. Only
the two effective flags must also avoid the retained kernel's borrowed sites. -/
structure MixedTranscriptFieldLayout (w : Nat → Wire) (b g swap effG effS : Wire) : Prop where
  shared : (skywalkSharedWires w).Nodup
  controls : (b::g::swap::effG::effS::(skywalkSharedField w).wires).Nodup
  gKernel : effG∉fusedSharedIds.map w
  gUnused : effG∉skywalkSharedUnused w
  sUnused : effS∉skywalkSharedUnused w

namespace MixedTranscriptFieldLayout



end MixedTranscriptFieldLayout

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MixedTranscriptReplay.lean
noncomputable section

namespace ECDSAAdd.Arithmetic
open Secp256k1

/-- The complete exact divisor-one transcript, computed from the same pure
integer transition as the actual recorded transcript. These are build-time
Boolean gate parameters; there is no approximate or truncated transcript. -/
def mixedTranscriptUnitTrace : List (Bool×Bool) :=
  SkywalkTrace.trace 512 (SkywalkRails.encode false false (1 : Int) (p : Int))

abbrev MixedTranscriptLetter := (Wire×Wire)×(Bool×Bool)

def mixedTranscriptTape (w : Nat → Wire) : List MixedTranscriptLetter :=
  (skywalkSharedTape w).zip mixedTranscriptUnitTrace

def MixedTranscriptReplayLayout (w : Nat → Wire) (b effG effS : Wire)
    (ls : List MixedTranscriptLetter) : Prop :=
  ∀ l∈ls, MixedTranscriptFieldLayout w b l.1.1 l.1.2 effG effS

private theorem mixedTranscript_zip_record (rs : List (Wire×Wire))
    (cs : List (Bool×Bool)) (l : MixedTranscriptLetter) (hl : l∈rs.zip cs) :
    l.1∈rs := by
  induction rs generalizing cs with
  | nil => simp at hl
  | cons r rs ih =>
    cases cs with
    | nil => simp at hl
    | cons c cs =>
      simp only [List.zip_cons_cons,List.mem_cons] at hl
      rcases hl with rfl|hl
      · simp
      · exact List.mem_cons_of_mem r (ih cs hl)

theorem mixedTranscriptTape_layout (w : Nat → Wire) (b effG effS : Wire)
    (hl : ∀ r∈skywalkSharedTape w,
      MixedTranscriptFieldLayout w b r.1 r.2 effG effS) :
    MixedTranscriptReplayLayout w b effG effS (mixedTranscriptTape w) := by
  intro l hm
  exact hl l.1 (mixedTranscript_zip_record _ _ l hm)

end ECDSAAdd.Arithmetic
end

