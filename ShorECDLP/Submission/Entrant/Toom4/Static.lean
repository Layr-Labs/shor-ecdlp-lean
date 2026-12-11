/-
Ported from public Apache-2.0 `ecdsafail-lean` (`ECDSAAdd/Submission/Entrant/MainT4.lean`,
derived from dadon `64ac5eb0`, jungjipdo `8e2ce1db`, ercumentyildirim `786ace0d`,
kaankolcu `49924f52`, and Toom-4 square proofs) into `ShorECDLP.Submission.Entrant.Toom4`
for `cryptography.consulting`.
-/
import ShorECDLP.Submission.Entrant.Toom4.Defs

set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option autoImplicit false

section
-- Section: W4_Toom4_StaticA

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_StaticA`: Zero-Sorry Parametric `ProgStat` & `CtxOK` Certificates (Sections 1–4)

Zero `sorry`, zero `decide +kernel`, zero `native_decide`.
Proves bundled wire-containment (`wires ⊆ U`), strict physicality (`T4Challenge.instructionValid`,
implying `GatePhysical` and `repeatedControls = 0`), exact pure-`Nat` `(T, M, slots)` shadows,
and exact `List.count` pool conservation for Sections 1–4 of `W4_Toom4_Square.lean`:
- Section 1: `alloc`, `release`, `grow`, `shrinkTop`, `rshiftRelease`, `lshiftAlloc`, `notReg`,
  `copyReg`, `fanOut`, `xorWhenFalse`.
- Section 2: `addGidney`, `subGidney`, `addKBC`/`Rev`, `subKBC`/`Rev`, `rsubKBC`/`Rev`,
  `addOutOfPlace`/`uncomputeAddOop0T`, `addShiftedOop`/`uncomputeAddShiftedOop0T`,
  `borrowChainFwd`/`Rev0T`, `absDiffOop`/`uncomputeAbsDiffOop0T`, `oddAbsDiffHalfMake`/`Clear`.
- Section 3: `exactDiv2kp1Bank`/`Mul`/`KBC`/`Rev` (`div3`, `div9`) and
  `exactDiv2km1Bank`/`Mul`/`KBC`/`Rev` (`div15`).
- Section 4: `rawMakeSquare`, `rawClearSquare`, `signedDiagSub`/`Add`, `directSquareMake`/`Clear`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

namespace T4Challenge

def correctionValid : Correction → Prop
  | .Z _ => True
  | .CZ a b => a ≠ b

def instructionValid : Instr → Prop
  | .X _ => True
  | .CX c t => c ≠ t
  | .CCX a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t
  | .measureX _ c₀ c₁ =>
      (∀ c ∈ c₀, correctionValid c) ∧ (∀ c ∈ c₁, correctionValid c)

def instructionSlots : Instr → Nat
  | .measureX _ c₀ c₁ => 1 + c₀.length + c₁.length
  | _ => 1

def gateSlots (p : Program) : Nat := (p.map instructionSlots).sum

@[simp] theorem gateSlots_append (p q : Program) :
    gateSlots (p ++ q) = gateSlots p + gateSlots q := by
  simp [gateSlots]

end T4Challenge

/-! ## Part 0: `Counts`, `ProgStat`, `CtxOK`, and `List.count` Algebra -/

structure Counts where
  tc : Nat
  mc : Nat
  sl : Nat
  deriving DecidableEq, Repr

def Counts.zero : Counts := ⟨0, 0, 0⟩
def Counts.add (a b : Counts) : Counts := ⟨a.tc + b.tc, a.mc + b.mc, a.sl + b.sl⟩

@[simp] theorem Counts.add_zero (a : Counts) : a.add Counts.zero = a := by
  cases a; simp [Counts.add, Counts.zero]

@[simp] theorem Counts.zero_add (a : Counts) : Counts.zero.add a = a := by
  cases a; simp [Counts.add, Counts.zero]

theorem Counts.add_assoc (a b c : Counts) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [Counts.add, Nat.add_assoc]

/-- Bundled static certificate: wire containment in `U`, strict instruction validity
    (which implies BOTH `GatePhysical` and `repeatedControls = 0`), and exact `(T, M, slots)`. -/
structure ProgStat (U : List Wire) (p : Program) (c : Counts) : Prop where
  sub  : ∀ w ∈ wires p, w ∈ U
  phys : ∀ i ∈ p, T4Challenge.instructionValid i
  tc   : toffoliCount p = c.tc
  mc   : measurementCount p = c.mc
  sl   : T4Challenge.gateSlots p = c.sl

/-- Wire context invariant: `l` has pairwise-distinct wires all lying in `U`. -/
structure CtxOK (U l : List Wire) : Prop where
  nodup : l.Nodup
  sub   : ∀ w ∈ l, w ∈ U

def optL (o : Option Wire) : List Wire :=
  match o with
  | none   => []
  | some w => [w]

@[simp] theorem optL_none : optL none = [] := rfl
@[simp] theorem optL_some (w : Wire) : optL (some w) = [w] := rfl

theorem CtxOK.of_count_le {U l1 l2 : List Wire} (h : CtxOK U l1)
    (hle : ∀ w, l2.count w ≤ l1.count w) : CtxOK U l2 := by
  refine ⟨List.nodup_iff_count.mpr (fun w => Nat.le_trans (hle w) (List.nodup_iff_count.mp h.nodup w)), ?_⟩
  intro w hw
  have h1 : 0 < l2.count w := List.count_pos_iff.mpr hw
  have h2 : 0 < l1.count w := Nat.lt_of_lt_of_le h1 (hle w)
  exact h.sub w (List.count_pos_iff.mp h2)

theorem CtxOK.ne_of_count_le {U l : List Wire} {a b : Wire} (h : CtxOK U l)
    (hle : ∀ w, ([a, b] : List Wire).count w ≤ l.count w) : a ≠ b := by
  have hnd := (CtxOK.of_count_le h hle).nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  exact hnd.1

theorem CtxOK.mem_of_count_le {U l : List Wire} {a : Wire} (h : CtxOK U l)
    (hle : ∀ w, ([a] : List Wire).count w ≤ l.count w) : a ∈ U :=
  (CtxOK.of_count_le h hle).sub a (by simp)

theorem count_take_add_drop (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

theorem count_take_le (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w ≤ l.count w := by
  have hz1 := count_take_add_drop l k w; (clear * - hz1; omega)

theorem count_drop_le (l : List Wire) (k : Nat) (w : Wire) :
    (l.drop k).count w ≤ l.count w := by
  have hz2 := count_take_add_drop l k w; (clear * - hz2; omega)

theorem count_slice_le (l : List Wire) (lo hi : Nat) (w : Wire) :
    (slice l lo hi).count w ≤ l.count w := by
  unfold slice
  exact Nat.le_trans (count_take_le (l.drop lo) (hi - lo) w) (count_drop_le l lo w)

theorem count_slice_eq_split (l : List Wire) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (w : Wire) :
    (slice l lo mid).count w + (slice l mid hi).count w = (slice l lo hi).count w := by
  unfold slice
  have hsplit : (l.drop lo).take (hi - lo) =
      (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) := by
    have hdrop : l.drop mid = (l.drop lo).drop (mid - lo) := by
      rw [List.drop_drop]; congr 1; (clear * - h1; omega)
    rw [hdrop]
    have hlen : hi - lo = (mid - lo) + (hi - mid) := by (clear * - h1 h2; omega)
    rw [hlen, List.take_add]
  rw [hsplit, List.count_append]

theorem count_reverse_eq (l : List Wire) (w : Wire) :
    l.reverse.count w = l.count w :=
  List.Perm.count_eq (List.reverse_perm l) w

theorem count_headD_add_tail {l : List Wire} (hl : 0 < l.length) (w : Wire) :
    [l.headD 0].count w + l.tail.count w = l.count w := by
  cases l with
  | nil => simp at hl
  | cons x xs => simp [List.headD, List.count_cons, Nat.add_comm]

theorem count_drop_headD_split {l : List Wire} {k : Nat} (hk : k < l.length) (w : Wire) :
    (l.take k).count w + [(l.drop k).headD 0].count w + (l.drop (k + 1)).count w = l.count w := by
  have h1 := count_take_add_drop l k w
  have hd_pos : 0 < (l.drop k).length := by simp; (clear * - hk; omega)
  have h2 := count_headD_add_tail hd_pos w
  have htail : (l.drop k).tail = l.drop (k + 1) := by
    rw [← List.drop_one, List.drop_drop, Nat.add_comm]
  rw [htail] at h2
  (clear * - h1 h2; omega)

theorem count_cons_eq (a : Wire) (l : List Wire) (w : Wire) :
    (a :: l).count w = l.count w + (if a == w then 1 else 0) :=
  List.count_cons ..

theorem slice_length (l : List Wire) (lo hi : Nat) :
    (slice l lo hi).length = min (l.length - lo) (hi - lo) := by
  simp [slice, List.length_take, List.length_drop, Nat.min_comm]

theorem slice_length_of_le (l : List Wire) (lo hi : Nat) (h : hi ≤ l.length) :
    (slice l lo hi).length = hi - lo := by
  rw [slice_length]; (clear * - h; omega)

theorem slice_drop_eq (l : List Wire) (lo hi : Nat) (h : l.length ≤ hi) :
    slice l lo hi = l.drop lo := by
  unfold slice
  exact List.take_of_length_le (by simp; (clear * - h; omega))

/-! ### `ProgStat` constructors and projections -/

theorem gateSlots_nil : T4Challenge.gateSlots [] = 0 := rfl

theorem gateSlots_cons (i : Instr) (p : Program) :
    T4Challenge.gateSlots (i :: p) = T4Challenge.instructionSlots i + T4Challenge.gateSlots p := by
  simp [T4Challenge.gateSlots]

theorem gateSlots_append (p q : Program) :
    T4Challenge.gateSlots (p ++ q) = T4Challenge.gateSlots p + T4Challenge.gateSlots q := by
  simp [T4Challenge.gateSlots, List.map_append, List.sum_append]

theorem ProgStat.of_eq {U : List Wire} {p : Program} {c1 c2 : Counts}
    (h : ProgStat U p c1) (heq : c1 = c2) : ProgStat U p c2 :=
  heq ▸ h

theorem ProgStat.nil (U : List Wire) : ProgStat U [] Counts.zero := by
  refine ⟨fun w hw => by simp [wires] at hw, fun i hi => by simp at hi, rfl, rfl, rfl⟩

theorem ProgStat.append {U : List Wire} {p1 p2 : Program} {c1 c2 : Counts}
    (h1 : ProgStat U p1 c1) (h2 : ProgStat U p2 c2) :
    ProgStat U (p1 ++ p2) (c1.add c2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [wires_append, Finset.mem_union] at hw
    rcases hw with hw | hw
    · exact h1.sub w hw
    · exact h2.sub w hw
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact h1.phys i hi
    · exact h2.phys i hi
  · rw [toffoliCount_append, h1.tc, h2.tc]; rfl
  · rw [measurementCount_append, h1.mc, h2.mc]; rfl
  · rw [gateSlots_append, h1.sl, h2.sl]; rfl

theorem ProgStat.X {U : List Wire} {a : Wire} (ha : a ∈ U) :
    ProgStat U [.X a] ⟨0, 0, 1⟩ := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro w hw; simp [wires, Instr.wires] at hw; subst hw; exact ha
  · intro i hi; simp at hi; subst hi; trivial

theorem ProgStat.CX {U : List Wire} {a b : Wire} (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b) :
    ProgStat U [.CX a b] ⟨0, 0, 1⟩ := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro w hw
    simp [wires, Instr.wires] at hw
    rcases hw with rfl | rfl <;> assumption
  · intro i hi; simp at hi; subst hi; exact hne

theorem ProgStat.CCX {U : List Wire} {a b c : Wire}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ProgStat U [.CCX a b c] ⟨1, 0, 1⟩ := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro w hw
    simp [wires, Instr.wires] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · intro i hi; simp at hi; subst hi; exact ⟨hab, hac, hbc⟩

theorem ProgStat.measureX {U : List Wire} {t : Wire} {c0 c1 : List Correction}
    (ht : t ∈ U)
    (h0w : ∀ w ∈ correctionWires c0, w ∈ U)
    (h1w : ∀ w ∈ correctionWires c1, w ∈ U)
    (h0v : ∀ c ∈ c0, T4Challenge.correctionValid c)
    (h1v : ∀ c ∈ c1, T4Challenge.correctionValid c) :
    ProgStat U [.measureX t c0 c1] ⟨0, 1, 1 + c0.length + c1.length⟩ := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro w hw
    simp only [wires, List.foldr_cons, List.foldr_nil, Finset.union_empty, Instr.wires,
      Finset.mem_singleton, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with (rfl | hw) | hw
    · exact ht
    · exact h0w w hw
    · exact h1w w hw
  · intro i hi; simp at hi; subst hi; exact ⟨h0v, h1v⟩
  · simp [T4Challenge.gateSlots, T4Challenge.instructionSlots]

theorem ProgStat.measureX_nil {U : List Wire} {t : Wire} (ht : t ∈ U) :
    ProgStat U [.measureX t [] []] ⟨0, 1, 1⟩ :=
  ProgStat.measureX ht (by simp [correctionWires]) (by simp [correctionWires]) (by simp) (by simp)

theorem ProgStat.measureX_Z {U : List Wire} {t a : Wire} (ht : t ∈ U) (ha : a ∈ U) :
    ProgStat U [.measureX t [] [.Z a]] ⟨0, 1, 2⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; subst hw; exact ha)
    (by simp) (by simp [T4Challenge.correctionValid])

theorem ProgStat.measureX_CZ {U : List Wire} {t a b : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ProgStat U [.measureX t [] [.CZ a b]] ⟨0, 1, 2⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab])

theorem ProgStat.measureX_Z_CZ {U : List Wire} {t a b : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ProgStat U [.measureX t [] [.Z a, .CZ a b]] ⟨0, 1, 3⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab])

theorem ProgStat.measureX_Z_CZ2 {U : List Wire} {t a b : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ProgStat U [.measureX t [] [.Z b, .CZ a b]] ⟨0, 1, 3⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab])

theorem ProgStat.measureX_CZ2 {U : List Wire} {t a b c : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hcb : c ≠ b) :
    ProgStat U [.measureX t [] [.CZ a b, .CZ c b]] ⟨0, 1, 3⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hcb])

theorem ProgStat.measureX_ZZ_CZ {U : List Wire} {t a b : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ProgStat U [.measureX t [] [.Z a, .Z b, .CZ a b]] ⟨0, 1, 4⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab])

theorem ProgStat.measureX_CZ3 {U : List Wire} {t a b c : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ProgStat U [.measureX t [] [.CZ a b, .CZ a c, .CZ b c]] ⟨0, 1, 4⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hac, hbc])

theorem ProgStat.measureX_Z_CZ_CZ {U : List Wire} {t a b c : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) :
    ProgStat U [.measureX t [] [.Z a, .CZ a b, .CZ a c]] ⟨0, 1, 4⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hac])

theorem ProgStat.measureX_5 {U : List Wire} {t a b c : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ProgStat U [.measureX t [] [.Z a, .Z b, .CZ a b, .CZ a c, .CZ b c]] ⟨0, 1, 6⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by
      simp [correctionWires] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hac, hbc])

theorem ProgStat.measureX_borrow5 {U : List Wire} {t a b c : Wire}
    (ht : t ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ProgStat U [.measureX t [] [.Z b, .CZ a b, .Z c, .CZ a c, .CZ b c]] ⟨0, 1, 6⟩ :=
  ProgStat.measureX ht (by simp [correctionWires])
    (fun w hw => by
      simp [correctionWires] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hac, hbc])

theorem ProgStat.gatePhysical {U : List Wire} {p : Program} {c : Counts}
    (h : ProgStat U p c) : GatePhysical p := by
  intro i hi
  have hv := h.phys i hi
  cases i with
  | X _ => trivial
  | CX _ _ => exact hv
  | CCX _ _ _ => exact ⟨hv.2.1, hv.2.2⟩
  | measureX _ _ _ => trivial

/-! ## Section 1: Allocator `List.count` & Basic Register `ProgStat` Lemmas -/

theorem alloc_spec (n : Nat) (pool : Pool) (hn : n ≤ pool.length) :
    (alloc n pool).1.length = n ∧ (alloc n pool).2.length = pool.length - n ∧
    ∀ w, (alloc n pool).1.count w + (alloc n pool).2.count w = pool.count w := by
  refine ⟨by simp [alloc, hn], by simp [alloc], fun w => ?_⟩
  simp only [alloc]
  exact count_take_add_drop pool n w

theorem alloc1_spec (pool : Pool) (hn : 1 ≤ pool.length) :
    (alloc1 pool).2.length = pool.length - 1 ∧
    ∀ w, [(alloc1 pool).1].count w + (alloc1 pool).2.count w = pool.count w := by
  cases pool with
  | nil => simp at hn
  | cons x xs =>
    refine ⟨by simp [alloc1], fun w => ?_⟩
    simp only [alloc1, count_cons_eq, List.count_nil]
    (clear * -; omega)

theorem alloc2_spec (pool : Pool) (hn : 2 ≤ pool.length) :
    (alloc2 pool).2.2.length = pool.length - 2 ∧
    ∀ w, [(alloc2 pool).1].count w + [(alloc2 pool).2.1].count w +
      (alloc2 pool).2.2.count w = pool.count w := by
  cases pool with
  | nil => simp at hn
  | cons x0 rest =>
    cases rest with
    | nil => simp at hn
    | cons x1 xs =>
      refine ⟨by simp [alloc2, alloc1], fun w => ?_⟩
      simp only [alloc2, alloc1, count_cons_eq, List.count_nil]
      (clear * -; omega)

theorem alloc3_spec (pool : Pool) (hn : 3 ≤ pool.length) :
    (alloc3 pool).2.2.2.length = pool.length - 3 ∧
    ∀ w, [(alloc3 pool).1].count w + [(alloc3 pool).2.1].count w + [(alloc3 pool).2.2.1].count w +
      (alloc3 pool).2.2.2.count w = pool.count w := by
  cases pool with
  | nil => simp at hn
  | cons x0 r1 =>
    cases r1 with
    | nil => simp at hn
    | cons x1 r2 =>
      cases r2 with
      | nil => simp at hn
      | cons x2 xs =>
        refine ⟨by simp [alloc3, alloc1], fun w => ?_⟩
        simp only [alloc3, alloc1, count_cons_eq, List.count_nil]
        (clear * -; omega)

theorem alloc5_spec (pool : Pool) (hn : 5 ≤ pool.length) :
    (alloc5 pool).2.2.2.2.2.length = pool.length - 5 ∧
    ∀ w, [(alloc5 pool).1].count w + [(alloc5 pool).2.1].count w + [(alloc5 pool).2.2.1].count w +
      [(alloc5 pool).2.2.2.1].count w + [(alloc5 pool).2.2.2.2.1].count w +
      (alloc5 pool).2.2.2.2.2.count w = pool.count w := by
  rcases pool with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> try (simp at hn; done)
  refine ⟨by simp [alloc5, alloc1], fun w => ?_⟩
  simp only [alloc5, alloc1, count_cons_eq, List.count_nil]
  (clear * -; omega)

theorem release_spec (ws : List Wire) (pool : Pool) :
    (release ws pool).length = ws.length + pool.length ∧
    ∀ w, (release ws pool).count w = ws.count w + pool.count w := by
  refine ⟨by simp [release], fun w => ?_⟩
  simp only [release, List.count_append, count_reverse_eq]

theorem release1_spec (x : Wire) (pool : Pool) :
    (release1 x pool).length = pool.length + 1 ∧
    ∀ w, (release1 x pool).count w = [x].count w + pool.count w := by
  refine ⟨by simp [release1], fun w => ?_⟩
  simp only [release1, count_cons_eq, List.count_nil]
  (clear * -; omega)

theorem grow_spec (reg : List Wire) (d : Nat) (pool : Pool) (hd : d ≤ pool.length) :
    (grow reg d pool).1.length = reg.length + d ∧ (grow reg d pool).2.length = pool.length - d ∧
    ∀ w, (grow reg d pool).1.count w + (grow reg d pool).2.count w = reg.count w + pool.count w := by
  unfold grow
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have ha := alloc_spec d pool hd
    refine ⟨by simp [ha.1], ha.2.1, fun w => ?_⟩
    simp only [List.count_append]
    have hz3 := ha.2.2 w; (clear * - hz3; omega)

theorem shrinkTop_spec (reg : List Wire) (d : Nat) (pool : Pool) (hd : d ≤ reg.length) :
    (shrinkTop reg d pool).1.length = reg.length - d ∧ (shrinkTop reg d pool).2.length = pool.length + d ∧
    ∀ w, (shrinkTop reg d pool).1.count w + (shrinkTop reg d pool).2.count w = reg.count w + pool.count w := by
  unfold shrinkTop
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    refine ⟨by simp, by simp [release]; (clear * - hd; omega), fun w => ?_⟩
    simp only [release, List.count_append, count_reverse_eq]
    have hsp := count_take_add_drop reg (reg.length - d) w
    (clear * - hsp; omega)

theorem rshiftRelease_spec (reg : List Wire) (k : Nat) (pool : Pool) (hk : k ≤ reg.length) :
    (rshiftRelease reg k pool).1.length = reg.length - k ∧
    (rshiftRelease reg k pool).2.length = pool.length + k ∧
    ∀ w, (rshiftRelease reg k pool).1.count w + (rshiftRelease reg k pool).2.count w =
      reg.count w + pool.count w := by
  unfold rshiftRelease
  refine ⟨by simp, by simp [release, hk]; (clear * -; omega), fun w => ?_⟩
  simp only [release, List.count_append, count_reverse_eq]
  have hsp := count_take_add_drop reg k w
  (clear * - hsp; omega)

theorem lshiftAlloc_spec (reg : List Wire) (k : Nat) (pool : Pool) (hk : k ≤ pool.length) :
    (lshiftAlloc reg k pool).1.length = reg.length + k ∧
    (lshiftAlloc reg k pool).2.length = pool.length - k ∧
    ∀ w, (lshiftAlloc reg k pool).1.count w + (lshiftAlloc reg k pool).2.count w =
      reg.count w + pool.count w := by
  unfold lshiftAlloc
  have ha := alloc_spec k pool hk
  refine ⟨by simp [ha.1]; (clear * -; omega), ha.2.1, fun w => ?_⟩
  simp only [List.count_append]
  have hz4 := ha.2.2 w; (clear * - hz4; omega)

theorem notReg_stat {U : List Wire} (ws : List Wire) (hsub : ∀ w ∈ ws, w ∈ U) :
    ProgStat U (notReg ws) ⟨0, 0, ws.length⟩ := by
  induction ws with
  | nil => exact ProgStat.nil U
  | cons a rest ih =>
    have h1 : ProgStat U [.X a] ⟨0, 0, 1⟩ := ProgStat.X (hsub a (by simp))
    have h2 := ih (fun w hw => hsub w (List.mem_cons_of_mem _ hw))
    have h3 : notReg (a :: rest) = [.X a] ++ notReg rest := rfl
    rw [h3]
    exact (ProgStat.append h1 h2).of_eq (by simp [Counts.add]; (clear * -; omega))

theorem copyReg_stat {U : List Wire} (src dst : List Wire) (hctx : CtxOK U (src ++ dst)) :
    ProgStat U (copyReg src dst) ⟨0, 0, min src.length dst.length⟩ := by
  induction src generalizing dst with
  | nil => exact ProgStat.nil U
  | cons s ss ih =>
    cases dst with
    | nil => exact ProgStat.nil U
    | cons d ds =>
      have hs : s ∈ U := hctx.sub s (by simp)
      have hd : d ∈ U := hctx.sub d (by simp)
      have hne : s ≠ d := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hsub : CtxOK U (ss ++ ds) := CtxOK.of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have h1 : ProgStat U [.CX s d] ⟨0, 0, 1⟩ := ProgStat.CX hs hd hne
      have h2 := ih ds hsub
      have h3 : copyReg (s :: ss) (d :: ds) = [.CX s d] ++ copyReg ss ds := rfl
      rw [h3]
      exact (ProgStat.append h1 h2).of_eq (by simp [Counts.add]; (clear * -; omega))

theorem fanOut_stat {U : List Wire} (c : Wire) (ys : List Wire) (hctx : CtxOK U (c :: ys)) :
    ProgStat U (fanOut c ys) ⟨0, 0, ys.length⟩ := by
  induction ys with
  | nil => exact ProgStat.nil U
  | cons y rest ih =>
    have hc : c ∈ U := hctx.sub c (by simp)
    have hy : y ∈ U := hctx.sub y (by simp)
    have hne : c ≠ y := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hsub : CtxOK U (c :: rest) := CtxOK.of_count_le hctx (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have h1 : ProgStat U [.CX c y] ⟨0, 0, 1⟩ := ProgStat.CX hc hy hne
    have h2 := ih hsub
    have h3 : fanOut c (y :: rest) = [.CX c y] ++ fanOut c rest := rfl
    rw [h3]
    exact (ProgStat.append h1 h2).of_eq (by simp [Counts.add]; (clear * -; omega))

theorem xorWhenFalse_stat {U : List Wire} (c : Wire) (ys : List Wire) (hctx : CtxOK U (c :: ys)) :
    ProgStat U (xorWhenFalse c ys) ⟨0, 0, 2 * ys.length⟩ := by
  induction ys with
  | nil => exact ProgStat.nil U
  | cons y rest ih =>
    have hc : c ∈ U := hctx.sub c (by simp)
    have hy : y ∈ U := hctx.sub y (by simp)
    have hne : c ≠ y := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hsub : CtxOK U (c :: rest) := CtxOK.of_count_le hctx (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have h1 : ProgStat U [.X y] ⟨0, 0, 1⟩ := ProgStat.X hy
    have h2 : ProgStat U [.CX c y] ⟨0, 0, 1⟩ := ProgStat.CX hc hy hne
    have h3 := ih hsub
    have heq : xorWhenFalse c (y :: rest) = [.X y] ++ [.CX c y] ++ xorWhenFalse c rest := rfl
    rw [heq]
    exact (ProgStat.append (ProgStat.append h1 h2) h3).of_eq (by simp [Counts.add]; (clear * -; omega))

/-! ## Section 2: Gidney Adder/Subtractor, Variable-Bank KBC, Out-of-Place Add, AbsDiff -/

def addGidneyCnt (aLen : Nat) : Nat → Bool → Bool → Counts
  | 0, _, _ => Counts.zero
  | 1, hasCin, hasCout =>
      let hasA := decide (0 < aLen)
      if !hasCout then
        ⟨0, 0, (if hasA then 1 else 0) + (if hasCin then 1 else 0)⟩
      else
        match hasA, hasCin with
        | true,  true  => ⟨1, 0, 6⟩
        | true,  false => ⟨1, 0, 2⟩
        | false, true  => ⟨1, 0, 2⟩
        | false, false => Counts.zero
  | n + 2, hasCin, hasCout =>
      let hasA := decide (0 < aLen)
      let step : Counts :=
        match hasA, hasCin with
        | true,  false => ⟨1, 1, 4⟩
        | true,  true  => ⟨1, 1, 10⟩
        | false, true  => ⟨1, 1, 4⟩
        | false, false => Counts.zero
      step.add (addGidneyCnt (aLen - 1) (n + 1) true hasCout)

theorem addGidney_stat {U : List Wire} (A B carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ B ++ carries ++ optL cin ++ optL cout))
    (hc : B.length - 1 ≤ carries.length) :
    ProgStat U (addGidney A B carries cin cout)
      (addGidneyCnt A.length B.length cin.isSome cout.isSome) := by
  induction B generalizing A carries cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hb : b ∈ U := hctx.sub b (by simp)
      cases cout with
      | none =>
        cases A with
        | nil =>
          cases cin with
          | none => exact ProgStat.nil U
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.CX hci hb hcb).of_eq (by simp [addGidneyCnt])
        | cons a as =>
          have ha : a ∈ U := hctx.sub a (by simp)
          have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CX ha hb hab) (ProgStat.nil U)).of_eq
              (by simp [addGidneyCnt, Counts.add, Counts.zero])
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CX ha hb hab) (ProgStat.CX hci hb hcb)).of_eq
              (by simp [addGidneyCnt, Counts.add])
      | some co =>
        have hco : co ∈ U := hctx.sub co (by simp)
        have hbco : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        cases A with
        | nil =>
          cases cin with
          | none => exact (ProgStat.nil U).of_eq (by simp [addGidneyCnt])
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have h1 := ProgStat.CCX hci hb hco hcb hcco hbco
            have h2 := ProgStat.CX hci hb hcb
            exact (ProgStat.append h1 h2).of_eq (by simp [addGidneyCnt, Counts.add])
        | cons a as =>
          have ha : a ∈ U := hctx.sub a (by simp)
          have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have haco : a ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
          cases cin with
          | none =>
            have h1 := ProgStat.CCX ha hb hco hab haco hbco
            have h2 := ProgStat.CX ha hb hab
            exact (ProgStat.append h1 h2).of_eq (by simp [addGidneyCnt, Counts.add])
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hca : ci ≠ a := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hp : ProgStat U [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b] ⟨1, 0, 6⟩ := by
              have s1 := ProgStat.CX hci ha hca
              have s2 := ProgStat.CX hci hb hcb
              have s3 := ProgStat.CCX ha hb hco hab haco hbco
              have s4 := ProgStat.CX hci hco hcco
              have s5 := ProgStat.CX hci ha hca
              have s6 := ProgStat.CX ha hb hab
              exact (ProgStat.append s1 (ProgStat.append s2 (ProgStat.append s3
                (ProgStat.append s4 (ProgStat.append s5 s6))))).of_eq rfl
            exact hp.of_eq (by simp [addGidneyCnt])
    | cons b' bs' =>
      cases carries with
      | nil => simp at hc
      | cons co cs =>
        have hb : b ∈ U := hctx.sub b (by simp)
        have hco : co ∈ U := hctx.sub co (by simp)
        have hbco : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U (A.tail ++ (b' :: bs') ++ cs ++ optL (some co) ++ optL cout) :=
          CtxOK.of_count_le hctx (fun w => by
            have ht : A.tail.count w ≤ A.count w := by
              cases A with | nil => simp | cons x xs => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - ht; omega))
        have hrec := ih A.tail cs (some co) hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        have hAlen : A.tail.length = A.length - 1 := by simp
        rw [hAlen] at hrec
        unfold addGidney
        cases A with
        | nil =>
          cases cin with
          | none =>
            simpa only [List.head?_nil, List.tail_nil, List.nil_append, List.append_nil,
              Option.isSome_none, Option.isSome_some, List.length_cons, addGidneyCnt, List.length_nil,
              Nat.lt_irrefl, decide_false, Nat.zero_sub, Counts.zero_add] using hrec
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hfwd := ProgStat.CCX hci hb hco hcb hcco hbco
            have hbwd := ProgStat.append (ProgStat.measureX_CZ hco hci hb hcb) (ProgStat.CX hci hb hcb)
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, addGidneyCnt, List.length_nil, Nat.lt_irrefl, decide_false,
                Option.isSome_some, Nat.zero_sub, Counts.add]; congr 1 <;> (clear * -; omega))
        | cons a as =>
          have ha : a ∈ U := hctx.sub a (by simp)
          have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have haco : a ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          cases cin with
          | none =>
            have hfwd := ProgStat.CCX ha hb hco hab haco hbco
            have hbwd := ProgStat.append (ProgStat.measureX_CZ hco ha hb hab) (ProgStat.CX ha hb hab)
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [addGidneyCnt, List.length_cons, Nat.zero_lt_succ, decide_true,
                Option.isSome_none, Option.isSome_some, Nat.add_sub_cancel, Counts.add]
              congr 1 <;> (clear * -; omega))
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hca : ci ≠ a := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hfwd : ProgStat U [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] ⟨1, 0, 5⟩ :=
              (ProgStat.append (ProgStat.CX hci ha hca)
                (ProgStat.append (ProgStat.CX hci hb hcb)
                  (ProgStat.append (ProgStat.CCX ha hb hco hab haco hbco)
                    (ProgStat.append (ProgStat.CX hci hco hcco) (ProgStat.CX hci ha hca))))).of_eq rfl
            have hbwd : ProgStat U [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] ⟨0, 1, 5⟩ :=
              (ProgStat.append (ProgStat.CX hci hco hcco)
                (ProgStat.append (ProgStat.measureX_CZ2 hco ha hb hci hab hcb)
                  (ProgStat.CX ha hb hab))).of_eq rfl
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [addGidneyCnt, List.length_cons, Nat.zero_lt_succ, decide_true,
                Option.isSome_some, Nat.add_sub_cancel, Counts.add]
              congr 1 <;> (clear * -; omega))

def subGidneyCnt (aLen bLen : Nat) (hasCin hasCout : Bool) : Counts :=
  (⟨0, 0, bLen⟩ : Counts).add ((addGidneyCnt aLen bLen hasCin hasCout).add ⟨0, 0, bLen⟩)

theorem subGidney_stat {U : List Wire} (A B carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ B ++ carries ++ optL cin ++ optL cout))
    (hc : B.length - 1 ≤ carries.length) :
    ProgStat U (subGidney A B carries cin cout)
      (subGidneyCnt A.length B.length cin.isSome cout.isSome) := by
  have hBsub : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  unfold subGidney subGidneyCnt
  exact (ProgStat.append (ProgStat.append (notReg_stat B hBsub)
    (addGidney_stat A B carries cin cout hctx hc)) (notReg_stat B hBsub)).of_eq
    (Counts.add_assoc _ _ _)

section AddGidneyOptStat
local infixl:65 " +ᶜ " => Counts.add
local infixl:65 " ++ˢ " => ProgStat.append

def addGidneyOptFwdCnt (hasA hasCin : Bool) : Counts :=
  match hasA, hasCin with
  | true,  false => ⟨1, 0, 1⟩
  | true,  true  => ⟨1, 0, 5⟩
  | false, true  => ⟨1, 0, 1⟩
  | false, false => Counts.zero

def addGidneyOptBwdCnt (hasA hasCin : Bool) : Counts :=
  match hasA, hasCin with
  | true,  false => ⟨0, 1, 3⟩
  | true,  true  => ⟨0, 1, 5⟩
  | false, true  => ⟨0, 1, 3⟩
  | false, false => Counts.zero

def addGidneyOptCnt (mask : List Bool) : Nat → Bool → Bool → Counts
  | 0, _, _ => Counts.zero
  | 1, hasCin, hasCout =>
      let hasA := mask.headD false
      if !hasCout then
        (if hasA then ⟨0, 0, 1⟩ else Counts.zero) +ᶜ (if hasCin then ⟨0, 0, 1⟩ else Counts.zero)
      else
        match hasA, hasCin with
        | true,  true  => ⟨1, 0, 6⟩
        | true,  false => ⟨1, 0, 2⟩
        | false, true  => ⟨1, 0, 2⟩
        | false, false => Counts.zero
  | n + 2, hasCin, hasCout =>
      let hasA := mask.headD false
      addGidneyOptFwdCnt hasA hasCin +ᶜ
      addGidneyOptCnt mask.tail (n + 1) true hasCout +ᶜ
      addGidneyOptBwdCnt hasA hasCin

def subGidneyOptCnt (mask : List Bool) (bLen : Nat) (hasCin hasCout : Bool) : Counts :=
  (⟨0, 0, bLen⟩ : Counts) +ᶜ addGidneyOptCnt mask bLen hasCin hasCout +ᶜ ⟨0, 0, bLen⟩

def v33Mask : List Bool :=
  [true, false, false, false, true, false, true, true, true, true, true] ++ List.replicate 22 true

theorem addGidneyOpt_stat {U : List Wire} (A : List (Option Wire)) (B carries : List Wire)
    (cin cout : Option Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ optL cout))
    (hAU : ∀ w ∈ optWires A, w ∈ U)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (hc : B.length - 1 ≤ carries.length) :
    ProgStat U (addGidneyOpt A B carries cin cout)
      (addGidneyOptCnt (A.map Option.isSome) B.length cin.isSome cout.isSome) := by
  induction B generalizing A carries cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hhead : (A.map Option.isSome).headD false = ((A.head?).join).isSome := by
      cases A with
      | nil => rfl
      | cons o os => cases o <;> rfl
    have htail : (A.map Option.isSome).tail = A.tail.map Option.isSome := by
      cases A <;> rfl
    have hbU : b ∈ U := hctx.sub b (by simp)
    cases bs with
    | nil =>
      unfold addGidneyOpt addGidneyOptCnt
      rw [List.length_singleton, hhead]
      cases ha : (A.head?).join with
      | none =>
        cases cin with
        | none =>
          cases cout <;> exact ProgStat.nil U
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp [optL])
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
          cases cout with
          | none => exact (ProgStat.nil U ++ˢ ProgStat.CX hciU hbU hcb).of_eq rfl
          | some co =>
            have hcoU : co ∈ U := hctx.sub co (by simp [optL])
            have hco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
            have hbo : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
            exact (ProgStat.CCX hciU hbU hcoU hcb hco hbo ++ˢ ProgStat.CX hciU hbU hcb).of_eq rfl
      | some a =>
        have haM : a ∈ optWires A := by
          cases A with
          | nil => simp at ha
          | cons o os => cases o <;> simp [optWires] at ha ⊢; exact Or.inl ha.symm
        have haU : a ∈ U := hAU a haM
        have haN := hdisj a haM
        have hab : a ≠ b := fun h => haN (by simp [h])
        cases cin with
        | none =>
          cases cout with
          | none => exact (ProgStat.CX haU hbU hab ++ˢ ProgStat.nil U).of_eq rfl
          | some co =>
            have hcoU : co ∈ U := hctx.sub co (by simp [optL])
            have hao : a ≠ co := fun h => haN (by simp [optL, h])
            have hbo : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
            exact (ProgStat.CCX haU hbU hcoU hab hao hbo ++ˢ ProgStat.CX haU hbU hab).of_eq rfl
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp [optL])
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
          have hca : ci ≠ a := fun h => haN (by simp [optL, h])
          cases cout with
          | none => exact (ProgStat.CX haU hbU hab ++ˢ ProgStat.CX hciU hbU hcb).of_eq rfl
          | some co =>
            have hcoU : co ∈ U := hctx.sub co (by simp [optL])
            have hco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
            have hbo : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
            have hao : a ≠ co := fun h => haN (by simp [optL, h])
            exact (ProgStat.CX hciU haU hca ++ˢ ProgStat.CX hciU hbU hcb ++ˢ
              ProgStat.CCX haU hbU hcoU hab hao hbo ++ˢ ProgStat.CX hciU hcoU hco ++ˢ
              ProgStat.CX hciU haU hca ++ˢ ProgStat.CX haU hbU hab).of_eq rfl
    | cons b' bs' =>
      cases carries with
      | nil => simp at hc
      | cons co cs =>
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hbo : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        have hctx_rec : CtxOK U ((b' :: bs') ++ cs ++ optL (some co) ++ optL cout) :=
          CtxOK.of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
        have htail_sub : ∀ w ∈ optWires A.tail, w ∈ optWires A := by
          intro w hw; cases A with
          | nil => simp [optWires] at hw
          | cons o os => cases o with | none => exact hw | some x => exact List.mem_cons_of_mem x hw
        have hdisj_rec : ∀ w ∈ optWires A.tail, w ∉ (b' :: bs') ++ cs ++ optL (some co) ++ optL cout := by
          intro w hw hm
          apply hdisj w (htail_sub w hw)
          simp only [optL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with ((h1 | h2) | h3) | h4
          · left; left; left; right; exact h1
          · left; left; right; right; exact h2
          · left; left; right; left; exact h3
          · right; exact h4
        have hrec := ih A.tail cs (some co) hctx_rec (fun w hw => hAU w (htail_sub w hw)) hdisj_rec (by simp at hc ⊢; omega)
        rw [← htail, Option.isSome_some] at hrec
        have hfwd : ProgStat U (addGidneyOptFwd (A.head?).join cin b co)
            (addGidneyOptFwdCnt ((A.head?).join).isSome cin.isSome) := by
          cases ha : (A.head?).join with
          | none =>
            cases cin with
            | none => exact ProgStat.nil U
            | some ci =>
              have hciU : ci ∈ U := hctx.sub ci (by simp [optL])
              have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              have hco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              exact (ProgStat.CCX hciU hbU hcoU hcb hco hbo).of_eq rfl
          | some a =>
            have haM : a ∈ optWires A := by
              cases A with | nil => simp at ha | cons o os => cases o <;> simp [optWires] at ha ⊢; exact Or.inl ha.symm
            have haU : a ∈ U := hAU a haM
            have haN := hdisj a haM
            have hab : a ≠ b := fun h => haN (by simp [h])
            have hao : a ≠ co := fun h => haN (by simp [h])
            cases cin with
            | none => exact (ProgStat.CCX haU hbU hcoU hab hao hbo).of_eq rfl
            | some ci =>
              have hciU : ci ∈ U := hctx.sub ci (by simp [optL])
              have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              have hco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              have hca : ci ≠ a := fun h => haN (by simp [optL, h])
              exact (ProgStat.CX hciU haU hca ++ˢ ProgStat.CX hciU hbU hcb ++ˢ
                ProgStat.CCX haU hbU hcoU hab hao hbo ++ˢ ProgStat.CX hciU hcoU hco ++ˢ
                ProgStat.CX hciU haU hca).of_eq rfl
        have hbwd : ProgStat U (addGidneyOptBwd (A.head?).join cin b co)
            (addGidneyOptBwdCnt ((A.head?).join).isSome cin.isSome) := by
          cases ha : (A.head?).join with
          | none =>
            cases cin with
            | none => exact ProgStat.nil U
            | some ci =>
              have hciU : ci ∈ U := hctx.sub ci (by simp [optL])
              have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              exact (ProgStat.measureX_CZ hcoU hciU hbU hcb ++ˢ ProgStat.CX hciU hbU hcb).of_eq rfl
          | some a =>
            have haM : a ∈ optWires A := by
              cases A with | nil => simp at ha | cons o os => cases o <;> simp [optWires] at ha ⊢; exact Or.inl ha.symm
            have haU : a ∈ U := hAU a haM
            have haN := hdisj a haM
            have hab : a ≠ b := fun h => haN (by simp [h])
            cases cin with
            | none => exact (ProgStat.measureX_CZ hcoU haU hbU hab ++ˢ ProgStat.CX haU hbU hab).of_eq rfl
            | some ci =>
              have hciU : ci ∈ U := hctx.sub ci (by simp [optL])
              have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              have hco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL, count_cons_eq]; try omega)
              have hmx : ProgStat U [.measureX co [] [.CZ a b, .CZ ci b]] ⟨0, 1, 3⟩ :=
                ProgStat.measureX hcoU (by simp [correctionWires])
                  (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption)
                  (by simp) (by simp [T4Challenge.correctionValid, hab, hcb])
              exact (ProgStat.CX hciU hcoU hco ++ˢ hmx ++ˢ ProgStat.CX haU hbU hab).of_eq rfl
        unfold addGidneyOpt addGidneyOptCnt
        rw [List.length_cons, List.length_cons, hhead]
        exact (hfwd ++ˢ hrec) ++ˢ hbwd

theorem v33OptWires_mem (u2 u3 u4 u5 neg w : Wire)
    (hw : w ∈ optWires (v33OptWires u2 u3 u4 u5 neg)) :
    w ∈ [u2, u3, u4, u5, neg] := by
  simp only [v33OptWires, List.replicate, List.cons_append, List.nil_append,
    optWires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem v33OptWires_mask (u2 u3 u4 u5 neg : Wire) :
    (v33OptWires u2 u3 u4 u5 neg).map Option.isSome = v33Mask := rfl

theorem subGidneyOpt_stat
    {U : List Wire} (A : List (Option Wire)) (B carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ optL cout))
    (hAU : ∀ w ∈ optWires A, w ∈ U)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (hc : B.length - 1 ≤ carries.length) :
    ProgStat U (subGidneyOpt A B carries cin cout)
      (subGidneyOptCnt (A.map Option.isSome) B.length cin.isSome cout.isSome) := by
  unfold subGidneyOpt subGidneyOptCnt
  have hN := notReg_stat B (fun w hw => hctx.sub w (by simp [hw]))
  exact hN ++ˢ addGidneyOpt_stat A B carries cin cout hctx hAU hdisj hc ++ˢ hN
end AddGidneyOptStat

/-- Pure-`Nat` shadow for `addKBCAux`: returns `(ok, counts, keptShape, outAv)`. -/
def addKBCAuxCnt : Nat → Nat → Nat → Nat → Bool → Bool → Nat →
    Bool × Counts × List (Nat × Nat) × Nat
  | 0, _, bLen, pos, _, _, av => (decide (pos ≥ bLen), Counts.zero, [], av)
  | fuel + 1, aLen, bLen, pos, hasCin, hasCout, av =>
      if pos ≥ bLen then (true, Counts.zero, [], av)
      else
        let rem := bLen - pos
        if rem - 1 ≤ av then
          (true, addGidneyCnt (aLen - pos) rem hasCin hasCout, [], av)
        else
          if av = 0 then (false, Counts.zero, [], 0)
          else
            let bsz := av
            let c1 := addGidneyCnt (min (aLen - pos) bsz) bsz hasCin true
            let (ok2, c2, ks, av') := addKBCAuxCnt fuel aLen bLen (pos + bsz) true hasCout (av - 1)
            (ok2, c1.add c2, (pos, bsz) :: ks, av')

def addKBCCnt (aLen bLen : Nat) (hasCin hasCout : Bool) (av : Nat) :=
  addKBCAuxCnt bLen aLen bLen 0 hasCin hasCout av

theorem addKBCAux_stat {U : List Wire} (fuel : Nat) (A B : List Wire) (pos : Nat)
    (curCin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ optL curCin ++ optL cout ++ pool))
    (hok : (addKBCAuxCnt fuel A.length B.length pos curCin.isSome cout.isSome pool.length).1 = true) :
    ProgStat U (addKBCAux fuel A B pos curCin cout pool).1
      (addKBCAuxCnt fuel A.length B.length pos curCin.isSome cout.isSome pool.length).2.1 ∧
    (addKBCAux fuel A B pos curCin cout pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (addKBCAuxCnt fuel A.length B.length pos curCin.isSome cout.isSome pool.length).2.2.1 ∧
    (addKBCAux fuel A B pos curCin cout pool).2.2.length =
      (addKBCAuxCnt fuel A.length B.length pos curCin.isSome cout.isSome pool.length).2.2.2 ∧
    ∀ w, ((addKBCAux fuel A B pos curCin cout pool).2.1.map BankEntry.kc).count w +
      (addKBCAux fuel A B pos curCin cout pool).2.2.count w = pool.count w := by
  induction fuel generalizing pos curCin pool with
  | zero =>
    refine ⟨ProgStat.nil U, rfl, rfl, fun w => by simp [addKBCAux]⟩
  | succ f ih =>
    unfold addKBCAuxCnt at hok ⊢
    unfold addKBCAux
    by_cases hge : pos ≥ B.length
    · simp only [hge, ↓reduceIte]
      exact ⟨ProgStat.nil U, rfl, trivial, fun w => by simp⟩
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hrem : B.length - pos - 1 ≤ pool.length
      · simp only [hrem, ↓reduceIte]
        have ha := alloc_spec (B.length - pos - 1) pool hrem
        have hrel := release_spec (alloc (B.length - pos - 1) pool).1 (alloc (B.length - pos - 1) pool).2
        have hctxG : CtxOK U (slice A pos B.length ++ slice B pos B.length ++
            (alloc (B.length - pos - 1) pool).1 ++ optL curCin ++ optL cout) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_slice_le A pos B.length w
            have h2 := count_slice_le B pos B.length w
            have h3 := ha.2.2 w
            simp only [List.count_append]; (clear * - h1 h2 h3; omega))
        have hBlen : (slice B pos B.length).length = B.length - pos :=
          slice_length_of_le B pos B.length (le_refl _)
        have hAlen : (slice A pos B.length).length = min (A.length - pos) (B.length - pos) :=
          slice_length A pos B.length
        have hG := addGidney_stat (slice A pos B.length) (slice B pos B.length)
          (alloc (B.length - pos - 1) pool).1 curCin cout hctxG (by (clear * - hBlen ha; omega))
        -- Note: addGidneyCnt (min (A.length - pos) rem) rem = addGidneyCnt (A.length - pos) rem
        have hMinEq : ∀ k aLen hc ho, addGidneyCnt (min aLen k) k hc ho = addGidneyCnt aLen k hc ho := by
          intro k
          induction k with
          | zero => intro _ _ _; rfl
          | succ m ihm =>
            intro aLen hc ho
            cases m with
            | zero =>
              have hlt : decide (0 < min aLen 1) = decide (0 < aLen) := by
                by_cases h0 : 0 < aLen <;> simp [h0]
              simp only [addGidneyCnt, hlt]
            | succ m' =>
              have hlt : decide (0 < min aLen (m' + 2)) = decide (0 < aLen) := by
                by_cases h0 : 0 < aLen <;> simp [h0]
              have hsub : min aLen (m' + 2) - 1 = min (aLen - 1) (m' + 1) := by (clear * -; omega)
              simp only [addGidneyCnt, hlt, hsub, ihm]
        rw [hAlen, hBlen, hMinEq] at hG
        refine ⟨hG, rfl, by (clear * - ha hrel hrem; omega), fun w => ?_⟩
        simp only [List.map_nil, List.count_nil, zero_add]
        rw [hrel.2 w, ha.2.2 w]
      · simp only [hrem, ↓reduceIte] at hok ⊢
        have havPos : pool.length ≠ 0 := by
          intro h0; simp [h0] at hok
        simp only [havPos, ↓reduceIte] at hok ⊢
        set bsz := pool.length
        have ha1 := alloc1_spec pool (by (clear * - havPos; omega))
        set kc := (alloc1 pool).1
        set p1 := (alloc1 pool).2
        have ha2 := alloc_spec (bsz - 1) p1 (by (clear * - ha1; omega))
        set cs := (alloc (bsz - 1) p1).1
        set p2 := (alloc (bsz - 1) p1).2
        have hrel := release_spec cs p2
        set p3 := release cs p2
        have hp3len : p3.length = bsz - 1 := by (clear * - ha1 ha2 hrel; omega)
        have hp3cnt : ∀ w, [kc].count w + p3.count w = pool.count w := fun w => by
          have h1 := ha1.2 w; have h2 := ha2.2.2 w; have h3 := hrel.2 w; (clear * - h1 h2 h3; omega)
        have hctxG : CtxOK U (slice A pos (pos + bsz) ++ slice B pos (pos + bsz) ++
            cs ++ optL curCin ++ optL (some kc)) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_slice_le A pos (pos + bsz) w
            have h2 := count_slice_le B pos (pos + bsz) w
            have h3 := ha1.2 w; have h4 := ha2.2.2 w
            simp only [List.count_append, optL_some]; (clear * - h1 h2 h3 h4; omega))
        have hBlen : (slice B pos (pos + bsz)).length = bsz := by
          rw [slice_length]; (clear * - hrem; omega)
        have hAlen : (slice A pos (pos + bsz)).length = min (A.length - pos) bsz := by
          rw [slice_length]; congr 1; (clear * -; omega)
        have hG := addGidney_stat (slice A pos (pos + bsz)) (slice B pos (pos + bsz))
          cs curCin (some kc) hctxG (by (clear * - hBlen ha2; omega))
        rw [hAlen, hBlen] at hG
        have hctxRec : CtxOK U (A ++ B ++ optL (some kc) ++ optL cout ++ p3) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := hp3cnt w; simp only [List.count_append, optL_some]; (clear * - h1; omega))
        have hokRec : (addKBCAuxCnt f A.length B.length (pos + bsz) true cout.isSome p3.length).1 = true := by
          rw [hp3len]; exact hok
        have hrec := ih (pos + bsz) (some kc) p3 hctxRec hokRec
        simp only [Option.isSome_some, hp3len] at hrec
        refine ⟨ProgStat.append hG hrec.1, ?_, hrec.2.2.1, fun w => ?_⟩
        · simp only [List.map_cons, hrec.2.1]
        · change ((kc :: (addKBCAux f A B (pos + bsz) (some kc) cout p3).2.1.map BankEntry.kc)).count w +
              (addKBCAux f A B (pos + bsz) (some kc) cout p3).2.2.count w = pool.count w
          simp only [count_cons_eq, List.count_nil]
          have h1 := hp3cnt w; have h2 := hrec.2.2.2 w
          simp only [count_cons_eq, List.count_nil] at h1
          (clear * - h1 h2; omega)

def buildRevBanksCnt (n curPos : Nat) (hasCin hasCout : Bool) :
    List (Nat × Nat) → List (Nat × Nat × Bool × Bool × Bool)
  | [] => if curPos < n then [(curPos, n - curPos, hasCin, hasCout, false)] else []
  | (_, bsz) :: es =>
      (curPos, bsz, hasCin, true, true) :: buildRevBanksCnt n (curPos + bsz) true hasCout es

def addKBCRevLoopCnt (aLen bLen : Nat) :
    List (Nat × Nat × Bool × Bool × Bool) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz, hasCin, hasCout, isKept) :: bks, av =>
      let ok1 := decide (bsz - 1 ≤ av ∧ pos + bsz ≤ bLen)
      let c1 := subGidneyCnt (min (aLen - pos) bsz) bsz hasCin hasCout
      let av' := if isKept && hasCout then av + 1 else av
      let (ok2, c2, avFin) := addKBCRevLoopCnt aLen bLen bks av'
      (ok1 && ok2, c1.add c2, avFin)

def addKBCRevCnt (aLen bLen : Nat) (ks : List (Nat × Nat)) (hasCin hasCout : Bool) (av : Nat) :=
  addKBCRevLoopCnt aLen bLen (buildRevBanksCnt bLen 0 hasCin hasCout ks).reverse av

def revBankWires (bks : List RevBank) : List Wire :=
  bks.flatMap (fun bk => if bk.isKept then optL bk.bcout else [])

def revBankShape (bk : RevBank) : Nat × Nat × Bool × Bool × Bool :=
  (bk.pos, bk.bsz, bk.bcin.isSome, bk.bcout.isSome, bk.isKept)

def RevBanksInv (ext : List Wire) : List RevBank → Prop
  | [] => True
  | bk :: bks =>
      (∀ w, (optL bk.bcin ++ optL bk.bcout).count w ≤ (ext ++ revBankWires (bk :: bks)).count w) ∧
      RevBanksInv ext bks

theorem revBankWires_append (l1 l2 : List RevBank) :
    revBankWires (l1 ++ l2) = revBankWires l1 ++ revBankWires l2 :=
  List.flatMap_append

theorem revBankWires_cons (bk : RevBank) (bks : List RevBank) :
    revBankWires (bk :: bks) = (if bk.isKept then optL bk.bcout else []) ++ revBankWires bks := rfl

theorem revBankWires_reverse_count (l : List RevBank) (w : Wire) :
    (revBankWires l.reverse).count w = (revBankWires l).count w := by
  induction l with
  | nil => rfl
  | cons bk bks ih =>
    rw [List.reverse_cons, revBankWires_append, revBankWires_cons, List.count_append,
      List.count_append, ih, revBankWires_cons, List.count_append]
    simp only [revBankWires, List.flatMap_nil, List.count_nil]
    (clear * -; omega)

theorem RevBanksInv_mono {ext1 ext2 : List Wire} {bks : List RevBank}
    (h : RevBanksInv ext1 bks)
    (hle : ∀ w, ext1.count w ≤ ext2.count w) : RevBanksInv ext2 bks := by
  induction bks with
  | nil => trivial
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h.2⟩
    have h1 := h.1 w
    have h2 := hle w
    simp only [List.count_append] at h1 ⊢
    (clear * - h1 h2; omega)

theorem RevBanksInv_append {ext : List Wire} {l1 l2 : List RevBank}
    (h1 : RevBanksInv (ext ++ revBankWires l2) l1) (h2 : RevBanksInv ext l2) :
    RevBanksInv ext (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h1.2⟩
    have hb := h1.1 w
    change (optL bk.bcin ++ optL bk.bcout).count w ≤ (ext ++ revBankWires (bk :: (rest ++ l2))).count w
    rw [revBankWires_cons, revBankWires_append]
    rw [revBankWires_cons] at hb
    simp only [List.count_append] at hb ⊢
    (clear * - hb; omega)

theorem buildRevBanks_rev_spec (n curPos : Nat) (curCin cout : Option Wire) (kept : List BankEntry) :
    let bks := buildRevBanks n curPos curCin cout kept
    bks.map revBankShape =
      buildRevBanksCnt n curPos curCin.isSome cout.isSome (kept.map (fun e => (e.pos, e.bsz))) ∧
    (∀ w, (revBankWires bks.reverse).count w = (kept.map BankEntry.kc).count w) ∧
    RevBanksInv (optL curCin ++ optL cout) bks.reverse := by
  induction kept generalizing curPos curCin with
  | nil =>
    simp only [buildRevBanks, buildRevBanksCnt, List.map_nil]
    by_cases hlt : curPos < n
    · simp only [hlt, ↓reduceIte, List.map_cons, List.map_nil, revBankShape, List.reverse_cons,
        List.reverse_nil, List.nil_append]
      refine ⟨trivial, fun w => by simp [revBankWires], ?_⟩
      refine ⟨fun w => by simp [revBankWires], trivial⟩
    · simp only [hlt, ↓reduceIte, List.map_nil, List.reverse_nil, revBankWires, List.flatMap_nil,
        RevBanksInv, implies_true, and_self]
  | cons e es ih =>
    unfold buildRevBanks buildRevBanksCnt
    have hrec := ih (curPos + e.bsz) (some e.kc)
    dsimp only at hrec
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, revBankShape, Option.isSome_some, hrec.1]
    · intro w
      rw [List.reverse_cons, revBankWires_append, List.count_append, hrec.2.1 w]
      simp only [revBankWires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, optL_some,
        List.append_nil, List.map_cons, count_cons_eq, List.count_nil]
      (clear * -; omega)
    · rw [List.reverse_cons]
      apply RevBanksInv_append
      · refine RevBanksInv_mono hrec.2.2 (fun w => ?_)
        simp only [revBankWires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, optL_some,
          List.append_nil, List.count_append]
        (clear * -; omega)
      · refine ⟨fun w => ?_, trivial⟩
        simp only [revBankWires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, optL_some,
          List.append_nil, List.count_append]
        (clear * -; omega)

theorem addKBCRevLoop_stat {U : List Wire} (A B ext : List Wire) (bks : List RevBank) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ ext ++ revBankWires bks ++ pool))
    (hinv : RevBanksInv ext bks)
    (hok : (addKBCRevLoopCnt A.length B.length (bks.map revBankShape) pool.length).1 = true) :
    ProgStat U (addKBCRevLoop A B bks pool).1
      (addKBCRevLoopCnt A.length B.length (bks.map revBankShape) pool.length).2.1 ∧
    (addKBCRevLoop A B bks pool).2.length =
      (addKBCRevLoopCnt A.length B.length (bks.map revBankShape) pool.length).2.2 ∧
    ∀ w, (addKBCRevLoop A B bks pool).2.count w = (revBankWires bks).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [addKBCRevLoop, addKBCRevLoopCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp [revBankWires]⟩
  | cons bk rest ih =>
    unfold addKBCRevLoopCnt at hok ⊢
    unfold addKBCRevLoop
    simp only [List.map_cons, revBankShape, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨hbsz, hbound⟩, hokRest⟩ := hok
    have ha := alloc_spec (bk.bsz - 1) pool hbsz
    set cs := (alloc (bk.bsz - 1) pool).1
    set p1 := (alloc (bk.bsz - 1) pool).2
    have hrel := release_spec cs p1
    set p2 := release cs p1
    have hp2len : p2.length = pool.length := by (clear * - ha hbsz hrel; omega)
    have hp2cnt : ∀ w, p2.count w = pool.count w := fun w => by
      rw [hrel.2 w, ha.2.2 w]
    have hctxSub : CtxOK U (slice A bk.pos (bk.pos + bk.bsz) ++
        slice B bk.pos (bk.pos + bk.bsz) ++ cs ++ optL bk.bcin ++ optL bk.bcout) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le A bk.pos (bk.pos + bk.bsz) w
        have h2 := count_slice_le B bk.pos (bk.pos + bk.bsz) w
        have h3 := ha.2.2 w
        have h4 := hinv.1 w
        simp only [List.count_append] at h4 ⊢
        (clear * - h1 h2 h3 h4; omega))
    have hBlen : (slice B bk.pos (bk.pos + bk.bsz)).length = bk.bsz := by
      rw [slice_length]; (clear * - hbound; omega)
    have hAlen : (slice A bk.pos (bk.pos + bk.bsz)).length = min (A.length - bk.pos) bk.bsz := by
      rw [slice_length]; congr 1; (clear * -; omega)
    have hSub := subGidney_stat (slice A bk.pos (bk.pos + bk.bsz))
      (slice B bk.pos (bk.pos + bk.bsz)) cs bk.bcin bk.bcout hctxSub (by (clear * - hBlen ha; omega))
    rw [hAlen, hBlen] at hSub
    set p3 : Pool :=
      if bk.isKept then
        match bk.bcout with
        | some kc => release1 kc p2
        | none => p2
      else p2
    have hp3 : p3.length = (if bk.isKept = true ∧ bk.bcout.isSome = true then pool.length + 1 else pool.length) ∧
        ∀ w, p3.count w = (if bk.isKept then optL bk.bcout else []).count w + pool.count w := by
      cases hk : bk.isKept with
      | false => simp [p3, hk, hp2len, hp2cnt]
      | true =>
        cases ho : bk.bcout with
        | none => simp [p3, hk, ho, hp2len, hp2cnt]
        | some kc =>
          simp only [p3, hk, ho, ↓reduceIte, Option.isSome_some, and_self, optL_some]
          have hr1 := release1_spec kc p2
          exact ⟨by (clear * - ha hbsz hr1 hrel; omega), fun w => by rw [hr1.2 w, hp2cnt w]⟩
    have hctxNext : CtxOK U (A ++ B ++ ext ++ revBankWires rest ++ p3) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := hp3.2 w
        simp only [revBankWires, List.flatMap_cons, List.count_append] at h1 ⊢
        (clear * - h1; omega))
    have hokNext : (addKBCRevLoopCnt A.length B.length (rest.map revBankShape) p3.length).1 = true := by
      rw [hp3.1]; exact hokRest
    have hrec := ih p3 hctxNext hinv.2 hokNext
    rw [hp3.1] at hrec
    refine ⟨ProgStat.append hSub hrec.1, hrec.2.1, fun w => ?_⟩
    change (addKBCRevLoop A B rest p3).2.count w = (revBankWires (bk :: rest)).count w + pool.count w
    rw [hrec.2.2 w, hp3.2 w, revBankWires_cons, List.count_append]
    (clear * -; omega)

theorem addKBC_stat {U : List Wire} (A B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ optL cin ++ optL cout ++ pool))
    (hok : (addKBCCnt A.length B.length cin.isSome cout.isSome pool.length).1 = true) :
    ProgStat U (addKBC A B cin cout pool).1
      (addKBCCnt A.length B.length cin.isSome cout.isSome pool.length).2.1 ∧
    (addKBC A B cin cout pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (addKBCCnt A.length B.length cin.isSome cout.isSome pool.length).2.2.1 ∧
    (addKBC A B cin cout pool).2.2.length =
      (addKBCCnt A.length B.length cin.isSome cout.isSome pool.length).2.2.2 ∧
    ∀ w, ((addKBC A B cin cout pool).2.1.map BankEntry.kc).count w +
      (addKBC A B cin cout pool).2.2.count w = pool.count w :=
  addKBCAux_stat B.length A B 0 cin cout pool hctx hok

theorem addKBCRev_stat {U : List Wire} (A B : List Wire) (kept : List BankEntry)
    (cin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ optL cin ++ optL cout ++ kept.map BankEntry.kc ++ pool))
    (hok : (addKBCRevCnt A.length B.length (kept.map (fun e => (e.pos, e.bsz)))
      cin.isSome cout.isSome pool.length).1 = true) :
    ProgStat U (addKBCRev A B kept cin cout pool).1
      (addKBCRevCnt A.length B.length (kept.map (fun e => (e.pos, e.bsz)))
        cin.isSome cout.isSome pool.length).2.1 ∧
    (addKBCRev A B kept cin cout pool).2.length =
      (addKBCRevCnt A.length B.length (kept.map (fun e => (e.pos, e.bsz)))
        cin.isSome cout.isSome pool.length).2.2 ∧
    ∀ w, (addKBCRev A B kept cin cout pool).2.count w =
      (kept.map BankEntry.kc).count w + pool.count w := by
  have hbr := buildRevBanks_rev_spec B.length 0 cin cout kept
  dsimp only at hbr
  set bks := buildRevBanks B.length 0 cin cout kept
  have hshape : bks.reverse.map revBankShape =
      (buildRevBanksCnt B.length 0 cin.isSome cout.isSome (kept.map (fun e => (e.pos, e.bsz)))).reverse := by
    rw [List.map_reverse, hbr.1]
  have hctxL : CtxOK U (A ++ B ++ (optL cin ++ optL cout) ++ revBankWires bks.reverse ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by
      have hw := hbr.2.1 w
      simp only [List.count_append]; (clear * - hw; omega))
  have hokL : (addKBCRevLoopCnt A.length B.length (bks.reverse.map revBankShape) pool.length).1 = true := by
    rw [hshape]; exact hok
  have hL := addKBCRevLoop_stat A B (optL cin ++ optL cout) bks.reverse pool hctxL hbr.2.2 hokL
  unfold addKBCRev addKBCRevCnt
  rw [hshape] at hL
  exact ⟨hL.1, hL.2.1, fun w => by rw [hL.2.2 w, hbr.2.1 w]⟩

def subKBCCnt (aLen bLen : Nat) (hasCin hasCout : Bool) (av : Nat) :=
  let s := addKBCCnt aLen bLen hasCin hasCout av
  (s.1, ((⟨0, 0, bLen⟩ : Counts).add s.2.1).add ⟨0, 0, bLen⟩, s.2.2.1, s.2.2.2)

theorem subKBC_stat {U : List Wire} (A B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ optL cin ++ optL cout ++ pool))
    (hok : (subKBCCnt A.length B.length cin.isSome cout.isSome pool.length).1 = true) :
    ProgStat U (subKBC A B cin cout pool).1
      (subKBCCnt A.length B.length cin.isSome cout.isSome pool.length).2.1 ∧
    (subKBC A B cin cout pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (subKBCCnt A.length B.length cin.isSome cout.isSome pool.length).2.2.1 ∧
    (subKBC A B cin cout pool).2.2.length =
      (subKBCCnt A.length B.length cin.isSome cout.isSome pool.length).2.2.2 ∧
    ∀ w, ((subKBC A B cin cout pool).2.1.map BankEntry.kc).count w +
      (subKBC A B cin cout pool).2.2.count w = pool.count w := by
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  have ha := addKBC_stat A B cin cout pool hctx hok
  unfold subKBC subKBCCnt
  exact ⟨ProgStat.append (ProgStat.append (notReg_stat B hB) ha.1) (notReg_stat B hB),
    ha.2.1, ha.2.2.1, ha.2.2.2⟩

def subKBCRevCnt (aLen bLen : Nat) (ks : List (Nat × Nat)) (hasCin hasCout : Bool) (av : Nat) :=
  let s := addKBCRevCnt aLen bLen ks hasCin hasCout av
  (s.1, ((⟨0, 0, bLen⟩ : Counts).add s.2.1).add ⟨0, 0, bLen⟩, s.2.2)

theorem subKBCRev_stat {U : List Wire} (A B : List Wire) (kept : List BankEntry)
    (cin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ optL cin ++ optL cout ++ kept.map BankEntry.kc ++ pool))
    (hok : (subKBCRevCnt A.length B.length (kept.map (fun e => (e.pos, e.bsz)))
      cin.isSome cout.isSome pool.length).1 = true) :
    ProgStat U (subKBCRev A B kept cin cout pool).1
      (subKBCRevCnt A.length B.length (kept.map (fun e => (e.pos, e.bsz)))
        cin.isSome cout.isSome pool.length).2.1 ∧
    (subKBCRev A B kept cin cout pool).2.length =
      (subKBCRevCnt A.length B.length (kept.map (fun e => (e.pos, e.bsz)))
        cin.isSome cout.isSome pool.length).2.2 ∧
    ∀ w, (subKBCRev A B kept cin cout pool).2.count w =
      (kept.map BankEntry.kc).count w + pool.count w := by
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  have ha := addKBCRev_stat A B kept cin cout pool hctx hok
  unfold subKBCRev subKBCRevCnt
  exact ⟨ProgStat.append (ProgStat.append (notReg_stat B hB) ha.1) (notReg_stat B hB),
    ha.2.1, ha.2.2⟩

def rsubKBCCnt (sLen dLen av : Nat) :=
  if av = 0 then (false, Counts.zero, ([] : List (Nat × Nat)), 0)
  else
    let s := addKBCCnt sLen dLen true false (av - 1)
    (s.1, (((⟨0, 0, dLen⟩ : Counts).add ⟨0, 0, 1⟩).add s.2.1).add ⟨0, 0, 1⟩, s.2.2.1, s.2.2.2 + 1)

theorem rsubKBC_stat {U : List Wire} (src dst : List Wire) (pool : Pool)
    (hctx : CtxOK U (src ++ dst ++ pool))
    (hok : (rsubKBCCnt src.length dst.length pool.length).1 = true) :
    ProgStat U (rsubKBC src dst pool).1
      (rsubKBCCnt src.length dst.length pool.length).2.1 ∧
    (rsubKBC src dst pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (rsubKBCCnt src.length dst.length pool.length).2.2.1 ∧
    (rsubKBC src dst pool).2.2.length =
      (rsubKBCCnt src.length dst.length pool.length).2.2.2 ∧
    ∀ w, ((rsubKBC src dst pool).2.1.map BankEntry.kc).count w +
      (rsubKBC src dst pool).2.2.count w = pool.count w := by
  unfold rsubKBCCnt at hok ⊢
  unfold rsubKBC
  have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
  simp only [hav, ↓reduceIte] at hok ⊢
  have ha1 := alloc1_spec pool (by (clear * - hav; omega))
  set w1 := (alloc1 pool).1
  set p1 := (alloc1 pool).2
  have hw1U : w1 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
    have hz5 := ha1.2 w; simp only [List.count_append]; (clear * - hz5; omega))
  have hdstU : ∀ w ∈ dst, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  have hctxA : CtxOK U (src ++ dst ++ optL (some w1) ++ optL none ++ p1) :=
    CtxOK.of_count_le hctx (fun w => by
      have hz6 := ha1.2 w; simp only [List.count_append, optL_some, optL_none, List.count_nil]; (clear * - hz6; omega))
  have hokA : (addKBCCnt src.length dst.length true false p1.length).1 = true := by
    rw [ha1.1]; exact hok
  have hA := addKBC_stat src dst (some w1) none p1 hctxA hokA
  simp only [Option.isSome_some, Option.isSome_none, ha1.1] at hA
  have hrel := release1_spec w1 (addKBC src dst (some w1) none p1).2.2
  refine ⟨ProgStat.append (ProgStat.append (ProgStat.append (notReg_stat dst hdstU) (ProgStat.X hw1U))
    hA.1) (ProgStat.X hw1U), hA.2.1, by rw [hrel.1, hA.2.2.1], fun w => ?_⟩
  change ((addKBC src dst (some w1) none p1).2.1.map BankEntry.kc).count w +
      (release1 w1 (addKBC src dst (some w1) none p1).2.2).count w = pool.count w
  rw [hrel.2 w]
  have h1 := ha1.2 w; have h2 := hA.2.2.2 w; (clear * - h1 h2; omega)

def rsubKBCRevCnt (sLen dLen : Nat) (ks : List (Nat × Nat)) (av : Nat) :=
  if av = 0 then (false, Counts.zero, 0)
  else
    let s := addKBCRevCnt sLen dLen ks true false (av - 1)
    (s.1, (((⟨0, 0, 1⟩ : Counts).add s.2.1).add ⟨0, 0, 1⟩).add ⟨0, 0, dLen⟩, s.2.2 + 1)

theorem rsubKBCRev_stat {U : List Wire} (src dst : List Wire) (kept : List BankEntry) (pool : Pool)
    (hctx : CtxOK U (src ++ dst ++ kept.map BankEntry.kc ++ pool))
    (hok : (rsubKBCRevCnt src.length dst.length (kept.map (fun e => (e.pos, e.bsz))) pool.length).1 = true) :
    ProgStat U (rsubKBCRev src dst kept pool).1
      (rsubKBCRevCnt src.length dst.length (kept.map (fun e => (e.pos, e.bsz))) pool.length).2.1 ∧
    (rsubKBCRev src dst kept pool).2.length =
      (rsubKBCRevCnt src.length dst.length (kept.map (fun e => (e.pos, e.bsz))) pool.length).2.2 ∧
    ∀ w, (rsubKBCRev src dst kept pool).2.count w =
      (kept.map BankEntry.kc).count w + pool.count w := by
  unfold rsubKBCRevCnt at hok ⊢
  unfold rsubKBCRev
  have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
  simp only [hav, ↓reduceIte] at hok ⊢
  have ha1 := alloc1_spec pool (by (clear * - hav; omega))
  set w1 := (alloc1 pool).1
  set p1 := (alloc1 pool).2
  have hw1U : w1 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
    have hz7 := ha1.2 w; simp only [List.count_append]; (clear * - hz7; omega))
  have hdstU : ∀ w ∈ dst, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  have hctxA : CtxOK U (src ++ dst ++ optL (some w1) ++ optL none ++ kept.map BankEntry.kc ++ p1) :=
    CtxOK.of_count_le hctx (fun w => by
      have hz8 := ha1.2 w; simp only [List.count_append, optL_some, optL_none, List.count_nil]; (clear * - hz8; omega))
  have hokA : (addKBCRevCnt src.length dst.length (kept.map (fun e => (e.pos, e.bsz)))
      true false p1.length).1 = true := by
    rw [ha1.1]; exact hok
  have hA := addKBCRev_stat src dst kept (some w1) none p1 hctxA hokA
  simp only [Option.isSome_some, Option.isSome_none, ha1.1] at hA
  have hrel := release1_spec w1 (addKBCRev src dst kept (some w1) none p1).2
  refine ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.X hw1U) hA.1) (ProgStat.X hw1U))
    (notReg_stat dst hdstU), by rw [hrel.1, hA.2.1], fun w => ?_⟩
  rw [hrel.2 w]
  have h1 := ha1.2 w; have h2 := hA.2.2 w; (clear * - h1 h2; omega)

/-! ### Out-of-Place Adder & Uncompute -/

def addOopCarriesCnt (aLen bLen : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, _ => Counts.zero
  | n + 2, hasCin =>
      let hasA := decide (0 < aLen)
      let hasB := decide (0 < bLen)
      let step : Counts :=
        match hasA, hasB, hasCin with
        | true,  true,  false => ⟨1, 0, 1⟩
        | true,  true,  true  => ⟨1, 0, 6⟩
        | true,  false, true  => ⟨1, 0, 1⟩
        | false, true,  true  => ⟨1, 0, 1⟩
        | _,     _,     _     => Counts.zero
      step.add (addOopCarriesCnt (aLen - 1) (bLen - 1) (n + 1) true)

theorem addOopCarries_stat {U : List Wire} (A B Z : List Wire) (cin : Option Wire)
    (hctx : CtxOK U (A ++ B ++ Z.tail ++ optL cin)) :
    ProgStat U (addOopCarries A B Z cin) (addOopCarriesCnt A.length B.length Z.length cin.isSome) := by
  induction Z generalizing A B cin with
  | nil => exact ProgStat.nil U
  | cons z zs ih =>
    cases zs with
    | nil => exact ProgStat.nil U
    | cons z' zs' =>
      simp only [List.tail_cons] at hctx
      have hz' : z' ∈ U := hctx.sub z' (by simp)
      have hctxNext : CtxOK U (A.tail ++ B.tail ++ (z' :: zs').tail ++ optL (some z')) :=
        CtxOK.of_count_le hctx (fun w => by
          have ha : A.tail.count w ≤ A.count w := by
            cases A with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
          have hb : B.tail.count w ≤ B.count w := by
            cases B with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - ha hb; omega))
      have hrec := ih A.tail B.tail (some z') hctxNext
      simp only [List.length_tail, Option.isSome_some] at hrec
      unfold addOopCarries addOopCarriesCnt
      cases A with
      | nil =>
        cases B with
        | nil =>
          simpa only [List.head?_nil, List.tail_nil, List.length_nil, Nat.lt_irrefl, decide_false,
            Nat.zero_sub, List.nil_append, Counts.zero_add] using hrec
        | cons b bs =>
          have hb : b ∈ U := hctx.sub b (by simp)
          have hbz : b ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          cases cin with
          | none =>
            simpa only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
              List.length_nil, List.length_cons, Nat.lt_irrefl, Nat.zero_lt_succ, decide_false,
              decide_true, Option.isSome_none, Nat.zero_sub, Nat.add_sub_cancel,
              List.nil_append, Counts.zero_add] using hrec
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hbc : b ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcz : ci ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CCX hb hci hz' hbc hbz hcz) hrec).of_eq (by
              simp [Nat.zero_sub, Nat.add_sub_cancel])
      | cons a as =>
        have ha : a ∈ U := hctx.sub a (by simp)
        have haz : a ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        cases B with
        | nil =>
          cases cin with
          | none =>
            simpa only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
              List.length_nil, List.length_cons, Nat.lt_irrefl, Nat.zero_lt_succ, decide_false,
              decide_true, Option.isSome_none, Nat.zero_sub, Nat.add_sub_cancel,
              List.nil_append, Counts.zero_add] using hrec
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hac : a ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcz : ci ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CCX ha hci hz' hac haz hcz) hrec).of_eq (by
              simp [Nat.zero_sub, Nat.add_sub_cancel])
        | cons b bs =>
          have hb : b ∈ U := hctx.sub b (by simp)
          have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hbz : b ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CCX ha hb hz' hab haz hbz) hrec).of_eq (by
              simp [Nat.add_sub_cancel])
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hca : ci ≠ a := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hcz : ci ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hst : ProgStat U [.CX ci a, .CX ci b, .CCX a b z', .CX ci z', .CX ci a, .CX ci b] ⟨1, 0, 6⟩ :=
              (ProgStat.append (ProgStat.CX hci ha hca)
                (ProgStat.append (ProgStat.CX hci hb hcb)
                  (ProgStat.append (ProgStat.CCX ha hb hz' hab haz hbz)
                    (ProgStat.append (ProgStat.CX hci hz' hcz)
                      (ProgStat.append (ProgStat.CX hci ha hca) (ProgStat.CX hci hb hcb)))))).of_eq rfl
            exact (ProgStat.append hst hrec).of_eq (by simp [Nat.add_sub_cancel])

def addOutOfPlaceCnt (aLen bLen zLen : Nat) : Counts :=
  ((addOopCarriesCnt aLen bLen zLen false).add ⟨0, 0, min aLen zLen⟩).add ⟨0, 0, min bLen zLen⟩

theorem addOutOfPlace_stat {U : List Wire} (A B Z : List Wire)
    (hctx : CtxOK U (A ++ B ++ Z)) :
    ProgStat U (addOutOfPlace A B Z) (addOutOfPlaceCnt A.length B.length Z.length) := by
  have h1 : CtxOK U (A ++ B ++ Z.tail ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have hz : Z.tail.count w ≤ Z.count w := by
        cases Z with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
      simp only [List.count_append, optL_none, List.count_nil]; (clear * - hz; omega))
  have h2 : CtxOK U (A ++ Z) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h3 : CtxOK U (B ++ Z) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  unfold addOutOfPlace addOutOfPlaceCnt
  exact ProgStat.append (ProgStat.append (addOopCarries_stat A B Z none h1) (copyReg_stat A Z h2))
    (copyReg_stat B Z h3)

/-- Count the specialized first carry only when both inputs and two output bits exist. -/
def addOddOutOfPlaceCnt (a b z : Nat) : Counts :=
  let c := addOutOfPlaceCnt a b z
  if 0 < a ∧ 0 < b ∧ 2 ≤ z then {c with tc := c.tc - 1} else c

theorem addOddOutOfPlace_stat {U : List Wire} (A B Z : List Wire)
    (hctx : CtxOK U (A ++ B ++ Z)) :
    ProgStat U (addOddOutOfPlace A B Z) (addOddOutOfPlaceCnt A.length B.length Z.length) := by
  have h := addOutOfPlace_stat A B Z hctx
  cases A with
  | nil => simpa [addOddOutOfPlace, addOddOutOfPlaceCnt] using h
  | cons a as =>
    cases B with
    | nil => simpa [addOddOutOfPlace, addOddOutOfPlaceCnt] using h
    | cons b bs =>
      cases Z with
      | nil => simpa [addOddOutOfPlace, addOddOutOfPlaceCnt] using h
      | cons z zs =>
        cases zs with
        | nil => simpa [addOddOutOfPlace, addOddOutOfPlaceCnt] using h
        | cons t ts =>
          let tail := addOopCarries as bs (t :: ts) (some t) ++
            copyReg (a :: as) (z :: t :: ts) ++ copyReg (b :: bs) (z :: t :: ts)
          change ProgStat U (.CCX a b t :: tail) _ at h
          change ProgStat U (.CX b t :: tail) _
          simp only [addOddOutOfPlaceCnt, List.length_cons, Nat.zero_lt_succ,
            Nat.succ_le_succ_iff, Nat.zero_le, and_self, if_true]
          refine ⟨?_, ?_, ?_, h.mc, h.sl⟩
          · intro w hw
            apply h.sub w
            simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hw ⊢
            tauto
          · intro i hi
            rcases List.mem_cons.mp hi with rfl | hi
            · exact (h.phys _ List.mem_cons_self).2.2
            · exact h.phys _ (List.mem_cons_of_mem _ hi)
          · have ht := h.tc
            change 1 + toffoliCount tail = _ at ht
            simp only [List.length_cons] at ht
            change toffoliCount tail = _ - 1
            omega

def uncompOopCarriesCnt (aLen bLen : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, _ => Counts.zero
  | n + 2, hasCin =>
      let hasA := decide (0 < aLen)
      let hasB := decide (0 < bLen)
      let step : Counts :=
        match hasA, hasB, hasCin with
        | true,  true,  false => ⟨0, 1, 2⟩
        | true,  true,  true  => ⟨0, 1, 4⟩
        | true,  false, true  => ⟨0, 1, 2⟩
        | false, true,  true  => ⟨0, 1, 2⟩
        | _,     _,     _     => Counts.zero
      (uncompOopCarriesCnt (aLen - 1) (bLen - 1) (n + 1) true).add step

theorem uncompOopCarries_stat {U : List Wire} (A B Z : List Wire) (cin : Option Wire)
    (hctx : CtxOK U (A ++ B ++ Z.tail ++ optL cin)) :
    ProgStat U (uncompOopCarries A B Z cin) (uncompOopCarriesCnt A.length B.length Z.length cin.isSome) := by
  induction Z generalizing A B cin with
  | nil => exact ProgStat.nil U
  | cons z zs ih =>
    cases zs with
    | nil => exact ProgStat.nil U
    | cons z' zs' =>
      simp only [List.tail_cons] at hctx
      have hz' : z' ∈ U := hctx.sub z' (by simp)
      have hctxNext : CtxOK U (A.tail ++ B.tail ++ (z' :: zs').tail ++ optL (some z')) :=
        CtxOK.of_count_le hctx (fun w => by
          have ha : A.tail.count w ≤ A.count w := by
            cases A with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
          have hb : B.tail.count w ≤ B.count w := by
            cases B with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
          simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * - ha hb; omega))
      have hrec := ih A.tail B.tail (some z') hctxNext
      simp only [List.length_tail, Option.isSome_some] at hrec
      unfold uncompOopCarries uncompOopCarriesCnt
      cases A with
      | nil =>
        cases B with
        | nil =>
          simpa only [List.head?_nil, List.tail_nil, List.length_nil, Nat.lt_irrefl, decide_false,
            Nat.zero_sub, List.append_nil, Counts.add_zero] using hrec
        | cons b bs =>
          have hb : b ∈ U := hctx.sub b (by simp)
          cases cin with
          | none =>
            simpa only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
              List.length_nil, List.length_cons, Nat.lt_irrefl, Nat.zero_lt_succ, decide_false,
              decide_true, Option.isSome_none, Nat.zero_sub, Nat.add_sub_cancel,
              List.append_nil, Counts.add_zero] using hrec
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hbc : b ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.append hrec (ProgStat.measureX_CZ hz' hb hci hbc)).of_eq (by
              simp [Nat.zero_sub, Nat.add_sub_cancel])
      | cons a as =>
        have ha : a ∈ U := hctx.sub a (by simp)
        cases B with
        | nil =>
          cases cin with
          | none =>
            simpa only [List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
              List.length_nil, List.length_cons, Nat.lt_irrefl, Nat.zero_lt_succ, decide_false,
              decide_true, Option.isSome_none, Nat.zero_sub, Nat.add_sub_cancel,
              List.append_nil, Counts.add_zero] using hrec
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hac : a ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.append hrec (ProgStat.measureX_CZ hz' ha hci hac)).of_eq (by
              simp [Nat.zero_sub, Nat.add_sub_cancel])
        | cons b bs =>
          have hb : b ∈ U := hctx.sub b (by simp)
          have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          cases cin with
          | none =>
            exact (ProgStat.append hrec (ProgStat.measureX_CZ hz' ha hb hab)).of_eq (by
              simp [Nat.add_sub_cancel])
          | some ci =>
            have hci : ci ∈ U := hctx.sub ci (by simp)
            have hac : a ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            have hbc : b ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
            exact (ProgStat.append hrec (ProgStat.measureX_CZ3 hz' ha hb hci hab hac hbc)).of_eq (by
              simp [Nat.add_sub_cancel])

def uncomputeAddOop0TCnt (aLen bLen zLen : Nat) : Counts :=
  ((⟨0, 0, min aLen zLen⟩ : Counts).add ⟨0, 0, min bLen zLen⟩).add
    (uncompOopCarriesCnt aLen bLen zLen false)

theorem uncomputeAddOop0T_stat {U : List Wire} (A B Z : List Wire)
    (hctx : CtxOK U (A ++ B ++ Z)) :
    ProgStat U (uncomputeAddOop0T A B Z) (uncomputeAddOop0TCnt A.length B.length Z.length) := by
  have h1 : CtxOK U (A ++ Z) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h2 : CtxOK U (B ++ Z) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h3 : CtxOK U (A ++ B ++ Z.tail ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have hz : Z.tail.count w ≤ Z.count w := by
        cases Z with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
      simp only [List.count_append, optL_none, List.count_nil]; (clear * - hz; omega))
  unfold uncomputeAddOop0T uncomputeAddOop0TCnt
  exact ProgStat.append (ProgStat.append (copyReg_stat A Z h1) (copyReg_stat B Z h2))
    (uncompOopCarries_stat A B Z none h3)

def addShiftedOopCnt (aLen bLen shiftB zLen : Nat) : Counts :=
  (⟨0, 0, min (min shiftB aLen) (min shiftB zLen)⟩ : Counts).add
    (addOutOfPlaceCnt (aLen - shiftB) bLen (zLen - shiftB))

theorem addShiftedOop_stat {U : List Wire} (A B : List Wire) (shiftB : Nat) (Z : List Wire)
    (hctx : CtxOK U (A ++ B ++ Z)) :
    ProgStat U (addShiftedOop A B shiftB Z) (addShiftedOopCnt A.length B.length shiftB Z.length) := by
  have h1 : CtxOK U (A.take shiftB ++ Z.take shiftB) :=
    CtxOK.of_count_le hctx (fun w => by
      have hA := count_take_le A shiftB w; have hZ := count_take_le Z shiftB w
      simp only [List.count_append]; (clear * - hA hZ; omega))
  have h2 : CtxOK U (A.drop shiftB ++ B ++ Z.drop shiftB) :=
    CtxOK.of_count_le hctx (fun w => by
      have hA := count_drop_le A shiftB w; have hZ := count_drop_le Z shiftB w
      simp only [List.count_append]; (clear * - hA hZ; omega))
  unfold addShiftedOop addShiftedOopCnt
  have hc1 := copyReg_stat (A.take shiftB) (Z.take shiftB) h1
  have hc2 := addOutOfPlace_stat (A.drop shiftB) B (Z.drop shiftB) h2
  simp only [List.length_take, List.length_drop] at hc1 hc2
  exact ProgStat.append hc1 hc2

def uncomputeAddShiftedOop0TCnt (aLen bLen shiftB zLen : Nat) : Counts :=
  (uncomputeAddOop0TCnt (aLen - shiftB) bLen (zLen - shiftB)).add
    ⟨0, 0, min (min shiftB aLen) (min shiftB zLen)⟩

theorem uncomputeAddShiftedOop0T_stat {U : List Wire} (A B : List Wire) (shiftB : Nat) (Z : List Wire)
    (hctx : CtxOK U (A ++ B ++ Z)) :
    ProgStat U (uncomputeAddShiftedOop0T A B shiftB Z)
      (uncomputeAddShiftedOop0TCnt A.length B.length shiftB Z.length) := by
  have h1 : CtxOK U (A.drop shiftB ++ B ++ Z.drop shiftB) :=
    CtxOK.of_count_le hctx (fun w => by
      have hA := count_drop_le A shiftB w; have hZ := count_drop_le Z shiftB w
      simp only [List.count_append]; (clear * - hA hZ; omega))
  have h2 : CtxOK U (A.take shiftB ++ Z.take shiftB) :=
    CtxOK.of_count_le hctx (fun w => by
      have hA := count_take_le A shiftB w; have hZ := count_take_le Z shiftB w
      simp only [List.count_append]; (clear * - hA hZ; omega))
  unfold uncomputeAddShiftedOop0T uncomputeAddShiftedOop0TCnt
  have hc1 := uncomputeAddOop0T_stat (A.drop shiftB) B (Z.drop shiftB) h1
  have hc2 := copyReg_stat (A.take shiftB) (Z.take shiftB) h2
  simp only [List.length_take, List.length_drop] at hc1 hc2
  exact ProgStat.append hc1 hc2

/-! ### Borrow Chains, `absDiffOop`, and `oddAbsDiffHalf` -/

def borrowChainFwdCnt (aLen bLen : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | n + 1, hasBin =>
      let hasA := decide (0 < aLen)
      let hasB := decide (0 < bLen)
      let prePost : Counts := if hasA then ⟨0, 0, 2⟩ else Counts.zero
      let body : Counts :=
        match hasA, hasB, hasBin with
        | true,  true,  false => ⟨1, 0, 1⟩
        | true,  true,  true  => ⟨1, 0, 6⟩
        | true,  false, true  => ⟨1, 0, 1⟩
        | false, true,  false => ⟨0, 0, 1⟩
        | false, true,  true  => ⟨1, 0, 3⟩
        | _,     _,     _     => Counts.zero
      let nextBin := decide (0 < n)
      (prePost.add body).add (borrowChainFwdCnt (aLen - 1) (bLen - 1) n nextBin)

private theorem match_cons_eq_head? (ds : List Wire) :
    (match ds with | d' :: _ => some d' | [] => none) = ds.head? := by
  cases ds <;> rfl

private theorem borrowFwdStep_stat {U : List Wire} (A B : List Wire) (bin : Option Wire) (bOut : Wire) :
    CtxOK U (A ++ B ++ [bOut] ++ optL bin) →
    ProgStat U
      ((match A.head? with | some a => [.X a] | none => []) ++
       (match A.head?, B.head?, bin with
        | some a, some b, none    => [.CCX a b bOut]
        | some a, some b, some bi => [.CX bi a, .CX bi b, .CCX a b bOut, .CX bi bOut, .CX bi a, .CX bi b]
        | some a, none,   some bi => [.CCX a bi bOut]
        | none,   some b, none    => [.CX b bOut]
        | none,   some b, some bi => [.CX b bOut, .CX bi bOut, .CCX b bi bOut]
        | _,      _,      _       => []) ++
       (match A.head? with | some a => [.X a] | none => []))
      ((if decide (0 < A.length) then ⟨0, 0, 2⟩ else Counts.zero).add
       (match decide (0 < A.length), decide (0 < B.length), bin.isSome with
        | true,  true,  false => ⟨1, 0, 1⟩
        | true,  true,  true  => ⟨1, 0, 6⟩
        | true,  false, true  => ⟨1, 0, 1⟩
        | false, true,  false => ⟨0, 0, 1⟩
        | false, true,  true  => ⟨1, 0, 3⟩
        | _,     _,     _     => Counts.zero)) := by
  intro hCtxStep
  have hbOutU : bOut ∈ U := hCtxStep.sub bOut (by simp)
  cases A with
  | nil =>
    cases B with
    | nil => exact (ProgStat.nil U).of_eq (by simp [Counts.add, Counts.zero])
    | cons b bs =>
      have hb : b ∈ U := hCtxStep.sub b (by simp)
      have hbo : b ≠ bOut := CtxOK.ne_of_count_le hCtxStep (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      cases bin with
      | none => exact (ProgStat.CX hb hbOutU hbo).of_eq (by simp [Counts.add, Counts.zero])
      | some bi =>
        have hbi : bi ∈ U := hCtxStep.sub bi (by simp)
        have hbbi : b ≠ bi := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        have hbio : bi ≠ bOut := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        exact (ProgStat.append (ProgStat.CX hb hbOutU hbo)
          (ProgStat.append (ProgStat.CX hbi hbOutU hbio)
            (ProgStat.CCX hb hbi hbOutU hbbi hbo hbio))).of_eq (by simp [Counts.add, Counts.zero])
  | cons a as =>
    have ha : a ∈ U := hCtxStep.sub a (by simp)
    have hao : a ≠ bOut := CtxOK.ne_of_count_le hCtxStep (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hXa := ProgStat.X ha
    cases B with
    | nil =>
      cases bin with
      | none =>
        exact (ProgStat.append (ProgStat.append hXa (ProgStat.nil U)) hXa).of_eq (by simp [Counts.add, Counts.zero])
      | some bi =>
        have hbi : bi ∈ U := hCtxStep.sub bi (by simp)
        have habi : a ≠ bi := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        have hbio : bi ≠ bOut := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        exact (ProgStat.append (ProgStat.append hXa (ProgStat.CCX ha hbi hbOutU habi hao hbio)) hXa).of_eq
          (by simp [Counts.add, Counts.zero])
    | cons b bs =>
      have hb : b ∈ U := hCtxStep.sub b (by simp)
      have hab : a ≠ b := CtxOK.ne_of_count_le hCtxStep (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hbo : b ≠ bOut := CtxOK.ne_of_count_le hCtxStep (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      cases bin with
      | none =>
        exact (ProgStat.append (ProgStat.append hXa (ProgStat.CCX ha hb hbOutU hab hao hbo)) hXa).of_eq
          (by simp [Counts.add, Counts.zero])
      | some bi =>
        have hbi : bi ∈ U := hCtxStep.sub bi (by simp)
        have hbia : bi ≠ a := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        have hbib : bi ≠ b := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        have hbio : bi ≠ bOut := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        have hmid : ProgStat U [.CX bi a, .CX bi b, .CCX a b bOut, .CX bi bOut, .CX bi a, .CX bi b] ⟨1, 0, 6⟩ :=
          (ProgStat.append (ProgStat.CX hbi ha hbia)
            (ProgStat.append (ProgStat.CX hbi hb hbib)
              (ProgStat.append (ProgStat.CCX ha hb hbOutU hab hao hbo)
                (ProgStat.append (ProgStat.CX hbi hbOutU hbio)
                  (ProgStat.append (ProgStat.CX hbi ha hbia) (ProgStat.CX hbi hb hbib)))))).of_eq rfl
        exact (ProgStat.append (ProgStat.append hXa hmid) hXa).of_eq (by simp [Counts.add, Counts.zero])

theorem borrowChainFwd_stat {U : List Wire} (A B D : List Wire) (sgn : Wire) (bin : Option Wire)
    (hctx : CtxOK U (A ++ B ++ D.tail ++ [sgn] ++ optL bin)) :
    ProgStat U (borrowChainFwd A B D sgn bin)
      (borrowChainFwdCnt A.length B.length D.length bin.isSome) := by
  induction D generalizing A B bin with
  | nil => exact ProgStat.nil U
  | cons d ds ih =>
    simp only [List.tail_cons] at hctx
    let bOut := match ds with | d' :: _ => d' | [] => sgn
    have hctxNext : CtxOK U (A.tail ++ B.tail ++ ds.tail ++ [sgn] ++ optL ds.head?) :=
      CtxOK.of_count_le hctx (fun w => by
        have ha : A.tail.count w ≤ A.count w := by
          cases A with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
        have hb : B.tail.count w ≤ B.count w := by
          cases B with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
        cases ds with
        | nil => simp only [List.head?_nil, List.tail_nil, optL_none, List.count_nil, List.count_append]; (clear * - ha hb; omega)
        | cons d' ds' =>
          simp only [List.head?_cons, List.tail_cons, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * - ha hb; omega))
    have hrec := ih A.tail B.tail ds.head? hctxNext
    have hnextIsSome : ds.head?.isSome = decide (0 < ds.length) := by
      cases ds <;> rfl
    simp only [List.length_tail, hnextIsSome] at hrec
    have hCtxStep : CtxOK U (A ++ B ++ [bOut] ++ optL bin) :=
      CtxOK.of_count_le hctx (fun w => by
        cases ds with
        | nil => simp only [bOut, List.count_append]; (clear * -; omega)
        | cons d' ds' => simp only [bOut, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hStep := borrowFwdStep_stat A B bin bOut hCtxStep
    have hdLen : (d :: ds).length = ds.length + 1 := List.length_cons
    rw [hdLen]
    unfold borrowChainFwd borrowChainFwdCnt
    dsimp only
    cases ds <;> cases A <;> cases B <;> cases bin <;> exact ProgStat.append hStep hrec

def borrowChainRev0TCnt (aLen bLen : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | n + 1, hasBin =>
      let hasA := decide (0 < aLen)
      let hasB := decide (0 < bLen)
      let c1Len : Nat :=
        match hasA, hasB, hasBin with
        | true,  true,  false => 2
        | true,  true,  true  => 5
        | true,  false, true  => 2
        | false, true,  false => 1
        | false, true,  true  => 3
        | _,     _,     _     => 0
      let nextBin := decide (0 < n)
      (borrowChainRev0TCnt (aLen - 1) (bLen - 1) n nextBin).add ⟨0, 1, 1 + c1Len⟩

private theorem borrowRev0TStep_stat {U : List Wire} (A B : List Wire) (bin : Option Wire) (bOut : Wire) :
    CtxOK U (A ++ B ++ [bOut] ++ optL bin) →
    ProgStat U
      [.measureX bOut []
        (match A.head?, B.head?, bin with
         | some a, some b, none    => [.Z b, .CZ a b]
         | some a, some b, some bi => [.Z b, .CZ a b, .Z bi, .CZ a bi, .CZ b bi]
         | some a, none,   some bi => [.Z bi, .CZ a bi]
         | none,   some b, none    => [.Z b]
         | none,   some b, some bi => [.Z b, .Z bi, .CZ b bi]
         | _,      _,      _       => [])]
      ⟨0, 1, 1 + match decide (0 < A.length), decide (0 < B.length), bin.isSome with
        | true,  true,  false => 2
        | true,  true,  true  => 5
        | true,  false, true  => 2
        | false, true,  false => 1
        | false, true,  true  => 3
        | _,     _,     _     => 0⟩ := by
  intro hCtxStep
  have hbOutU : bOut ∈ U := hCtxStep.sub bOut (by simp)
  cases A with
  | nil =>
    cases B with
    | nil => exact (ProgStat.measureX_nil hbOutU).of_eq (by simp)
    | cons b bs =>
      have hb : b ∈ U := hCtxStep.sub b (by simp)
      cases bin with
      | none => exact (ProgStat.measureX_Z hbOutU hb).of_eq (by simp)
      | some bi =>
        have hbi : bi ∈ U := hCtxStep.sub bi (by simp)
        have hbbi : b ≠ bi := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        exact (ProgStat.measureX_ZZ_CZ hbOutU hb hbi hbbi).of_eq (by simp)
  | cons a as =>
    have ha : a ∈ U := hCtxStep.sub a (by simp)
    cases B with
    | nil =>
      cases bin with
      | none => exact (ProgStat.measureX_nil hbOutU).of_eq (by simp)
      | some bi =>
        have hbi : bi ∈ U := hCtxStep.sub bi (by simp)
        have habi : a ≠ bi := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        exact (ProgStat.measureX_Z_CZ2 hbOutU ha hbi habi).of_eq (by simp)
    | cons b bs =>
      have hb : b ∈ U := hCtxStep.sub b (by simp)
      have hab : a ≠ b := CtxOK.ne_of_count_le hCtxStep (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      cases bin with
      | none => exact (ProgStat.measureX_Z_CZ2 hbOutU ha hb hab).of_eq (by simp)
      | some bi =>
        have hbi : bi ∈ U := hCtxStep.sub bi (by simp)
        have habi : a ≠ bi := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        have hbbi : b ≠ bi := CtxOK.ne_of_count_le hCtxStep (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some]; (clear * -; omega))
        exact (ProgStat.measureX_borrow5 hbOutU ha hb hbi hab habi hbbi).of_eq (by simp)

theorem borrowChainRev0T_stat {U : List Wire} (A B D : List Wire) (sgn : Wire) (bin : Option Wire)
    (hctx : CtxOK U (A ++ B ++ D.tail ++ [sgn] ++ optL bin)) :
    ProgStat U (borrowChainRev0T A B D sgn bin)
      (borrowChainRev0TCnt A.length B.length D.length bin.isSome) := by
  induction D generalizing A B bin with
  | nil => exact ProgStat.nil U
  | cons d ds ih =>
    simp only [List.tail_cons] at hctx
    let bOut := match ds with | d' :: _ => d' | [] => sgn
    have hctxNext : CtxOK U (A.tail ++ B.tail ++ ds.tail ++ [sgn] ++ optL ds.head?) :=
      CtxOK.of_count_le hctx (fun w => by
        have ha : A.tail.count w ≤ A.count w := by
          cases A with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
        have hb : B.tail.count w ≤ B.count w := by
          cases B with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
        cases ds with
        | nil => simp only [List.head?_nil, List.tail_nil, optL_none, List.count_nil, List.count_append]; (clear * - ha hb; omega)
        | cons d' ds' =>
          simp only [List.head?_cons, List.tail_cons, optL_some, List.count_append, count_cons_eq, List.count_nil]; (clear * - ha hb; omega))
    have hrec := ih A.tail B.tail ds.head? hctxNext
    have hnextIsSome : ds.head?.isSome = decide (0 < ds.length) := by
      cases ds <;> rfl
    simp only [List.length_tail, hnextIsSome] at hrec
    have hCtxStep : CtxOK U (A ++ B ++ [bOut] ++ optL bin) :=
      CtxOK.of_count_le hctx (fun w => by
        cases ds with
        | nil => simp only [bOut, List.count_append]; (clear * -; omega)
        | cons d' ds' => simp only [bOut, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hStep := borrowRev0TStep_stat A B bin bOut hCtxStep
    have hdLen : (d :: ds).length = ds.length + 1 := List.length_cons
    rw [hdLen]
    unfold borrowChainRev0T borrowChainRev0TCnt
    dsimp only
    cases ds <;> cases A <;> cases B <;> cases bin <;> exact ProgStat.append hrec hStep

def absDiffNegCarryFwdCnt (dLen zLen : Nat) : Counts :=
  let steps := min dLen (zLen - 1)
  ⟨steps, 0, 3 * steps⟩

theorem absDiffNegCarryFwd_stat {U : List Wire} (D Z : List Wire) (kin : Wire)
    (hctx : CtxOK U (D ++ Z.tail ++ [kin])) :
    ProgStat U (absDiffNegCarryFwd D Z kin) (absDiffNegCarryFwdCnt D.length Z.length) := by
  induction D generalizing Z kin with
  | nil =>
    exact (ProgStat.nil U).of_eq (by simp [absDiffNegCarryFwdCnt, Counts.zero])
  | cons d ds ih =>
    cases Z with
    | nil => exact (ProgStat.nil U).of_eq (by simp [absDiffNegCarryFwdCnt, Counts.zero])
    | cons z zs =>
      cases zs with
      | nil => exact (ProgStat.nil U).of_eq (by simp [absDiffNegCarryFwdCnt, Counts.zero])
      | cons z' zs' =>
        simp only [List.tail_cons] at hctx
        have hd : d ∈ U := hctx.sub d (by simp)
        have hz' : z' ∈ U := hctx.sub z' (by simp)
        have hkin : kin ∈ U := hctx.sub kin (by simp)
        have hkd : kin ≠ d := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hkz : kin ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hdz : d ≠ z' := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have h1 : ProgStat U [.X d, .CCX kin d z', .X d] ⟨1, 0, 3⟩ :=
          (ProgStat.append (ProgStat.X hd)
            (ProgStat.append (ProgStat.CCX hkin hd hz' hkd hkz hdz) (ProgStat.X hd))).of_eq rfl
        have hctxNext : CtxOK U (ds ++ (z' :: zs').tail ++ [z']) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih (z' :: zs') z' hctxNext
        unfold absDiffNegCarryFwd
        exact (ProgStat.append h1 hrec).of_eq (by
          simp only [absDiffNegCarryFwdCnt, List.length_cons, Counts.add]; congr 1 <;> (clear * -; omega))

def absDiffNegCarryRev0TCnt (dLen zLen : Nat) : Counts :=
  let steps := min dLen (zLen - 1)
  ⟨0, steps, 3 * steps⟩

theorem absDiffNegCarryRev0T_stat {U : List Wire} (D Z : List Wire) (kin : Wire)
    (hctx : CtxOK U (D ++ Z.tail ++ [kin])) :
    ProgStat U (absDiffNegCarryRev0T D Z kin) (absDiffNegCarryRev0TCnt D.length Z.length) := by
  induction D generalizing Z kin with
  | nil =>
    exact (ProgStat.nil U).of_eq (by simp [absDiffNegCarryRev0TCnt, Counts.zero])
  | cons d ds ih =>
    cases Z with
    | nil => exact (ProgStat.nil U).of_eq (by simp [absDiffNegCarryRev0TCnt, Counts.zero])
    | cons z zs =>
      cases zs with
      | nil => exact (ProgStat.nil U).of_eq (by simp [absDiffNegCarryRev0TCnt, Counts.zero])
      | cons z' zs' =>
        simp only [List.tail_cons] at hctx
        have hd : d ∈ U := hctx.sub d (by simp)
        have hz' : z' ∈ U := hctx.sub z' (by simp)
        have hkin : kin ∈ U := hctx.sub kin (by simp)
        have hkd : kin ≠ d := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U (ds ++ (z' :: zs').tail ++ [z']) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.tail_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih (z' :: zs') z' hctxNext
        have h1 := ProgStat.measureX_Z_CZ hz' hkin hd hkd
        unfold absDiffNegCarryRev0T
        exact (ProgStat.append hrec h1).of_eq (by
          simp only [absDiffNegCarryRev0TCnt, List.length_cons, Counts.add]; congr 1 <;> (clear * -; omega))

def absDiffXorFinalCnt (dLen zLen : Nat) (isFirst : Bool) : Counts :=
  let k := min dLen zLen
  if k = 0 then Counts.zero
  else if isFirst then ⟨0, 0, 2 * k - 1⟩
  else ⟨0, 0, 2 * k⟩

theorem absDiffXorFinal_stat {U : List Wire} (D Z : List Wire) (sgn : Wire) (isFirst : Bool)
    (hctx : CtxOK U (D ++ Z ++ [sgn])) :
    ProgStat U (absDiffXorFinal D Z sgn isFirst) (absDiffXorFinalCnt D.length Z.length isFirst) := by
  induction D generalizing Z isFirst with
  | nil => exact (ProgStat.nil U).of_eq (by simp [absDiffXorFinalCnt])
  | cons d ds ih =>
    cases Z with
    | nil => exact (ProgStat.nil U).of_eq (by simp [absDiffXorFinalCnt])
    | cons z zs =>
      have hd : d ∈ U := hctx.sub d (by simp)
      have hz : z ∈ U := hctx.sub z (by simp)
      have hs : sgn ∈ U := hctx.sub sgn (by simp)
      have hdz : d ≠ z := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hsz : sgn ≠ z := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hctxNext : CtxOK U (ds ++ zs ++ [sgn]) :=
        CtxOK.of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hrec := ih zs false hctxNext
      unfold absDiffXorFinal
      cases isFirst
      · have h1 := ProgStat.append (ProgStat.CX hd hz hdz) (ProgStat.CX hs hz hsz)
        exact (ProgStat.append h1 hrec).of_eq (by
          simp only [absDiffXorFinalCnt, List.length_cons, Counts.add, Counts.zero]
          by_cases hk : min ds.length zs.length = 0
          · simp [hk]
          · simp [hk]; (clear * -; omega))
      · have h1 := ProgStat.CX hd hz hdz
        exact (ProgStat.append h1 hrec).of_eq (by
          simp only [absDiffXorFinalCnt, List.length_cons, Counts.add, Counts.zero]
          by_cases hk : min ds.length zs.length = 0
          · simp [hk]
          · simp [hk]; (clear * -; omega))

def absDiffOopCnt (aLen bLen zLen av : Nat) : Bool × Counts × Nat :=
  let m := max aLen bLen
  if m ≤ av then
    let c :=
      ((((borrowChainFwdCnt aLen bLen m false).add ⟨0, 0, min aLen m⟩).add
        ⟨0, 0, min bLen m⟩).add (absDiffNegCarryFwdCnt m zLen)).add
      (absDiffXorFinalCnt m zLen true)
    (true, c, av - m)
  else (false, Counts.zero, 0)

theorem absDiffOop_stat {U : List Wire} (A B Z : List Wire) (sgn : Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ Z ++ [sgn] ++ pool))
    (hok : (absDiffOopCnt A.length B.length Z.length pool.length).1 = true) :
    ProgStat U (absDiffOop A B Z sgn pool).1
      (absDiffOopCnt A.length B.length Z.length pool.length).2.1 ∧
    (absDiffOop A B Z sgn pool).2.1.length = max A.length B.length ∧
    (absDiffOop A B Z sgn pool).2.2.length =
      (absDiffOopCnt A.length B.length Z.length pool.length).2.2 ∧
    ∀ w, (absDiffOop A B Z sgn pool).2.1.count w + (absDiffOop A B Z sgn pool).2.2.count w =
      pool.count w := by
  unfold absDiffOopCnt at hok ⊢
  unfold absDiffOop
  set m := max A.length B.length
  have hm : m ≤ pool.length := by
    by_contra h; simp [h] at hok
  simp only [hm, ↓reduceIte]
  have ha := alloc_spec m pool hm
  set D := (alloc m pool).1
  set p1 := (alloc m pool).2
  have h1 : CtxOK U (A ++ B ++ D.tail ++ [sgn] ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have hd : D.tail.count w ≤ D.count w := by
        cases D with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
      have ha' := ha.2.2 w; simp only [List.count_append, optL_none, List.count_nil]; (clear * - ha' hd; omega))
  have h2 : CtxOK U (A ++ D) := CtxOK.of_count_le hctx (fun w => by
    have hz9 := ha.2.2 w; simp only [List.count_append]; (clear * - hz9; omega))
  have h3 : CtxOK U (B ++ D) := CtxOK.of_count_le hctx (fun w => by
    have hz10 := ha.2.2 w; simp only [List.count_append]; (clear * - hz10; omega))
  have h4 : CtxOK U (D ++ Z.tail ++ [sgn]) := CtxOK.of_count_le hctx (fun w => by
    have hz : Z.tail.count w ≤ Z.count w := by
      cases Z with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
    have hz11 := ha.2.2 w; simp only [List.count_append]; (clear * - hz hz11; omega))
  have h5 : CtxOK U (D ++ Z ++ [sgn]) := CtxOK.of_count_le hctx (fun w => by
    have hz12 := ha.2.2 w; simp only [List.count_append]; (clear * - hz12; omega))
  have p1s := borrowChainFwd_stat A B D sgn none h1
  have p2s := copyReg_stat A D h2
  have p3s := copyReg_stat B D h3
  have p4s := absDiffNegCarryFwd_stat D Z sgn h4
  have p5s := absDiffXorFinal_stat D Z sgn true h5
  rw [ha.1] at p1s p2s p3s p4s p5s
  exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append p1s p2s) p3s) p4s) p5s,
    ha.1, ha.2.1, ha.2.2⟩

def uncomputeAbsDiffOop0TCnt (aLen bLen zLen dLen av : Nat) : Counts × Nat :=
  let c :=
    ((((absDiffXorFinalCnt dLen zLen true).add (absDiffNegCarryRev0TCnt dLen zLen)).add
      ⟨0, 0, min aLen dLen⟩).add ⟨0, 0, min bLen dLen⟩).add
    (borrowChainRev0TCnt aLen bLen dLen false)
  (c, dLen + av)

theorem uncomputeAbsDiffOop0T_stat {U : List Wire} (A B Z : List Wire) (sgn : Wire)
    (D : List Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ B ++ Z ++ [sgn] ++ D ++ pool)) :
    ProgStat U (uncomputeAbsDiffOop0T A B Z sgn D pool).1
      (uncomputeAbsDiffOop0TCnt A.length B.length Z.length D.length pool.length).1 ∧
    (uncomputeAbsDiffOop0T A B Z sgn D pool).2.length =
      (uncomputeAbsDiffOop0TCnt A.length B.length Z.length D.length pool.length).2 ∧
    ∀ w, (uncomputeAbsDiffOop0T A B Z sgn D pool).2.count w = D.count w + pool.count w := by
  have h1 : CtxOK U (D ++ Z ++ [sgn]) := CtxOK.of_count_le hctx (fun w => by
    simp only [List.count_append]; (clear * -; omega))
  have h2 : CtxOK U (D ++ Z.tail ++ [sgn]) := CtxOK.of_count_le hctx (fun w => by
    have hz : Z.tail.count w ≤ Z.count w := by
      cases Z with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
    simp only [List.count_append]; (clear * - hz; omega))
  have h3 : CtxOK U (A ++ D) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h4 : CtxOK U (B ++ D) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h5 : CtxOK U (A ++ B ++ D.tail ++ [sgn] ++ optL none) := CtxOK.of_count_le hctx (fun w => by
    have hd : D.tail.count w ≤ D.count w := by
      cases D with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
    simp only [List.count_append, optL_none, List.count_nil]; (clear * - hd; omega))
  have hrel := release_spec D pool
  unfold uncomputeAbsDiffOop0T uncomputeAbsDiffOop0TCnt
  exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
    (absDiffXorFinal_stat D Z sgn true h1) (absDiffNegCarryRev0T_stat D Z sgn h2))
    (copyReg_stat A D h3)) (copyReg_stat B D h4)) (borrowChainRev0T_stat A B D sgn none h5),
    hrel.1, hrel.2⟩

def oddAbsDiffHalfMakeCnt (u0Len u1Len dLen : Nat) : Counts :=
  (((borrowChainFwdCnt u0Len u1Len dLen false).add ⟨0, 0, min u0Len dLen⟩).add
    ⟨0, 0, min u1Len dLen⟩).add ⟨0, 0, dLen⟩

theorem oddAbsDiffHalfMake_stat {U : List Wire} (u0Hi u1 dst : List Wire) (sgn : Wire)
    (hctx : CtxOK U (u0Hi ++ u1 ++ dst ++ [sgn])) :
    ProgStat U (oddAbsDiffHalfMake u0Hi u1 dst sgn)
      (oddAbsDiffHalfMakeCnt u0Hi.length u1.length dst.length) := by
  have h1 : CtxOK U (u0Hi ++ u1 ++ dst.tail ++ [sgn] ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have hd : dst.tail.count w ≤ dst.count w := by
        cases dst with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
      simp only [List.count_append, optL_none, List.count_nil]; (clear * - hd; omega))
  have h2 : CtxOK U (u0Hi ++ dst) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h3 : CtxOK U (u1 ++ dst) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h4 : CtxOK U (sgn :: dst) := CtxOK.of_count_le hctx (fun w => by
    simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  unfold oddAbsDiffHalfMake oddAbsDiffHalfMakeCnt
  exact ProgStat.append (ProgStat.append (ProgStat.append (borrowChainFwd_stat u0Hi u1 dst sgn none h1)
    (copyReg_stat u0Hi dst h2)) (copyReg_stat u1 dst h3)) (fanOut_stat sgn dst h4)

def oddAbsDiffHalfClearCnt (u0Len u1Len dLen : Nat) : Counts :=
  (((⟨0, 0, dLen⟩ : Counts).add ⟨0, 0, min u0Len dLen⟩).add
    ⟨0, 0, min u1Len dLen⟩).add (borrowChainRev0TCnt u0Len u1Len dLen false)

theorem oddAbsDiffHalfClear_stat {U : List Wire} (u0Hi u1 dst : List Wire) (sgn : Wire)
    (hctx : CtxOK U (u0Hi ++ u1 ++ dst ++ [sgn])) :
    ProgStat U (oddAbsDiffHalfClear u0Hi u1 dst sgn)
      (oddAbsDiffHalfClearCnt u0Hi.length u1.length dst.length) := by
  have h1 : CtxOK U (sgn :: dst) := CtxOK.of_count_le hctx (fun w => by
    simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have h2 : CtxOK U (u0Hi ++ dst) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h3 : CtxOK U (u1 ++ dst) := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have h4 : CtxOK U (u0Hi ++ u1 ++ dst.tail ++ [sgn] ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have hd : dst.tail.count w ≤ dst.count w := by
        cases dst with | nil => simp | cons _ _ => simp only [List.tail_cons, count_cons_eq, List.count_nil]; (clear * -; omega)
      simp only [List.count_append, optL_none, List.count_nil]; (clear * - hd; omega))
  unfold oddAbsDiffHalfClear oddAbsDiffHalfClearCnt
  exact ProgStat.append (ProgStat.append (ProgStat.append (fanOut_stat sgn dst h1)
    (copyReg_stat u0Hi dst h2)) (copyReg_stat u1 dst h3)) (borrowChainRev0T_stat u0Hi u1 dst sgn none h4)

end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
-- Section: W4_Toom4_StaticB

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_StaticB`: Zero-Sorry Parametric `ProgStat` & `CtxOK` Certificates (Sections 3–4)

Zero `sorry`, zero `decide +kernel`, zero `native_decide`.
Proves `ProgStat` + exact pool conservation for:
- Section 3: `exactDiv2kp1Bank`/`Mul`/`KBC`/`Rev` (`div3`, `div9`) and
  `exactDiv2km1Bank`/`Mul`/`KBC`/`Rev` (`div15`).
- Section 4: `rawMakeSquare`, `rawClearSquare`, `signedDiagSub`, `signedDiagAdd`,
  `directSquareMake`, `directSquareClear`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

/-! ## Section 3a: Exact `div_{2^k + 1}` (`div3`, `div9`) Static Certificates -/

def exactDiv2kp1BankAuxCnt : Nat → Bool → Bool → Counts
  | 0, _, _ => Counts.zero
  | 1, hasCin, hasCout =>
      let base : Counts := ⟨0, 0, if hasCin then 2 else 1⟩
      let co : Counts :=
        match hasCout, hasCin with
        | false, _     => Counts.zero
        | true,  false => ⟨1, 0, 1⟩
        | true,  true  => ⟨1, 0, 6⟩
      base.add co
  | n + 2, hasCin, hasCout =>
      let step : Counts := if hasCin then ⟨1, 1, 12⟩ else ⟨1, 1, 4⟩
      step.add (exactDiv2kp1BankAuxCnt (n + 1) true hasCout)

private theorem nodup_ne_of_disj {l1 l2 : List Wire} {a b : Wire}
    (hd : ∀ w ∈ l2, w ∉ l1) (ha : a ∈ l1) (hb : b ∈ l2) : a ≠ b :=
  fun h => hd b hb (h ▸ ha)

theorem exactDiv2kp1BankAux_stat {U : List Wire} (Qprev Aseg carries : List Wire)
    (cin cout : Option Wire)
    (hSubQ : ∀ w ∈ Qprev, w ∈ U)
    (hSubA : ∀ w ∈ Aseg, w ∈ U)
    (hCtxC : CtxOK U (carries ++ optL cin ++ optL cout))
    (hDisj : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ Qprev ∧ w ∉ Aseg)
    (hQlen : Aseg.length ≤ Qprev.length)
    (hQne : ∀ p ∈ Qprev.zip Aseg, p.1 ≠ p.2)
    (hc : Aseg.length - 1 ≤ carries.length) :
    ProgStat U (exactDiv2kp1BankAux Qprev Aseg carries cin cout)
      (exactDiv2kp1BankAuxCnt Aseg.length cin.isSome cout.isSome) := by
  induction Aseg generalizing Qprev carries cin with
  | nil => cases Qprev <;> exact ProgStat.nil U
  | cons a as ih =>
    cases Qprev with
    | nil => simp at hQlen
    | cons qp qps =>
      have haU : a ∈ U := hSubA a (by simp)
      have hqpU : qp ∈ U := hSubQ qp (by simp)
      have hqpa : qp ≠ a := hQne (qp, a) (by simp)
      cases as with
      | nil =>
        unfold exactDiv2kp1BankAux exactDiv2kp1BankAuxCnt
        cases cout with
        | none =>
          cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.nil U))
              (ProgStat.nil U)).of_eq (by simp [Counts.add, Counts.zero])
          | some ci =>
            have hciU : ci ∈ U := hCtxC.sub ci (by simp)
            have hcia : ci ≠ a := fun h => (hDisj ci (by simp)).2 (by simp [h])
            exact (ProgStat.append (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.CX hciU haU hcia))
              (ProgStat.nil U)).of_eq (by simp [Counts.add, Counts.zero])
        | some co =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hqco : qp ≠ co := fun h => (hDisj co (by simp)).1 (by simp [h])
          cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.nil U))
              (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)).of_eq (by simp [Counts.add, Counts.zero])
          | some ci =>
            have hciU : ci ∈ U := hCtxC.sub ci (by simp)
            have hcia : ci ≠ a := fun h => (hDisj ci (by simp)).2 (by simp [h])
            have hciq : ci ≠ qp := fun h => (hDisj ci (by simp)).1 (by simp [h])
            have hcic : ci ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcoS : ProgStat U [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp] ⟨1, 0, 6⟩ :=
              (ProgStat.append (ProgStat.CX hciU haU hcia)
                (ProgStat.append (ProgStat.CX hciU hqpU hciq)
                  (ProgStat.append (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)
                    (ProgStat.append (ProgStat.CX hciU hcoU hcic)
                      (ProgStat.append (ProgStat.CX hciU haU hcia)
                        (ProgStat.CX hciU hqpU hciq)))))).of_eq rfl
            exact (ProgStat.append (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.CX hciU haU hcia))
              hcoS).of_eq (by simp [Counts.add, Counts.zero])
      | cons a' as' =>
        cases carries with
        | nil => simp at hc
        | cons co cs =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hqco : qp ≠ co := fun h => (hDisj co (by simp)).1 (by simp [h])
          have hCtxNext : CtxOK U (cs ++ optL (some co) ++ optL cout) :=
            CtxOK.of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hDisjNext : ∀ w ∈ cs ++ optL (some co) ++ optL cout, w ∉ qps ∧ w ∉ a' :: as' := by
            intro w hw
            have hw0 : w ∈ (co :: cs) ++ optL cin ++ optL cout := by
              simp only [List.mem_append, optL_some, List.mem_singleton] at hw ⊢
              rcases hw with (hw | rfl) | hw
              · exact Or.inl (Or.inl (List.mem_cons_of_mem _ hw))
              · exact Or.inl (Or.inl (List.mem_cons_self ..))
              · exact Or.inr hw
            have hd := hDisj w hw0
            exact ⟨fun h => hd.1 (List.mem_cons_of_mem _ h), fun h => hd.2 (List.mem_cons_of_mem _ h)⟩
          have hrec := ih qps cs (some co)
            (fun w hw => hSubQ w (List.mem_cons_of_mem _ hw))
            (fun w hw => hSubA w (List.mem_cons_of_mem _ hw))
            hCtxNext hDisjNext (by simp at hQlen ⊢; (clear * - hQlen; omega))
            (fun p hp => hQne p (List.mem_cons_of_mem _ hp))
            (by simp at hc ⊢; (clear * - hc; omega))
          unfold exactDiv2kp1BankAux
          cases cin with
          | none =>
            have hfwd : ProgStat U ([.CX qp a] ++ [] ++ [.CCX a qp co]) ⟨1, 0, 2⟩ :=
              (ProgStat.append (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.nil U))
                (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)).of_eq rfl
            have hbwd : ProgStat U [.measureX co [] [.CZ a qp]] ⟨0, 1, 2⟩ :=
              ProgStat.measureX_CZ hcoU haU hqpU hqpa.symm
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, exactDiv2kp1BankAuxCnt, Option.isSome_none,
                Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Counts.add]
              congr 1 <;> (clear * -; omega))
          | some ci =>
            have hciU : ci ∈ U := hCtxC.sub ci (by simp)
            have hcia : ci ≠ a := fun h => (hDisj ci (by simp)).2 (by simp [h])
            have hciq : ci ≠ qp := fun h => (hDisj ci (by simp)).1 (by simp [h])
            have hcic : ci ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hfwd : ProgStat U (([.CX qp a] ++ [.CX ci a]) ++
                [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]) ⟨1, 0, 8⟩ :=
              (ProgStat.append (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.CX hciU haU hcia))
                (ProgStat.append (ProgStat.CX hciU haU hcia)
                  (ProgStat.append (ProgStat.CX hciU hqpU hciq)
                    (ProgStat.append (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)
                      (ProgStat.append (ProgStat.CX hciU hcoU hcic)
                        (ProgStat.append (ProgStat.CX hciU haU hcia)
                          (ProgStat.CX hciU hqpU hciq))))))).of_eq rfl
            have hbwd : ProgStat U [.measureX co [] [.CZ a qp, .CZ a ci, .CZ qp ci]] ⟨0, 1, 4⟩ :=
              ProgStat.measureX_CZ3 hcoU haU hqpU hciU hqpa.symm hcia.symm hciq.symm
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, exactDiv2kp1BankAuxCnt, Option.isSome_some,
                ↓reduceIte, Counts.add]
              congr 1 <;> (clear * -; omega))

theorem exactMul2kp1BankAux_stat {U : List Wire} (Qprev Aseg carries : List Wire)
    (cin cout : Option Wire)
    (hSubQ : ∀ w ∈ Qprev, w ∈ U)
    (hSubA : ∀ w ∈ Aseg, w ∈ U)
    (hCtxC : CtxOK U (carries ++ optL cin ++ optL cout))
    (hDisj : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ Qprev ∧ w ∉ Aseg)
    (hQlen : Aseg.length ≤ Qprev.length)
    (hQne : ∀ p ∈ Qprev.zip Aseg, p.1 ≠ p.2)
    (hc : Aseg.length - 1 ≤ carries.length) :
    ProgStat U (exactMul2kp1BankAux Qprev Aseg carries cin cout)
      (exactDiv2kp1BankAuxCnt Aseg.length cin.isSome cout.isSome) := by
  induction Aseg generalizing Qprev carries cin with
  | nil => cases Qprev <;> exact ProgStat.nil U
  | cons a as ih =>
    cases Qprev with
    | nil => simp at hQlen
    | cons qp qps =>
      have haU : a ∈ U := hSubA a (by simp)
      have hqpU : qp ∈ U := hSubQ qp (by simp)
      have hqpa : qp ≠ a := hQne (qp, a) (by simp)
      cases as with
      | nil =>
        unfold exactMul2kp1BankAux exactDiv2kp1BankAuxCnt
        cases cout with
        | none =>
          cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.nil U)
              (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.nil U))).of_eq (by simp [Counts.add, Counts.zero])
          | some ci =>
            have hciU : ci ∈ U := hCtxC.sub ci (by simp)
            have hcia : ci ≠ a := fun h => (hDisj ci (by simp)).2 (by simp [h])
            exact (ProgStat.append (ProgStat.nil U)
              (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.CX hciU haU hcia))).of_eq (by simp [Counts.add, Counts.zero])
        | some co =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hqco : qp ≠ co := fun h => (hDisj co (by simp)).1 (by simp [h])
          cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)
              (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.nil U))).of_eq (by simp [Counts.add, Counts.zero])
          | some ci =>
            have hciU : ci ∈ U := hCtxC.sub ci (by simp)
            have hcia : ci ≠ a := fun h => (hDisj ci (by simp)).2 (by simp [h])
            have hciq : ci ≠ qp := fun h => (hDisj ci (by simp)).1 (by simp [h])
            have hcic : ci ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcoS : ProgStat U [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp] ⟨1, 0, 6⟩ :=
              (ProgStat.append (ProgStat.CX hciU haU hcia)
                (ProgStat.append (ProgStat.CX hciU hqpU hciq)
                  (ProgStat.append (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)
                    (ProgStat.append (ProgStat.CX hciU hcoU hcic)
                      (ProgStat.append (ProgStat.CX hciU haU hcia)
                        (ProgStat.CX hciU hqpU hciq)))))).of_eq rfl
            exact (ProgStat.append hcoS
              (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.CX hciU haU hcia))).of_eq (by simp [Counts.add, Counts.zero])
      | cons a' as' =>
        cases carries with
        | nil => simp at hc
        | cons co cs =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hqco : qp ≠ co := fun h => (hDisj co (by simp)).1 (by simp [h])
          have hCtxNext : CtxOK U (cs ++ optL (some co) ++ optL cout) :=
            CtxOK.of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hDisjNext : ∀ w ∈ cs ++ optL (some co) ++ optL cout, w ∉ qps ∧ w ∉ a' :: as' := by
            intro w hw
            have hw0 : w ∈ (co :: cs) ++ optL cin ++ optL cout := by
              simp only [List.mem_append, optL_some, List.mem_singleton] at hw ⊢
              rcases hw with (hw | rfl) | hw
              · exact Or.inl (Or.inl (List.mem_cons_of_mem _ hw))
              · exact Or.inl (Or.inl (List.mem_cons_self ..))
              · exact Or.inr hw
            have hd := hDisj w hw0
            exact ⟨fun h => hd.1 (List.mem_cons_of_mem _ h), fun h => hd.2 (List.mem_cons_of_mem _ h)⟩
          have hrec := ih qps cs (some co)
            (fun w hw => hSubQ w (List.mem_cons_of_mem _ hw))
            (fun w hw => hSubA w (List.mem_cons_of_mem _ hw))
            hCtxNext hDisjNext (by simp at hQlen ⊢; (clear * - hQlen; omega))
            (fun p hp => hQne p (List.mem_cons_of_mem _ hp))
            (by simp at hc ⊢; (clear * - hc; omega))
          unfold exactMul2kp1BankAux
          cases cin with
          | none =>
            have hfwd := ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco
            have hbwd : ProgStat U ([.measureX co [] [.CZ a qp]] ++ [.CX qp a] ++ []) ⟨0, 1, 3⟩ :=
              (ProgStat.append (ProgStat.append (ProgStat.measureX_CZ hcoU haU hqpU hqpa.symm)
                (ProgStat.CX hqpU haU hqpa)) (ProgStat.nil U)).of_eq rfl
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, exactDiv2kp1BankAuxCnt, Option.isSome_none,
                Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Counts.add]
              congr 1 <;> (clear * -; omega))
          | some ci =>
            have hciU : ci ∈ U := hCtxC.sub ci (by simp)
            have hcia : ci ≠ a := fun h => (hDisj ci (by simp)).2 (by simp [h])
            have hciq : ci ≠ qp := fun h => (hDisj ci (by simp)).1 (by simp [h])
            have hcic : ci ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hfwd : ProgStat U [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp] ⟨1, 0, 6⟩ :=
              (ProgStat.append (ProgStat.CX hciU haU hcia)
                (ProgStat.append (ProgStat.CX hciU hqpU hciq)
                  (ProgStat.append (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)
                    (ProgStat.append (ProgStat.CX hciU hcoU hcic)
                      (ProgStat.append (ProgStat.CX hciU haU hcia)
                        (ProgStat.CX hciU hqpU hciq)))))).of_eq rfl
            have hbwd : ProgStat U ([.measureX co [] [.CZ a qp, .CZ a ci, .CZ qp ci]] ++ [.CX qp a] ++ [.CX ci a]) ⟨0, 1, 6⟩ :=
              (ProgStat.append (ProgStat.append
                (ProgStat.measureX_CZ3 hcoU haU hqpU hciU hqpa.symm hcia.symm hciq.symm)
                (ProgStat.CX hqpU haU hqpa)) (ProgStat.CX hciU haU hcia)).of_eq rfl
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, exactDiv2kp1BankAuxCnt, Option.isSome_some,
                ↓reduceIte, Counts.add]
              congr 1 <;> (clear * -; omega))

private theorem nodup_drop_zip_slice_ne {A : List Wire} (hnd : A.Nodup) {k lo hi : Nat}
    (hk : 1 ≤ k) (hlo : k ≤ lo) (hhi : hi ≤ A.length) :
    ∀ p ∈ (A.drop (lo - k)).zip (slice A lo hi), p.1 ≠ p.2 := by
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hiLen, rfl⟩ := hp
  simp only [List.length_zip, List.length_drop, slice_length_of_le A lo hi hhi] at hiLen
  simp only [List.getElem_zip, List.getElem_drop, slice, List.getElem_take]
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hIdx : (⟨lo - k + i, by (clear * - hiLen; omega)⟩ : Fin A.length) = ⟨lo + i, by (clear * - hhi hiLen; omega)⟩ := hinj heq
  simp only [Fin.mk.injEq] at hIdx
  (clear * - hIdx hk hlo; omega)

theorem exactDiv2kp1Bank_stat {U : List Wire} (A : List Wire) (k lo hi : Nat)
    (carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ carries ++ optL cin ++ optL cout))
    (hk : 1 ≤ k) (hlo : k ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ A.length)
    (hc : hi - lo - 1 ≤ carries.length) :
    ProgStat U (exactDiv2kp1Bank A k lo hi carries cin cout)
      (exactDiv2kp1BankAuxCnt (hi - lo) cin.isSome cout.isSome) := by
  have hA : CtxOK U A := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hC : CtxOK U (carries ++ optL cin ++ optL cout) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hDisjA : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ A := by
    intro w hw hA'
    have hnd := List.nodup_iff_count.mp hctx.nodup w
    have h1 : 0 < A.count w := List.count_pos_iff.mpr hA'
    have h2 : 0 < (carries ++ optL cin ++ optL cout).count w := List.count_pos_iff.mpr hw
    simp only [List.count_append] at hnd h2; (clear * - h1 h2 hnd; omega)
  have hDisj : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ A.drop (lo - k) ∧ w ∉ slice A lo hi :=
    fun w hw => ⟨fun h => hDisjA w hw (List.mem_of_mem_drop h),
      fun h => hDisjA w hw (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩
  have hst := exactDiv2kp1BankAux_stat (A.drop (lo - k)) (slice A lo hi) carries cin cout
    (fun w hw => hA.sub w (List.mem_of_mem_drop hw))
    (fun w hw => hA.sub w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    hC hDisj
    (by rw [slice_length_of_le A lo hi hhi, List.length_drop]; (clear * - hhi; omega))
    (nodup_drop_zip_slice_ne hA.nodup hk hlo hhi)
    (by rw [slice_length_of_le A lo hi hhi]; exact hc)
  rw [slice_length_of_le A lo hi hhi] at hst
  exact hst

theorem exactMul2kp1Bank_stat {U : List Wire} (A : List Wire) (k lo hi : Nat)
    (carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ carries ++ optL cin ++ optL cout))
    (hk : 1 ≤ k) (hlo : k ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ A.length)
    (hc : hi - lo - 1 ≤ carries.length) :
    ProgStat U (exactMul2kp1Bank A k lo hi carries cin cout)
      (exactDiv2kp1BankAuxCnt (hi - lo) cin.isSome cout.isSome) := by
  have hA : CtxOK U A := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hC : CtxOK U (carries ++ optL cin ++ optL cout) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hDisjA : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ A := by
    intro w hw hA'
    have hnd := List.nodup_iff_count.mp hctx.nodup w
    have h1 : 0 < A.count w := List.count_pos_iff.mpr hA'
    have h2 : 0 < (carries ++ optL cin ++ optL cout).count w := List.count_pos_iff.mpr hw
    simp only [List.count_append] at hnd h2; (clear * - h1 h2 hnd; omega)
  have hDisj : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ A.drop (lo - k) ∧ w ∉ slice A lo hi :=
    fun w hw => ⟨fun h => hDisjA w hw (List.mem_of_mem_drop h),
      fun h => hDisjA w hw (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩
  have hst := exactMul2kp1BankAux_stat (A.drop (lo - k)) (slice A lo hi) carries cin cout
    (fun w hw => hA.sub w (List.mem_of_mem_drop hw))
    (fun w hw => hA.sub w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    hC hDisj
    (by rw [slice_length_of_le A lo hi hhi, List.length_drop]; (clear * - hhi; omega))
    (nodup_drop_zip_slice_ne hA.nodup hk hlo hhi)
    (by rw [slice_length_of_le A lo hi hhi]; exact hc)
  rw [slice_length_of_le A lo hi hhi] at hst
  exact hst

def exactDiv2kp1KBCAuxCnt : Nat → Nat → Nat → Bool → Nat →
    Bool × Counts × List (Nat × Nat) × Nat
  | 0, W, pos, _, av => (decide (pos ≥ W), Counts.zero, [], av)
  | fuel + 1, W, pos, hasCin, av =>
      if pos ≥ W then (true, Counts.zero, [], av)
      else
        let rem := W - pos
        if rem - 1 ≤ av then
          (true, exactDiv2kp1BankAuxCnt rem hasCin false, [], av)
        else
          if av = 0 then (false, Counts.zero, [], 0)
          else
            let bsz := av
            let c1 := exactDiv2kp1BankAuxCnt bsz hasCin true
            let (ok2, c2, ks, av') := exactDiv2kp1KBCAuxCnt fuel W (pos + bsz) true (av - 1)
            (ok2, c1.add c2, (pos, bsz) :: ks, av')

def exactDiv2kp1KBCCnt (W k av : Nat) :=
  exactDiv2kp1KBCAuxCnt W W k false av

theorem exactDiv2kp1KBCAux_stat {U : List Wire} (fuel : Nat) (A : List Wire) (k pos : Nat)
    (curCin : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ optL curCin ++ pool))
    (hk : 1 ≤ k) (hpos : k ≤ pos)
    (hok : (exactDiv2kp1KBCAuxCnt fuel A.length pos curCin.isSome pool.length).1 = true) :
    ProgStat U (exactDiv2kp1KBCAux fuel A k pos curCin pool).1
      (exactDiv2kp1KBCAuxCnt fuel A.length pos curCin.isSome pool.length).2.1 ∧
    (exactDiv2kp1KBCAux fuel A k pos curCin pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (exactDiv2kp1KBCAuxCnt fuel A.length pos curCin.isSome pool.length).2.2.1 ∧
    (exactDiv2kp1KBCAux fuel A k pos curCin pool).2.2.length =
      (exactDiv2kp1KBCAuxCnt fuel A.length pos curCin.isSome pool.length).2.2.2 ∧
    ∀ w, ((exactDiv2kp1KBCAux fuel A k pos curCin pool).2.1.map BankEntry.kc).count w +
      (exactDiv2kp1KBCAux fuel A k pos curCin pool).2.2.count w = pool.count w := by
  induction fuel generalizing pos curCin pool with
  | zero => exact ⟨ProgStat.nil U, rfl, rfl, fun w => by simp [exactDiv2kp1KBCAux]⟩
  | succ f ih =>
    unfold exactDiv2kp1KBCAuxCnt at hok ⊢
    unfold exactDiv2kp1KBCAux
    by_cases hge : pos ≥ A.length
    · simp only [hge, ↓reduceIte]
      exact ⟨ProgStat.nil U, rfl, trivial, fun w => by simp⟩
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hrem : A.length - pos - 1 ≤ pool.length
      · simp only [hrem, ↓reduceIte]
        have ha := alloc_spec (A.length - pos - 1) pool hrem
        have hrel := release_spec (alloc (A.length - pos - 1) pool).1 (alloc (A.length - pos - 1) pool).2
        have hctxB : CtxOK U (A ++ (alloc (A.length - pos - 1) pool).1 ++ optL curCin ++ optL none) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz1 := ha.2.2 w; simp only [List.count_append, optL_none, List.count_nil]; (clear * - hz1; omega))
        have hB := exactDiv2kp1Bank_stat A k pos A.length (alloc (A.length - pos - 1) pool).1
          curCin none hctxB hk hpos (by (clear * - hge; omega)) (le_refl _) (by (clear * - ha; omega))
        refine ⟨hB, rfl, by (clear * - ha hrel hrem; omega), fun w => ?_⟩
        simp only [List.map_nil, List.count_nil, zero_add]
        rw [hrel.2 w, ha.2.2 w]
      · simp only [hrem, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        set bsz := pool.length
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set kc := (alloc1 pool).1; set p1 := (alloc1 pool).2
        have ha2 := alloc_spec (bsz - 1) p1 (by (clear * - ha1; omega))
        set cs := (alloc (bsz - 1) p1).1; set p2 := (alloc (bsz - 1) p1).2
        have hrel := release_spec cs p2
        set p3 := release cs p2
        have hp3len : p3.length = bsz - 1 := by (clear * - ha1 ha2 hrel; omega)
        have hp3cnt : ∀ w, [kc].count w + p3.count w = pool.count w := fun w => by
          have h1 := ha1.2 w; have h2 := ha2.2.2 w; have h3 := hrel.2 w; (clear * - h1 h2 h3; omega)
        have hctxB : CtxOK U (A ++ cs ++ optL curCin ++ optL (some kc)) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := ha1.2 w; have h2 := ha2.2.2 w
            simp only [List.count_append, optL_some]; (clear * - h1 h2; omega))
        have hB := exactDiv2kp1Bank_stat A k pos (pos + bsz) cs curCin (some kc) hctxB
          hk hpos (by (clear * -; omega)) (by (clear * - hrem; omega)) (by (clear * - ha2; omega))
        have hsub : pos + bsz - pos = bsz := by (clear * -; omega)
        rw [hsub] at hB
        have hctxRec : CtxOK U (A ++ optL (some kc) ++ p3) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz2 := hp3cnt w; simp only [List.count_append, optL_some]; (clear * - hz2; omega))
        have hokRec : (exactDiv2kp1KBCAuxCnt f A.length (pos + bsz) true p3.length).1 = true := by
          rw [hp3len]; exact hok
        have hrec := ih (pos + bsz) (some kc) p3 hctxRec (by (clear * - hpos; omega)) hokRec
        simp only [Option.isSome_some, hp3len] at hrec
        refine ⟨ProgStat.append hB hrec.1, by simp only [List.map_cons, hrec.2.1], hrec.2.2.1, fun w => ?_⟩
        simp only [List.map_cons, count_cons_eq, List.count_nil]
        have h1 := hp3cnt w; have h2 := hrec.2.2.2 w
        change ((exactDiv2kp1KBCAux f A k (pos + bsz) (some kc) p3).2.1.map BankEntry.kc).count w +
          (exactDiv2kp1KBCAux f A k (pos + bsz) (some kc) p3).2.2.count w = p3.count w at h2
        simp only [count_cons_eq, List.count_nil] at h1
        change ((exactDiv2kp1KBCAux f A k (pos + bsz) (some kc) p3).2.1.map BankEntry.kc).count w +
          (if (kc == w) = true then 1 else 0) +
          (exactDiv2kp1KBCAux f A k (pos + bsz) (some kc) p3).2.2.count w = pool.count w
        (clear * - h1 h2; omega)

theorem exactDiv2kp1KBC_stat {U : List Wire} (A : List Wire) (k : Nat) (pool : Pool)
    (hctx : CtxOK U (A ++ pool)) (hk : 1 ≤ k)
    (hok : (exactDiv2kp1KBCCnt A.length k pool.length).1 = true) :
    ProgStat U (exactDiv2kp1KBC A k pool).1 (exactDiv2kp1KBCCnt A.length k pool.length).2.1 ∧
    (exactDiv2kp1KBC A k pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (exactDiv2kp1KBCCnt A.length k pool.length).2.2.1 ∧
    (exactDiv2kp1KBC A k pool).2.2.length = (exactDiv2kp1KBCCnt A.length k pool.length).2.2.2 ∧
    ∀ w, ((exactDiv2kp1KBC A k pool).2.1.map BankEntry.kc).count w +
      (exactDiv2kp1KBC A k pool).2.2.count w = pool.count w := by
  have hctx' : CtxOK U (A ++ optL none ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, optL_none, List.count_nil]; (clear * -; omega))
  exact exactDiv2kp1KBCAux_stat A.length A k k none pool hctx' hk (le_refl _) hok

def exactMul2kp1KBCLoopCnt (W k : Nat) :
    List (Nat × Nat × Bool × Bool × Bool) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz, hasCin, hasCout, isKept) :: bks, av =>
      let ok1 := decide (k ≤ pos ∧ bsz - 1 ≤ av ∧ pos + bsz ≤ W)
      let c1 := exactDiv2kp1BankAuxCnt bsz hasCin hasCout
      let av' := if isKept && hasCout then av + 1 else av
      let (ok2, c2, avFin) := exactMul2kp1KBCLoopCnt W k bks av'
      (ok1 && ok2, c1.add c2, avFin)

def exactMul2kp1KBCCnt (W k : Nat) (ks : List (Nat × Nat)) (av : Nat) :=
  exactMul2kp1KBCLoopCnt W k (buildRevBanksCnt W k false false ks).reverse av

theorem exactMul2kp1KBCLoop_stat {U : List Wire} (A ext : List Wire) (k : Nat)
    (bks : List RevBank) (pool : Pool)
    (hctx : CtxOK U (A ++ ext ++ revBankWires bks ++ pool))
    (hk : 1 ≤ k)
    (hinv : RevBanksInv ext bks)
    (hok : (exactMul2kp1KBCLoopCnt A.length k (bks.map revBankShape) pool.length).1 = true) :
    ProgStat U (exactMul2kp1KBCLoop A k bks pool).1
      (exactMul2kp1KBCLoopCnt A.length k (bks.map revBankShape) pool.length).2.1 ∧
    (exactMul2kp1KBCLoop A k bks pool).2.length =
      (exactMul2kp1KBCLoopCnt A.length k (bks.map revBankShape) pool.length).2.2 ∧
    ∀ w, (exactMul2kp1KBCLoop A k bks pool).2.count w = (revBankWires bks).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [exactMul2kp1KBCLoop, exactMul2kp1KBCLoopCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp [revBankWires]⟩
  | cons bk rest ih =>
    unfold exactMul2kp1KBCLoopCnt at hok ⊢
    unfold exactMul2kp1KBCLoop
    simp only [List.map_cons, revBankShape] at hok ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hkpos, hbsz, hbound⟩, hokRest⟩ := hok
    have ha := alloc_spec (bk.bsz - 1) pool hbsz
    set cs := (alloc (bk.bsz - 1) pool).1; set p1 := (alloc (bk.bsz - 1) pool).2
    have hrel := release_spec cs p1
    set p2 := release cs p1
    have hp2len : p2.length = pool.length := by rw [hrel.1]; (clear * - ha hbsz; omega)
    have hp2cnt : ∀ w, p2.count w = pool.count w := fun w => by rw [hrel.2 w, ha.2.2 w]
    have hctxB : CtxOK U (A ++ cs ++ optL bk.bcin ++ optL bk.bcout) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := ha.2.2 w; have h2 := hinv.1 w
        simp only [List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
    have hB := exactMul2kp1Bank_stat A k bk.pos (bk.pos + bk.bsz) cs bk.bcin bk.bcout hctxB
      hk hkpos (by (clear * -; omega)) hbound (by (clear * - ha; omega))
    have hsub : bk.pos + bk.bsz - bk.pos = bk.bsz := by (clear * -; omega)
    rw [hsub] at hB
    set p3 : Pool :=
      if bk.isKept then match bk.bcout with | some kc => release1 kc p2 | none => p2 else p2
    have hp3 : p3.length = (if bk.isKept && bk.bcout.isSome then pool.length + 1 else pool.length) ∧
        ∀ w, p3.count w = (if bk.isKept then optL bk.bcout else []).count w + pool.count w := by
      cases hkp : bk.isKept <;> cases ho : bk.bcout
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · rename_i kc
        simp only [p3, hkp, ho, ↓reduceIte, Bool.and_self, Option.isSome_some, optL_some]
        have hr1 := release1_spec kc p2
        exact ⟨by rw [hr1.1, hp2len], fun w => by rw [hr1.2 w, hp2cnt w]⟩
    have hctxNext : CtxOK U (A ++ ext ++ revBankWires rest ++ p3) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := hp3.2 w
        simp only [revBankWires_cons, List.count_append] at h1 ⊢; (clear * - h1; omega))
    have hokNext : (exactMul2kp1KBCLoopCnt A.length k (rest.map revBankShape) p3.length).1 = true := by
      rw [hp3.1]; exact hokRest
    have hrec := ih p3 hctxNext hinv.2 hokNext
    rw [hp3.1] at hrec
    refine ⟨ProgStat.append hB hrec.1, hrec.2.1, fun w => ?_⟩
    change (exactMul2kp1KBCLoop A k rest p3).2.count w = (revBankWires (bk :: rest)).count w + pool.count w
    rw [hrec.2.2 w, hp3.2 w]
    simp only [revBankWires_cons, List.count_append]; (clear * -; omega)

theorem exactMul2kp1KBC_stat {U : List Wire} (A : List Wire) (k : Nat)
    (kept : List BankEntry) (pool : Pool)
    (hctx : CtxOK U (A ++ kept.map BankEntry.kc ++ pool)) (hk : 1 ≤ k)
    (hok : (exactMul2kp1KBCCnt A.length k (kept.map (fun e => (e.pos, e.bsz))) pool.length).1 = true) :
    ProgStat U (exactMul2kp1KBC A k kept pool).1
      (exactMul2kp1KBCCnt A.length k (kept.map (fun e => (e.pos, e.bsz))) pool.length).2.1 ∧
    (exactMul2kp1KBC A k kept pool).2.length =
      (exactMul2kp1KBCCnt A.length k (kept.map (fun e => (e.pos, e.bsz))) pool.length).2.2 ∧
    ∀ w, (exactMul2kp1KBC A k kept pool).2.count w = (kept.map BankEntry.kc).count w + pool.count w := by
  have hbr := buildRevBanks_rev_spec A.length k none none kept
  dsimp only at hbr
  set bks := buildRevBanks A.length k none none kept
  have hshape : bks.reverse.map revBankShape =
      (buildRevBanksCnt A.length k false false (kept.map (fun e => (e.pos, e.bsz)))).reverse := by
    rw [List.map_reverse, hbr.1]; rfl
  have hctxL : CtxOK U (A ++ (optL none ++ optL none) ++ revBankWires bks.reverse ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by
      have hz3 := hbr.2.1 w; simp only [List.count_append, optL_none, List.count_nil]; (clear * - hz3; omega))
  have hokL : (exactMul2kp1KBCLoopCnt A.length k (bks.reverse.map revBankShape) pool.length).1 = true := by
    rw [hshape]; exact hok
  have hL := exactMul2kp1KBCLoop_stat A (optL none ++ optL none) k bks.reverse pool hctxL hk hbr.2.2 hokL
  unfold exactMul2kp1KBC exactMul2kp1KBCCnt
  rw [hshape] at hL
  exact ⟨hL.1, hL.2.1, fun w => by rw [hL.2.2 w, hbr.2.1 w]⟩

/-! ## Section 3b: Exact `div_{2^k - 1}` (`div15`) Static Certificates -/

def carryStep2km1Cnt (hasQp hasCin : Bool) : Counts :=
  match hasQp, hasCin with
  | false, false => ⟨0, 0, 1⟩
  | false, true  => ⟨1, 0, 3⟩
  | true,  false => ⟨1, 0, 2⟩
  | true,  true  => ⟨1, 0, 8⟩

def carryMeas2km1Cnt (hasQp hasCin : Bool) : Counts :=
  match hasQp, hasCin with
  | false, false => ⟨0, 1, 2⟩
  | false, true  => ⟨0, 1, 4⟩
  | true,  false => ⟨0, 1, 3⟩
  | true,  true  => ⟨0, 1, 6⟩

theorem carryStep2km1_stat {U : List Wire} (a : Wire) (qpOpt cin : Option Wire) (co : Wire)
    (haU : a ∈ U) (hcoU : co ∈ U) (haco : a ≠ co)
    (hqp : ∀ q, qpOpt = some q → q ∈ U ∧ q ≠ a ∧ q ≠ co)
    (hci : ∀ c, cin = some c → c ∈ U ∧ c ≠ a ∧ c ≠ co ∧ ∀ q, qpOpt = some q → c ≠ q) :
    ProgStat U (carryStep2km1 a qpOpt cin co) (carryStep2km1Cnt qpOpt.isSome cin.isSome) := by
  cases qpOpt with
  | none =>
    cases cin with
    | none => exact ProgStat.CX haU hcoU haco
    | some ci =>
      obtain ⟨hciU, hcia, hcic, _⟩ := hci ci rfl
      exact (ProgStat.append (ProgStat.CX haU hcoU haco)
        (ProgStat.append (ProgStat.CX hciU hcoU hcic)
          (ProgStat.CCX haU hciU hcoU hcia.symm haco hcic))).of_eq rfl
  | some qp =>
    obtain ⟨hqpU, hqpa, hqco⟩ := hqp qp rfl
    cases cin with
    | none =>
      exact (ProgStat.append (ProgStat.CX haU hcoU haco)
        (ProgStat.CCX haU hqpU hcoU hqpa.symm haco hqco)).of_eq rfl
    | some ci =>
      obtain ⟨hciU, hcia, hcic, hciq0⟩ := hci ci rfl
      have hciq := hciq0 qp rfl
      exact (ProgStat.append (ProgStat.CX hqpU haU hqpa)
        (ProgStat.append (ProgStat.CX hqpU hciU hciq.symm)
          (ProgStat.append (ProgStat.CCX haU hciU hcoU hcia.symm haco hcic)
            (ProgStat.append (ProgStat.CX hqpU haU hqpa)
              (ProgStat.append (ProgStat.CX hqpU hciU hciq.symm)
                (ProgStat.append (ProgStat.CX haU hcoU haco)
                  (ProgStat.append (ProgStat.CX hciU hcoU hcic)
                    (ProgStat.CX hqpU hcoU hqco)))))))).of_eq rfl

theorem carryMeas2km1_stat {U : List Wire} (a : Wire) (qpOpt cin : Option Wire) (co : Wire)
    (haU : a ∈ U) (hcoU : co ∈ U)
    (hqp : ∀ q, qpOpt = some q → q ∈ U ∧ q ≠ a)
    (hci : ∀ c, cin = some c → c ∈ U ∧ c ≠ a ∧ ∀ q, qpOpt = some q → c ≠ q) :
    ProgStat U (carryMeas2km1 a qpOpt cin co) (carryMeas2km1Cnt qpOpt.isSome cin.isSome) := by
  cases qpOpt with
  | none =>
    cases cin with
    | none => exact ProgStat.measureX_Z hcoU haU
    | some ci =>
      obtain ⟨hciU, hcia, _⟩ := hci ci rfl
      exact ProgStat.measureX_ZZ_CZ hcoU haU hciU hcia.symm
  | some qp =>
    obtain ⟨hqpU, hqpa⟩ := hqp qp rfl
    cases cin with
    | none => exact ProgStat.measureX_Z_CZ hcoU haU hqpU hqpa.symm
    | some ci =>
      obtain ⟨hciU, hcia, hciq0⟩ := hci ci rfl
      have hciq := hciq0 qp rfl
      exact ProgStat.measureX_5 hcoU haU hciU hqpU hcia.symm hqpa.symm hciq

def exactDiv2km1BankAuxCnt : List Bool → Nat → Bool → Bool → Counts
  | _, 0, _, _ => Counts.zero
  | [], _, _, _ => Counts.zero
  | hasQp :: _, 1, hasCin, hasCout =>
      let upd : Counts := ⟨0, 0, (if hasQp then 1 else 0) + (if hasCin then 1 else 0)⟩
      let co : Counts := if hasCout then carryStep2km1Cnt hasQp hasCin else Counts.zero
      upd.add co
  | hasQp :: qps, n + 2, hasCin, hasCout =>
      let upd : Counts := ⟨0, 0, (if hasQp then 1 else 0) + (if hasCin then 1 else 0)⟩
      let fwd := upd.add (carryStep2km1Cnt hasQp hasCin)
      let bwd := carryMeas2km1Cnt hasQp hasCin
      (fwd.add (exactDiv2km1BankAuxCnt qps (n + 1) true hasCout)).add bwd

private theorem upd2km1_stat {U : List Wire} (a : Wire) (qpOpt cin : Option Wire) :
    a ∈ U →
    (∀ q, qpOpt = some q → q ∈ U ∧ q ≠ a) →
    (∀ c, cin = some c → c ∈ U ∧ c ≠ a) →
    ProgStat U
      ((match qpOpt with | some qp => [.CX qp a] | none => []) ++
       (match cin with | some ci => [.CX ci a] | none => []))
      ⟨0, 0, (if qpOpt.isSome then 1 else 0) + (if cin.isSome then 1 else 0)⟩ := by
  intro haU hqp hci
  cases qpOpt with
  | none =>
    cases cin with
    | none => exact (ProgStat.nil U).of_eq (by simp [Counts.zero])
    | some ci =>
      obtain ⟨hciU, hcia⟩ := hci ci rfl
      exact (ProgStat.CX hciU haU hcia).of_eq (by simp)
  | some qp =>
    obtain ⟨hqpU, hqpa⟩ := hqp qp rfl
    cases cin with
    | none => exact (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.nil U)).of_eq (by simp [Counts.add, Counts.zero])
    | some ci =>
      obtain ⟨hciU, hcia⟩ := hci ci rfl
      exact (ProgStat.append (ProgStat.CX hqpU haU hqpa) (ProgStat.CX hciU haU hcia)).of_eq (by simp [Counts.add])

theorem exactDiv2km1BankAux_stat {U : List Wire} (Qopts : List (Option Wire)) (Aseg carries : List Wire)
    (cin cout : Option Wire)
    (hSubQ : ∀ o ∈ Qopts, ∀ q, o = some q → q ∈ U)
    (hSubA : ∀ w ∈ Aseg, w ∈ U)
    (hCtxC : CtxOK U (carries ++ optL cin ++ optL cout))
    (hDisj : ∀ w ∈ carries ++ optL cin ++ optL cout,
      (∀ o ∈ Qopts, o ≠ some w) ∧ w ∉ Aseg)
    (hQlen : Aseg.length ≤ Qopts.length)
    (hQne : ∀ p ∈ Qopts.zip Aseg, ∀ q, p.1 = some q → q ≠ p.2)
    (hc : Aseg.length - 1 ≤ carries.length) :
    ProgStat U (exactDiv2km1BankAux Qopts Aseg carries cin cout)
      (exactDiv2km1BankAuxCnt (Qopts.map Option.isSome) Aseg.length cin.isSome cout.isSome) := by
  induction Aseg generalizing Qopts carries cin with
  | nil => cases Qopts <;> exact ProgStat.nil U
  | cons a as ih =>
    cases Qopts with
    | nil => simp at hQlen
    | cons qpOpt qps =>
      have haU : a ∈ U := hSubA a (by simp)
      have hupd := upd2km1_stat a qpOpt cin haU
        (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq⟩)
        (fun c hcEq => by
          subst hcEq
          exact ⟨hCtxC.sub c (by simp), fun h => (hDisj c (by simp)).2 (by simp [h])⟩)
      cases as with
      | nil =>
        unfold exactDiv2km1BankAux exactDiv2km1BankAuxCnt
        cases cout with
        | none =>
          cases qpOpt <;> cases cin <;>
            exact (ProgStat.append hupd (ProgStat.nil U)).of_eq (by simp [Counts.add, Counts.zero])
        | some co =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hco := carryStep2km1_stat a qpOpt cin co haU hcoU haco
            (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq,
              fun h => (hDisj co (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
            (fun c hcEq => by
              subst hcEq
              have hciU : c ∈ U := hCtxC.sub c (by simp)
              have hcia : c ≠ a := fun h => (hDisj c (by simp)).2 (by simp [h])
              have hcic : c ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
                simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
              exact ⟨hciU, hcia, hcic, fun q hq h => (hDisj c (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
          cases qpOpt <;> cases cin <;>
            exact (ProgStat.append hupd hco).of_eq (by simp [Counts.add, Counts.zero])
      | cons a' as' =>
        cases carries with
        | nil => simp at hc
        | cons co cs =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hcs := carryStep2km1_stat a qpOpt cin co haU hcoU haco
            (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq,
              fun h => (hDisj co (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
            (fun c hcEq => by
              subst hcEq
              have hciU : c ∈ U := hCtxC.sub c (by simp)
              have hcia : c ≠ a := fun h => (hDisj c (by simp)).2 (by simp [h])
              have hcic : c ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
                simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
              exact ⟨hciU, hcia, hcic, fun q hq h => (hDisj c (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
          have hcm := carryMeas2km1_stat a qpOpt cin co haU hcoU
            (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq⟩)
            (fun c hcEq => by
              subst hcEq
              have hciU : c ∈ U := hCtxC.sub c (by simp)
              have hcia : c ≠ a := fun h => (hDisj c (by simp)).2 (by simp [h])
              exact ⟨hciU, hcia, fun q hq h => (hDisj c (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
          have hCtxNext : CtxOK U (cs ++ optL (some co) ++ optL cout) :=
            CtxOK.of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hDisjNext : ∀ w ∈ cs ++ optL (some co) ++ optL cout,
              (∀ o ∈ qps, o ≠ some w) ∧ w ∉ a' :: as' := by
            intro w hw
            have hw0 : w ∈ (co :: cs) ++ optL cin ++ optL cout := by
              simp only [List.mem_append, optL_some, List.mem_singleton] at hw ⊢
              rcases hw with (hw | rfl) | hw
              · exact Or.inl (Or.inl (List.mem_cons_of_mem _ hw))
              · exact Or.inl (Or.inl (List.mem_cons_self ..))
              · exact Or.inr hw
            have hd := hDisj w hw0
            exact ⟨fun o ho => hd.1 o (List.mem_cons_of_mem _ ho), fun h => hd.2 (List.mem_cons_of_mem _ h)⟩
          have hrec := ih qps cs (some co)
            (fun o ho => hSubQ o (List.mem_cons_of_mem _ ho))
            (fun w hw => hSubA w (List.mem_cons_of_mem _ hw))
            hCtxNext hDisjNext (by simp at hQlen ⊢; (clear * - hQlen; omega))
            (fun p hp => hQne p (List.mem_cons_of_mem _ hp))
            (by simp at hc ⊢; (clear * - hc; omega))
          unfold exactDiv2km1BankAux
          cases qpOpt <;> cases cin <;>
            exact (ProgStat.append (ProgStat.append hupd hcs) (ProgStat.append hrec hcm)).of_eq (by
              simp only [List.length_cons, List.map_cons, exactDiv2km1BankAuxCnt, Option.isSome_some,
                Option.isSome_none, Counts.add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

theorem exactMul2km1BankAux_stat {U : List Wire} (Qopts : List (Option Wire)) (Aseg carries : List Wire)
    (cin cout : Option Wire)
    (hSubQ : ∀ o ∈ Qopts, ∀ q, o = some q → q ∈ U)
    (hSubA : ∀ w ∈ Aseg, w ∈ U)
    (hCtxC : CtxOK U (carries ++ optL cin ++ optL cout))
    (hDisj : ∀ w ∈ carries ++ optL cin ++ optL cout,
      (∀ o ∈ Qopts, o ≠ some w) ∧ w ∉ Aseg)
    (hQlen : Aseg.length ≤ Qopts.length)
    (hQne : ∀ p ∈ Qopts.zip Aseg, ∀ q, p.1 = some q → q ≠ p.2)
    (hc : Aseg.length - 1 ≤ carries.length) :
    ProgStat U (exactMul2km1BankAux Qopts Aseg carries cin cout)
      (exactDiv2km1BankAuxCnt (Qopts.map Option.isSome) Aseg.length cin.isSome cout.isSome) := by
  induction Aseg generalizing Qopts carries cin with
  | nil => cases Qopts <;> exact ProgStat.nil U
  | cons a as ih =>
    cases Qopts with
    | nil => simp at hQlen
    | cons qpOpt qps =>
      have haU : a ∈ U := hSubA a (by simp)
      have hupd := upd2km1_stat a qpOpt cin haU
        (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq⟩)
        (fun c hcEq => by
          subst hcEq
          exact ⟨hCtxC.sub c (by simp), fun h => (hDisj c (by simp)).2 (by simp [h])⟩)
      cases as with
      | nil =>
        unfold exactMul2km1BankAux exactDiv2km1BankAuxCnt
        cases cout with
        | none =>
          cases qpOpt <;> cases cin <;>
            exact (ProgStat.append (ProgStat.nil U) hupd).of_eq (by simp [Counts.add, Counts.zero])
        | some co =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hco := carryStep2km1_stat a qpOpt cin co haU hcoU haco
            (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq,
              fun h => (hDisj co (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
            (fun c hcEq => by
              subst hcEq
              have hciU : c ∈ U := hCtxC.sub c (by simp)
              have hcia : c ≠ a := fun h => (hDisj c (by simp)).2 (by simp [h])
              have hcic : c ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
                simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
              exact ⟨hciU, hcia, hcic, fun q hq h => (hDisj c (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
          cases qpOpt <;> cases cin <;>
            exact (ProgStat.append hco hupd).of_eq (by
              simp [Counts.add, Nat.add_comm, Nat.add_assoc])
      | cons a' as' =>
        cases carries with
        | nil => simp at hc
        | cons co cs =>
          have hcoU : co ∈ U := hCtxC.sub co (by simp)
          have haco : a ≠ co := fun h => (hDisj co (by simp)).2 (by simp [h])
          have hcs := carryStep2km1_stat a qpOpt cin co haU hcoU haco
            (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq,
              fun h => (hDisj co (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
            (fun c hcEq => by
              subst hcEq
              have hciU : c ∈ U := hCtxC.sub c (by simp)
              have hcia : c ≠ a := fun h => (hDisj c (by simp)).2 (by simp [h])
              have hcic : c ≠ co := CtxOK.ne_of_count_le hCtxC (fun w => by
                simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
              exact ⟨hciU, hcia, hcic, fun q hq h => (hDisj c (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
          have hcm := carryMeas2km1_stat a qpOpt cin co haU hcoU
            (fun q hq => ⟨hSubQ qpOpt (by simp) q hq, hQne (qpOpt, a) (by simp) q hq⟩)
            (fun c hcEq => by
              subst hcEq
              have hciU : c ∈ U := hCtxC.sub c (by simp)
              have hcia : c ≠ a := fun h => (hDisj c (by simp)).2 (by simp [h])
              exact ⟨hciU, hcia, fun q hq h => (hDisj c (by simp)).1 qpOpt (by simp) (by rw [hq, h])⟩)
          have hCtxNext : CtxOK U (cs ++ optL (some co) ++ optL cout) :=
            CtxOK.of_count_le hCtxC (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hDisjNext : ∀ w ∈ cs ++ optL (some co) ++ optL cout,
              (∀ o ∈ qps, o ≠ some w) ∧ w ∉ a' :: as' := by
            intro w hw
            have hw0 : w ∈ (co :: cs) ++ optL cin ++ optL cout := by
              simp only [List.mem_append, optL_some, List.mem_singleton] at hw ⊢
              rcases hw with (hw | rfl) | hw
              · exact Or.inl (Or.inl (List.mem_cons_of_mem _ hw))
              · exact Or.inl (Or.inl (List.mem_cons_self ..))
              · exact Or.inr hw
            have hd := hDisj w hw0
            exact ⟨fun o ho => hd.1 o (List.mem_cons_of_mem _ ho), fun h => hd.2 (List.mem_cons_of_mem _ h)⟩
          have hrec := ih qps cs (some co)
            (fun o ho => hSubQ o (List.mem_cons_of_mem _ ho))
            (fun w hw => hSubA w (List.mem_cons_of_mem _ hw))
            hCtxNext hDisjNext (by simp at hQlen ⊢; (clear * - hQlen; omega))
            (fun p hp => hQne p (List.mem_cons_of_mem _ hp))
            (by simp at hc ⊢; (clear * - hc; omega))
          unfold exactMul2km1BankAux
          cases qpOpt <;> cases cin <;>
            exact (ProgStat.append hcs (ProgStat.append hrec
              (ProgStat.append hcm hupd))).of_eq (by
                simp only [List.length_cons, List.map_cons, exactDiv2km1BankAuxCnt, Option.isSome_some,
                  Option.isSome_none, Counts.add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

def qopts2km1Mask (aLen k lo : Nat) : List Bool :=
  if lo < k then
    List.replicate (k - lo) false ++ List.replicate aLen true
  else
    List.replicate (aLen - (lo - k)) true

theorem qopts2km1_map_isSome (A : List Wire) (k lo : Nat) :
    (qopts2km1 A k lo).map Option.isSome = qopts2km1Mask A.length k lo := by
  unfold qopts2km1 qopts2km1Mask
  split_ifs
  · simp only [List.map_append, List.map_replicate, List.map_map, Option.isSome_none]
    congr 1
    induction A with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ, ih]
  · simp only [List.map_map]
    have hlen : (A.drop (lo - k)).length = A.length - (lo - k) := List.length_drop
    rw [← hlen]
    generalize A.drop (lo - k) = l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ, ih]

private theorem qopts2km1_zip_slice_ne {A : List Wire} (hnd : A.Nodup) {k lo hi : Nat}
    (hk : 1 ≤ k) (hhi : hi ≤ A.length) :
    ∀ p ∈ (qopts2km1 A k lo).zip (slice A lo hi), ∀ q, p.1 = some q → q ≠ p.2 := by
  intro p hp q hq
  rw [List.mem_iff_getElem] at hp
  obtain ⟨i, hiLen, rfl⟩ := hp
  simp only [List.getElem_zip, slice, List.getElem_take, List.getElem_drop] at hq ⊢
  unfold qopts2km1 at hiLen hq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  by_cases hlt : lo < k
  · simp only [hlt, ↓reduceIte] at hiLen hq
    by_cases hi1 : i < k - lo
    · simp only [List.getElem_append_left (show i < (List.replicate (k - lo) none).length by simp; (clear * - hi1; omega)),
        List.getElem_replicate] at hq
      cases hq
    · simp only [List.getElem_append_right (show (List.replicate (k - lo) none).length ≤ i by simp; (clear * - hi1; omega)),
        List.length_replicate, List.getElem_map] at hq
      cases hq
      intro heq
      have hIdx : (⟨i - (k - lo), by simp [List.length_zip, slice_length_of_le A lo hi hhi] at hiLen; (clear * - hhi hiLen; omega)⟩ : Fin A.length) =
          ⟨lo + i, by simp [List.length_zip, slice_length_of_le A lo hi hhi] at hiLen; (clear * - hhi hiLen; omega)⟩ := hinj heq
      simp only [Fin.mk.injEq] at hIdx
      (clear * - hIdx hi1 hk; omega)
  · simp only [hlt, ↓reduceIte, List.getElem_map, List.getElem_drop] at hiLen hq
    cases hq
    intro heq
    have hIdx : (⟨lo - k + i, by simp [List.length_zip, slice_length_of_le A lo hi hhi] at hiLen; (clear * - hiLen; omega)⟩ : Fin A.length) =
        ⟨lo + i, by simp [List.length_zip, slice_length_of_le A lo hi hhi] at hiLen; (clear * - hhi hiLen; omega)⟩ := hinj heq
    simp only [Fin.mk.injEq] at hIdx
    (clear * - hIdx hk hlt; omega)

private theorem qopts2km1_mem_some {A : List Wire} {k lo : Nat} {o : Option Wire} {q : Wire}
    (ho : o ∈ qopts2km1 A k lo) (hq : o = some q) : q ∈ A := by
  unfold qopts2km1 at ho
  split_ifs at ho
  · simp only [List.mem_append, List.mem_replicate, List.mem_map] at ho
    rcases ho with ⟨_, hnone⟩ | ⟨w, hw, hEq⟩
    · rw [hq] at hnone; cases hnone
    · rw [hq] at hEq; cases hEq; exact hw
  · simp only [List.mem_map] at ho
    obtain ⟨w, hw, hEq⟩ := ho
    rw [hq] at hEq; cases hEq
    exact List.mem_of_mem_drop hw

theorem exactDiv2km1Bank_stat {U : List Wire} (A : List Wire) (k lo hi : Nat)
    (carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ carries ++ optL cin ++ optL cout))
    (hk : 1 ≤ k) (hle : lo ≤ hi) (hhi : hi ≤ A.length)
    (hc : hi - lo - 1 ≤ carries.length) :
    ProgStat U (exactDiv2km1Bank A k lo hi carries cin cout)
      (exactDiv2km1BankAuxCnt (qopts2km1Mask A.length k lo) (hi - lo) cin.isSome cout.isSome) := by
  have hA : CtxOK U A := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hC : CtxOK U (carries ++ optL cin ++ optL cout) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hDisjA : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ A := by
    intro w hw hA'
    have hnd := List.nodup_iff_count.mp hctx.nodup w
    have h1 : 0 < A.count w := List.count_pos_iff.mpr hA'
    have h2 : 0 < (carries ++ optL cin ++ optL cout).count w := List.count_pos_iff.mpr hw
    simp only [List.count_append] at hnd h2; (clear * - h1 h2 hnd; omega)
  have hQlen : (slice A lo hi).length ≤ (qopts2km1 A k lo).length := by
    rw [slice_length_of_le A lo hi hhi]
    unfold qopts2km1
    split_ifs <;> simp <;> (clear * - hhi; omega)
  have hst := exactDiv2km1BankAux_stat (qopts2km1 A k lo) (slice A lo hi) carries cin cout
    (fun o ho q hq => hA.sub q (qopts2km1_mem_some ho hq))
    (fun w hw => hA.sub w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    hC
    (fun w hw => ⟨fun o ho hEq => hDisjA w hw (qopts2km1_mem_some ho hEq),
      fun h => hDisjA w hw (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩)
    hQlen (qopts2km1_zip_slice_ne hA.nodup hk hhi)
    (by rw [slice_length_of_le A lo hi hhi]; exact hc)
  rw [slice_length_of_le A lo hi hhi, qopts2km1_map_isSome] at hst
  exact hst

theorem exactMul2km1Bank_stat {U : List Wire} (A : List Wire) (k lo hi : Nat)
    (carries : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U (A ++ carries ++ optL cin ++ optL cout))
    (hk : 1 ≤ k) (hle : lo ≤ hi) (hhi : hi ≤ A.length)
    (hc : hi - lo - 1 ≤ carries.length) :
    ProgStat U (exactMul2km1Bank A k lo hi carries cin cout)
      (exactDiv2km1BankAuxCnt (qopts2km1Mask A.length k lo) (hi - lo) cin.isSome cout.isSome) := by
  have hA : CtxOK U A := CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hC : CtxOK U (carries ++ optL cin ++ optL cout) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append]; (clear * -; omega))
  have hDisjA : ∀ w ∈ carries ++ optL cin ++ optL cout, w ∉ A := by
    intro w hw hA'
    have hnd := List.nodup_iff_count.mp hctx.nodup w
    have h1 : 0 < A.count w := List.count_pos_iff.mpr hA'
    have h2 : 0 < (carries ++ optL cin ++ optL cout).count w := List.count_pos_iff.mpr hw
    simp only [List.count_append] at hnd h2; (clear * - h1 h2 hnd; omega)
  have hQlen : (slice A lo hi).length ≤ (qopts2km1 A k lo).length := by
    rw [slice_length_of_le A lo hi hhi]
    unfold qopts2km1
    split_ifs <;> simp <;> (clear * - hhi; omega)
  have hst := exactMul2km1BankAux_stat (qopts2km1 A k lo) (slice A lo hi) carries cin cout
    (fun o ho q hq => hA.sub q (qopts2km1_mem_some ho hq))
    (fun w hw => hA.sub w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    hC
    (fun w hw => ⟨fun o ho hEq => hDisjA w hw (qopts2km1_mem_some ho hEq),
      fun h => hDisjA w hw (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩)
    hQlen (qopts2km1_zip_slice_ne hA.nodup hk hhi)
    (by rw [slice_length_of_le A lo hi hhi]; exact hc)
  rw [slice_length_of_le A lo hi hhi, qopts2km1_map_isSome] at hst
  exact hst

def exactDiv2km1KBCAuxCnt : Nat → Nat → Nat → Nat → Bool → Nat →
    Bool × Counts × List (Nat × Nat) × Nat
  | 0, W, _, pos, _, av => (decide (pos ≥ W), Counts.zero, [], av)
  | fuel + 1, W, k, pos, hasCin, av =>
      if pos ≥ W then (true, Counts.zero, [], av)
      else
        let rem := W - pos
        if rem - 1 ≤ av then
          (true, exactDiv2km1BankAuxCnt (qopts2km1Mask W k pos) rem hasCin false, [], av)
        else
          if av = 0 then (false, Counts.zero, [], 0)
          else
            let bsz := av
            let c1 := exactDiv2km1BankAuxCnt (qopts2km1Mask W k pos) bsz hasCin true
            let (ok2, c2, ks, av') := exactDiv2km1KBCAuxCnt fuel W k (pos + bsz) true (av - 1)
            (ok2, c1.add c2, (pos, bsz) :: ks, av')

def exactDiv2km1KBCCnt (W k av : Nat) :=
  exactDiv2km1KBCAuxCnt W W k 0 false av

theorem exactDiv2km1KBCAux_stat {U : List Wire} (fuel : Nat) (A : List Wire) (k pos : Nat)
    (curCin : Option Wire) (pool : Pool)
    (hctx : CtxOK U (A ++ optL curCin ++ pool))
    (hk : 1 ≤ k)
    (hok : (exactDiv2km1KBCAuxCnt fuel A.length k pos curCin.isSome pool.length).1 = true) :
    ProgStat U (exactDiv2km1KBCAux fuel A k pos curCin pool).1
      (exactDiv2km1KBCAuxCnt fuel A.length k pos curCin.isSome pool.length).2.1 ∧
    (exactDiv2km1KBCAux fuel A k pos curCin pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (exactDiv2km1KBCAuxCnt fuel A.length k pos curCin.isSome pool.length).2.2.1 ∧
    (exactDiv2km1KBCAux fuel A k pos curCin pool).2.2.length =
      (exactDiv2km1KBCAuxCnt fuel A.length k pos curCin.isSome pool.length).2.2.2 ∧
    ∀ w, ((exactDiv2km1KBCAux fuel A k pos curCin pool).2.1.map BankEntry.kc).count w +
      (exactDiv2km1KBCAux fuel A k pos curCin pool).2.2.count w = pool.count w := by
  induction fuel generalizing pos curCin pool with
  | zero => exact ⟨ProgStat.nil U, rfl, rfl, fun w => by simp [exactDiv2km1KBCAux]⟩
  | succ f ih =>
    unfold exactDiv2km1KBCAuxCnt at hok ⊢
    unfold exactDiv2km1KBCAux
    by_cases hge : pos ≥ A.length
    · simp only [hge, ↓reduceIte]
      exact ⟨ProgStat.nil U, rfl, trivial, fun w => by simp⟩
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hrem : A.length - pos - 1 ≤ pool.length
      · simp only [hrem, ↓reduceIte]
        have ha := alloc_spec (A.length - pos - 1) pool hrem
        have hrel := release_spec (alloc (A.length - pos - 1) pool).1 (alloc (A.length - pos - 1) pool).2
        have hctxB : CtxOK U (A ++ (alloc (A.length - pos - 1) pool).1 ++ optL curCin ++ optL none) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz4 := ha.2.2 w; simp only [List.count_append, optL_none, List.count_nil]; (clear * - hz4; omega))
        have hB := exactDiv2km1Bank_stat A k pos A.length (alloc (A.length - pos - 1) pool).1
          curCin none hctxB hk (by (clear * - hge; omega)) (le_refl _) (by (clear * - ha; omega))
        refine ⟨hB, rfl, by (clear * - ha hrel hrem; omega), fun w => ?_⟩
        simp only [List.map_nil, List.count_nil, zero_add]
        rw [hrel.2 w, ha.2.2 w]
      · simp only [hrem, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        set bsz := pool.length
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set kc := (alloc1 pool).1; set p1 := (alloc1 pool).2
        have ha2 := alloc_spec (bsz - 1) p1 (by (clear * - ha1; omega))
        set cs := (alloc (bsz - 1) p1).1; set p2 := (alloc (bsz - 1) p1).2
        have hrel := release_spec cs p2
        set p3 := release cs p2
        have hp3len : p3.length = bsz - 1 := by (clear * - ha1 ha2 hrel; omega)
        have hp3cnt : ∀ w, [kc].count w + p3.count w = pool.count w := fun w => by
          have h1 := ha1.2 w; have h2 := ha2.2.2 w; have h3 := hrel.2 w; (clear * - h1 h2 h3; omega)
        have hctxB : CtxOK U (A ++ cs ++ optL curCin ++ optL (some kc)) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := ha1.2 w; have h2 := ha2.2.2 w
            simp only [List.count_append, optL_some]; (clear * - h1 h2; omega))
        have hB := exactDiv2km1Bank_stat A k pos (pos + bsz) cs curCin (some kc) hctxB
          hk (by (clear * -; omega)) (by (clear * - hrem; omega)) (by (clear * - ha2; omega))
        have hsub : pos + bsz - pos = bsz := by (clear * -; omega)
        rw [hsub] at hB
        have hctxRec : CtxOK U (A ++ optL (some kc) ++ p3) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz5 := hp3cnt w; simp only [List.count_append, optL_some]; (clear * - hz5; omega))
        have hokRec : (exactDiv2km1KBCAuxCnt f A.length k (pos + bsz) true p3.length).1 = true := by
          rw [hp3len]; exact hok
        have hrec := ih (pos + bsz) (some kc) p3 hctxRec hokRec
        simp only [Option.isSome_some, hp3len] at hrec
        refine ⟨ProgStat.append hB hrec.1, by simp only [List.map_cons, hrec.2.1], hrec.2.2.1, fun w => ?_⟩
        simp only [List.map_cons, count_cons_eq, List.count_nil]
        have h1 := hp3cnt w; have h2 := hrec.2.2.2 w
        change ((exactDiv2km1KBCAux f A k (pos + bsz) (some kc) p3).2.1.map BankEntry.kc).count w +
          (exactDiv2km1KBCAux f A k (pos + bsz) (some kc) p3).2.2.count w = p3.count w at h2
        simp only [count_cons_eq, List.count_nil] at h1
        change ((exactDiv2km1KBCAux f A k (pos + bsz) (some kc) p3).2.1.map BankEntry.kc).count w +
          (if (kc == w) = true then 1 else 0) +
          (exactDiv2km1KBCAux f A k (pos + bsz) (some kc) p3).2.2.count w = pool.count w
        (clear * - h1 h2; omega)

theorem exactDiv2km1KBC_stat {U : List Wire} (A : List Wire) (k : Nat) (pool : Pool)
    (hctx : CtxOK U (A ++ pool)) (hk : 1 ≤ k)
    (hok : (exactDiv2km1KBCCnt A.length k pool.length).1 = true) :
    ProgStat U (exactDiv2km1KBC A k pool).1 (exactDiv2km1KBCCnt A.length k pool.length).2.1 ∧
    (exactDiv2km1KBC A k pool).2.1.map (fun e => (e.pos, e.bsz)) =
      (exactDiv2km1KBCCnt A.length k pool.length).2.2.1 ∧
    (exactDiv2km1KBC A k pool).2.2.length = (exactDiv2km1KBCCnt A.length k pool.length).2.2.2 ∧
    ∀ w, ((exactDiv2km1KBC A k pool).2.1.map BankEntry.kc).count w +
      (exactDiv2km1KBC A k pool).2.2.count w = pool.count w := by
  have hctx' : CtxOK U (A ++ optL none ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, optL_none, List.count_nil]; (clear * -; omega))
  exact exactDiv2km1KBCAux_stat A.length A k 0 none pool hctx' hk hok

def exactMul2km1KBCLoopCnt (W k : Nat) :
    List (Nat × Nat × Bool × Bool × Bool) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz, hasCin, hasCout, isKept) :: bks, av =>
      let ok1 := decide (bsz - 1 ≤ av ∧ pos + bsz ≤ W)
      let c1 := exactDiv2km1BankAuxCnt (qopts2km1Mask W k pos) bsz hasCin hasCout
      let av' := if isKept && hasCout then av + 1 else av
      let (ok2, c2, avFin) := exactMul2km1KBCLoopCnt W k bks av'
      (ok1 && ok2, c1.add c2, avFin)

def exactMul2km1KBCCnt (W k : Nat) (ks : List (Nat × Nat)) (av : Nat) :=
  exactMul2km1KBCLoopCnt W k (buildRevBanksCnt W 0 false false ks).reverse av

theorem exactMul2km1KBCLoop_stat {U : List Wire} (A ext : List Wire) (k : Nat)
    (bks : List RevBank) (pool : Pool)
    (hctx : CtxOK U (A ++ ext ++ revBankWires bks ++ pool))
    (hk : 1 ≤ k)
    (hinv : RevBanksInv ext bks)
    (hok : (exactMul2km1KBCLoopCnt A.length k (bks.map revBankShape) pool.length).1 = true) :
    ProgStat U (exactMul2km1KBCLoop A k bks pool).1
      (exactMul2km1KBCLoopCnt A.length k (bks.map revBankShape) pool.length).2.1 ∧
    (exactMul2km1KBCLoop A k bks pool).2.length =
      (exactMul2km1KBCLoopCnt A.length k (bks.map revBankShape) pool.length).2.2 ∧
    ∀ w, (exactMul2km1KBCLoop A k bks pool).2.count w = (revBankWires bks).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [exactMul2km1KBCLoop, exactMul2km1KBCLoopCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp [revBankWires]⟩
  | cons bk rest ih =>
    unfold exactMul2km1KBCLoopCnt at hok ⊢
    unfold exactMul2km1KBCLoop
    simp only [List.map_cons, revBankShape] at hok ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hbsz, hbound⟩, hokRest⟩ := hok
    have ha := alloc_spec (bk.bsz - 1) pool hbsz
    set cs := (alloc (bk.bsz - 1) pool).1; set p1 := (alloc (bk.bsz - 1) pool).2
    have hrel := release_spec cs p1
    set p2 := release cs p1
    have hp2len : p2.length = pool.length := by rw [hrel.1]; (clear * - ha hbsz; omega)
    have hp2cnt : ∀ w, p2.count w = pool.count w := fun w => by rw [hrel.2 w, ha.2.2 w]
    have hctxB : CtxOK U (A ++ cs ++ optL bk.bcin ++ optL bk.bcout) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := ha.2.2 w; have h2 := hinv.1 w
        simp only [List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
    have hB := exactMul2km1Bank_stat A k bk.pos (bk.pos + bk.bsz) cs bk.bcin bk.bcout hctxB
      hk (by (clear * -; omega)) hbound (by (clear * - ha; omega))
    have hsub : bk.pos + bk.bsz - bk.pos = bk.bsz := by (clear * -; omega)
    rw [hsub] at hB
    set p3 : Pool :=
      if bk.isKept then match bk.bcout with | some kc => release1 kc p2 | none => p2 else p2
    have hp3 : p3.length = (if bk.isKept && bk.bcout.isSome then pool.length + 1 else pool.length) ∧
        ∀ w, p3.count w = (if bk.isKept then optL bk.bcout else []).count w + pool.count w := by
      cases hkp : bk.isKept <;> cases ho : bk.bcout
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · rename_i kc
        simp only [p3, hkp, ho, ↓reduceIte, Bool.and_self, Option.isSome_some, optL_some]
        have hr1 := release1_spec kc p2
        exact ⟨by rw [hr1.1, hp2len], fun w => by rw [hr1.2 w, hp2cnt w]⟩
    have hctxNext : CtxOK U (A ++ ext ++ revBankWires rest ++ p3) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := hp3.2 w
        simp only [revBankWires_cons, List.count_append] at h1 ⊢; (clear * - h1; omega))
    have hokNext : (exactMul2km1KBCLoopCnt A.length k (rest.map revBankShape) p3.length).1 = true := by
      rw [hp3.1]; exact hokRest
    have hrec := ih p3 hctxNext hinv.2 hokNext
    rw [hp3.1] at hrec
    refine ⟨ProgStat.append hB hrec.1, hrec.2.1, fun w => ?_⟩
    change (exactMul2km1KBCLoop A k rest p3).2.count w = (revBankWires (bk :: rest)).count w + pool.count w
    rw [hrec.2.2 w, hp3.2 w]
    simp only [revBankWires_cons, List.count_append]; (clear * -; omega)

theorem exactMul2km1KBC_stat {U : List Wire} (A : List Wire) (k : Nat)
    (kept : List BankEntry) (pool : Pool)
    (hctx : CtxOK U (A ++ kept.map BankEntry.kc ++ pool)) (hk : 1 ≤ k)
    (hok : (exactMul2km1KBCCnt A.length k (kept.map (fun e => (e.pos, e.bsz))) pool.length).1 = true) :
    ProgStat U (exactMul2km1KBC A k kept pool).1
      (exactMul2km1KBCCnt A.length k (kept.map (fun e => (e.pos, e.bsz))) pool.length).2.1 ∧
    (exactMul2km1KBC A k kept pool).2.length =
      (exactMul2km1KBCCnt A.length k (kept.map (fun e => (e.pos, e.bsz))) pool.length).2.2 ∧
    ∀ w, (exactMul2km1KBC A k kept pool).2.count w = (kept.map BankEntry.kc).count w + pool.count w := by
  have hbr := buildRevBanks_rev_spec A.length 0 none none kept
  dsimp only at hbr
  set bks := buildRevBanks A.length 0 none none kept
  have hshape : bks.reverse.map revBankShape =
      (buildRevBanksCnt A.length 0 false false (kept.map (fun e => (e.pos, e.bsz)))).reverse := by
    rw [List.map_reverse, hbr.1]; rfl
  have hctxL : CtxOK U (A ++ (optL none ++ optL none) ++ revBankWires bks.reverse ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by
      have hz6 := hbr.2.1 w; simp only [List.count_append, optL_none, List.count_nil]; (clear * - hz6; omega))
  have hokL : (exactMul2km1KBCLoopCnt A.length k (bks.reverse.map revBankShape) pool.length).1 = true := by
    rw [hshape]; exact hok
  have hL := exactMul2km1KBCLoop_stat A (optL none ++ optL none) k bks.reverse pool hctxL hk hbr.2.2 hokL
  unfold exactMul2km1KBC exactMul2km1KBCCnt
  rw [hshape] at hL
  exact ⟨hL.1, hL.2.1, fun w => by rw [hL.2.2 w, hbr.2.1 w]⟩

/-! ## Section 4: Direct `0-liveT` Signed Triangular Square (`directSquareMake`/`Clear`) -/

theorem row0InitLoop_stat {U : List Wire} (c0 : Wire) (rs ws : List Wire)
    (hctx : CtxOK U ([c0] ++ rs ++ ws)) :
    ProgStat U (row0InitLoop c0 rs ws) ⟨0, 0, 3 * min rs.length ws.length⟩ := by
  induction rs generalizing ws with
  | nil => exact ProgStat.nil U
  | cons r rs' ih =>
    cases ws with
    | nil => exact ProgStat.nil U
    | cons w ws' =>
      have hc0 : c0 ∈ U := hctx.sub c0 (by simp)
      have hr : r ∈ U := hctx.sub r (by simp)
      have hw : w ∈ U := hctx.sub w (by simp)
      have hrw : r ≠ w := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hcw : c0 ≠ w := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hsub : CtxOK U ([c0] ++ rs' ++ ws') := CtxOK.of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have h1 : ProgStat U [.CX r w, .X w, .CX c0 w] ⟨0, 0, 3⟩ :=
        (ProgStat.append (ProgStat.CX hr hw hrw)
          (ProgStat.append (ProgStat.X hw) (ProgStat.CX hc0 hw hcw))).of_eq rfl
      have hrec := ih ws' hsub
      have heq : row0InitLoop c0 (r :: rs') (w :: ws') = [.CX r w, .X w, .CX c0 w] ++ row0InitLoop c0 rs' ws' := rfl
      rw [heq]
      exact (ProgStat.append h1 hrec).of_eq (by
        simp only [List.length_cons, Counts.add]; congr 1; (clear * -; omega))

def row0AndChainCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨1, 0, 2⟩
  | n + 2 => (⟨1, 1, 4⟩ : Counts).add (row0AndChainCnt (n + 1))

theorem row0AndChain_stat {U : List Wire} (kin : Wire) (rowMid : List Wire) (rLast : Wire)
    (cs : List Wire)
    (hctx : CtxOK U ([kin] ++ rowMid ++ [rLast] ++ cs))
    (hc : rowMid.length - 1 ≤ cs.length) :
    ProgStat U (row0AndChain kin rowMid rLast cs) (row0AndChainCnt rowMid.length) := by
  induction rowMid generalizing kin cs with
  | nil => exact ProgStat.nil U
  | cons rj rs ih =>
    have hkin : kin ∈ U := hctx.sub kin (by simp)
    have hrj : rj ∈ U := hctx.sub rj (by simp)
    have hkr : kin ≠ rj := CtxOK.ne_of_count_le hctx (fun x => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases rs with
    | nil =>
      have hrl : rLast ∈ U := hctx.sub rLast (by simp)
      have hkl : kin ≠ rLast := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hrjl : rj ≠ rLast := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      unfold row0AndChain row0AndChainCnt
      exact (ProgStat.append (ProgStat.CCX hkin hrj hrl hkr hkl hrjl)
        (ProgStat.CX hkin hrj hkr)).of_eq rfl
    | cons rj' rs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco : co ∈ U := hctx.sub co (by simp)
        have hkco : kin ≠ co := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrco : rj ≠ co := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hsub : CtxOK U ([co] ++ (rj' :: rs') ++ [rLast] ++ cs') :=
          CtxOK.of_count_le hctx (fun x => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih co cs' hsub (by simp at hc ⊢; (clear * - hc; omega))
        have hfwd := ProgStat.CCX hkin hrj hco hkr hkco hrco
        have hbwd := ProgStat.append (ProgStat.measureX_CZ hco hkin hrj hkr)
          (ProgStat.CX hkin hrj hkr)
        unfold row0AndChain
        exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
          simp only [List.length_cons, row0AndChainCnt, Counts.add]; congr 1 <;> (clear * -; omega))

def rawMakeRowsCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨0, 0, 1⟩
  | n + 2 =>
      let k := n + 1
      let pRow := ((⟨0, 0, 2 * k⟩ : Counts).add (addGidneyCnt k k true true)).add ⟨0, 0, 2 * (k + 1)⟩
      pRow.add (rawMakeRowsCnt (n + 1))

theorem rawMakeRows_stat {U : List Wire} (xs dstSlice : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dstSlice ++ pool))
    (hd : 2 * xs.length - 1 ≤ dstSlice.length)
    (hp : xs.length - 2 ≤ pool.length) :
    ProgStat U (rawMakeRows xs dstSlice pool).1 (rawMakeRowsCnt xs.length) ∧
    (rawMakeRows xs dstSlice pool).2.length = pool.length ∧
    ∀ w, (rawMakeRows xs dstSlice pool).2.count w = pool.count w := by
  induction xs generalizing dstSlice pool with
  | nil => exact ⟨ProgStat.nil U, rfl, fun _ => rfl⟩
  | cons ci rest ih =>
    cases rest with
    | nil =>
      cases dstSlice with
      | nil => simp at hd
      | cons dTop ds =>
        have hci : ci ∈ U := hctx.sub ci (by simp)
        have hdU : dTop ∈ U := hctx.sub dTop (by simp)
        have hne : ci ≠ dTop := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        exact ⟨ProgStat.CX hci hdU hne, rfl, fun _ => rfl⟩
    | cons x1 xs' =>
      set k := (x1 :: xs').length
      have hk1 : 1 ≤ k := by simp [k]
      have hha := alloc_spec (k - 1) pool (by simp [k] at hp ⊢; (clear * - hp; omega))
      set cs := (alloc (k - 1) pool).1; set p1 := (alloc (k - 1) pool).2
      have hrel := release_spec cs p1
      set p2 := release cs p1
      have hp2len : p2.length = pool.length := by rw [hrel.1, hha.1, hha.2.1]; simp [k] at hp ⊢; (clear * - hp; omega)
      have hp2cnt : ∀ w, p2.count w = pool.count w := fun w => by rw [hrel.2 w, hha.2.2 w]
      set row := dstSlice.take (k + 1)
      have hrowLen : row.length = k + 1 := by
        have hdst : k + 1 ≤ dstSlice.length := by simp only [List.length_cons, k] at hd ⊢; (clear * - hd; omega)
        simp [row]; (clear * - hdst; omega)
      set rowLo := row.take k
      set rowTop := (row.drop k).headD 0
      have hrowSplit : ∀ w, rowLo.count w + [rowTop].count w ≤ dstSlice.count w := fun w => by
        have h1 := count_drop_headD_split (l := row) (k := k) (by (clear * - hrowLen; omega)) w
        have h2 := count_take_le dstSlice (k + 1) w
        change rowLo.count w + [rowTop].count w + (row.drop (k + 1)).count w = row.count w at h1
        change row.count w ≤ dstSlice.count w at h2
        (clear * - h1 h2; omega)
      have hctxX1 : CtxOK U (ci :: rowLo) := CtxOK.of_count_le hctx (fun w => by
        have hz7 := hrowSplit w; simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hz7; omega))
      have hctxG : CtxOK U ((x1 :: xs') ++ rowLo ++ cs ++ optL (some ci) ++ optL (some rowTop)) :=
        CtxOK.of_count_le hctx (fun w => by
          have h1 := hrowSplit w; have h2 := hha.2.2 w
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1 h2; omega))
      have hctxX2 : CtxOK U (ci :: row) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_take_le dstSlice (k + 1) w
        change row.count w ≤ dstSlice.count w at h1
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
      have hrowLoLen : rowLo.length = k := by simp [rowLo, hrowLen]
      have hX1 := xorWhenFalse_stat ci rowLo hctxX1
      have hG := addGidney_stat (x1 :: xs') rowLo cs (some ci) (some rowTop) hctxG (by (clear * - hha hrowLoLen; omega))
      have hX2 := xorWhenFalse_stat ci row hctxX2
      rw [hrowLoLen] at hX1 hG
      rw [hrowLen] at hX2
      have hctxNext : CtxOK U ((x1 :: xs') ++ dstSlice.drop 2 ++ p2) :=
        CtxOK.of_count_le hctx (fun w => by
          have h1 := count_drop_le dstSlice 2 w; have h2 := hp2cnt w
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hrec := ih (dstSlice.drop 2) p2 hctxNext
        (by simp [k] at hd ⊢; (clear * - hd; omega)) (by simp [k] at hp ⊢; (clear * - hha hp hrel; omega))
      unfold rawMakeRows
      refine ⟨(ProgStat.append (ProgStat.append (ProgStat.append hX1 hG) hX2) hrec.1).of_eq ?_,
        by rw [hrec.2.1, hp2len], fun w => by rw [hrec.2.2 w, hp2cnt w]⟩
      simp only [List.length_cons, rawMakeRowsCnt, Option.isSome_some, k, Counts.add]

def rawMakeSquareCnt (n : Nat) : Counts :=
  match n with
  | 0 => Counts.zero
  | 1 => Counts.zero
  | 2 => (⟨0, 0, 3⟩ : Counts).add ((⟨0, 0, 2⟩ : Counts).add (rawMakeRowsCnt 1))
  | k0 + 1 =>
      let pre : Counts := ⟨0, 0, 3 * k0⟩
      let body : Counts := (row0AndChainCnt (k0 - 1)).add ⟨0, 0, 1⟩
      (pre.add body).add (rawMakeRowsCnt k0)

theorem rawMakeSquare_stat {U : List Wire} (xs dstFrom1 : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dstFrom1 ++ pool))
    (hxs : 2 ≤ xs.length)
    (hd : 2 * xs.length - 1 ≤ dstFrom1.length)
    (hp : xs.length - 2 ≤ pool.length) :
    ProgStat U (rawMakeSquare xs dstFrom1 pool).1 (rawMakeSquareCnt xs.length) ∧
    (rawMakeSquare xs dstFrom1 pool).2.length = pool.length ∧
    ∀ w, (rawMakeSquare xs dstFrom1 pool).2.count w = pool.count w := by
  cases xs with
  | nil => simp at hxs
  | cons c0 rest0 =>
    set k0 := rest0.length
    have hk0 : 1 ≤ k0 := by simp [k0] at hxs ⊢; (clear * - hxs; omega)
    set row0 := dstFrom1.take (k0 + 1)
    have hrow0Len : row0.length = k0 + 1 := by
      have hdst : k0 + 1 ≤ dstFrom1.length := by simp [k0] at hd; (clear * - hd; omega)
      simp [row0]; (clear * - hdst; omega)
    have hctxPre : CtxOK U ([c0] ++ rest0 ++ row0.take k0) := CtxOK.of_count_le hctx (fun w => by
      have h1 := count_take_le row0 k0 w; have h2 := count_take_le dstFrom1 (k0 + 1) w
      change row0.count w ≤ dstFrom1.count w at h2
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
    have hPre := row0InitLoop_stat c0 rest0 (row0.take k0) hctxPre
    have hMin : min rest0.length (row0.take k0).length = k0 := by simp [k0, hrow0Len]
    rw [hMin] at hPre
    unfold rawMakeSquare
    by_cases hk1 : k0 = 1
    · have hk1' : rest0.length = 1 := hk1
      simp only [hk1', ↓reduceIte]
      rcases hrow0Eq : dstFrom1.take (1 + 1) with _ | ⟨w0, _ | ⟨w1, rs0⟩⟩
      · have hz8 : row0.length = 0 := by simp [row0, k0, hk1', hrow0Eq]
        (clear * - hrow0Len hz8; omega)
      · have hz9 : row0.length = 1 := by simp [row0, k0, hk1', hrow0Eq]
        (clear * - hk0 hrow0Len hz9; omega)
      · have hw0U : w0 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
          have h1 := count_take_le dstFrom1 (1 + 1) w
          rw [hrow0Eq] at h1
          simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega))
        have hw1U : w1 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
          have h1 := count_take_le dstFrom1 (1 + 1) w
          rw [hrow0Eq] at h1
          simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega))
        have hne : w0 ≠ w1 := CtxOK.ne_of_count_le hctx (fun w => by
          have h1 := count_take_le dstFrom1 (1 + 1) w
          rw [hrow0Eq] at h1
          simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega))
        have hRow0 : ProgStat U (row0InitLoop c0 rest0 (List.take 1 (w0 :: w1 :: rs0)) ++ [.CX w0 w1, .X w0])
            ((⟨0, 0, 3 * k0⟩ : Counts).add ⟨0, 0, 2⟩) := by
          have hPre' : ProgStat U (row0InitLoop c0 rest0 (List.take 1 (w0 :: w1 :: rs0))) ⟨0, 0, 3 * k0⟩ := by
            simpa only [row0, k0, hk1', hrow0Eq] using hPre
          exact ProgStat.append hPre' (ProgStat.append (ProgStat.CX hw0U hw1U hne) (ProgStat.X hw0U))
        have hctxNext : CtxOK U (rest0 ++ dstFrom1.drop 2 ++ pool) := CtxOK.of_count_le hctx (fun w => by
          have h1 := count_drop_le dstFrom1 2 w
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
        have hRest := rawMakeRows_stat rest0 (dstFrom1.drop 2) pool hctxNext
          (by simp [k0] at hd ⊢; (clear * - hd; omega)) (by simp [k0] at hp ⊢; (clear * - hk1; omega))
        refine ⟨(ProgStat.append hRow0 hRest.1).of_eq ?_, hRest.2.1, hRest.2.2⟩
        have hlen : (c0 :: rest0).length = 2 := by simp [hk1']
        rw [hlen]; simp only [rawMakeSquareCnt, hk1, hk1', Counts.add, Nat.add_assoc]
    · have hk2 : 2 ≤ k0 := by (clear * - hk0 hk1; omega)
      have hk1' : rest0.length ≠ 1 := hk1
      simp only [hk1', ↓reduceIte]
      have hha := alloc_spec (k0 - 2) pool (by simp [k0] at hp ⊢; (clear * - hp; omega))
      set cs := (alloc (k0 - 2) pool).1; set p1' := (alloc (k0 - 2) pool).2
      have hrel := release_spec cs p1'
      set p1 := release cs p1'
      have hp1len : p1.length = pool.length := by rw [hrel.1, hha.1, hha.2.1]; simp [k0] at hp; (clear * - hp; omega)
      have hp1cnt : ∀ w, p1.count w = pool.count w := fun w => by rw [hrel.2 w, hha.2.2 w]
      set w0 := row0.headD 0
      set rowMid := (row0.drop 1).take (k0 - 1)
      set rLast := (row0.drop k0).headD 0
      have hrow0Split : ∀ w, [w0].count w + rowMid.count w + [rLast].count w ≤ dstFrom1.count w := fun w => by
        have h1 := count_headD_add_tail (l := row0) (by (clear * - hrow0Len; omega)) w
        have htail : row0.tail = row0.drop 1 := by rw [← List.drop_one]
        rw [htail] at h1
        have h2 := count_drop_headD_split (l := row0.drop 1) (k := k0 - 1) (by simp [hrow0Len]; (clear * - hk0; omega)) w
        have hdrop : (row0.drop 1).drop (k0 - 1) = row0.drop k0 := by
          rw [List.drop_drop]; congr 1; (clear * - hk0; omega)
        rw [hdrop] at h2
        have h3 := count_take_le dstFrom1 (k0 + 1) w
        change [w0].count w + (row0.drop 1).count w = row0.count w at h1
        change rowMid.count w + [rLast].count w + ((row0.drop 1).drop (k0 - 1 + 1)).count w = (row0.drop 1).count w at h2
        change row0.count w ≤ dstFrom1.count w at h3
        (clear * - h1 h2 h3; omega)
      have hctxChain : CtxOK U ([w0] ++ rowMid ++ [rLast] ++ cs) := CtxOK.of_count_le hctx (fun w => by
        have h1 := hrow0Split w; have h2 := hha.2.2 w
        simp only [List.count_append]; (clear * - h1 h2; omega))
      have hw0U : w0 ∈ U := hctxChain.sub w0 (by simp)
      have hmidLen : rowMid.length = k0 - 1 := by simp [rowMid, hrow0Len]
      have hChain := row0AndChain_stat w0 rowMid rLast cs hctxChain (by (clear * - hha hmidLen; omega))
      rw [hmidLen] at hChain
      have hctxNext : CtxOK U (rest0 ++ dstFrom1.drop 2 ++ p1) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_drop_le dstFrom1 2 w; have h2 := hp1cnt w
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hRest := rawMakeRows_stat rest0 (dstFrom1.drop 2) p1 hctxNext
        (by simp [k0] at hd ⊢; (clear * - hd; omega)) (by simp [k0] at hp ⊢; (clear * - hha hrel; omega))
      refine ⟨(ProgStat.append (ProgStat.append hPre (ProgStat.append hChain (ProgStat.X hw0U))) hRest.1).of_eq ?_,
        by rw [hRest.2.1, hp1len], fun w => by rw [hRest.2.2 w, hp1cnt w]⟩
      cases rest0 with
      | nil => simp [k0] at hk2
      | cons a rest1 =>
        cases rest1 with
        | nil => simp [k0] at hk2
        | cons b rest2 =>
          simp only [List.length_cons, rawMakeSquareCnt, k0, Counts.add]

def clearRowInnerCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨0, 1, 7⟩
  | n + 2 => (⟨1, 1, 11⟩ : Counts).add (clearRowInnerCnt (n + 1))

theorem clearRowInner_stat {U : List Wire} (rest row cs : List Wire) (cin : Wire)
    (hctx : CtxOK U (rest ++ row ++ cs ++ [cin]))
    (hr : rest.length + 1 ≤ row.length)
    (hc : rest.length - 1 ≤ cs.length) :
    ProgStat U (clearRowInner rest row cs cin) (clearRowInnerCnt rest.length) := by
  induction rest generalizing row cs cin with
  | nil => exact ProgStat.nil U
  | cons r rs ih =>
    cases rs with
    | nil =>
      rcases row with _ | ⟨w, _ | ⟨wTop, ws⟩⟩ <;> try (simp at hr; done)
      have hrU : r ∈ U := hctx.sub r (by simp)
      have hwU : w ∈ U := hctx.sub w (by simp)
      have htU : wTop ∈ U := hctx.sub wTop (by simp)
      have hciU : cin ∈ U := hctx.sub cin (by simp)
      have hrw : r ≠ w := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hcw : cin ≠ w := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hrc : r ≠ cin := CtxOK.ne_of_count_le hctx (fun x => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      unfold clearRowInner clearRowInnerCnt
      exact (ProgStat.append (ProgStat.X hwU)
        (ProgStat.append (ProgStat.CX hrU hwU hrw)
          (ProgStat.append (ProgStat.CX hciU hwU hcw)
            (ProgStat.measureX_CZ3 htU hrU hwU hciU hrw hrc hcw.symm)))).of_eq rfl
    | cons r' rs' =>
      rcases row with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;> try (simp at hr; done)
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hrU : r ∈ U := hctx.sub r (by simp)
        have hwU : w ∈ U := hctx.sub w (by simp)
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hciU : cin ∈ U := hctx.sub cin (by simp)
        have hcr : cin ≠ r := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hcw : cin ≠ w := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrw : r ≠ w := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrco : r ≠ co := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hwco : w ≠ co := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hcco : cin ≠ co := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hfwd : ProgStat U [.CX cin r, .CX cin w, .CCX r w co, .CX cin co, .CX cin r] ⟨1, 0, 5⟩ :=
          (ProgStat.append (ProgStat.CX hciU hrU hcr)
            (ProgStat.append (ProgStat.CX hciU hwU hcw)
              (ProgStat.append (ProgStat.CCX hrU hwU hcoU hrw hrco hwco)
                (ProgStat.append (ProgStat.CX hciU hcoU hcco)
                  (ProgStat.CX hciU hrU hcr))))).of_eq rfl
        have hbwd : ProgStat U [.CX cin co, .measureX co [] [.CZ r w, .CZ cin w], .CX r w, .X w] ⟨0, 1, 6⟩ :=
          (ProgStat.append (ProgStat.CX hciU hcoU hcco)
            (ProgStat.append (ProgStat.measureX_CZ2 hcoU hrU hwU hciU hrw hcw)
              (ProgStat.append (ProgStat.CX hrU hwU hrw) (ProgStat.X hwU)))).of_eq rfl
        have hsub : CtxOK U ((r' :: rs') ++ (w' :: ws) ++ cs' ++ [co]) :=
          CtxOK.of_count_le hctx (fun x => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih (w' :: ws) cs' co hsub (by simp at hr ⊢; (clear * - hr; omega)) (by simp at hc ⊢; (clear * - hc; omega))
        unfold clearRowInner
        exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
          simp only [List.length_cons, clearRowInnerCnt, Counts.add]; congr 1 <;> (clear * -; omega))

def rawClearRowsCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨0, 0, 1⟩
  | n + 2 =>
      let k := n + 1
      let pRow :=
        (((⟨0, 0, 2 * (k + 1)⟩ : Counts).add ⟨0, 0, k⟩).add (clearRowInnerCnt k)).add ⟨0, 0, 2 * k⟩
      (rawClearRowsCnt (n + 1)).add pRow

theorem rawClearRows_stat {U : List Wire} (xs dstSlice : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dstSlice ++ pool))
    (hd : 2 * xs.length - 1 ≤ dstSlice.length)
    (hp : xs.length - 2 ≤ pool.length) :
    ProgStat U (rawClearRows xs dstSlice pool).1 (rawClearRowsCnt xs.length) ∧
    (rawClearRows xs dstSlice pool).2.length = pool.length ∧
    ∀ w, (rawClearRows xs dstSlice pool).2.count w = pool.count w := by
  induction xs generalizing dstSlice pool with
  | nil => exact ⟨ProgStat.nil U, rfl, fun _ => rfl⟩
  | cons ci rest ih =>
    cases rest with
    | nil =>
      cases dstSlice with
      | nil => simp at hd
      | cons dTop ds =>
        have hci : ci ∈ U := hctx.sub ci (by simp)
        have hdU : dTop ∈ U := hctx.sub dTop (by simp)
        have hne : ci ≠ dTop := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        exact ⟨ProgStat.CX hci hdU hne, rfl, fun _ => rfl⟩
    | cons x1 xs' =>
      set k := (x1 :: xs').length
      have hctxUp : CtxOK U ((x1 :: xs') ++ dstSlice.drop 2 ++ pool) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_drop_le dstSlice 2 w
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
      have hUp := ih (dstSlice.drop 2) pool hctxUp
        (by simp [k] at hd ⊢; (clear * - hd; omega)) (by simp [k] at hp ⊢; (clear * - hp; omega))
      set p1 := (rawClearRows (x1 :: xs') (dstSlice.drop 2) pool).2
      have ha := alloc_spec (k - 1) p1 (by rw [hUp.2.1]; simp [k] at hp ⊢; (clear * - hp; omega))
      set cs := (alloc (k - 1) p1).1; set p2 := (alloc (k - 1) p1).2
      have hrel := release_spec cs p2
      set row := dstSlice.take (k + 1)
      have hrowLen : row.length = k + 1 := by
        have hdst : k + 1 ≤ dstSlice.length := by simp only [List.length_cons, k] at hd ⊢; (clear * - hd; omega)
        simp [row]; (clear * - hdst; omega)
      set rowLo := row.take k
      have hrowLoLen : rowLo.length = k := by simp [rowLo, hrowLen]
      have hctxX1 : CtxOK U (ci :: row) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_take_le dstSlice (k + 1) w
        change row.count w ≤ dstSlice.count w at h1
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
      have hrowLoU : ∀ w ∈ rowLo, w ∈ U := fun w hw =>
        hctx.sub w (by simp [List.mem_of_mem_take (List.mem_of_mem_take hw)])
      have hctxClr : CtxOK U ((x1 :: xs') ++ row ++ cs ++ [ci]) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_take_le dstSlice (k + 1) w
        change row.count w ≤ dstSlice.count w at h1
        have h2 := ha.2.2 w; have h3 := hUp.2.2 w
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2 h3; omega))
      have hctxX2 : CtxOK U (ci :: rowLo) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_take_le row k w; have h2 := count_take_le dstSlice (k + 1) w
        change rowLo.count w ≤ row.count w at h1
        change row.count w ≤ dstSlice.count w at h2
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hX1 := xorWhenFalse_stat ci row hctxX1
      have hNot := notReg_stat rowLo hrowLoU
      have hClr := clearRowInner_stat (x1 :: xs') row cs ci hctxClr (by (clear * - hrowLen; omega)) (by (clear * - ha; omega))
      have hX2 := xorWhenFalse_stat ci rowLo hctxX2
      rw [hrowLen] at hX1; rw [hrowLoLen] at hNot hX2
      unfold rawClearRows
      refine ⟨(ProgStat.append hUp.1 (ProgStat.append (ProgStat.append (ProgStat.append hX1 hNot) hClr) hX2)).of_eq ?_,
        by rw [hrel.1, ha.1, ha.2.1, hUp.2.1]; simp [k] at hp ⊢; (clear * - hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w, hUp.2.2 w]⟩
      simp only [List.length_cons, rawClearRowsCnt, k, Counts.add]

theorem row0ClearMeasAcc_stat {U : List Wire} (c0 : Wire) (rs ws wns : List Wire)
    (acc : Program) (cAcc : Counts) (hAcc : ProgStat U acc cAcc)
    (hctx : CtxOK U ([c0] ++ rs ++ ws))
    (hWns : ∀ w ∈ wns, w ∈ U) :
    let m := min rs.length (min ws.length wns.length)
    ProgStat U (row0ClearMeasAcc c0 rs ws wns acc) (cAcc.add ⟨0, m, 4 * m⟩) := by
  induction rs generalizing ws wns acc cAcc with
  | nil => exact hAcc.of_eq (by simp [Counts.add])
  | cons r rs' ih =>
    cases ws with
    | nil => exact hAcc.of_eq (by simp [Counts.add])
    | cons w ws' =>
      cases wns with
      | nil => exact hAcc.of_eq (by simp [Counts.add])
      | cons wNext wns' =>
        have hc0 : c0 ∈ U := hctx.sub c0 (by simp)
        have hr : r ∈ U := hctx.sub r (by simp)
        have hw : w ∈ U := hctx.sub w (by simp)
        have hwn : wNext ∈ U := hWns wNext (by simp)
        have hwr : w ≠ r := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hwc : w ≠ c0 := CtxOK.ne_of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hm := ProgStat.measureX_Z_CZ_CZ hwn hw hr hc0 hwr hwc
        have hAcc' : ProgStat U (.measureX wNext [] [.Z w, .CZ w r, .CZ w c0] :: acc)
            ((⟨0, 1, 4⟩ : Counts).add cAcc) := ProgStat.append hm hAcc
        have hctxNext : CtxOK U ([c0] ++ rs' ++ ws') := CtxOK.of_count_le hctx (fun x => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih ws' wns' _ _ hAcc' hctxNext (fun x hx => hWns x (List.mem_cons_of_mem _ hx))
        unfold row0ClearMeasAcc
        exact hrec.of_eq (by
          simp only [List.length_cons, Counts.add]; congr 1 <;> (clear * -; omega))

def rawClearSquareCnt (n : Nat) : Counts :=
  match n with
  | 0 => Counts.zero
  | k0 + 1 =>
      let pRow0 : Counts :=
        (((⟨0, 0, 1⟩ : Counts).add ⟨0, 0, 3 * k0⟩).add ⟨0, k0 - 1, 4 * (k0 - 1)⟩).add ⟨0, 0, 3⟩
      (rawClearRowsCnt k0).add pRow0

theorem rawClearSquare_stat {U : List Wire} (xs dstFrom1 : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dstFrom1 ++ pool))
    (hxs : 2 ≤ xs.length)
    (hd : 2 * xs.length - 1 ≤ dstFrom1.length)
    (hp : xs.length - 2 ≤ pool.length) :
    ProgStat U (rawClearSquare xs dstFrom1 pool).1 (rawClearSquareCnt xs.length) ∧
    (rawClearSquare xs dstFrom1 pool).2.length = pool.length ∧
    ∀ w, (rawClearSquare xs dstFrom1 pool).2.count w = pool.count w := by
  cases xs with
  | nil => simp at hxs
  | cons c0 rest0 =>
    set k0 := rest0.length
    have hk0 : 1 ≤ k0 := by simp [k0] at hxs ⊢; (clear * - hxs; omega)
    have hctxUp : CtxOK U (rest0 ++ dstFrom1.drop 2 ++ pool) := CtxOK.of_count_le hctx (fun w => by
      have h1 := count_drop_le dstFrom1 2 w
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
    have hUp := rawClearRows_stat rest0 (dstFrom1.drop 2) pool hctxUp
      (by simp [k0] at hd ⊢; (clear * - hd; omega)) (by simp [k0] at hp ⊢; (clear * - hp; omega))
    set row0 := dstFrom1.take (k0 + 1)
    have hrow0Len : row0.length = k0 + 1 := by
      have hdst : k0 + 1 ≤ dstFrom1.length := by simp [k0] at hd; (clear * - hd; omega)
      simp [row0]; (clear * - hdst; omega)
    set w0 := row0.headD 0
    set w1 := (row0.drop 1).headD 0
    set r0 := rest0.headD 0
    have hw0U : w0 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
      have h1 := count_headD_add_tail (l := row0) (by (clear * - hrow0Len; omega)) w
      have h2 := count_take_le dstFrom1 (k0 + 1) w
      change [w0].count w + row0.tail.count w = row0.count w at h1
      change row0.count w ≤ dstFrom1.count w at h2
      simp only [List.count_append]; (clear * - h1 h2; omega))
    have hctxPre : CtxOK U ([c0] ++ rest0 ++ row0.take k0) := CtxOK.of_count_le hctx (fun w => by
      have h1 := count_take_le row0 k0 w; have h2 := count_take_le dstFrom1 (k0 + 1) w
      change row0.count w ≤ dstFrom1.count w at h2
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
    have hPre := row0InitLoop_stat c0 rest0 (row0.take k0) hctxPre
    have hPreMin : min rest0.length (row0.take k0).length = k0 := by simp [k0, hrow0Len]
    rw [hPreMin] at hPre
    have hctxMeas : CtxOK U ([c0] ++ rest0.drop 1 ++ (row0.drop 1).take (k0 - 1)) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := count_drop_le rest0 1 w
        have h2 := count_take_le (row0.drop 1) (k0 - 1) w
        have h3 := count_drop_le row0 1 w
        have h4 := count_take_le dstFrom1 (k0 + 1) w
        change row0.count w ≤ dstFrom1.count w at h4
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - h1 h2 h3 h4; omega))
    have hWnsU : ∀ w ∈ row0.drop 2, w ∈ U := fun w hw =>
      hctx.sub w (by simp [List.mem_of_mem_take (List.mem_of_mem_drop hw)])
    have hMeas := row0ClearMeasAcc_stat c0 (rest0.drop 1) ((row0.drop 1).take (k0 - 1))
      (row0.drop 2) [] Counts.zero (ProgStat.nil U) hctxMeas hWnsU
    have hMeasMin : min (rest0.drop 1).length (min ((row0.drop 1).take (k0 - 1)).length (row0.drop 2).length) = k0 - 1 := by
      simp [k0, hrow0Len]
    dsimp only at hMeas
    rw [hMeasMin, Counts.zero_add] at hMeas
    have hctxTail : CtxOK U ([c0, r0, w1]) := CtxOK.of_count_le hctx (fun w => by
      have h1 := count_headD_add_tail (l := rest0) (by (clear * - hk0; omega)) w
      have h2 := count_drop_headD_split (l := row0) (k := 1) (by (clear * - hk0 hrow0Len; omega)) w
      have h3 := count_take_le dstFrom1 (k0 + 1) w
      change [r0].count w + rest0.tail.count w = rest0.count w at h1
      change (row0.take 1).count w + [w1].count w + (row0.drop 2).count w = row0.count w at h2
      change row0.count w ≤ dstFrom1.count w at h3
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2 h3; omega))
    have hc0U : c0 ∈ U := hctxTail.sub c0 (by simp)
    have hr0U : r0 ∈ U := hctxTail.sub r0 (by simp)
    have hw1U : w1 ∈ U := hctxTail.sub w1 (by simp)
    have hr0w1 : r0 ≠ w1 := CtxOK.ne_of_count_le hctxTail (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hc0w1 : c0 ≠ w1 := CtxOK.ne_of_count_le hctxTail (fun w => by
      simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
    have hTail : ProgStat U [.CX r0 w1, .X w1, .CX c0 w1] ⟨0, 0, 3⟩ :=
      (ProgStat.append (ProgStat.CX hr0U hw1U hr0w1)
        (ProgStat.append (ProgStat.X hw1U) (ProgStat.CX hc0U hw1U hc0w1))).of_eq rfl
    unfold rawClearSquare
    refine ⟨(ProgStat.append hUp.1 (ProgStat.append (ProgStat.append (ProgStat.append
      (ProgStat.X hw0U) hPre) hMeas) hTail)).of_eq ?_, hUp.2.1, hUp.2.2⟩
    simp only [List.length_cons, rawClearSquareCnt, k0]

def signedDiagCnt (n : Nat) : Counts :=
  ((((⟨0, 0, 1⟩ : Counts).add ⟨0, 0, n - 1⟩).add ⟨0, 0, n - 1⟩).add
    (subGidneyCnt (2 * (n - 1)) (2 * n - 1) true false)).add
  ((⟨0, 0, n - 1⟩ : Counts).add ⟨0, 0, n - 1⟩)

theorem signedDiagSub_stat {U : List Wire} (xs dst : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ pool))
    (hxs : 2 ≤ xs.length) (hd : dst.length = 2 * xs.length) (hp : 3 * xs.length - 3 ≤ pool.length) :
    ProgStat U (signedDiagSub xs dst pool).1 (signedDiagCnt xs.length) ∧
    (signedDiagSub xs dst pool).2.length = pool.length ∧
    ∀ w, (signedDiagSub xs dst pool).2.count w = pool.count w := by
  set n := xs.length
  have ha1 := alloc_spec (n - 1) pool (by (clear * - hp; omega))
  set mask := (alloc (n - 1) pool).1; set p1 := (alloc (n - 1) pool).2
  have ha2 := alloc_spec (2 * n - 2) p1 (by (clear * - ha1 hp; omega))
  set cs := (alloc (2 * n - 2) p1).1; set p2 := (alloc (2 * n - 2) p1).2
  have hrel1 := release_spec cs p2
  have hrel2 := release_spec mask (release cs p2)
  set x0 := xs.headD 0; set d0 := dst.headD 0
  have hctxXd : CtxOK U [x0, d0] := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_headD_add_tail (l := xs) (by (clear * - hxs; omega)) w
    have h2 := count_headD_add_tail (l := dst) (by (clear * - hd hxs; omega)) w
    change [x0].count w + xs.tail.count w = xs.count w at h1
    change [d0].count w + dst.tail.count w = dst.count w at h2
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega))
  have hx0U : x0 ∈ U := hctxXd.sub x0 (by simp)
  have hd0U : d0 ∈ U := hctxXd.sub d0 (by simp)
  have hxd : x0 ≠ d0 := CtxOK.ne_of_count_le hctxXd (fun w => by simp)
  have hctxCp : CtxOK U (xs.take (n - 1) ++ mask) := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_take_le xs (n - 1) w; have h2 := ha1.2.2 w
    simp only [List.count_append]; (clear * - h1 h2; omega))
  have hmaskU : ∀ w ∈ mask, w ∈ U := fun w hw => hctxCp.sub w (by simp [hw])
  have hctxSub : CtxOK U ((xs.drop 1 ++ mask) ++ dst.drop 1 ++ cs ++ optL (some x0) ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := count_headD_add_tail (l := xs) (by (clear * - hxs; omega)) w
      have htail : xs.tail = xs.drop 1 := by rw [← List.drop_one]
      rw [htail] at h1
      change [x0].count w + (xs.drop 1).count w = xs.count w at h1
      have h2 := count_drop_le dst 1 w
      have h3 := ha1.2.2 w; have h4 := ha2.2.2 w
      simp only [List.count_append, optL_some, optL_none, List.count_nil]; (clear * - h1 h2 h3 h4; omega))
  have hCp := copyReg_stat (xs.take (n - 1)) mask hctxCp
  have hNot := notReg_stat mask hmaskU
  have hSub := subGidney_stat (xs.drop 1 ++ mask) (dst.drop 1) cs (some x0) none hctxSub
    (by simp [ha2.1, hd]; (clear * -; omega))
  have hCpLen : min (xs.take (n - 1)).length mask.length = n - 1 := by simp [ha1.1, n]
  have hSrcLen : (xs.drop 1 ++ mask).length = 2 * (n - 1) := by simp [ha1.1, n]; (clear * -; omega)
  have hDstLen : (dst.drop 1).length = 2 * n - 1 := by simp [hd, n]
  rw [hCpLen] at hCp; rw [ha1.1] at hNot; rw [hSrcLen, hDstLen] at hSub
  unfold signedDiagSub signedDiagCnt
  refine ⟨(ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
    (ProgStat.append (ProgStat.CX hx0U hd0U hxd) hCp) hNot) hSub) hNot) hCp).of_eq ?_,
    by rw [hrel2.1, hrel1.1]; (clear * - ha1 ha2 hp; omega), fun w => by rw [hrel2.2 w, hrel1.2 w, ha2.2.2 w, ha1.2.2 w]⟩
  simp only [Option.isSome_some, Option.isSome_none, Counts.add, Nat.add_assoc]

def signedDiagAddCnt (n : Nat) : Counts :=
  ((((⟨0, 0, n - 1⟩ : Counts).add ⟨0, 0, n - 1⟩).add
    (addGidneyCnt (2 * (n - 1)) (2 * n - 1) true false)).add ⟨0, 0, n - 1⟩).add
  ((⟨0, 0, n - 1⟩ : Counts).add ⟨0, 0, 1⟩)

theorem signedDiagAdd_stat {U : List Wire} (xs dst : List Wire) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ pool))
    (hxs : 2 ≤ xs.length) (hd : dst.length = 2 * xs.length) (hp : 3 * xs.length - 3 ≤ pool.length) :
    ProgStat U (signedDiagAdd xs dst pool).1 (signedDiagAddCnt xs.length) ∧
    (signedDiagAdd xs dst pool).2.length = pool.length ∧
    ∀ w, (signedDiagAdd xs dst pool).2.count w = pool.count w := by
  set n := xs.length
  have ha1 := alloc_spec (n - 1) pool (by (clear * - hp; omega))
  set mask := (alloc (n - 1) pool).1; set p1 := (alloc (n - 1) pool).2
  have ha2 := alloc_spec (2 * n - 2) p1 (by (clear * - ha1 hp; omega))
  set cs := (alloc (2 * n - 2) p1).1; set p2 := (alloc (2 * n - 2) p1).2
  have hrel1 := release_spec cs p2
  have hrel2 := release_spec mask (release cs p2)
  set x0 := xs.headD 0; set d0 := dst.headD 0
  have hctxXd : CtxOK U [x0, d0] := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_headD_add_tail (l := xs) (by (clear * - hxs; omega)) w
    have h2 := count_headD_add_tail (l := dst) (by (clear * - hd hxs; omega)) w
    change [x0].count w + xs.tail.count w = xs.count w at h1
    change [d0].count w + dst.tail.count w = dst.count w at h2
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega))
  have hx0U : x0 ∈ U := hctxXd.sub x0 (by simp)
  have hd0U : d0 ∈ U := hctxXd.sub d0 (by simp)
  have hxd : x0 ≠ d0 := CtxOK.ne_of_count_le hctxXd (fun w => by simp)
  have hctxCp : CtxOK U (xs.take (n - 1) ++ mask) := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_take_le xs (n - 1) w; have h2 := ha1.2.2 w
    simp only [List.count_append]; (clear * - h1 h2; omega))
  have hmaskU : ∀ w ∈ mask, w ∈ U := fun w hw => hctxCp.sub w (by simp [hw])
  have hctxAdd : CtxOK U ((xs.drop 1 ++ mask) ++ dst.drop 1 ++ cs ++ optL (some x0) ++ optL none) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := count_headD_add_tail (l := xs) (by (clear * - hxs; omega)) w
      have htail : xs.tail = xs.drop 1 := by rw [← List.drop_one]
      rw [htail] at h1
      change [x0].count w + (xs.drop 1).count w = xs.count w at h1
      have h2 := count_drop_le dst 1 w
      have h3 := ha1.2.2 w; have h4 := ha2.2.2 w
      simp only [List.count_append, optL_some, optL_none, List.count_nil]; (clear * - h1 h2 h3 h4; omega))
  have hCp := copyReg_stat (xs.take (n - 1)) mask hctxCp
  have hNot := notReg_stat mask hmaskU
  have hAdd := addGidney_stat (xs.drop 1 ++ mask) (dst.drop 1) cs (some x0) none hctxAdd
    (by simp [ha2.1, hd]; (clear * -; omega))
  have hCpLen : min (xs.take (n - 1)).length mask.length = n - 1 := by simp [ha1.1, n]
  have hSrcLen : (xs.drop 1 ++ mask).length = 2 * (n - 1) := by simp [ha1.1, n]; (clear * -; omega)
  have hDstLen : (dst.drop 1).length = 2 * n - 1 := by simp [hd, n]
  rw [hCpLen] at hCp; rw [ha1.1] at hNot; rw [hSrcLen, hDstLen] at hAdd
  unfold signedDiagAdd signedDiagAddCnt
  refine ⟨(ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
    (ProgStat.append hCp hNot) hAdd) hNot) hCp) (ProgStat.CX hx0U hd0U hxd)).of_eq ?_,
    by rw [hrel2.1, hrel1.1]; (clear * - ha1 ha2 hp; omega), fun w => by rw [hrel2.2 w, hrel1.2 w, ha2.2.2 w, ha1.2.2 w]⟩
  simp only [Option.isSome_some, Option.isSome_none, Counts.add, Nat.add_assoc]

def directSquareMakeCnt (m dLen : Nat) (odd : Bool) : Counts :=
  if !odd then
    (rawMakeSquareCnt m).add (signedDiagCnt m)
  else if dLen = 2 * m + 2 then
    (rawMakeSquareCnt m).add
      ((((⟨0, 0, m - 1⟩ : Counts).add (subGidneyCnt (m - 1) m false false)).add ⟨0, 0, m - 1⟩).add ⟨0, 0, 1⟩)
  else
    (rawMakeSquareCnt m).add
      (((⟨0, 0, m - 1⟩ : Counts).add (subGidneyCnt (m - 1) (dLen - (m - 1)) false false)).add ⟨0, 0, m - 1⟩)

theorem directSquareMake_stat {U : List Wire} (xs dst : List Wire) (odd : Bool) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ pool))
    (hxs : 2 ≤ xs.length)
    (hd : if !odd then dst.length = 2 * xs.length
          else dst.length = 2 * xs.length + 2 ∨ dst.length = 2 * xs.length - 1)
    (hp : if !odd then 3 * xs.length - 3 ≤ pool.length else xs.length - 1 ≤ pool.length) :
    ProgStat U (directSquareMake xs dst odd pool).1 (directSquareMakeCnt xs.length dst.length odd) ∧
    (directSquareMake xs dst odd pool).2.length = pool.length ∧
    ∀ w, (directSquareMake xs dst odd pool).2.count w = pool.count w := by
  unfold directSquareMake directSquareMakeCnt
  cases odd
  · simp only [Bool.not_false, ↓reduceIte] at hd hp ⊢
    have hctxR : CtxOK U (xs ++ dst.drop 1 ++ pool) := CtxOK.of_count_le hctx (fun w => by
      have hz10 := count_drop_le dst 1 w; simp only [List.count_append]; (clear * - hz10; omega))
    have h1 := rawMakeSquare_stat xs (dst.drop 1) pool hctxR hxs (by simp [hd]) (by (clear * - hp; omega))
    set pool1 := (rawMakeSquare xs (dst.drop 1) pool).2
    have hctxD : CtxOK U (xs ++ dst ++ pool1) := CtxOK.of_count_le hctx (fun w => by
      have hz11 := h1.2.2 w; simp only [List.count_append]; (clear * - hz11; omega))
    have h2 := signedDiagSub_stat xs dst pool1 hctxD hxs hd (by rw [h1.2.1]; (clear * - hp; omega))
    exact ⟨ProgStat.append h1.1 h2.1, by rw [h2.2.1, h1.2.1], fun w => by rw [h2.2.2 w, h1.2.2 w]⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd hp ⊢
    set m := xs.length
    by_cases hfull : dst.length = 2 * m + 2
    · simp only [hfull, ↓reduceIte]
      have hctxR : CtxOK U (xs ++ dst.drop 3 ++ pool) := CtxOK.of_count_le hctx (fun w => by
        have hz12 := count_drop_le dst 3 w; simp only [List.count_append]; (clear * - hz12; omega))
      have h1 := rawMakeSquare_stat xs (dst.drop 3) pool hctxR hxs (by simp [hfull, m]) (by (clear * - hp; omega))
      set pool1 := (rawMakeSquare xs (dst.drop 3) pool).2
      have ha := alloc_spec (m - 1) pool1 (by rw [h1.2.1]; (clear * - hp; omega))
      set cs := (alloc (m - 1) pool1).1; set pool2 := (alloc (m - 1) pool1).2
      have hrel := release_spec cs pool2
      have hrLoU : ∀ w ∈ xs.take (m - 1), w ∈ U := fun w hw => hctx.sub w (by simp [List.mem_of_mem_take hw])
      have hd0U : dst.headD 0 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
        have := count_headD_add_tail (l := dst) (by (clear * - hd hxs; omega)) w; simp only [List.count_append]; omega)
      have hctxSub : CtxOK U (xs.take (m - 1) ++ dst.drop (2 + m) ++ cs ++ optL none ++ optL none) :=
        CtxOK.of_count_le hctx (fun w => by
          have h1' := count_take_le xs (m - 1) w; have h2' := count_drop_le dst (2 + m) w
          have h3' := ha.2.2 w; have h4' := h1.2.2 w
          simp only [List.count_append, optL_none, List.count_nil]; (clear * - h1' h2' h3' h4'; omega))
      have hNot := notReg_stat (xs.take (m - 1)) hrLoU
      have hSub := subGidney_stat (xs.take (m - 1)) (dst.drop (2 + m)) cs none none hctxSub
        (by simp [ha.1, hfull, m]; (clear * -; omega))
      have hl1 : (xs.take (m - 1)).length = m - 1 := by simp [m]
      have hl2 : (dst.drop (2 + m)).length = m := by simp [hfull]; (clear * -; omega)
      rw [hl1] at hNot hSub; rw [hl2] at hSub
      exact ⟨ProgStat.append h1.1 (ProgStat.append (ProgStat.append (ProgStat.append hNot hSub) hNot)
        (ProgStat.X hd0U)), by rw [hrel.1]; (clear * - h1 ha hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w, h1.2.2 w]⟩
    · simp only [hfull, ↓reduceIte]
      have hshort : dst.length = 2 * m - 1 := by rcases hd with h | h; exact absurd h hfull; exact h
      have h1 := rawMakeSquare_stat xs dst pool hctx hxs (by (clear * - hd; omega)) (by (clear * - hp; omega))
      set pool1 := (rawMakeSquare xs dst pool).2
      have ha := alloc_spec (m - 1) pool1 (by rw [h1.2.1]; (clear * - hp; omega))
      set cs := (alloc (m - 1) pool1).1; set pool2 := (alloc (m - 1) pool1).2
      have hrel := release_spec cs pool2
      have hrLoU : ∀ w ∈ xs.take (m - 1), w ∈ U := fun w hw => hctx.sub w (by simp [List.mem_of_mem_take hw])
      have hctxSub : CtxOK U (xs.take (m - 1) ++ dst.drop (m - 1) ++ cs ++ optL none ++ optL none) :=
        CtxOK.of_count_le hctx (fun w => by
          have h1' := count_take_le xs (m - 1) w; have h2' := count_drop_le dst (m - 1) w
          have h3' := ha.2.2 w; have h4' := h1.2.2 w
          simp only [List.count_append, optL_none, List.count_nil]; (clear * - h1' h2' h3' h4'; omega))
      have hNot := notReg_stat (xs.take (m - 1)) hrLoU
      have hSub := subGidney_stat (xs.take (m - 1)) (dst.drop (m - 1)) cs none none hctxSub
        (by simp [ha.1, hshort, m]; (clear * -; omega))
      have hl1 : (xs.take (m - 1)).length = m - 1 := by simp [m]
      have hl2 : (dst.drop (m - 1)).length = dst.length - (m - 1) := by simp
      rw [hl1] at hNot hSub; rw [hl2] at hSub
      exact ⟨ProgStat.append h1.1 (ProgStat.append (ProgStat.append hNot hSub) hNot),
        by rw [hrel.1]; (clear * - h1 ha hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w, h1.2.2 w]⟩

def directSquareClearCnt (m dLen : Nat) (odd : Bool) : Counts :=
  if !odd then
    (signedDiagAddCnt m).add (rawClearSquareCnt m)
  else if dLen = 2 * m + 2 then
    ((((⟨0, 0, 1⟩ : Counts).add ⟨0, 0, m - 1⟩).add (addGidneyCnt (m - 1) m false false)).add ⟨0, 0, m - 1⟩).add
      (rawClearSquareCnt m)
  else
    (((⟨0, 0, m - 1⟩ : Counts).add (addGidneyCnt (m - 1) (dLen - (m - 1)) false false)).add ⟨0, 0, m - 1⟩).add
      (rawClearSquareCnt m)

theorem directSquareClear_stat {U : List Wire} (xs dst : List Wire) (odd : Bool) (pool : Pool)
    (hctx : CtxOK U (xs ++ dst ++ pool))
    (hxs : 2 ≤ xs.length)
    (hd : if !odd then dst.length = 2 * xs.length
          else dst.length = 2 * xs.length + 2 ∨ dst.length = 2 * xs.length - 1)
    (hp : if !odd then 3 * xs.length - 3 ≤ pool.length else xs.length - 1 ≤ pool.length) :
    ProgStat U (directSquareClear xs dst odd pool).1 (directSquareClearCnt xs.length dst.length odd) ∧
    (directSquareClear xs dst odd pool).2.length = pool.length ∧
    ∀ w, (directSquareClear xs dst odd pool).2.count w = pool.count w := by
  unfold directSquareClear directSquareClearCnt
  cases odd
  · simp only [Bool.not_false, ↓reduceIte] at hd hp ⊢
    have h1 := signedDiagAdd_stat xs dst pool hctx hxs hd hp
    set pool1 := (signedDiagAdd xs dst pool).2
    have hctxR : CtxOK U (xs ++ dst.drop 1 ++ pool1) := CtxOK.of_count_le hctx (fun w => by
      have h1' := count_drop_le dst 1 w; have h2' := h1.2.2 w
      simp only [List.count_append]; (clear * - h1' h2'; omega))
    have h2 := rawClearSquare_stat xs (dst.drop 1) pool1 hctxR hxs (by simp [hd])
      (by rw [h1.2.1]; (clear * - hp; omega))
    exact ⟨ProgStat.append h1.1 h2.1, by rw [h2.2.1, h1.2.1], fun w => by rw [h2.2.2 w, h1.2.2 w]⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd hp ⊢
    set m := xs.length
    by_cases hfull : dst.length = 2 * m + 2
    · simp only [hfull, ↓reduceIte]
      have ha := alloc_spec (m - 1) pool (by (clear * - hp; omega))
      set cs := (alloc (m - 1) pool).1; set pool1 := (alloc (m - 1) pool).2
      have hrel := release_spec cs pool1
      set pool2 := release cs pool1
      have hp2len : pool2.length = pool.length := by (clear * - ha hp hrel; omega)
      have hp2cnt : ∀ w, pool2.count w = pool.count w := fun w => by rw [hrel.2 w, ha.2.2 w]
      have hrLoU : ∀ w ∈ xs.take (m - 1), w ∈ U := fun w hw => hctx.sub w (by simp [List.mem_of_mem_take hw])
      have hd0U : dst.headD 0 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
        have := count_headD_add_tail (l := dst) (by (clear * - hd hxs; omega)) w; simp only [List.count_append]; omega)
      have hctxAdd : CtxOK U (xs.take (m - 1) ++ dst.drop (2 + m) ++ cs ++ optL none ++ optL none) :=
        CtxOK.of_count_le hctx (fun w => by
          have h1' := count_take_le xs (m - 1) w; have h2' := count_drop_le dst (2 + m) w
          have h3' := ha.2.2 w
          simp only [List.count_append, optL_none, List.count_nil]; (clear * - h1' h2' h3'; omega))
      have hNot := notReg_stat (xs.take (m - 1)) hrLoU
      have hAdd := addGidney_stat (xs.take (m - 1)) (dst.drop (2 + m)) cs none none hctxAdd
        (by simp [ha.1, hfull, m]; (clear * -; omega))
      have hl1 : (xs.take (m - 1)).length = m - 1 := by simp [m]
      have hl2 : (dst.drop (2 + m)).length = m := by simp [hfull]; (clear * -; omega)
      rw [hl1] at hNot hAdd; rw [hl2] at hAdd
      have hctxR : CtxOK U (xs ++ dst.drop 3 ++ pool2) := CtxOK.of_count_le hctx (fun w => by
        have h1' := count_drop_le dst 3 w; have h2' := hp2cnt w
        simp only [List.count_append]; (clear * - h1' h2'; omega))
      have h2 := rawClearSquare_stat xs (dst.drop 3) pool2 hctxR hxs (by simp [hfull, m])
        (by rw [hp2len]; (clear * - hp; omega))
      exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
        (ProgStat.X hd0U) hNot) hAdd) hNot) h2.1,
        by rw [h2.2.1, hp2len], fun w => by rw [h2.2.2 w, hp2cnt w]⟩
    · simp only [hfull, ↓reduceIte]
      have hshort : dst.length = 2 * m - 1 := by rcases hd with h | h; exact absurd h hfull; exact h
      have ha := alloc_spec (m - 1) pool (by (clear * - hp; omega))
      set cs := (alloc (m - 1) pool).1; set pool1 := (alloc (m - 1) pool).2
      have hrel := release_spec cs pool1
      set pool2 := release cs pool1
      have hp2len : pool2.length = pool.length := by (clear * - ha hp hrel; omega)
      have hp2cnt : ∀ w, pool2.count w = pool.count w := fun w => by rw [hrel.2 w, ha.2.2 w]
      have hrLoU : ∀ w ∈ xs.take (m - 1), w ∈ U := fun w hw => hctx.sub w (by simp [List.mem_of_mem_take hw])
      have hctxAdd : CtxOK U (xs.take (m - 1) ++ dst.drop (m - 1) ++ cs ++ optL none ++ optL none) :=
        CtxOK.of_count_le hctx (fun w => by
          have h1' := count_take_le xs (m - 1) w; have h2' := count_drop_le dst (m - 1) w
          have h3' := ha.2.2 w
          simp only [List.count_append, optL_none, List.count_nil]; (clear * - h1' h2' h3'; omega))
      have hNot := notReg_stat (xs.take (m - 1)) hrLoU
      have hAdd := addGidney_stat (xs.take (m - 1)) (dst.drop (m - 1)) cs none none hctxAdd
        (by simp [ha.1, hshort, m]; (clear * -; omega))
      have hl1 : (xs.take (m - 1)).length = m - 1 := by simp [m]
      have hl2 : (dst.drop (m - 1)).length = dst.length - (m - 1) := by simp
      rw [hl1] at hNot hAdd; rw [hl2] at hAdd
      have hctxR : CtxOK U (xs ++ dst ++ pool2) := CtxOK.of_count_le hctx (fun w => by
        have h2' := hp2cnt w; simp only [List.count_append]; (clear * - h2'; omega))
      have h2 := rawClearSquare_stat xs dst pool2 hctxR hxs (by (clear * - hd; omega)) (by rw [hp2len]; (clear * - hp; omega))
      exact ⟨ProgStat.append (ProgStat.append (ProgStat.append hNot hAdd) hNot) h2.1,
        by rw [h2.2.1, hp2len], fun w => by rw [h2.2.2 w, hp2cnt w]⟩

end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
-- Section: W4_Toom4_StaticC

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_StaticC`: Zero-Sorry Parametric `ProgStat` & `CtxOK` Certificates (Sections 5–6)

Zero `sorry`, zero `decide +kernel`, zero `native_decide`.
Proves `ProgStat` + exact pool conservation for Sections 5–6 of `W4_Toom4_Square.lean`:
- Section 5: `cuccaroAddCtrl`, `cuccaroLtCtrl`, `andChainFlat`/`Kbank`/`Unblocks`/`Rev`,
  `dec1BankFwd`, `uncompDec1Bout`/`Kbank`, `dec1Kbank`, `addFlagConstK`, `subFlagConstK`,
  `carryOutFlagConstK`, `banks22FwdLoop`/`RevLoop`, `subFlagC256`, `qprogTqCtrl`.
- Section 6: `carry977Loop`, `toggleCarry977`, `toggleLoGeBody`, `normalizeWloModP`/`Rev`,
  `buildSPos`/`unbuildSPos`, `buildU`/`unbuildU`, `carryOut3Bit`, `propKbcLoop`/`RevLoop`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

/-! ## Section 5a: Controlled Cuccaro Add & Less-Than -/

theorem cuccaroMaj_stat {U : List Wire} (c b a : Wire) (hctx : CtxOK U [c, b, a]) :
    ProgStat U (cuccaroMaj c b a) ⟨1, 0, 3⟩ := by
  have hc : c ∈ U := hctx.sub c (by simp)
  have hb : b ∈ U := hctx.sub b (by simp)
  have ha : a ∈ U := hctx.sub a (by simp)
  have hcb : c ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hca : c ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hba : b ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  exact (ProgStat.append (ProgStat.CX ha hb hba.symm)
    (ProgStat.append (ProgStat.CX ha hc hca.symm) (ProgStat.CCX hc hb ha hcb hca hba))).of_eq rfl

theorem cuccaroMajInv_stat {U : List Wire} (c b a : Wire) (hctx : CtxOK U [c, b, a]) :
    ProgStat U (cuccaroMajInv c b a) ⟨1, 0, 3⟩ := by
  have hc : c ∈ U := hctx.sub c (by simp)
  have hb : b ∈ U := hctx.sub b (by simp)
  have ha : a ∈ U := hctx.sub a (by simp)
  have hcb : c ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hca : c ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hba : b ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  exact (ProgStat.append (ProgStat.CCX hc hb ha hcb hca hba)
    (ProgStat.append (ProgStat.CX ha hc hca.symm) (ProgStat.CX ha hb hba.symm))).of_eq rfl

theorem cuccaroGUma_stat {U : List Wire} (G c b a : Wire) (hctx : CtxOK U [G, c, b, a]) :
    ProgStat U (cuccaroGUma G c b a) ⟨2, 0, 4⟩ := by
  have hG : G ∈ U := hctx.sub G (by simp)
  have hc : c ∈ U := hctx.sub c (by simp)
  have hb : b ∈ U := hctx.sub b (by simp)
  have ha : a ∈ U := hctx.sub a (by simp)
  have hGc : G ≠ c := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hGb : G ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hcb : c ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hca : c ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hba : b ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  exact (ProgStat.append (ProgStat.CCX hc hb ha hcb hca hba)
    (ProgStat.append (ProgStat.CCX hG hc hb hGc hGb hcb)
      (ProgStat.append (ProgStat.CX ha hc hca.symm) (ProgStat.CX ha hb hba.symm)))).of_eq rfl

def cuccaroAddCtrlCnt : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, hasCout => if hasCout then ⟨4, 0, 8⟩ else ⟨3, 0, 7⟩
  | n + 2, hasCout => (⟨3, 0, 7⟩ : Counts).add (cuccaroAddCtrlCnt (n + 1) hasCout)

theorem cuccaroAddCtrl_stat {U : List Wire} (G : Wire) (A B : List Wire)
    (cin : Wire) (cout : Option Wire)
    (hctx : CtxOK U ([G, cin] ++ A ++ B ++ optL cout)) (hlen : A.length = B.length) :
    ProgStat U (cuccaroAddCtrl G A B cin cout) (cuccaroAddCtrlCnt A.length cout.isSome) := by
  unfold cuccaroAddCtrl
  induction A generalizing B cin with
  | nil =>
    cases B with
    | nil => exact ProgStat.nil U
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have hMaj := cuccaroMaj_stat cin b a (CtxOK.of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
      have hUma := cuccaroGUma_stat G cin b a (CtxOK.of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
      cases as with
      | nil =>
        cases bs with
        | cons _ _ => simp at hlen
        | nil =>
          unfold cuccaroAddCtrlAux cuccaroAddCtrlCnt
          cases cout with
          | none =>
            exact (ProgStat.append (ProgStat.append hMaj (ProgStat.nil U)) hUma).of_eq (by
              simp [Counts.add, Counts.zero])
          | some co =>
            have hG : G ∈ U := hctx.sub G (by simp)
            have ha : a ∈ U := hctx.sub a (by simp)
            have hcoU : co ∈ U := hctx.sub co (by simp)
            have hGa : G ≠ a := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hGc : G ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hac : a ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.append hMaj (ProgStat.CCX hG ha hcoU hGa hGc hac)) hUma).of_eq (by
              simp [Counts.add])
      | cons a' as' =>
        cases bs with
        | nil => simp at hlen
        | cons b' bs' =>
          have hctxNext : CtxOK U ([G, a] ++ (a' :: as') ++ (b' :: bs') ++ optL cout) :=
            CtxOK.of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hrec := ih (b' :: bs') a hctxNext (by simp at hlen ⊢; exact hlen)
          unfold cuccaroAddCtrlAux
          exact (ProgStat.append (ProgStat.append hMaj hrec) hUma).of_eq (by
            simp only [List.length_cons, cuccaroAddCtrlCnt, Counts.add]; congr 1 <;> (clear * -; omega))

def cuccaroLtCtrlAuxCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨3, 0, 7⟩
  | n + 2 => (⟨2, 0, 6⟩ : Counts).add (cuccaroLtCtrlAuxCnt (n + 1))

theorem cuccaroLtCtrlAux_stat {U : List Wire} (G : Wire) (B A : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrlAux G B A cin target) (cuccaroLtCtrlAuxCnt B.length) := by
  induction B generalizing A cin with
  | nil =>
    cases A with
    | nil => exact ProgStat.nil U
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      have hMaj := cuccaroMaj_stat cin b a (CtxOK.of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
      have hInv := cuccaroMajInv_stat cin b a (CtxOK.of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega)))
      cases bs with
      | nil =>
        cases as with
        | cons _ _ => simp at hlen
        | nil =>
          have hG : G ∈ U := hctx.sub G (by simp)
          have ha : a ∈ U := hctx.sub a (by simp)
          have ht : target ∈ U := hctx.sub target (by simp)
          have hGa : G ≠ a := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hGt : G ≠ target := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hat : a ≠ target := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          unfold cuccaroLtCtrlAux cuccaroLtCtrlAuxCnt
          exact (ProgStat.append (ProgStat.append hMaj (ProgStat.CCX hG ha ht hGa hGt hat)) hInv).of_eq rfl
      | cons b' bs' =>
        cases as with
        | nil => simp at hlen
        | cons a' as' =>
          have hctxNext : CtxOK U ([G, a, target] ++ (b' :: bs') ++ (a' :: as')) :=
            CtxOK.of_count_le hctx (fun w => by
              simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hrec := ih (a' :: as') a hctxNext (by simp at hlen ⊢; exact hlen)
          unfold cuccaroLtCtrlAux
          exact (ProgStat.append (ProgStat.append hMaj hrec) hInv).of_eq (by
            simp only [List.length_cons, cuccaroLtCtrlAuxCnt, Counts.add]; congr 1 <;> (clear * -; omega))

def cuccaroLtCtrlCnt (n : Nat) : Counts :=
  ((⟨0, 0, n⟩ : Counts).add (cuccaroLtCtrlAuxCnt n)).add ⟨0, 0, n⟩

theorem cuccaroLtCtrl_stat {U : List Wire} (G : Wire) (B A : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrl G B A cin target) (cuccaroLtCtrlCnt B.length) := by
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  unfold cuccaroLtCtrl cuccaroLtCtrlCnt
  exact ProgStat.append (ProgStat.append (notReg_stat B hB) (cuccaroLtCtrlAux_stat G B A cin target hctx hlen))
    (notReg_stat B hB)

/-! ## Section 5b: `andChainFlat`, `andChainKbank`, `andChainKbankUnblocks`, `andChainKbankRev` -/

def andChainFlatAuxCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨1, 0, 1⟩
  | n + 2 => (⟨1, 1, 3⟩ : Counts).add (andChainFlatAuxCnt (n + 1))

theorem andChainFlatAux_stat {U : List Wire} (prev : Wire) (rest ts : List Wire) (target : Wire)
    (hctx : CtxOK U ([prev, target] ++ rest ++ ts)) (ht : rest.length - 1 ≤ ts.length) :
    ProgStat U (andChainFlatAux prev rest ts target) (andChainFlatAuxCnt rest.length) := by
  induction rest generalizing prev ts with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hpU : prev ∈ U := hctx.sub prev (by simp)
    have hbU : b ∈ U := hctx.sub b (by simp)
    have hpb : prev ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases bs with
    | nil =>
      have htU : target ∈ U := hctx.sub target (by simp)
      have hpt : prev ≠ target := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hbt : b ≠ target := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      exact ProgStat.CCX hpU hbU htU hpb hpt hbt
    | cons b' bs' =>
      cases ts with
      | nil => simp at ht
      | cons co ts' =>
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hpco : prev ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hbco : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U ([co, target] ++ (b' :: bs') ++ ts') :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih co ts' hctxNext (by simp at ht ⊢; (clear * - ht; omega))
        unfold andChainFlatAux
        exact (ProgStat.append (ProgStat.CCX hpU hbU hcoU hpb hpco hbco)
          (ProgStat.append hrec (ProgStat.measureX_CZ hcoU hpU hbU hpb))).of_eq (by
            simp only [List.length_cons, andChainFlatAuxCnt, Counts.add]; congr 1 <;> (clear * -; omega))

def andChainFlatCnt : Nat → Counts
  | 0 => ⟨0, 0, 1⟩
  | 1 => ⟨0, 0, 1⟩
  | n + 2 => andChainFlatAuxCnt (n + 1)

theorem andChainFlat_stat {U : List Wire} (bits : List Wire) (target : Wire) (pool : Pool)
    (hctx : CtxOK U (bits ++ [target] ++ pool)) (hp : bits.length - 2 ≤ pool.length) :
    ProgStat U (andChainFlat bits target pool).1 (andChainFlatCnt bits.length) ∧
    (andChainFlat bits target pool).2.length = pool.length ∧
    ∀ w, (andChainFlat bits target pool).2.count w = pool.count w := by
  cases bits with
  | nil =>
    exact ⟨ProgStat.X (hctx.sub target (by simp)), rfl, fun _ => rfl⟩
  | cons b0 rest =>
    cases rest with
    | nil =>
      have hb0 : b0 ∈ U := hctx.sub b0 (by simp)
      have ht : target ∈ U := hctx.sub target (by simp)
      have hne : b0 ≠ target := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      exact ⟨ProgStat.CX hb0 ht hne, rfl, fun _ => rfl⟩
    | cons b1 rest' =>
      have ha := alloc_spec ((b0 :: b1 :: rest').length - 2) pool hp
      set ts := (alloc ((b0 :: b1 :: rest').length - 2) pool).1
      set p1 := (alloc ((b0 :: b1 :: rest').length - 2) pool).2
      have hrel := release_spec ts p1
      have hctxA : CtxOK U ([b0, target] ++ (b1 :: rest') ++ ts) :=
        CtxOK.of_count_le hctx (fun w => by
          have hz1 := ha.2.2 w
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hz1; omega))
      have hA := andChainFlatAux_stat b0 (b1 :: rest') ts target hctxA (by simp [ha.1])
      unfold andChainFlat
      refine ⟨hA, by rw [hrel.1]; (clear * - ha hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w]⟩

inductive AndChainShape where
  | flat (n : Nat)
  | oneLvl (blkLens : List Nat) (newCurLen : Nat)
  | clean (n : Nat)
  deriving DecidableEq, Repr

def andChainStateShape : AndChainState → AndChainShape
  | .flat bits => .flat bits.length
  | .oneLvl blocks newCur => .oneLvl (blocks.map (fun p => p.1.length)) newCur.length
  | .clean bits => .clean bits.length

def andChainStateWires : AndChainState → List Wire
  | .flat _ => []
  | .oneLvl blocks _ => blocks.map Prod.snd
  | .clean _ => []

def AndChainInv (bits : List Wire) : AndChainState → Prop
  | .flat b => (∀ w, b.count w ≤ bits.count w)
  | .oneLvl blocks newCur =>
      (∀ p ∈ blocks, ∀ w, p.1.count w ≤ bits.count w) ∧
      (∀ w, newCur.count w ≤ (bits ++ blocks.map Prod.snd).count w)
  | .clean b => (∀ w, b.count w ≤ bits.count w)

def andChain1LvlLoopCnt : Nat → Nat → Nat → List Nat → Nat → Nat →
    Bool × Counts × List Nat × Nat × Nat
  | 0, n, pos, blks, curLen, av => (decide (pos ≥ n), Counts.zero, blks, curLen, av)
  | fuel + 1, n, pos, blks, curLen, av =>
      if pos ≥ n then (true, Counts.zero, blks, curLen, av)
      else
        let rem := n - pos
        if curLen + rem - 2 ≤ av then
          (true, Counts.zero, blks, curLen + rem, av)
        else
          if av = 0 then (false, Counts.zero, [], 0, 0)
          else
            let bsz := min rem (av + 1)
            let ok1 := decide (bsz - 2 ≤ av - 1)
            let c1 := andChainFlatCnt bsz
            let (ok2, c2, blks', curLen', av') :=
              andChain1LvlLoopCnt fuel n (pos + bsz) (blks ++ [bsz]) (curLen + 1) (av - 1)
            (ok1 && ok2, c1.add c2, blks', curLen', av')

theorem andChain1LvlLoop_stat {U : List Wire} (fuel : Nat) (bits : List Wire) (pos : Nat)
    (blocks : List (List Wire × Wire)) (newCur : List Wire) (pool : Pool)
    (hctx : CtxOK U (bits ++ blocks.map Prod.snd ++ pool))
    (hpos : pos ≤ bits.length)
    (hInvB : ∀ p ∈ blocks, ∀ w, p.1.count w ≤ bits.count w)
    (hInvC : ∀ w, newCur.count w ≤ (bits.take pos ++ blocks.map Prod.snd).count w)
    (hok : (andChain1LvlLoopCnt fuel bits.length pos (blocks.map (fun p => p.1.length))
      newCur.length pool.length).1 = true) :
    ProgStat U (andChain1LvlLoop fuel bits pos blocks newCur pool).1
      (andChain1LvlLoopCnt fuel bits.length pos (blocks.map (fun p => p.1.length))
        newCur.length pool.length).2.1 ∧
    (andChain1LvlLoop fuel bits pos blocks newCur pool).2.1.map (fun p => p.1.length) =
      (andChain1LvlLoopCnt fuel bits.length pos (blocks.map (fun p => p.1.length))
        newCur.length pool.length).2.2.1 ∧
    (andChain1LvlLoop fuel bits pos blocks newCur pool).2.2.1.length =
      (andChain1LvlLoopCnt fuel bits.length pos (blocks.map (fun p => p.1.length))
        newCur.length pool.length).2.2.2.1 ∧
    (andChain1LvlLoop fuel bits pos blocks newCur pool).2.2.2.length =
      (andChain1LvlLoopCnt fuel bits.length pos (blocks.map (fun p => p.1.length))
        newCur.length pool.length).2.2.2.2 ∧
    (∀ p ∈ (andChain1LvlLoop fuel bits pos blocks newCur pool).2.1, ∀ w, p.1.count w ≤ bits.count w) ∧
    (∀ w, (andChain1LvlLoop fuel bits pos blocks newCur pool).2.2.1.count w ≤
      (bits ++ (andChain1LvlLoop fuel bits pos blocks newCur pool).2.1.map Prod.snd).count w) ∧
    (∀ w, ((andChain1LvlLoop fuel bits pos blocks newCur pool).2.1.map Prod.snd).count w +
      (andChain1LvlLoop fuel bits pos blocks newCur pool).2.2.2.count w =
      (blocks.map Prod.snd).count w + pool.count w) := by
  induction fuel generalizing pos blocks newCur pool with
  | zero =>
    refine ⟨ProgStat.nil U, rfl, rfl, rfl, hInvB, fun w => ?_, fun w => rfl⟩
    have h1 := hInvC w; have h2 := count_take_le bits pos w
    simp only [andChain1LvlLoop, List.count_append] at h1 ⊢; (clear * - h1 h2; omega)
  | succ f ih =>
    unfold andChain1LvlLoopCnt at hok ⊢
    unfold andChain1LvlLoop
    by_cases hge : pos ≥ bits.length
    · simp only [hge, ↓reduceIte]
      refine ⟨ProgStat.nil U, trivial, trivial, trivial, hInvB, fun w => ?_, fun w => trivial⟩
      have h1 := hInvC w; have h2 := count_take_le bits pos w
      simp only [List.count_append] at h1 ⊢; (clear * - h1 h2; omega)
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hfin : newCur.length + (bits.length - pos) - 2 ≤ pool.length
      · simp only [hfin, ↓reduceIte]
        refine ⟨ProgStat.nil U, trivial, by simp, trivial, hInvB, fun w => ?_, fun w => trivial⟩
        have h1 := hInvC w; have h2 := count_take_add_drop bits pos w
        simp only [List.count_append] at h1 ⊢; (clear * - h1 h2; omega)
      · simp only [hfin, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hok1, hok2⟩ := hok
        set bsz := min (bits.length - pos) (pool.length + 1)
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set outW := (alloc1 pool).1; set p1 := (alloc1 pool).2
        set blk := slice bits pos (pos + bsz)
        have hblkLen : blk.length = bsz := by rw [slice_length]; (clear * -; omega)
        have hctxF : CtxOK U (blk ++ [outW] ++ p1) := CtxOK.of_count_le hctx (fun w => by
          have h1 := count_slice_le bits pos (pos + bsz) w
          change blk.count w ≤ bits.count w at h1
          have h2 := ha1.2 w
          simp only [List.count_append]; (clear * - h1 h2; omega))
        have hF := andChainFlat_stat blk outW p1 hctxF (by rw [hblkLen, ha1.1]; exact hok1)
        rw [hblkLen] at hF
        set p2 := (andChainFlat blk outW p1).2
        have hp2len : p2.length = pool.length - 1 := by rw [hF.2.1, ha1.1]
        have hp2cnt : ∀ w, [outW].count w + p2.count w = pool.count w := fun w => by
          rw [hF.2.2 w, ha1.2 w]
        have hctxRec : CtxOK U (bits ++ (blocks ++ [(blk, outW)]).map Prod.snd ++ p2) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz2 := hp2cnt w; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append]; (clear * - hz2; omega))
        have hInvB' : ∀ p ∈ blocks ++ [(blk, outW)], ∀ w, p.1.count w ≤ bits.count w := by
          intro p hp w
          rcases List.mem_append.mp hp with hp | hp
          · exact hInvB p hp w
          · simp only [List.mem_singleton] at hp; subst hp
            exact count_slice_le bits pos (pos + bsz) w
        have hInvC' : ∀ w, (newCur ++ [outW]).count w ≤
            (bits.take (pos + bsz) ++ (blocks ++ [(blk, outW)]).map Prod.snd).count w := fun w => by
          have h1 := hInvC w
          have h2 : (bits.take pos).count w ≤ (bits.take (pos + bsz)).count w := by
            have hsp : bits.take (pos + bsz) = bits.take pos ++ (bits.drop pos).take bsz := List.take_add
            rw [hsp, List.count_append]; (clear * -; omega)
          simp only [List.map_append, List.map_cons, List.map_nil, List.count_append] at h1 ⊢
          (clear * - h1 h2; omega)
        have hblksMap : (blocks ++ [(blk, outW)]).map (fun p => p.1.length) =
            blocks.map (fun p => p.1.length) ++ [bsz] := by
          simp [List.map_append, hblkLen]
        have hcurLen : (newCur ++ [outW]).length = newCur.length + 1 := by simp
        have hokRec : (andChain1LvlLoopCnt f bits.length (pos + bsz)
            ((blocks ++ [(blk, outW)]).map (fun p => p.1.length))
            (newCur ++ [outW]).length p2.length).1 = true := by
          rw [hblksMap, hcurLen, hp2len]; exact hok2
        have hrec := ih (pos + bsz) (blocks ++ [(blk, outW)]) (newCur ++ [outW]) p2
          hctxRec (by (clear * - hpos; omega)) hInvB' hInvC' hokRec
        rw [hblksMap, hcurLen, hp2len] at hrec
        refine ⟨ProgStat.append hF.1 hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
          hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, fun w => ?_⟩
        rw [hrec.2.2.2.2.2.2 w]
        have hz3 := hp2cnt w
        simp only [List.map_append, List.map_cons, List.map_nil, List.count_append]; (clear * - hz3; omega)

def andChainUnblocksLoopCnt : List Nat → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | bLen :: rest, av =>
      let ok1 := decide (bLen - 2 ≤ av)
      let c1 := andChainFlatCnt bLen
      let (ok2, c2, av') := andChainUnblocksLoopCnt rest (av + 1)
      (ok1 && ok2, c1.add c2, av')

theorem andChainUnblocksLoop_stat {U : List Wire} (bits : List Wire)
    (blocks : List (List Wire × Wire)) (pool : Pool)
    (hctx : CtxOK U (bits ++ blocks.map Prod.snd ++ pool))
    (hInvB : ∀ p ∈ blocks, ∀ w, p.1.count w ≤ bits.count w)
    (hok : (andChainUnblocksLoopCnt (blocks.map (fun p => p.1.length)) pool.length).1 = true) :
    ProgStat U (andChainUnblocksLoop blocks pool).1
      (andChainUnblocksLoopCnt (blocks.map (fun p => p.1.length)) pool.length).2.1 ∧
    (andChainUnblocksLoop blocks pool).2.length =
      (andChainUnblocksLoopCnt (blocks.map (fun p => p.1.length)) pool.length).2.2 ∧
    ∀ w, (andChainUnblocksLoop blocks pool).2.count w =
      (blocks.map Prod.snd).count w + pool.count w := by
  induction blocks generalizing pool with
  | nil =>
    simp only [andChainUnblocksLoop, andChainUnblocksLoopCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp⟩
  | cons p rest ih =>
    rcases p with ⟨blk, outW⟩
    unfold andChainUnblocksLoopCnt at hok ⊢
    unfold andChainUnblocksLoop
    simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨hok1, hok2⟩ := hok
    have hctxF : CtxOK U (blk ++ [outW] ++ pool) := CtxOK.of_count_le hctx (fun w => by
      have h1 := hInvB (blk, outW) (by simp) w
      change blk.count w ≤ bits.count w at h1
      simp only [List.map_cons, List.count_append, count_cons_eq, List.count_nil]; (clear * - h1; omega))
    have hF := andChainFlat_stat blk outW pool hctxF hok1
    set p1 := (andChainFlat blk outW pool).2
    have hr1 := release1_spec outW p1
    set p2 := release1 outW p1
    have hp2len : p2.length = pool.length + 1 := by rw [hr1.1, hF.2.1]
    have hp2cnt : ∀ w, p2.count w = [outW].count w + pool.count w := fun w => by
      rw [hr1.2 w, hF.2.2 w]
    have hctxRec : CtxOK U (bits ++ rest.map Prod.snd ++ p2) := CtxOK.of_count_le hctx (fun w => by
      have := hp2cnt w
      simp only [List.map_cons, List.count_append, count_cons_eq, List.count_nil] at this ⊢; omega)
    have hokRec : (andChainUnblocksLoopCnt (rest.map (fun p => p.1.length)) p2.length).1 = true := by
      rw [hp2len]; exact hok2
    have hrec := ih p2 hctxRec (fun q hq => hInvB q (List.mem_cons_of_mem _ hq)) hokRec
    rw [hp2len] at hrec
    refine ⟨ProgStat.append hF.1 hrec.1, hrec.2.1, fun w => ?_⟩
    rw [hrec.2.2 w, hp2cnt w]
    simp only [List.map_cons, count_cons_eq, List.count_nil]; (clear * -; omega)

def andChainKbankUnblocksCnt (sh : AndChainShape) (av : Nat) : Bool × Counts × Nat :=
  match sh with
  | .flat _ | .clean _ => (true, Counts.zero, av)
  | .oneLvl blkLens _ => andChainUnblocksLoopCnt blkLens.reverse av

theorem andChainKbankUnblocks_stat {U : List Wire} (bits : List Wire)
    (st : AndChainState) (pool : Pool)
    (hctx : CtxOK U (bits ++ andChainStateWires st ++ pool))
    (hInv : AndChainInv bits st)
    (hok : (andChainKbankUnblocksCnt (andChainStateShape st) pool.length).1 = true) :
    ProgStat U (andChainKbankUnblocks st pool).1
      (andChainKbankUnblocksCnt (andChainStateShape st) pool.length).2.1 ∧
    (andChainKbankUnblocks st pool).2.length =
      (andChainKbankUnblocksCnt (andChainStateShape st) pool.length).2.2 ∧
    ∀ w, (andChainKbankUnblocks st pool).2.count w =
      (andChainStateWires st).count w + pool.count w := by
  cases st with
  | flat b => exact ⟨ProgStat.nil U, rfl, fun w => by simp [andChainKbankUnblocks, andChainStateWires]⟩
  | clean b => exact ⟨ProgStat.nil U, rfl, fun w => by simp [andChainKbankUnblocks, andChainStateWires]⟩
  | oneLvl blocks newCur =>
    have hctxR : CtxOK U (bits ++ blocks.reverse.map Prod.snd ++ pool) :=
      CtxOK.of_count_le hctx (fun w => by
        simp only [andChainStateWires, List.map_reverse, List.count_append, count_reverse_eq]; (clear * -; omega))
    have hInvR : ∀ p ∈ blocks.reverse, ∀ w, p.1.count w ≤ bits.count w := fun p hp =>
      hInv.1 p (List.mem_reverse.mp hp)
    have hmap : blocks.reverse.map (fun p => p.1.length) = (blocks.map (fun p => p.1.length)).reverse :=
      List.map_reverse
    have hokR : (andChainUnblocksLoopCnt (blocks.reverse.map (fun p => p.1.length)) pool.length).1 = true := by
      rw [hmap]; exact hok
    have hU := andChainUnblocksLoop_stat bits blocks.reverse pool hctxR hInvR hokR
    unfold andChainKbankUnblocks andChainKbankUnblocksCnt andChainStateShape
    rw [hmap] at hU
    refine ⟨hU.1, hU.2.1, fun w => ?_⟩
    rw [hU.2.2 w]
    simp only [andChainStateWires, List.map_reverse, count_reverse_eq]

def andChainKbankAuxCnt : Nat → Nat → Nat → Bool × Counts × AndChainShape × Nat
  | 0, n, av => (false, Counts.zero, .clean n, av)
  | fuel + 1, n, av =>
      if n - 2 ≤ av then
        (true, andChainFlatCnt n, .flat n, av)
      else
        let kMax := (av + 2) / 2
        let maxCov := sumRangeCov av kMax
        if kMax ≥ 1 && n ≤ maxCov + (av + 2 - 2 * kMax) then
          let (ok1, c1, blks, curLen, av1) := andChain1LvlLoopCnt n n 0 [] 0 av
          let ok2 := decide (curLen - 2 ≤ av1)
          let c2 := andChainFlatCnt curLen
          (ok1 && ok2, c1.add c2, .oneLvl blks curLen, av1)
        else
          if av = 0 then (false, Counts.zero, .clean n, 0)
          else
            let mid := n / 2
            let (okL, cL, stL, av2) := andChainKbankAuxCnt fuel mid (av - 1)
            let (okLU, cLU, av3) := andChainKbankUnblocksCnt stL av2
            let (okR, cR, stR, av4) := andChainKbankAuxCnt fuel (1 + (n - mid)) av3
            let (okRU, cRU, av5) := andChainKbankUnblocksCnt stR av4
            let (okL2, cL2, stL2, av6) := andChainKbankAuxCnt fuel mid av5
            let (okL2U, cL2U, av7) := andChainKbankUnblocksCnt stL2 av6
            let c := ((((cL.add cLU).add cR).add cRU).add cL2).add cL2U
            (okL && okLU && okR && okRU && okL2 && okL2U, c, .clean n, av7 + 1)

def andChainKbankCnt (n av : Nat) := andChainKbankAuxCnt (n + 1) n av

theorem andChainKbankAux_stat {U : List Wire} (fuel : Nat) (bits : List Wire)
    (target : Wire) (pool : Pool)
    (hctx : CtxOK U (bits ++ [target] ++ pool))
    (hok : (andChainKbankAuxCnt fuel bits.length pool.length).1 = true) :
    ProgStat U (andChainKbankAux fuel bits target pool).1
      (andChainKbankAuxCnt fuel bits.length pool.length).2.1 ∧
    andChainStateShape (andChainKbankAux fuel bits target pool).2.1 =
      (andChainKbankAuxCnt fuel bits.length pool.length).2.2.1 ∧
    (andChainKbankAux fuel bits target pool).2.2.length =
      (andChainKbankAuxCnt fuel bits.length pool.length).2.2.2 ∧
    AndChainInv bits (andChainKbankAux fuel bits target pool).2.1 ∧
    ∀ w, (andChainStateWires (andChainKbankAux fuel bits target pool).2.1).count w +
      (andChainKbankAux fuel bits target pool).2.2.count w = pool.count w := by
  induction fuel generalizing bits target pool with
  | zero => simp [andChainKbankAuxCnt] at hok
  | succ f ih =>
    unfold andChainKbankAuxCnt at hok ⊢
    unfold andChainKbankAux
    by_cases hflat : bits.length - 2 ≤ pool.length
    · simp only [hflat, ↓reduceIte]
      have hF := andChainFlat_stat bits target pool hctx hflat
      exact ⟨hF.1, rfl, hF.2.1, fun w => le_refl _, fun w => by simp [andChainStateWires, hF.2.2 w]⟩
    · simp only [hflat, ↓reduceIte] at hok ⊢
      set kMax := (pool.length + 2) / 2
      set maxCov := sumRangeCov pool.length kMax
      by_cases h1l : (decide (kMax ≥ 1) && decide (bits.length ≤ maxCov + (pool.length + 2 - 2 * kMax))) = true
      · simp only [h1l, ↓reduceIte] at hok ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hok1, hok2⟩ := hok
        have hctxL : CtxOK U (bits ++ ([] : List (List Wire × Wire)).map Prod.snd ++ pool) :=
          CtxOK.of_count_le hctx (fun w => by simp only [List.map_nil, List.count_append, List.count_nil]; (clear * -; omega))
        have hL := andChain1LvlLoop_stat bits.length bits 0 [] [] pool hctxL (Nat.zero_le _)
          (fun _ h => by simp at h) (fun w => by simp) hok1
        simp only [List.map_nil, List.length_nil] at hL
        set rL := andChain1LvlLoop bits.length bits 0 [] [] pool
        have hctxF : CtxOK U (rL.2.2.1 ++ [target] ++ rL.2.2.2) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := hL.2.2.2.2.2.1 w
            have h2 := hL.2.2.2.2.2.2 w
            simp only [List.map_nil, List.count_nil, zero_add] at h2
            simp only [List.count_append] at h1 ⊢; (clear * - h1 h2; omega))
        have hF := andChainFlat_stat rL.2.2.1 target rL.2.2.2 hctxF
          (by rw [hL.2.2.1, hL.2.2.2.1]; exact hok2)
        rw [hL.2.2.1] at hF
        refine ⟨ProgStat.append hL.1 hF.1, ?_, by rw [hF.2.1, hL.2.2.2.1],
          ⟨hL.2.2.2.2.1, hL.2.2.2.2.2.1⟩, fun w => ?_⟩
        · simp only [andChainStateShape, hL.2.1, hL.2.2.1]
        · simp only [andChainStateWires, hF.2.2 w]
          have := hL.2.2.2.2.2.2 w
          simp only [List.map_nil, List.count_nil, zero_add] at this
          exact this
      · simp only [h1l, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨⟨⟨⟨hokL, hokLU⟩, hokR⟩, hokRU⟩, hokL2⟩, hokL2U⟩ := hok
        set mid := bits.length / 2
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set mb := (alloc1 pool).1; set p1 := (alloc1 pool).2
        have htakeLen : (bits.take mid).length = mid := by simp [mid]; (clear * -; omega)
        have hdropLen : (mb :: bits.drop mid).length = 1 + (bits.length - mid) := by simp; (clear * -; omega)
        -- Step L
        have hctxL : CtxOK U (bits.take mid ++ [mb] ++ p1) := CtxOK.of_count_le hctx (fun w => by
          have h1 := count_take_le bits mid w; have h2 := ha1.2 w
          simp only [List.count_append]; (clear * - h1 h2; omega))
        have hL := ih (bits.take mid) mb p1 hctxL (by rw [htakeLen, ha1.1]; exact hokL)
        rw [htakeLen, ha1.1] at hL
        set stL := (andChainKbankAux f (bits.take mid) mb p1).2.1
        set p2 := (andChainKbankAux f (bits.take mid) mb p1).2.2
        -- Step LU
        have hctxLU : CtxOK U (bits.take mid ++ andChainStateWires stL ++ p2) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_take_le bits mid w; have h2 := ha1.2 w; have h3 := hL.2.2.2.2 w
            simp only [List.count_append]; (clear * - h1 h2 h3; omega))
        have hLU := andChainKbankUnblocks_stat (bits.take mid) stL p2 hctxLU hL.2.2.2.1
          (by rw [hL.2.1, hL.2.2.1]; exact hokLU)
        rw [hL.2.1, hL.2.2.1] at hLU
        set p3 := (andChainKbankUnblocks stL p2).2
        have hp3cnt : ∀ w, [mb].count w + p3.count w = pool.count w := fun w => by
          rw [hLU.2.2 w, hL.2.2.2.2 w, ha1.2 w]
        -- Step R
        have hctxR : CtxOK U ((mb :: bits.drop mid) ++ [target] ++ p3) := CtxOK.of_count_le hctx (fun w => by
          have h1 := count_drop_le bits mid w; have h2 := hp3cnt w
          simp only [List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h1 h2; omega))
        have hR := ih (mb :: bits.drop mid) target p3 hctxR (by rw [hdropLen, hLU.2.1]; exact hokR)
        rw [hdropLen, hLU.2.1] at hR
        set stR := (andChainKbankAux f (mb :: bits.drop mid) target p3).2.1
        set p4 := (andChainKbankAux f (mb :: bits.drop mid) target p3).2.2
        -- Step RU
        have hctxRU : CtxOK U ((mb :: bits.drop mid) ++ andChainStateWires stR ++ p4) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_drop_le bits mid w; have h2 := hp3cnt w; have h3 := hR.2.2.2.2 w
            simp only [List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h1 h2 h3; omega))
        have hRU := andChainKbankUnblocks_stat (mb :: bits.drop mid) stR p4 hctxRU hR.2.2.2.1
          (by rw [hR.2.1, hR.2.2.1]; exact hokRU)
        rw [hR.2.1, hR.2.2.1] at hRU
        set p5 := (andChainKbankUnblocks stR p4).2
        have hp5cnt : ∀ w, [mb].count w + p5.count w = pool.count w := fun w => by
          rw [hRU.2.2 w, hR.2.2.2.2 w, hp3cnt w]
        -- Step L2
        have hctxL2 : CtxOK U (bits.take mid ++ [mb] ++ p5) := CtxOK.of_count_le hctx (fun w => by
          have h1 := count_take_le bits mid w; have h2 := hp5cnt w
          simp only [List.count_append]; (clear * - h1 h2; omega))
        have hL2 := ih (bits.take mid) mb p5 hctxL2 (by rw [htakeLen, hRU.2.1]; exact hokL2)
        rw [htakeLen, hRU.2.1] at hL2
        set stL2 := (andChainKbankAux f (bits.take mid) mb p5).2.1
        set p6 := (andChainKbankAux f (bits.take mid) mb p5).2.2
        -- Step L2U
        have hctxL2U : CtxOK U (bits.take mid ++ andChainStateWires stL2 ++ p6) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_take_le bits mid w; have h2 := hp5cnt w; have h3 := hL2.2.2.2.2 w
            simp only [List.count_append]; (clear * - h1 h2 h3; omega))
        have hL2U := andChainKbankUnblocks_stat (bits.take mid) stL2 p6 hctxL2U hL2.2.2.2.1
          (by rw [hL2.2.1, hL2.2.2.1]; exact hokL2U)
        rw [hL2.2.1, hL2.2.2.1] at hL2U
        set p7 := (andChainKbankUnblocks stL2 p6).2
        have hr1 := release1_spec mb p7
        refine ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
          (ProgStat.append hL.1 hLU.1) hR.1) hRU.1) hL2.1) hL2U.1,
          rfl, by rw [hr1.1, hL2U.2.1], fun w => le_refl _, fun w => ?_⟩
        simp only [andChainStateWires, List.count_nil, zero_add]
        rw [hr1.2 w, hL2U.2.2 w, hL2.2.2.2.2 w, hp5cnt w]

theorem andChainKbank_stat {U : List Wire} (bits : List Wire) (target : Wire) (pool : Pool)
    (hctx : CtxOK U (bits ++ [target] ++ pool))
    (hok : (andChainKbankCnt bits.length pool.length).1 = true) :
    ProgStat U (andChainKbank bits target pool).1 (andChainKbankCnt bits.length pool.length).2.1 ∧
    andChainStateShape (andChainKbank bits target pool).2.1 =
      (andChainKbankCnt bits.length pool.length).2.2.1 ∧
    (andChainKbank bits target pool).2.2.length =
      (andChainKbankCnt bits.length pool.length).2.2.2 ∧
    AndChainInv bits (andChainKbank bits target pool).2.1 ∧
    ∀ w, (andChainStateWires (andChainKbank bits target pool).2.1).count w +
      (andChainKbank bits target pool).2.2.count w = pool.count w :=
  andChainKbankAux_stat (bits.length + 1) bits target pool hctx hok

def andChainKbankRevCnt (sh : AndChainShape) (av : Nat) : Bool × Counts × Nat :=
  match sh with
  | .flat n => (decide (n - 2 ≤ av), andChainFlatCnt n, av)
  | .oneLvl blks curLen =>
      let ok1 := decide (curLen - 2 ≤ av)
      let c1 := andChainFlatCnt curLen
      let (ok2, c2, av') := andChainUnblocksLoopCnt blks.reverse av
      (ok1 && ok2, c1.add c2, av')
  | .clean n =>
      let (ok1, c1, st1, av1) := andChainKbankCnt n av
      let (ok2, c2, av2) := andChainKbankUnblocksCnt st1 av1
      (ok1 && ok2, c1.add c2, av2)

theorem andChainKbankRev_stat {U : List Wire} (bits : List Wire) (st : AndChainState)
    (target : Wire) (pool : Pool)
    (hctx : CtxOK U (bits ++ [target] ++ andChainStateWires st ++ pool))
    (hInv : AndChainInv bits st)
    (hok : (andChainKbankRevCnt (andChainStateShape st) pool.length).1 = true) :
    ProgStat U (andChainKbankRev st target pool).1
      (andChainKbankRevCnt (andChainStateShape st) pool.length).2.1 ∧
    (andChainKbankRev st target pool).2.length =
      (andChainKbankRevCnt (andChainStateShape st) pool.length).2.2 ∧
    ∀ w, (andChainKbankRev st target pool).2.count w =
      (andChainStateWires st).count w + pool.count w := by
  cases st with
  | flat b =>
    unfold andChainKbankRevCnt at hok ⊢
    unfold andChainKbankRev
    simp only [andChainStateShape, decide_eq_true_eq] at hok ⊢
    have hctxF : CtxOK U (b ++ [target] ++ pool) := CtxOK.of_count_le hctx (fun w => by
      have hz4 := hInv w; simp only [andChainStateWires, List.count_nil, List.count_append]; (clear * - hz4; omega))
    have hF := andChainFlat_stat b target pool hctxF hok
    exact ⟨hF.1, hF.2.1, fun w => by simp [andChainStateWires, hF.2.2 w]⟩
  | oneLvl blocks newCur =>
    unfold andChainKbankRevCnt at hok ⊢
    unfold andChainKbankRev
    simp only [andChainStateShape, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨hok1, hok2⟩ := hok
    have hctxF : CtxOK U (newCur ++ [target] ++ pool) := CtxOK.of_count_le hctx (fun w => by
      have := hInv.2 w; simp only [andChainStateWires, List.count_append] at this ⊢; omega)
    have hF := andChainFlat_stat newCur target pool hctxF hok1
    set p1 := (andChainFlat newCur target pool).2
    have hctxU : CtxOK U (bits ++ blocks.reverse.map Prod.snd ++ p1) := CtxOK.of_count_le hctx (fun w => by
      have hz5 := hF.2.2 w
      simp only [andChainStateWires, List.map_reverse, count_reverse_eq, List.count_append]; (clear * - hz5; omega))
    have hmap : blocks.reverse.map (fun p => p.1.length) = (blocks.map (fun p => p.1.length)).reverse :=
      List.map_reverse
    have hU := andChainUnblocksLoop_stat bits blocks.reverse p1 hctxU
      (fun p hp => hInv.1 p (List.mem_reverse.mp hp)) (by rw [hmap, hF.2.1]; exact hok2)
    rw [hmap, hF.2.1] at hU
    refine ⟨ProgStat.append hF.1 hU.1, hU.2.1, fun w => ?_⟩
    rw [hU.2.2 w, hF.2.2 w]
    simp only [andChainStateWires, List.map_reverse, count_reverse_eq]
  | clean b =>
    unfold andChainKbankRevCnt at hok ⊢
    unfold andChainKbankRev
    simp only [andChainStateShape, Bool.and_eq_true] at hok ⊢
    obtain ⟨hok1, hok2⟩ := hok
    have hctx1 : CtxOK U (b ++ [target] ++ pool) := CtxOK.of_count_le hctx (fun w => by
      have hz6 := hInv w; simp only [andChainStateWires, List.count_nil, List.count_append]; (clear * - hz6; omega))
    have h1 := andChainKbank_stat b target pool hctx1 hok1
    set st1 := (andChainKbank b target pool).2.1
    set p1 := (andChainKbank b target pool).2.2
    have hctx2 : CtxOK U (b ++ andChainStateWires st1 ++ p1) := CtxOK.of_count_le hctx (fun w => by
      have hInv' := hInv w; have h1' := h1.2.2.2.2 w
      simp only [List.count_append]
      rw [show andChainStateWires (AndChainState.clean b) = [] from rfl, List.count_nil]
      (clear * - h1' hInv'; omega))
    have h2 := andChainKbankUnblocks_stat b st1 p1 hctx2 h1.2.2.2.1
      (by rw [h1.2.1, h1.2.2.1]; exact hok2)
    rw [h1.2.1, h1.2.2.1] at h2
    refine ⟨ProgStat.append h1.1 h2.1, h2.2.1, fun w => ?_⟩
    simp only [andChainStateWires, List.count_nil, zero_add]
    rw [h2.2.2 w, h1.2.2.2.2 w]

/-! ## Section 5c: `dec1BankFwd`, `uncompDec1Bout`, `dec1Kbank` -/

def dec1BankFwdAuxCnt : Nat → Bool → Counts
  | 0, hasBout => if hasBout then ⟨0, 0, 1⟩ else Counts.zero
  | 1, hasBout => if hasBout then ⟨1, 0, 4⟩ else ⟨0, 0, 1⟩
  | n + 2, hasBout => (⟨1, 1, 6⟩ : Counts).add (dec1BankFwdAuxCnt (n + 1) hasBout)

theorem dec1BankFwdAux_stat {U : List Wire} (reg cs : List Wire) (bin : Wire) (bout : Option Wire)
    (hctx : CtxOK U (reg ++ cs ++ [bin] ++ optL bout)) (hc : reg.length - 1 ≤ cs.length) :
    ProgStat U (dec1BankFwdAux reg cs bin bout) (dec1BankFwdAuxCnt reg.length bout.isSome) := by
  induction reg generalizing cs bin with
  | nil =>
    cases bout with
    | none => exact ProgStat.nil U
    | some bo =>
      have hbin : bin ∈ U := hctx.sub bin (by simp)
      have hbo : bo ∈ U := hctx.sub bo (by simp)
      have hne : bin ≠ bo := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
      exact ProgStat.CX hbin hbo hne
  | cons r rs ih =>
    have hr : r ∈ U := hctx.sub r (by simp)
    have hbin : bin ∈ U := hctx.sub bin (by simp)
    have hbr : bin ≠ r := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases rs with
    | nil =>
      cases bout with
      | none =>
        unfold dec1BankFwdAux dec1BankFwdAuxCnt
        exact (ProgStat.append (ProgStat.nil U) (ProgStat.CX hbin hr hbr)).of_eq rfl
      | some bo =>
        have hbo : bo ∈ U := hctx.sub bo (by simp)
        have hbb : bin ≠ bo := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrb : r ≠ bo := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
        unfold dec1BankFwdAux dec1BankFwdAuxCnt
        exact (ProgStat.append (ProgStat.append (ProgStat.X hr)
          (ProgStat.append (ProgStat.CCX hbin hr hbo hbr hbb hrb) (ProgStat.X hr)))
          (ProgStat.CX hbin hr hbr)).of_eq rfl
    | cons r' rs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco : co ∈ U := hctx.sub co (by simp)
        have hbco : bin ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrco : r ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hfwd : ProgStat U [.X r, .CCX bin r co, .X r, .CX bin r] ⟨1, 0, 4⟩ :=
          (ProgStat.append (ProgStat.X hr) (ProgStat.append (ProgStat.CCX hbin hr hco hbr hbco hrco)
            (ProgStat.append (ProgStat.X hr) (ProgStat.CX hbin hr hbr)))).of_eq rfl
        have hbwd := ProgStat.measureX_CZ hco hbin hr hbr
        have hctxNext : CtxOK U ((r' :: rs') ++ cs' ++ [co] ++ optL bout) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih cs' co hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        unfold dec1BankFwdAux
        exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
          simp only [List.length_cons, dec1BankFwdAuxCnt, Counts.add]; congr 1 <;> (clear * -; omega))

theorem dec1BankFwd_stat {U : List Wire} (reg : List Wire) (bin : Wire) (bout : Option Wire)
    (pool : Pool) (hctx : CtxOK U (reg ++ [bin] ++ optL bout ++ pool))
    (hp : reg.length - 1 ≤ pool.length) :
    ProgStat U (dec1BankFwd reg bin bout pool).1 (dec1BankFwdAuxCnt reg.length bout.isSome) ∧
    (dec1BankFwd reg bin bout pool).2.length = pool.length ∧
    ∀ w, (dec1BankFwd reg bin bout pool).2.count w = pool.count w := by
  unfold dec1BankFwd
  by_cases hm : reg.length ≤ 1
  · simp only [hm, ↓reduceIte]
    have hctx0 : CtxOK U (reg ++ [] ++ [bin] ++ optL bout) := CtxOK.of_count_le hctx (fun w => by
      simp only [List.count_append, List.count_nil]; (clear * -; omega))
    exact ⟨dec1BankFwdAux_stat reg [] bin bout hctx0 (by (clear * - hm; omega)), trivial, fun _ => trivial⟩
  · simp only [hm, ↓reduceIte]
    have ha := alloc_spec (reg.length - 1) pool hp
    set cs := (alloc (reg.length - 1) pool).1; set p1 := (alloc (reg.length - 1) pool).2
    have hrel := release_spec cs p1
    have hctxA : CtxOK U (reg ++ cs ++ [bin] ++ optL bout) := CtxOK.of_count_le hctx (fun w => by
      have hz7 := ha.2.2 w; simp only [List.count_append]; (clear * - hz7; omega))
    exact ⟨dec1BankFwdAux_stat reg cs bin bout hctxA (by (clear * - ha; omega)),
      by rw [hrel.1]; (clear * - ha hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w]⟩

def uncompDec1BoutAuxCnt : Nat → Counts
  | 0 => ⟨0, 0, 1⟩
  | 1 => ⟨1, 0, 1⟩
  | n + 2 => (⟨1, 1, 3⟩ : Counts).add (uncompDec1BoutAuxCnt (n + 1))

theorem uncompDec1BoutAux_stat {U : List Wire} (reg cs : List Wire) (bin bout : Wire)
    (hctx : CtxOK U (reg ++ cs ++ [bin, bout])) (hc : reg.length - 1 ≤ cs.length) :
    ProgStat U (uncompDec1BoutAux reg cs bin bout) (uncompDec1BoutAuxCnt reg.length) := by
  induction reg generalizing cs bin with
  | nil =>
    have hbin : bin ∈ U := hctx.sub bin (by simp)
    have hbo : bout ∈ U := hctx.sub bout (by simp)
    have hne : bin ≠ bout := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    exact ProgStat.CX hbin hbo hne
  | cons r rs ih =>
    have hr : r ∈ U := hctx.sub r (by simp)
    have hbin : bin ∈ U := hctx.sub bin (by simp)
    have hbr : bin ≠ r := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases rs with
    | nil =>
      have hbo : bout ∈ U := hctx.sub bout (by simp)
      have hbb : bin ≠ bout := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hrb : r ≠ bout := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      exact ProgStat.CCX hbin hr hbo hbr hbb hrb
    | cons r' rs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco : co ∈ U := hctx.sub co (by simp)
        have hbco : bin ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrco : r ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U ((r' :: rs') ++ cs' ++ [co, bout]) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih cs' co hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        unfold uncompDec1BoutAux
        exact (ProgStat.append (ProgStat.CCX hbin hr hco hbr hbco hrco)
          (ProgStat.append hrec (ProgStat.measureX_CZ hco hbin hr hbr))).of_eq (by
            simp only [List.length_cons, uncompDec1BoutAuxCnt, Counts.add]; congr 1 <;> (clear * -; omega))

theorem uncompDec1Bout_stat {U : List Wire} (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [bin, bout] ++ pool)) (hp : reg.length - 1 ≤ pool.length) :
    ProgStat U (uncompDec1Bout reg bin bout pool).1 (uncompDec1BoutAuxCnt reg.length) ∧
    (uncompDec1Bout reg bin bout pool).2.length = pool.length ∧
    ∀ w, (uncompDec1Bout reg bin bout pool).2.count w = pool.count w := by
  unfold uncompDec1Bout
  by_cases hm : reg.length ≤ 1
  · simp only [hm, ↓reduceIte]
    have hctx0 : CtxOK U (reg ++ [] ++ [bin, bout]) := CtxOK.of_count_le hctx (fun w => by
      simp only [List.count_append, List.count_nil]; (clear * -; omega))
    exact ⟨uncompDec1BoutAux_stat reg [] bin bout hctx0 (by (clear * - hm; omega)), trivial, fun _ => trivial⟩
  · simp only [hm, ↓reduceIte]
    have ha := alloc_spec (reg.length - 1) pool hp
    set cs := (alloc (reg.length - 1) pool).1; set p1 := (alloc (reg.length - 1) pool).2
    have hrel := release_spec cs p1
    have hctxA : CtxOK U (reg ++ cs ++ [bin, bout]) := CtxOK.of_count_le hctx (fun w => by
      have hz8 := ha.2.2 w; simp only [List.count_append]; (clear * - hz8; omega))
    exact ⟨uncompDec1BoutAux_stat reg cs bin bout hctxA (by (clear * - ha; omega)),
      by rw [hrel.1]; (clear * - ha hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w]⟩

def eraseDecBorrowCnt : Nat → Counts
  | 0 => ⟨0, 0, 1⟩
  | 1 => ⟨0, 1, 2⟩
  | n + 2 => (⟨1, 1, 3⟩ : Counts).add (eraseDecBorrowCnt (n + 1))

theorem eraseDecBorrowAux_stat {U : List Wire} (reg cs : List Wire) (bin bout : Wire)
    (hctx : CtxOK U (reg ++ cs ++ [bin, bout])) (hc : reg.length - 1 ≤ cs.length) :
    ProgStat U (eraseDecBorrowAux reg cs bin bout) (eraseDecBorrowCnt reg.length) := by
  induction reg generalizing cs bin with
  | nil =>
    have hbin : bin ∈ U := hctx.sub bin (by simp)
    have hbo : bout ∈ U := hctx.sub bout (by simp)
    have hne : bin ≠ bout := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    exact ProgStat.CX hbin hbo hne
  | cons r rs ih =>
    have hr : r ∈ U := hctx.sub r (by simp)
    have hbin : bin ∈ U := hctx.sub bin (by simp)
    have hbr : bin ≠ r := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases rs with
    | nil =>
      have hbo : bout ∈ U := hctx.sub bout (by simp)
      exact ProgStat.measureX_CZ hbo hbin hr hbr
    | cons r' rs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco : co ∈ U := hctx.sub co (by simp)
        have hbco : bin ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrco : r ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U ((r' :: rs') ++ cs' ++ [co, bout]) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih cs' co hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        unfold eraseDecBorrowAux
        exact (ProgStat.append (ProgStat.CCX hbin hr hco hbr hbco hrco)
          (ProgStat.append hrec (ProgStat.measureX_CZ hco hbin hr hbr))).of_eq (by
            simp only [List.length_cons, eraseDecBorrowCnt, Counts.add]; congr 1 <;> (clear * -; omega))

theorem eraseDecBorrow_stat {U : List Wire} (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [bin, bout] ++ pool)) (hp : reg.length - 1 ≤ pool.length) :
    ProgStat U (eraseDecBorrow reg bin bout pool).1 (eraseDecBorrowCnt reg.length) ∧
    (eraseDecBorrow reg bin bout pool).2.length = pool.length ∧
    ∀ w, (eraseDecBorrow reg bin bout pool).2.count w = pool.count w := by
  unfold eraseDecBorrow
  by_cases hm : reg.length ≤ 1
  · simp only [hm, ↓reduceIte]
    have hctx0 : CtxOK U (reg ++ [] ++ [bin, bout]) := CtxOK.of_count_le hctx (fun w => by
      simp only [List.count_append, List.count_nil]; (clear * -; omega))
    exact ⟨eraseDecBorrowAux_stat reg [] bin bout hctx0 (by (clear * - hm; omega)), trivial, fun _ => trivial⟩
  · simp only [hm, ↓reduceIte]
    have ha := alloc_spec (reg.length - 1) pool hp
    set cs := (alloc (reg.length - 1) pool).1; set p1 := (alloc (reg.length - 1) pool).2
    have hrel := release_spec cs p1
    have hctxA : CtxOK U (reg ++ cs ++ [bin, bout]) := CtxOK.of_count_le hctx (fun w => by
      have hz8 := ha.2.2 w; simp only [List.count_append]; (clear * - hz8; omega))
    exact ⟨eraseDecBorrowAux_stat reg cs bin bout hctxA (by (clear * - ha; omega)),
      by rw [hrel.1]; (clear * - ha hp; omega), fun w => by rw [hrel.2 w, ha.2.2 w]⟩

def uncompDec1BoutKbankCnt (n av : Nat) : Bool × Counts × Nat :=
  let (ok1, c1, st, av1) := andChainKbankCnt (n + 1) av
  let (ok2, c2, av2) := andChainKbankUnblocksCnt st av1
  (ok1 && ok2, c1.add c2, av2)

theorem uncompDec1BoutKbank_stat {U : List Wire} (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [bin, bout] ++ pool))
    (hok : (uncompDec1BoutKbankCnt reg.length pool.length).1 = true) :
    ProgStat U (uncompDec1BoutKbank reg bin bout pool).1
      (uncompDec1BoutKbankCnt reg.length pool.length).2.1 ∧
    (uncompDec1BoutKbank reg bin bout pool).2.length =
      (uncompDec1BoutKbankCnt reg.length pool.length).2.2 ∧
    ∀ w, (uncompDec1BoutKbank reg bin bout pool).2.count w = pool.count w := by
  unfold uncompDec1BoutKbankCnt at hok ⊢
  unfold uncompDec1BoutKbank
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  have hctx1 : CtxOK U ((bin :: reg) ++ [bout] ++ pool) := CtxOK.of_count_le hctx (fun w => by
    simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hlen : (bin :: reg).length = reg.length + 1 := List.length_cons
  have h1 := andChainKbank_stat (bin :: reg) bout pool hctx1 (by rw [hlen]; exact hok1)
  rw [hlen] at h1
  set st := (andChainKbank (bin :: reg) bout pool).2.1
  set p1 := (andChainKbank (bin :: reg) bout pool).2.2
  have hctx2 : CtxOK U ((bin :: reg) ++ andChainStateWires st ++ p1) := CtxOK.of_count_le hctx (fun w => by
    have hz9 := h1.2.2.2.2 w; simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * - hz9; omega))
  have h2 := andChainKbankUnblocks_stat (bin :: reg) st p1 hctx2 h1.2.2.2.1
    (by rw [h1.2.1, h1.2.2.1]; exact hok2)
  rw [h1.2.1, h1.2.2.1] at h2
  exact ⟨ProgStat.append h1.1 h2.1, h2.2.1, fun w => by rw [h2.2.2 w, h1.2.2.2.2 w]⟩

def Dec1RevInv (ext : List Wire) : List Dec1Bank → Prop
  | [] => True
  | bk :: bks =>
      (∀ w, ([bk.bin, bk.kb] : List Wire).count w ≤ (ext ++ (bk :: bks).map Dec1Bank.kb).count w) ∧
      Dec1RevInv ext bks

theorem Dec1RevInv_mono {e1 e2 : List Wire} {bks : List Dec1Bank}
    (h : Dec1RevInv e1 bks) (hle : ∀ w, e1.count w ≤ e2.count w) : Dec1RevInv e2 bks := by
  induction bks with
  | nil => trivial
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h.2⟩
    have h1 := h.1 w; have h2 := hle w
    simp only [List.count_append] at h1 ⊢; (clear * - h1 h2; omega)

theorem Dec1RevInv_append {ext : List Wire} {l1 l2 : List Dec1Bank}
    (h1 : Dec1RevInv (ext ++ l2.map Dec1Bank.kb) l1) (h2 : Dec1RevInv ext l2) :
    Dec1RevInv ext (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h1.2⟩
    have hb := h1.1 w
    change ([bk.bin, bk.kb] : List Wire).count w ≤ (ext ++ (bk :: (rest ++ l2)).map Dec1Bank.kb).count w
    simp only [List.map_cons, List.map_append, List.count_append,
      count_cons_eq, List.count_nil] at hb ⊢
    (clear * - hb; omega)

def dec1Kbank1LvlFwdCnt : Nat → Nat → Nat → Bool → Nat → Bool × Counts × List (Nat × Nat) × Nat
  | 0, n, pos, _, av => (decide (pos ≥ n), Counts.zero, [], av)
  | fuel + 1, n, pos, hasBout, av =>
      if pos ≥ n then (true, Counts.zero, [], av)
      else
        let rem := n - pos
        if rem - 1 ≤ av then
          (true, dec1BankFwdAuxCnt rem hasBout, [], av)
        else
          if av = 0 then (false, Counts.zero, [], 0)
          else
            let bsz := min av (rem - av)
            let c1 := dec1BankFwdAuxCnt bsz true
            let (ok2, c2, bs, av') := dec1Kbank1LvlFwdCnt fuel n (pos + bsz) hasBout (av - 1)
            (ok2, c1.add c2, (pos, bsz) :: bs, av')

theorem dec1Kbank1LvlFwd_stat {U : List Wire} (fuel : Nat) (reg : List Wire) (pos : Nat)
    (curB : Wire) (bout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [curB] ++ optL bout ++ pool))
    (hok : (dec1Kbank1LvlFwdCnt fuel reg.length pos bout.isSome pool.length).1 = true) :
    ProgStat U (dec1Kbank1LvlFwd fuel reg pos curB bout pool).1
      (dec1Kbank1LvlFwdCnt fuel reg.length pos bout.isSome pool.length).2.1 ∧
    (dec1Kbank1LvlFwd fuel reg pos curB bout pool).2.1.map (fun b => (b.pos, b.bsz)) =
      (dec1Kbank1LvlFwdCnt fuel reg.length pos bout.isSome pool.length).2.2.1 ∧
    (dec1Kbank1LvlFwd fuel reg pos curB bout pool).2.2.length =
      (dec1Kbank1LvlFwdCnt fuel reg.length pos bout.isSome pool.length).2.2.2 ∧
    Dec1RevInv [curB] (dec1Kbank1LvlFwd fuel reg pos curB bout pool).2.1.reverse ∧
    ∀ w, ((dec1Kbank1LvlFwd fuel reg pos curB bout pool).2.1.map Dec1Bank.kb).count w +
      (dec1Kbank1LvlFwd fuel reg pos curB bout pool).2.2.count w = pool.count w := by
  induction fuel generalizing pos curB pool with
  | zero => exact ⟨ProgStat.nil U, rfl, rfl, trivial, fun w => by simp [dec1Kbank1LvlFwd]⟩
  | succ f ih =>
    unfold dec1Kbank1LvlFwdCnt at hok ⊢
    unfold dec1Kbank1LvlFwd
    by_cases hge : pos ≥ reg.length
    · simp only [hge, ↓reduceIte]
      exact ⟨ProgStat.nil U, rfl, trivial, trivial, fun w => by simp⟩
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hrem : reg.length - pos - 1 ≤ pool.length
      · simp only [hrem, ↓reduceIte]
        have hctxF : CtxOK U (slice reg pos reg.length ++ [curB] ++ optL bout ++ pool) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz10 := count_slice_le reg pos reg.length w; simp only [List.count_append]; (clear * - hz10; omega))
        have hF := dec1BankFwd_stat (slice reg pos reg.length) curB bout pool hctxF
          (by rw [slice_length_of_le reg pos reg.length (le_refl _)]; exact hrem)
        rw [slice_length_of_le reg pos reg.length (le_refl _)] at hF
        exact ⟨hF.1, rfl, hF.2.1, trivial, fun w => by simp [hF.2.2 w]⟩
      · simp only [hrem, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        set bsz := min pool.length (reg.length - pos - pool.length) with hbsz
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set kb := (alloc1 pool).1; set p1 := (alloc1 pool).2
        have hctxF : CtxOK U (slice reg pos (pos + bsz) ++ [curB] ++ optL (some kb) ++ p1) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_slice_le reg pos (pos + bsz) w; have h2 := ha1.2 w
            simp only [List.count_append, optL_some]; (clear * - h1 h2; omega))
        have hSlen : (slice reg pos (pos + bsz)).length = bsz := by rw [slice_length, hbsz]; (clear * - hrem; omega)
        have hF := dec1BankFwd_stat (slice reg pos (pos + bsz)) curB (some kb) p1 hctxF
          (by rw [hSlen, ha1.1, hbsz]; (clear * - hav; omega))
        rw [hSlen] at hF
        set p2 := (dec1BankFwd (slice reg pos (pos + bsz)) curB (some kb) p1).2
        have hp2len : p2.length = pool.length - 1 := by rw [hF.2.1, ha1.1]
        have hp2cnt : ∀ w, [kb].count w + p2.count w = pool.count w := fun w => by
          rw [hF.2.2 w, ha1.2 w]
        have hctxRec : CtxOK U (reg ++ [kb] ++ optL bout ++ p2) := CtxOK.of_count_le hctx (fun w => by
          have hz11 := hp2cnt w; simp only [List.count_append]; (clear * - hz11; omega))
        have hrec := ih (pos + bsz) kb p2 hctxRec (by rw [hp2len]; exact hok)
        rw [hp2len] at hrec
        refine ⟨ProgStat.append hF.1 hrec.1, by simp only [List.map_cons, hrec.2.1], hrec.2.2.1, ?_, fun w => ?_⟩
        · rw [List.reverse_cons]
          apply Dec1RevInv_append
          · refine Dec1RevInv_mono hrec.2.2.2.1 (fun w => by
              simp only [List.map_cons, List.map_nil, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          · refine ⟨fun w => by
              simp only [List.map_cons, List.map_nil, List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega),
              trivial⟩
        · simp only [List.map_cons, count_cons_eq, List.count_nil]
          have h1 := hp2cnt w; have h2 := hrec.2.2.2.2 w
          change ((dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).2.1.map Dec1Bank.kb).count w +
            (dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).2.2.count w = p2.count w at h2
          simp only [count_cons_eq, List.count_nil] at h1
          change ((dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).2.1.map Dec1Bank.kb).count w +
            (if (kb == w) = true then 1 else 0) +
            (dec1Kbank1LvlFwd f reg (pos + bsz) kb bout p2).2.2.count w = pool.count w
          (clear * - h1 h2; omega)

def dec1Kbank1LvlRevCnt (n : Nat) : List (Nat × Nat) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz) :: bks, av =>
      let ok1 := decide (bsz - 1 ≤ av ∧ pos + bsz ≤ n)
      let c1 := eraseDecBorrowCnt bsz
      let (ok2, c2, av') := dec1Kbank1LvlRevCnt n bks (av + 1)
      (ok1 && ok2, c1.add c2, av')

theorem dec1Kbank1LvlRev_stat {U : List Wire} (reg ext : List Wire)
    (bks : List Dec1Bank) (pool : Pool)
    (hctx : CtxOK U (reg ++ ext ++ bks.map Dec1Bank.kb ++ pool))
    (hinv : Dec1RevInv ext bks)
    (hok : (dec1Kbank1LvlRevCnt reg.length (bks.map (fun b => (b.pos, b.bsz))) pool.length).1 = true) :
    ProgStat U (dec1Kbank1LvlRev reg bks pool).1
      (dec1Kbank1LvlRevCnt reg.length (bks.map (fun b => (b.pos, b.bsz))) pool.length).2.1 ∧
    (dec1Kbank1LvlRev reg bks pool).2.length =
      (dec1Kbank1LvlRevCnt reg.length (bks.map (fun b => (b.pos, b.bsz))) pool.length).2.2 ∧
    ∀ w, (dec1Kbank1LvlRev reg bks pool).2.count w = (bks.map Dec1Bank.kb).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [dec1Kbank1LvlRev, dec1Kbank1LvlRevCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp⟩
  | cons bk rest ih =>
    unfold dec1Kbank1LvlRevCnt at hok ⊢
    unfold dec1Kbank1LvlRev
    simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨hbsz, hbound⟩, hokRest⟩ := hok
    have hctxU : CtxOK U (slice reg bk.pos (bk.pos + bk.bsz) ++ [bk.bin, bk.kb] ++ pool) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le reg bk.pos (bk.pos + bk.bsz) w
        have h2 := hinv.1 w
        simp only [List.map_cons, List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
    have hSlen : (slice reg bk.pos (bk.pos + bk.bsz)).length = bk.bsz := by rw [slice_length]; (clear * - hbound; omega)
    have hU := eraseDecBorrow_stat (slice reg bk.pos (bk.pos + bk.bsz)) bk.bin bk.kb pool hctxU
      (by rw [hSlen]; exact hbsz)
    rw [hSlen] at hU
    set p1 := (eraseDecBorrow (slice reg bk.pos (bk.pos + bk.bsz)) bk.bin bk.kb pool).2
    have hr1 := release1_spec bk.kb p1
    set p2 := release1 bk.kb p1
    have hp2len : p2.length = pool.length + 1 := by rw [hr1.1, hU.2.1]
    have hp2cnt : ∀ w, p2.count w = [bk.kb].count w + pool.count w := fun w => by
      rw [hr1.2 w, hU.2.2 w]
    have hctxRec : CtxOK U (reg ++ ext ++ rest.map Dec1Bank.kb ++ p2) :=
      CtxOK.of_count_le hctx (fun w => by
        have := hp2cnt w
        simp only [List.map_cons, List.count_append, count_cons_eq, List.count_nil] at this ⊢; omega)
    have hrec := ih p2 hctxRec hinv.2 (by rw [hp2len]; exact hokRest)
    rw [hp2len] at hrec
    refine ⟨ProgStat.append hU.1 hrec.1, hrec.2.1, fun w => ?_⟩
    rw [hrec.2.2 w, hp2cnt w]
    simp only [List.map_cons, count_cons_eq, List.count_nil]; (clear * -; omega)

def dec1KbankAuxCnt : Nat → Nat → Bool → Nat → Bool × Counts × Nat
  | 0, _, _, av => (false, Counts.zero, av)
  | fuel + 1, n, hasBout, av =>
      if n - 1 ≤ av then
        (true, dec1BankFwdAuxCnt n hasBout, av)
      else
        let max1Lvl := av * (av + 1) / 2 - 1
        if n > max1Lvl then
          if av = 0 then (false, Counts.zero, 0)
          else
            let av2 := av - 1
            let kMax2 := (av2 + 2) / 2
            let maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
            let maxDec2 := av2 * (av2 + 1) / 2 - 1
            let mid :=
              if n ≤ maxAnd2 + maxDec2 then max 1 (n - maxDec2)
              else min (max 2 maxAnd2) (n / 2)
            let (okA, cA, av2') := dec1KbankAuxCnt fuel (min mid n) true (av - 1)
            let (okB, cB, av3') := dec1KbankAuxCnt fuel (n - mid) hasBout av2'
            let (okU, cU, av4') := uncompDec1BoutKbankCnt (min mid n) av3'
            (okA && okB && okU, (cA.add cB).add cU, av4' + 1)
        else
          let (ok1, c1, bks, av1) := dec1Kbank1LvlFwdCnt n n 0 hasBout av
          let (ok2, c2, av2) := dec1Kbank1LvlRevCnt n bks.reverse av1
          (ok1 && ok2, c1.add c2, av2)

def dec1KbankCnt (n : Nat) (hasBout : Bool) (av : Nat) := dec1KbankAuxCnt (n + 1) n hasBout av

theorem dec1KbankAux_stat {U : List Wire} (fuel : Nat) (reg : List Wire) (binW : Wire)
    (boutW : Option Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [binW] ++ optL boutW ++ pool))
    (hok : (dec1KbankAuxCnt fuel reg.length boutW.isSome pool.length).1 = true) :
    ProgStat U (dec1KbankAux fuel reg binW boutW pool).1
      (dec1KbankAuxCnt fuel reg.length boutW.isSome pool.length).2.1 ∧
    (dec1KbankAux fuel reg binW boutW pool).2.length =
      (dec1KbankAuxCnt fuel reg.length boutW.isSome pool.length).2.2 ∧
    ∀ w, (dec1KbankAux fuel reg binW boutW pool).2.count w = pool.count w := by
  induction fuel generalizing reg binW boutW pool with
  | zero => simp [dec1KbankAuxCnt] at hok
  | succ f ih =>
    unfold dec1KbankAuxCnt at hok ⊢
    unfold dec1KbankAux
    by_cases h1 : reg.length - 1 ≤ pool.length
    · simp only [h1, ↓reduceIte]
      exact dec1BankFwd_stat reg binW boutW pool hctx h1
    · simp only [h1, ↓reduceIte] at hok ⊢
      set max1Lvl := pool.length * (pool.length + 1) / 2 - 1
      by_cases hgt : reg.length > max1Lvl
      · simp only [hgt, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        simp only [Bool.and_eq_true] at hok
        obtain ⟨⟨hokA, hokB⟩, hokU⟩ := hok
        set av2 := pool.length - 1
        set kMax2 := (av2 + 2) / 2
        set maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
        set maxDec2 := av2 * (av2 + 1) / 2 - 1
        set mid := if reg.length ≤ maxAnd2 + maxDec2 then max 1 (reg.length - maxDec2)
                   else min (max 2 maxAnd2) (reg.length / 2)
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set mb := (alloc1 pool).1; set p1 := (alloc1 pool).2
        have hctxA : CtxOK U (reg.take mid ++ [binW] ++ optL (some mb) ++ p1) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1' := count_take_le reg mid w; have h2' := ha1.2 w
            simp only [List.count_append, optL_some]; (clear * - h1' h2'; omega))
        have hA := ih (reg.take mid) binW (some mb) p1 hctxA
          (by simp only [List.length_take, Option.isSome_some, ha1.1]; exact hokA)
        simp only [List.length_take, Option.isSome_some, ha1.1] at hA
        set p2 := (dec1KbankAux f (reg.take mid) binW (some mb) p1).2
        have hctxB : CtxOK U (reg.drop mid ++ [mb] ++ optL boutW ++ p2) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1' := count_drop_le reg mid w; have h2' := ha1.2 w; have h3' := hA.2.2 w
            simp only [List.count_append]; (clear * - h1' h2' h3'; omega))
        have hB := ih (reg.drop mid) mb boutW p2 hctxB
          (by simp only [List.length_drop, hA.2.1]; exact hokB)
        simp only [List.length_drop, hA.2.1] at hB
        set p3 := (dec1KbankAux f (reg.drop mid) mb boutW p2).2
        have hctxU : CtxOK U (reg.take mid ++ [binW, mb] ++ p3) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1' := count_take_le reg mid w; have h2' := ha1.2 w
            have h3' := hB.2.2 w; have h4' := hA.2.2 w
            simp only [List.count_append, count_cons_eq, List.count_nil] at h2' ⊢; (clear * - h1' h2' h3' h4'; omega))
        have hU := uncompDec1BoutKbank_stat (reg.take mid) binW mb p3 hctxU
          (by simp only [List.length_take, hB.2.1]; exact hokU)
        simp only [List.length_take, hB.2.1] at hU
        set p4 := (uncompDec1BoutKbank (reg.take mid) binW mb p3).2
        have hr1 := release1_spec mb p4
        refine ⟨ProgStat.append (ProgStat.append hA.1 hB.1) hU.1,
          by rw [hr1.1, hU.2.1], fun w => ?_⟩
        rw [hr1.2 w, hU.2.2 w, hB.2.2 w, hA.2.2 w, ha1.2 w]
      · simp only [hgt, ↓reduceIte] at hok ⊢
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hok1, hok2⟩ := hok
        have hF := dec1Kbank1LvlFwd_stat reg.length reg 0 binW boutW pool hctx hok1
        set banks := (dec1Kbank1LvlFwd reg.length reg 0 binW boutW pool).2.1
        set p1 := (dec1Kbank1LvlFwd reg.length reg 0 binW boutW pool).2.2
        have hctxR : CtxOK U (reg ++ [binW] ++ banks.reverse.map Dec1Bank.kb ++ p1) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz12 := hF.2.2.2.2 w
            simp only [List.map_reverse, count_reverse_eq, List.count_append]; (clear * - hz12; omega))
        have hmap : banks.reverse.map (fun b => (b.pos, b.bsz)) =
            (banks.map (fun b => (b.pos, b.bsz))).reverse := List.map_reverse
        have hR := dec1Kbank1LvlRev_stat reg [binW] banks.reverse p1 hctxR hF.2.2.2.1
          (by rw [hmap, hF.2.1, hF.2.2.1]; exact hok2)
        rw [hmap, hF.2.1, hF.2.2.1] at hR
        refine ⟨ProgStat.append hF.1 hR.1, hR.2.1, fun w => ?_⟩
        rw [hR.2.2 w]
        simp only [List.map_reverse, count_reverse_eq]
        exact hF.2.2.2.2 w

theorem dec1Kbank_stat {U : List Wire} (reg : List Wire) (binW : Wire)
    (boutW : Option Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [binW] ++ optL boutW ++ pool))
    (hok : (dec1KbankCnt reg.length boutW.isSome pool.length).1 = true) :
    ProgStat U (dec1Kbank reg binW boutW pool).1
      (dec1KbankCnt reg.length boutW.isSome pool.length).2.1 ∧
    (dec1Kbank reg binW boutW pool).2.length =
      (dec1KbankCnt reg.length boutW.isSome pool.length).2.2 ∧
    ∀ w, (dec1Kbank reg binW boutW pool).2.count w = pool.count w :=
  dec1KbankAux_stat (reg.length + 1) reg binW boutW pool hctx hok

/-! ## Section 5d: `addFlagConstK`, `subFlagConstK`, `carryOutFlagConstK`, `subFlagC256`, `qprogTqCtrl` -/

def addFlagConstKAuxCnt (constVal : Nat) : Nat → Bool → Bool → Counts
  | 0, _, _ => Counts.zero
  | 1, hasCin, hasCout =>
      let bit := constVal % 2 == 1
      if !hasCout then
        ⟨0, 0, (if bit then 1 else 0) + (if hasCin then 1 else 0)⟩
      else
        match bit, hasCin with
        | true,  false => ⟨1, 0, 2⟩
        | true,  true  => ⟨1, 0, 6⟩
        | false, false => Counts.zero
        | false, true  => ⟨1, 0, 2⟩
  | n + 2, hasCin, hasCout =>
      let bit := constVal % 2 == 1
      let step : Counts :=
        match bit, hasCin with
        | true,  false => ⟨1, 1, 4⟩
        | true,  true  => ⟨1, 1, 10⟩
        | false, false => Counts.zero
        | false, true  => ⟨1, 1, 4⟩
      step.add (addFlagConstKAuxCnt (constVal / 2) (n + 1) true hasCout)

theorem addFlagConstKAux_stat {U : List Wire} (flag : Wire) (constVal : Nat)
    (B cs : List Wire) (cin cout : Option Wire)
    (hctx : CtxOK U ([flag] ++ B ++ cs ++ optL cin ++ optL cout))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (addFlagConstKAux flag constVal B cs cin cout)
      (addFlagConstKAuxCnt constVal B.length cin.isSome cout.isSome) := by
  induction B generalizing constVal cs cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hfU : flag ∈ U := hctx.sub flag (by simp)
    have hbU : b ∈ U := hctx.sub b (by simp)
    have hfb : flag ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases bs with
    | nil =>
      unfold addFlagConstKAux addFlagConstKAuxCnt
      cases cout with
      | none =>
        cases hbit : (constVal % 2 == 1)
        · cases cin with
          | none => exact (ProgStat.append (ProgStat.nil U) (ProgStat.nil U)).of_eq (by simp [hbit, Counts.add, Counts.zero])
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.nil U) (ProgStat.CX hciU hbU hcb)).of_eq (by simp [hbit, Counts.add, Counts.zero])
        · cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CX hfU hbU hfb) (ProgStat.nil U)).of_eq (by simp [hbit, Counts.add, Counts.zero])
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CX hfU hbU hfb) (ProgStat.CX hciU hbU hcb)).of_eq (by simp [hbit, Counts.add])
      | some co =>
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hfco : flag ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hbco : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
        cases hbit : (constVal % 2 == 1)
        · cases cin with
          | none => exact (ProgStat.nil U).of_eq (by simp [hbit])
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CCX hciU hbU hcoU hcb hcco hbco)
              (ProgStat.CX hciU hbU hcb)).of_eq (by simp [hbit, Counts.add])
        · cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CCX hfU hbU hcoU hfb hfco hbco)
              (ProgStat.CX hfU hbU hfb)).of_eq (by simp [hbit, Counts.add])
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcf : ci ≠ flag := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CX hciU hfU hcf)
              (ProgStat.append (ProgStat.CX hciU hbU hcb)
                (ProgStat.append (ProgStat.CCX hfU hbU hcoU hfb hfco hbco)
                  (ProgStat.append (ProgStat.CX hciU hcoU hcco)
                    (ProgStat.append (ProgStat.CX hciU hfU hcf)
                      (ProgStat.CX hfU hbU hfb)))))).of_eq (by simp [hbit, Counts.add])
    | cons b' bs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hfco : flag ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hbco : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U ([flag] ++ (b' :: bs') ++ cs' ++ optL (some co) ++ optL cout) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih (constVal / 2) cs' (some co) hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        unfold addFlagConstKAux
        cases hbit : (constVal % 2 == 1)
        · cases cin with
          | none =>
            simpa only [hbit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
              List.length_cons, addFlagConstKAuxCnt, Option.isSome_none, Option.isSome_some,
              Counts.zero_add] using hrec
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hfwd := ProgStat.CCX hciU hbU hcoU hcb hcco hbco
            have hbwd := ProgStat.append (ProgStat.measureX_CZ hcoU hciU hbU hcb) (ProgStat.CX hciU hbU hcb)
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, addFlagConstKAuxCnt, hbit, Option.isSome_some, Counts.add]
              congr 1 <;> (clear * -; omega))
        · cases cin with
          | none =>
            have hfwd := ProgStat.CCX hfU hbU hcoU hfb hfco hbco
            have hbwd := ProgStat.append (ProgStat.measureX_CZ hcoU hfU hbU hfb) (ProgStat.CX hfU hbU hfb)
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, addFlagConstKAuxCnt, hbit, Option.isSome_none,
                Option.isSome_some, Counts.add]
              congr 1 <;> (clear * -; omega))
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcf : ci ≠ flag := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hfwd : ProgStat U [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag] ⟨1, 0, 5⟩ :=
              (ProgStat.append (ProgStat.CX hciU hfU hcf)
                (ProgStat.append (ProgStat.CX hciU hbU hcb)
                  (ProgStat.append (ProgStat.CCX hfU hbU hcoU hfb hfco hbco)
                    (ProgStat.append (ProgStat.CX hciU hcoU hcco) (ProgStat.CX hciU hfU hcf))))).of_eq rfl
            have hbwd : ProgStat U [.CX ci co, .measureX co [] [.CZ flag b, .CZ ci b], .CX flag b] ⟨0, 1, 5⟩ :=
              (ProgStat.append (ProgStat.CX hciU hcoU hcco)
                (ProgStat.append (ProgStat.measureX_CZ2 hcoU hfU hbU hciU hfb hcb)
                  (ProgStat.CX hfU hbU hfb))).of_eq rfl
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, addFlagConstKAuxCnt, hbit, Option.isSome_some, Counts.add]
              congr 1 <;> (clear * -; omega))

def addFlagConstKCnt (constVal bLen : Nat) (hasCout : Bool) : Counts :=
  addFlagConstKAuxCnt constVal bLen false hasCout

def subFlagConstKCnt (constVal bLen : Nat) (hasCout : Bool) : Counts :=
  ((⟨0, 0, bLen⟩ : Counts).add (addFlagConstKCnt constVal bLen hasCout)).add ⟨0, 0, bLen⟩

theorem addFlagConstK_stat {U : List Wire} (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cout : Option Wire) (hctx : CtxOK U ([flag] ++ B ++ cs ++ optL cout))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (addFlagConstK flag constVal B cs cout)
      (addFlagConstKCnt constVal B.length cout.isSome) :=
  addFlagConstKAux_stat flag constVal B cs none cout
    (CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, optL_none, List.count_nil]; (clear * -; omega))) hc

theorem subFlagConstK_stat {U : List Wire} (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cout : Option Wire) (hctx : CtxOK U ([flag] ++ B ++ cs ++ optL cout))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (subFlagConstK flag constVal B cs cout)
      (subFlagConstKCnt constVal B.length cout.isSome) := by
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  unfold subFlagConstK subFlagConstKCnt
  exact ProgStat.append (ProgStat.append (notReg_stat B hB)
    (addFlagConstK_stat flag constVal B cs cout hctx hc)) (notReg_stat B hB)

def carryOutFlagConstKAuxCnt (constVal : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, hasCin =>
      match (constVal % 2 == 1), hasCin with
      | true,  false => ⟨1, 0, 1⟩
      | true,  true  => ⟨1, 0, 6⟩
      | false, false => Counts.zero
      | false, true  => ⟨1, 0, 1⟩
  | n + 2, hasCin =>
      let step : Counts :=
        match (constVal % 2 == 1), hasCin with
        | true,  false => ⟨1, 1, 3⟩
        | true,  true  => ⟨1, 1, 10⟩
        | false, false => Counts.zero
        | false, true  => ⟨1, 1, 3⟩
      step.add (carryOutFlagConstKAuxCnt (constVal / 2) (n + 1) true)

theorem carryOutFlagConstKAux_stat {U : List Wire} (flag : Wire) (constVal : Nat)
    (B cs : List Wire) (cin : Option Wire) (cout : Wire)
    (hctx : CtxOK U ([flag, cout] ++ B ++ cs ++ optL cin))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (carryOutFlagConstKAux flag constVal B cs cin cout)
      (carryOutFlagConstKAuxCnt constVal B.length cin.isSome) := by
  induction B generalizing constVal cs cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hfU : flag ∈ U := hctx.sub flag (by simp)
    have hbU : b ∈ U := hctx.sub b (by simp)
    have hcoU : cout ∈ U := hctx.sub cout (by simp)
    have hfb : flag ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hfco : flag ≠ cout := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    have hbco : b ≠ cout := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases bs with
    | nil =>
      unfold carryOutFlagConstKAux carryOutFlagConstKAuxCnt
      cases hbit : (constVal % 2 == 1)
      · cases cin with
        | none => exact (ProgStat.nil U).of_eq (by simp [hbit])
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hcco : ci ≠ cout := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          exact (ProgStat.CCX hciU hbU hcoU hcb hcco hbco).of_eq (by simp [hbit])
      · cases cin with
        | none => exact (ProgStat.CCX hfU hbU hcoU hfb hfco hbco).of_eq (by simp [hbit])
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcf : ci ≠ flag := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          have hcco : ci ≠ cout := CtxOK.ne_of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
          exact (ProgStat.append (ProgStat.CX hciU hfU hcf)
            (ProgStat.append (ProgStat.CX hciU hbU hcb)
              (ProgStat.append (ProgStat.CCX hfU hbU hcoU hfb hfco hbco)
                (ProgStat.append (ProgStat.CX hciU hcoU hcco)
                  (ProgStat.append (ProgStat.CX hciU hfU hcf)
                    (ProgStat.CX hciU hbU hcb)))))).of_eq (by simp [hbit, Counts.add])
    | cons b' bs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco'U : co ∈ U := hctx.sub co (by simp)
        have hfco' : flag ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hbco' : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U ([flag, cout] ++ (b' :: bs') ++ cs' ++ optL (some co)) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih (constVal / 2) cs' (some co) hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        unfold carryOutFlagConstKAux
        cases hbit : (constVal % 2 == 1)
        · cases cin with
          | none =>
            simpa only [hbit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
              List.length_cons, carryOutFlagConstKAuxCnt, Option.isSome_none, Option.isSome_some,
              Counts.zero_add] using hrec
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcco' : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            exact (ProgStat.append (ProgStat.CCX hciU hbU hco'U hcb hcco' hbco')
              (ProgStat.append hrec (ProgStat.measureX_CZ hco'U hciU hbU hcb))).of_eq (by
                simp only [List.length_cons, carryOutFlagConstKAuxCnt, hbit, Option.isSome_some, Counts.add]
                congr 1 <;> (clear * -; omega))
        · cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CCX hfU hbU hco'U hfb hfco' hbco')
              (ProgStat.append hrec (ProgStat.measureX_CZ hco'U hfU hbU hfb))).of_eq (by
                simp only [List.length_cons, carryOutFlagConstKAuxCnt, hbit, Option.isSome_none,
                  Option.isSome_some, Counts.add]
                congr 1 <;> (clear * -; omega))
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcf : ci ≠ flag := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hcco' : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
              simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * -; omega))
            have hfwd : ProgStat U [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b] ⟨1, 0, 6⟩ :=
              (ProgStat.append (ProgStat.CX hciU hfU hcf)
                (ProgStat.append (ProgStat.CX hciU hbU hcb)
                  (ProgStat.append (ProgStat.CCX hfU hbU hco'U hfb hfco' hbco')
                    (ProgStat.append (ProgStat.CX hciU hco'U hcco')
                      (ProgStat.append (ProgStat.CX hciU hfU hcf) (ProgStat.CX hciU hbU hcb)))))).of_eq rfl
            have hbwd := ProgStat.measureX_CZ3 hco'U hfU hbU hciU hfb hcf.symm hcb.symm
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, carryOutFlagConstKAuxCnt, hbit, Option.isSome_some, Counts.add]
              congr 1 <;> (clear * -; omega))

def carryOutFlagConstKCnt (constVal bLen : Nat) : Counts :=
  carryOutFlagConstKAuxCnt constVal bLen false

theorem carryOutFlagConstK_stat {U : List Wire} (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cout : Wire) (hctx : CtxOK U ([flag, cout] ++ B ++ cs)) (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (carryOutFlagConstK flag constVal B cs cout)
      (carryOutFlagConstKCnt constVal B.length) :=
  carryOutFlagConstKAux_stat flag constVal B cs none cout
    (CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, optL_none, List.count_nil]; (clear * -; omega))) hc

def bank22Wires (bks : List Bank22) : List Wire :=
  bks.flatMap (fun bk => if bk.isMid then [bk.kb] else [])

def Bank22RevInv (ext : List Wire) : List Bank22 → Prop
  | [] => True
  | bk :: bks =>
      (∀ w, ([bk.bin, bk.kb] : List Wire).count w ≤ (ext ++ bank22Wires (bk :: bks)).count w) ∧
      Bank22RevInv ext bks

theorem bank22Wires_cons (bk : Bank22) (bks : List Bank22) :
    bank22Wires (bk :: bks) = (if bk.isMid then [bk.kb] else []) ++ bank22Wires bks := rfl

theorem bank22Wires_append (l1 l2 : List Bank22) :
    bank22Wires (l1 ++ l2) = bank22Wires l1 ++ bank22Wires l2 := List.flatMap_append

theorem bank22Wires_reverse_count (l : List Bank22) (w : Wire) :
    (bank22Wires l.reverse).count w = (bank22Wires l).count w := by
  induction l with
  | nil => rfl
  | cons bk bks ih =>
    rw [List.reverse_cons, bank22Wires_append, bank22Wires_cons, List.count_append,
      List.count_append, ih, bank22Wires_cons, List.count_append]
    simp only [bank22Wires, List.flatMap_nil, List.count_nil]; (clear * -; omega)

theorem Bank22RevInv_mono {e1 e2 : List Wire} {bks : List Bank22}
    (h : Bank22RevInv e1 bks) (hle : ∀ w, e1.count w ≤ e2.count w) : Bank22RevInv e2 bks := by
  induction bks with
  | nil => trivial
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h.2⟩
    have h1 := h.1 w; have h2 := hle w; simp only [List.count_append] at h1 ⊢; (clear * - h1 h2; omega)

theorem Bank22RevInv_append {ext : List Wire} {l1 l2 : List Bank22}
    (h1 : Bank22RevInv (ext ++ bank22Wires l2) l1) (h2 : Bank22RevInv ext l2) :
    Bank22RevInv ext (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h1.2⟩
    have hb := h1.1 w
    change ([bk.bin, bk.kb] : List Wire).count w ≤ (ext ++ bank22Wires (bk :: (rest ++ l2))).count w
    rw [bank22Wires_cons, bank22Wires_append]
    rw [bank22Wires_cons] at hb
    simp only [List.count_append] at hb ⊢; (clear * - hb; omega)

def banks22FwdLoopCnt : Nat → Nat → Nat → Bool × Counts × List (Nat × Nat × Bool) × Nat
  | 0, pos, av => (decide (pos ≥ 32), Counts.zero, [], av)
  | fuel + 1, pos, av =>
      if pos ≥ 32 then (true, Counts.zero, [], av)
      else
        let rem := 32 - pos
        if rem - 1 ≤ av then
          (true, dec1BankFwdAuxCnt rem true, [(pos, rem, false)], av)
        else
          if av = 0 then (false, Counts.zero, [], 0)
          else
            let bsz := av
            let c1 := dec1BankFwdAuxCnt bsz true
            let (ok2, c2, bs, av') := banks22FwdLoopCnt fuel (pos + bsz) (av - 1)
            (ok2, c1.add c2, (pos, bsz, true) :: bs, av')

theorem banks22FwdLoop_stat {U : List Wire} (fuel : Nat) (B : List Wire) (pos : Nat)
    (curB bw32 : Wire) (pool : Pool)
    (hctx : CtxOK U (B ++ [curB, bw32] ++ pool)) (hBlen : 32 ≤ B.length)
    (hok : (banks22FwdLoopCnt fuel pos pool.length).1 = true) :
    ProgStat U (banks22FwdLoop fuel B pos curB bw32 pool).1
      (banks22FwdLoopCnt fuel pos pool.length).2.1 ∧
    (banks22FwdLoop fuel B pos curB bw32 pool).2.1.map (fun b => (b.pos, b.bsz, b.isMid)) =
      (banks22FwdLoopCnt fuel pos pool.length).2.2.1 ∧
    (banks22FwdLoop fuel B pos curB bw32 pool).2.2.length =
      (banks22FwdLoopCnt fuel pos pool.length).2.2.2 ∧
    Bank22RevInv [curB, bw32] (banks22FwdLoop fuel B pos curB bw32 pool).2.1.reverse ∧
    ∀ w, (bank22Wires (banks22FwdLoop fuel B pos curB bw32 pool).2.1).count w +
      (banks22FwdLoop fuel B pos curB bw32 pool).2.2.count w = pool.count w := by
  induction fuel generalizing pos curB pool with
  | zero => exact ⟨ProgStat.nil U, rfl, rfl, trivial, fun w => by simp [banks22FwdLoop, bank22Wires]⟩
  | succ f ih =>
    unfold banks22FwdLoopCnt at hok ⊢
    unfold banks22FwdLoop
    by_cases hge : pos ≥ 32
    · simp only [hge, ↓reduceIte]
      exact ⟨ProgStat.nil U, rfl, trivial, trivial, fun w => by simp [bank22Wires]⟩
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hrem : 32 - pos - 1 ≤ pool.length
      · simp only [hrem, ↓reduceIte]
        have hctxF : CtxOK U (slice B pos 32 ++ [curB] ++ optL (some bw32) ++ pool) :=
          CtxOK.of_count_le hctx (fun w => by
            have hz13 := count_slice_le B pos 32 w
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * - hz13; omega))
        have hSlen : (slice B pos 32).length = 32 - pos := slice_length_of_le B pos 32 hBlen
        have hF := dec1BankFwd_stat (slice B pos 32) curB (some bw32) pool hctxF (by rw [hSlen]; exact hrem)
        rw [hSlen] at hF
        refine ⟨hF.1, rfl, hF.2.1, ?_, fun w => by simp [bank22Wires, hF.2.2 w]⟩
        refine ⟨fun w => by simp [bank22Wires], trivial⟩
      · simp only [hrem, ↓reduceIte] at hok ⊢
        have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
        simp only [hav, ↓reduceIte] at hok ⊢
        set bsz := pool.length
        have ha1 := alloc1_spec pool (by (clear * - hav; omega))
        set kb := (alloc1 pool).1; set p1 := (alloc1 pool).2
        have hctxF : CtxOK U (slice B pos (pos + bsz) ++ [curB] ++ optL (some kb) ++ p1) :=
          CtxOK.of_count_le hctx (fun w => by
            have h1 := count_slice_le B pos (pos + bsz) w; have h2 := ha1.2 w
            simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h1 h2; omega))
        have hSlen : (slice B pos (pos + bsz)).length = bsz := by rw [slice_length]; (clear * - hBlen hrem; omega)
        have hF := dec1BankFwd_stat (slice B pos (pos + bsz)) curB (some kb) p1 hctxF
          (by rw [hSlen, ha1.1])
        rw [hSlen] at hF
        set p2 := (dec1BankFwd (slice B pos (pos + bsz)) curB (some kb) p1).2
        have hp2len : p2.length = bsz - 1 := by rw [hF.2.1, ha1.1]
        have hp2cnt : ∀ w, [kb].count w + p2.count w = pool.count w := fun w => by
          rw [hF.2.2 w, ha1.2 w]
        have hctxRec : CtxOK U (B ++ [kb, bw32] ++ p2) := CtxOK.of_count_le hctx (fun w => by
          have := hp2cnt w; simp only [List.count_append, count_cons_eq, List.count_nil] at this ⊢; omega)
        have hrec := ih (pos + bsz) kb p2 hctxRec (by rw [hp2len]; exact hok)
        rw [hp2len] at hrec
        refine ⟨ProgStat.append hF.1 hrec.1, by simp only [List.map_cons, hrec.2.1], hrec.2.2.1, ?_, fun w => ?_⟩
        · rw [List.reverse_cons]
          apply Bank22RevInv_append
          · refine Bank22RevInv_mono hrec.2.2.2.1 (fun w => by
              simp only [bank22Wires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil,
                List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
          · refine ⟨fun w => by
              simp only [bank22Wires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil,
                List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega), trivial⟩
        · rw [bank22Wires_cons, List.count_append]
          simp only [↓reduceIte]
          have h1 := hp2cnt w; have h2 := hrec.2.2.2.2 w
          change (bank22Wires (banks22FwdLoop f B (pos + bsz) kb bw32 p2).2.1).count w +
            (banks22FwdLoop f B (pos + bsz) kb bw32 p2).2.2.count w = p2.count w at h2
          change [kb].count w + (bank22Wires (banks22FwdLoop f B (pos + bsz) kb bw32 p2).2.1).count w +
            (banks22FwdLoop f B (pos + bsz) kb bw32 p2).2.2.count w = pool.count w
          (clear * - h1 h2; omega)

def banks22RevLoopCnt (bLen : Nat) : List (Nat × Nat × Bool) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz, isMid) :: bks, av =>
      let ok1 := decide (bsz - 1 ≤ av ∧ pos + bsz ≤ bLen)
      let c1 := uncompDec1BoutAuxCnt bsz
      let av' := if isMid then av + 1 else av
      let (ok2, c2, avFin) := banks22RevLoopCnt bLen bks av'
      (ok1 && ok2, c1.add c2, avFin)

theorem banks22RevLoop_stat {U : List Wire} (B ext : List Wire) (bks : List Bank22) (pool : Pool)
    (hctx : CtxOK U (B ++ ext ++ bank22Wires bks ++ pool))
    (hinv : Bank22RevInv ext bks)
    (hok : (banks22RevLoopCnt B.length (bks.map (fun b => (b.pos, b.bsz, b.isMid))) pool.length).1 = true) :
    ProgStat U (banks22RevLoop B bks pool).1
      (banks22RevLoopCnt B.length (bks.map (fun b => (b.pos, b.bsz, b.isMid))) pool.length).2.1 ∧
    (banks22RevLoop B bks pool).2.length =
      (banks22RevLoopCnt B.length (bks.map (fun b => (b.pos, b.bsz, b.isMid))) pool.length).2.2 ∧
    ∀ w, (banks22RevLoop B bks pool).2.count w = (bank22Wires bks).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [banks22RevLoop, banks22RevLoopCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp [bank22Wires]⟩
  | cons bk rest ih =>
    unfold banks22RevLoopCnt at hok ⊢
    unfold banks22RevLoop
    simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨hbsz, hbound⟩, hokRest⟩ := hok
    have hctxU : CtxOK U (slice B bk.pos (bk.pos + bk.bsz) ++ [bk.bin, bk.kb] ++ pool) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B bk.pos (bk.pos + bk.bsz) w; have h2 := hinv.1 w
        simp only [List.count_append] at h2 ⊢; (clear * - h1 h2; omega))
    have hSlen : (slice B bk.pos (bk.pos + bk.bsz)).length = bk.bsz := by rw [slice_length]; (clear * - hbound; omega)
    have hU := uncompDec1Bout_stat (slice B bk.pos (bk.pos + bk.bsz)) bk.bin bk.kb pool hctxU
      (by rw [hSlen]; exact hbsz)
    rw [hSlen] at hU
    set p1 := (uncompDec1Bout (slice B bk.pos (bk.pos + bk.bsz)) bk.bin bk.kb pool).2
    set p2 : Pool := if bk.isMid then release1 bk.kb p1 else p1
    have hp2 : p2.length = (if bk.isMid then pool.length + 1 else pool.length) ∧
        ∀ w, p2.count w = (if bk.isMid then [bk.kb] else []).count w + pool.count w := by
      cases hm : bk.isMid
      · simp [p2, hm, hU.2.1, hU.2.2]
      · simp only [p2, hm, ↓reduceIte]
        have hr1 := release1_spec bk.kb p1
        exact ⟨by rw [hr1.1, hU.2.1], fun w => by rw [hr1.2 w, hU.2.2 w]⟩
    have hctxRec : CtxOK U (B ++ ext ++ bank22Wires rest ++ p2) := CtxOK.of_count_le hctx (fun w => by
      have hz14 := hp2.2 w; rw [bank22Wires_cons] at *; simp only [List.count_append] at *; (clear * - hz14; omega))
    have hrec := ih p2 hctxRec hinv.2 (by rw [hp2.1]; exact hokRest)
    rw [hp2.1] at hrec
    refine ⟨ProgStat.append hU.1 hrec.1, hrec.2.1, fun w => ?_⟩
    rw [hrec.2.2 w, hp2.2 w, bank22Wires_cons, List.count_append]; (clear * -; omega)

def subFlagC256Cnt (av : Nat) : Bool × Counts × Nat :=
  if av < 13 then (false, Counts.zero, 0)
  else
    let av1 := av - 3
    let c1 := subFlagConstKCnt 977 11 true
    let (ok2, c2, bks22, av4) := banks22FwdLoopCnt 21 11 av1
    let c3 : Counts := ⟨1, 0, 7⟩
    let (ok4, c4, av6) := dec1KbankCnt 223 false av4
    let c5 : Counts := ⟨0, 1, 4⟩
    let (ok6, c6, av8) := banks22RevLoopCnt 256 bks22.reverse av6
    let ok7 := decide (10 ≤ av8)
    let c7 := carryOutFlagConstKCnt 977 11
    (ok2 && ok4 && ok6 && ok7, (((((c1.add c2).add c3).add c4).add c5).add c6).add c7, av8 + 3)

section
attribute [local irreducible]
  dec1KbankCnt andChainKbankCnt andChainKbankUnblocksCnt andChainKbankRevCnt
  banks22FwdLoopCnt banks22RevLoopCnt addFlagConstKCnt subFlagConstKCnt carryOutFlagConstKCnt
  addKBCCnt subKBCCnt addKBCRevCnt subKBCRevCnt addGidneyCnt subGidneyCnt
  cuccaroAddCtrlCnt cuccaroLtCtrlCnt

theorem subFlagC256_stat {U : List Wire} (flag : Wire) (B : List Wire) (pool : Pool)
    (hctx : CtxOK U ([flag] ++ B ++ pool)) (hBlen : B.length = 256)
    (hok : (subFlagC256Cnt pool.length).1 = true) :
    ProgStat U (subFlagC256 flag B pool).1 (subFlagC256Cnt pool.length).2.1 ∧
    (subFlagC256 flag B pool).2.length = pool.length ∧
    ∀ w, (subFlagC256 flag B pool).2.count w = pool.count w := by
  unfold subFlagC256Cnt at hok ⊢
  unfold subFlagC256
  have hav13 : ¬ pool.length < 13 := by intro h; simp [h] at hok
  simp only [hav13, ↓reduceIte] at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hok2, hok4⟩, hok6⟩, hok7⟩ := hok
  have ha3 := alloc3_spec pool (by (clear * - hav13; omega))
  set bw10 := (alloc3 pool).1; set bw32 := (alloc3 pool).2.1
  set bw33 := (alloc3 pool).2.2.1; set p1 := (alloc3 pool).2.2.2
  have ha10 := alloc_spec 10 p1 (by rw [ha3.1]; (clear * - hav13; omega))
  set cs10 := (alloc 10 p1).1; set p2 := (alloc 10 p1).2
  have hrel3 := release_spec cs10 p2
  set p3 := release cs10 p2
  have hp3len : p3.length = pool.length - 3 := by rw [hrel3.1, ha10.1, ha10.2.1, ha3.1]; (clear * - hav13; omega)
  have hp3cnt : ∀ w, [bw10].count w + [bw32].count w + [bw33].count w + p3.count w = pool.count w :=
    fun w => by have h1 := ha3.2 w; have h2 := ha10.2.2 w; rw [hrel3.2 w]; (clear * - h1 h2; omega)
  -- Step 1: subFlagConstK on the low 11 bits
  have hS011 : (slice B 0 11).length = 11 := slice_length_of_le B 0 11 (by (clear * - hBlen; omega))
  have hctx1 : CtxOK U ([flag] ++ slice B 0 11 ++ cs10 ++ optL (some bw10)) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := count_slice_le B 0 11 w; have h2 := ha3.2 w; have h3 := ha10.2.2 w
      simp only [List.count_append, optL_some]; (clear * - h1 h2 h3; omega))
  have hSt1 := subFlagConstK_stat flag 977 (slice B 0 11) cs10 (some bw10) hctx1 (by (clear * - hS011 ha10; omega))
  rw [hS011] at hSt1
  -- Step 2: banks22FwdLoop over bits 11..32
  have hctx2 : CtxOK U (B ++ [bw10, bw32] ++ p3) := CtxOK.of_count_le hctx (fun w => by
    have := hp3cnt w; simp only [List.count_append, count_cons_eq, List.count_nil] at this ⊢; omega)
  have hSt2 := banks22FwdLoop_stat 21 B 11 bw10 bw32 p3 hctx2 (by (clear * - hBlen; omega)) (by rw [hp3len]; exact hok2)
  rw [hp3len] at hSt2
  set banks22 := (banks22FwdLoop 21 B 11 bw10 bw32 p3).2.1
  set p4 := (banks22FwdLoop 21 B 11 bw10 bw32 p3).2.2
  have hp4cnt : ∀ w, [bw10].count w + [bw32].count w + [bw33].count w +
      (bank22Wires banks22).count w + p4.count w = pool.count w := fun w => by
    have h1 := hp3cnt w; have h2 := hSt2.2.2.2.2 w; (clear * - h1 h2; omega)
  -- Steps 3 & 5
  set b32 := (B.drop 32).headD 0
  have hctx3 : CtxOK U [flag, b32, bw32, bw33] := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_drop_headD_split (l := B) (k := 32) (by (clear * - hBlen; omega)) w
    change (B.take 32).count w + [b32].count w + (B.drop 33).count w = B.count w at h1
    have h2 := hp3cnt w
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2; omega))
  have hfU : flag ∈ U := hctx3.sub flag (by simp)
  have hb32U : b32 ∈ U := hctx3.sub b32 (by simp)
  have hbw32U : bw32 ∈ U := hctx3.sub bw32 (by simp)
  have hbw33U : bw33 ∈ U := hctx3.sub bw33 (by simp)
  have h32f : bw32 ≠ flag := CtxOK.ne_of_count_le hctx3 (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hfb32 : flag ≠ b32 := CtxOK.ne_of_count_le hctx3 (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hf33 : flag ≠ bw33 := CtxOK.ne_of_count_le hctx3 (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hb3233 : b32 ≠ bw33 := CtxOK.ne_of_count_le hctx3 (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have h3233 : bw32 ≠ bw33 := CtxOK.ne_of_count_le hctx3 (fun w => by simp only [count_cons_eq, List.count_nil]; (clear * -; omega))
  have hSt3 : ProgStat U [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag] ⟨1, 0, 7⟩ :=
    (ProgStat.append (ProgStat.CX hbw32U hfU h32f)
      (ProgStat.append (ProgStat.X hb32U)
        (ProgStat.append (ProgStat.CCX hfU hb32U hbw33U hfb32 hf33 hb3233)
          (ProgStat.append (ProgStat.X hb32U)
            (ProgStat.append (ProgStat.CX hbw32U hbw33U h3233)
              (ProgStat.append (ProgStat.CX hfU hb32U hfb32)
                (ProgStat.CX hbw32U hfU h32f))))))).of_eq rfl
  have hSt5 : ProgStat U [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]] ⟨0, 1, 4⟩ :=
    ProgStat.measureX hbw33U (by simp [correctionWires])
      (by intro w hw; simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp) (by simp [T4Challenge.correctionValid, hfb32, CtxOK.ne_of_count_le hctx3 (a := bw32) (b := b32) (fun w => by simp [count_cons_eq]; try omega)])
  have hS33 : (slice B 33 256).length = 223 := slice_length_of_le B 33 256 (by (clear * - hBlen; omega))
  -- Step 4: dec1Kbank on the top 223 bits
  have hctx4 : CtxOK U (slice B 33 256 ++ [bw33] ++ optL none ++ p4) := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_slice_le B 33 256 w; have h2 := hp4cnt w
    simp only [List.count_append, optL_none, List.count_nil]; (clear * - h1 h2; omega))
  have hSt4 := dec1Kbank_stat (slice B 33 256) bw33 none p4 hctx4
    (by rw [hS33, hSt2.2.2.1]; exact hok4)
  simp only [hS33, hSt2.2.2.1, Option.isSome_none] at hSt4
  set p6 := (dec1Kbank (slice B 33 256) bw33 none p4).2
  -- Step 6: banks22RevLoop
  have hctx6 : CtxOK U (B ++ [bw10, bw32] ++ bank22Wires banks22.reverse ++ p6) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hp4cnt w; have h2 := hSt4.2.2 w
      have hrev := bank22Wires_reverse_count banks22 w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1 h2 hrev; omega))
  have hmap6 : banks22.reverse.map (fun b => (b.pos, b.bsz, b.isMid)) =
      (banks22.map (fun b => (b.pos, b.bsz, b.isMid))).reverse := List.map_reverse
  have hSt6 := banks22RevLoop_stat B [bw10, bw32] banks22.reverse p6 hctx6 hSt2.2.2.2.1
    (by rw [hBlen, hmap6, hSt2.2.1, hSt4.2.1]; exact hok6)
  rw [hBlen, hmap6, hSt2.2.1, hSt4.2.1] at hSt6
  set p8 := (banks22RevLoop B banks22.reverse p6).2
  have hp8cnt : ∀ w, [bw10].count w + [bw32].count w + [bw33].count w + p8.count w = pool.count w :=
    fun w => by
      have h1 := hp4cnt w; have h2 := hSt4.2.2 w; have h3 := hSt6.2.2 w
      have hrev := bank22Wires_reverse_count banks22 w; (clear * - h1 h2 h3 hrev; omega)
  -- Step 7: carryOutFlagConstK clears bw10
  have ha10d := alloc_spec 10 p8 (by rw [hSt6.2.1]; exact hok7)
  have hrel10 := release_spec (alloc 10 p8).1 (alloc 10 p8).2
  have hrel11 := release_spec [bw33, bw32, bw10] (release (alloc 10 p8).1 (alloc 10 p8).2)
  have hctx7 : CtxOK U ([flag, bw10] ++ slice B 0 11 ++ (alloc 10 p8).1) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := count_slice_le B 0 11 w; have h2 := hp8cnt w; have h3 := ha10d.2.2 w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h1 h2 h3; omega))
  have hSt7 := carryOutFlagConstK_stat flag 977 (slice B 0 11) (alloc 10 p8).1 bw10 hctx7 (by (clear * - hS011 ha10d; omega))
  rw [hS011] at hSt7
  have hFinCnt : ∀ w, (release [bw33, bw32, bw10] (release (alloc 10 p8).1 (alloc 10 p8).2)).count w =
      pool.count w := fun w => by
    rw [hrel11.2 w, hrel10.2 w, ha10d.2.2 w]
    have := hp8cnt w; simp only [count_cons_eq, List.count_nil] at this ⊢; omega
  exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
    (ProgStat.append hSt1 hSt2.1) hSt3) hSt4.1) hSt5) hSt6.1) hSt7,
    (List.perm_iff_count.mpr hFinCnt).length_eq, hFinCnt⟩

end

section Mod4Stat
local infixl:65 " +ᶜ " => Counts.add
local infixl:65 " ++ˢ " => ProgStat.append

def gidneyAddCtrlTopCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨3, 1, 16⟩
  | n + 2 => (⟨2, 1, 15⟩ : Counts).add (gidneyAddCtrlTopCnt (n + 1))

def gidneyLtCtrlTopCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨2, 1, 11⟩
  | n + 2 => (⟨1, 1, 10⟩ : Counts).add (gidneyLtCtrlTopCnt (n + 1))

def cuccaroAddCtrlHybridCnt : Nat → Nat → Counts
  | 0, _ => Counts.zero
  | n + 1, k =>
      if n + 1 ≤ k then gidneyAddCtrlTopCnt (n + 1)
      else (⟨3, 0, 7⟩ : Counts).add (cuccaroAddCtrlHybridCnt n k)

def cuccaroLtCtrlHybridAuxCnt : Nat → Nat → Counts
  | 0, _ => Counts.zero
  | n + 1, k =>
      if n + 1 ≤ k then gidneyLtCtrlTopCnt (n + 1)
      else (⟨2, 0, 6⟩ : Counts).add (cuccaroLtCtrlHybridAuxCnt n k)

def cuccaroLtCtrlHybridCnt (n k : Nat) : Counts :=
  ((⟨0, 0, n⟩ : Counts).add (cuccaroLtCtrlHybridAuxCnt n k)).add ⟨0, 0, n⟩

def cuccaroAddCtrlHybrid0Cnt : Nat → Nat → Counts
  | 0, _ => Counts.zero
  | n + 1, k => (((⟨1, 0, 1⟩ : Counts).add (cuccaroAddCtrlHybridCnt n k)).add ⟨0, 1, 2⟩).add ⟨1, 0, 1⟩

def cuccaroLtCtrlHybrid0Cnt : Nat → Nat → Counts
  | 0, _ => Counts.zero
  | n + 1, k => ((((⟨0, 0, n + 1⟩ : Counts).add ⟨1, 0, 1⟩).add (cuccaroLtCtrlHybridAuxCnt n k)).add ⟨0, 1, 2⟩).add
      ⟨0, 0, n + 1⟩

def qprogTqCtrlCnt (av : Nat) : Bool × Counts × Nat :=
  if av < 2 then (false, Counts.zero, 0)
  else
    let cA := (⟨0, 0, 256⟩ : Counts).add (cuccaroAddCtrlHybrid0Cnt 256 (av - 2))
    let cB : Counts := ⟨0, 0, 1⟩
    let (okC, cC, _) := subFlagC256Cnt (av - 1)
    let cD : Counts := ⟨0, 0, 1⟩
    let cE := cuccaroLtCtrlHybrid0Cnt 256 (av - 2)
    (okC, (((cA.add cB).add cC).add cD).add cE, av)


/-! ## ProgStat Proofs for Mod 4 -/

private theorem fwdMaj_stat {U : List Wire} (a b cin co : Wire)
    (hctx : CtxOK U [cin, a, b, co]) :
    ProgStat U [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ⟨1, 0, 6⟩ := by
  have hcU := hctx.sub cin (by simp)
  have haU := hctx.sub a (by simp)
  have hbU := hctx.sub b (by simp)
  have hoU := hctx.sub co (by simp)
  have hca : cin ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hcb : cin ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hco : cin ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hao : a ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hbo : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  exact (ProgStat.CX hcU haU hca ++ˢ ProgStat.CX hcU hbU hcb ++ˢ
    ProgStat.CCX haU hbU hoU hab hao hbo ++ˢ ProgStat.CX hcU hoU hco ++ˢ
    ProgStat.CX hcU haU hca ++ˢ ProgStat.CX hcU hbU hcb).of_eq rfl

private theorem updCtrl_stat {U : List Wire} (G a b cin : Wire)
    (hctx : CtxOK U [G, cin, a, b]) :
    ProgStat U [.CX a cin, .CCX G cin b, .CX a cin] ⟨1, 0, 3⟩ := by
  have hGU := hctx.sub G (by simp)
  have hcU := hctx.sub cin (by simp)
  have haU := hctx.sub a (by simp)
  have hbU := hctx.sub b (by simp)
  have hac : a ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hGc : G ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hGb : G ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hcb : cin ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  exact (ProgStat.CX haU hcU hac ++ˢ ProgStat.CCX hGU hcU hbU hGc hGb hcb ++ˢ
    ProgStat.CX haU hcU hac).of_eq rfl

private theorem measureX_ctrlMaj_stat {U : List Wire} (G a b cin co : Wire)
    (hctx : CtxOK U [G, cin, a, b, co]) :
    ProgStat U [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] ⟨0, 1, 6⟩ := by
  have hGU := hctx.sub G (by simp)
  have hcU := hctx.sub cin (by simp)
  have haU := hctx.sub a (by simp)
  have hbU := hctx.sub b (by simp)
  have hoU := hctx.sub co (by simp)
  have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hac : a ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hbc : b ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hGa : G ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hGc : G ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  exact ProgStat.measureX hoU (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hac, hbc, hGa, hGc])

private theorem measureX_maj_stat {U : List Wire} (a b cin co : Wire)
    (hctx : CtxOK U [cin, a, b, co]) :
    ProgStat U [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] ⟨0, 1, 4⟩ := by
  have hcU := hctx.sub cin (by simp)
  have haU := hctx.sub a (by simp)
  have hbU := hctx.sub b (by simp)
  have hoU := hctx.sub co (by simp)
  have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hac : a ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  have hbc : b ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  exact ProgStat.measureX hoU (by simp [correctionWires])
    (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) (by simp [T4Challenge.correctionValid, hab, hac, hbc])

theorem gidneyAddCtrlTop_stat {U : List Wire} (G : Wire) (A B cs : List Wire) (cin high : Wire)
    (hctx : CtxOK U ([G, cin, high] ++ A ++ B ++ cs))
    (hlen : A.length = B.length) (hcs : B.length ≤ cs.length) :
    ProgStat U (gidneyAddCtrlTop G A B cs cin high) (gidneyAddCtrlTopCnt B.length) := by
  induction B generalizing A cs cin with
  | nil => cases A <;> (try simp [gidneyAddCtrlTop, gidneyAddCtrlTopCnt, gidneyLtCtrlTop, gidneyLtCtrlTopCnt, cuccaroAddCtrlHybrid, cuccaroAddCtrlHybridCnt, cuccaroLtCtrlHybridAux, cuccaroLtCtrlHybridAuxCnt]; exact ProgStat.nil U)
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hlen' : as.length = bs.length := by simpa using hlen
        have hFwd := fwdMaj_stat a b cin co (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hUpd := updCtrl_stat G a b cin (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hMx := measureX_ctrlMaj_stat G a b cin co (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at hlen'
          | nil =>
            have hGU := hctx.sub G (by simp)
            have hoU := hctx.sub co (by simp)
            have hhU := hctx.sub high (by simp)
            have hGo : G ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
            have hGh : G ≠ high := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
            have hoh : co ≠ high := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
            have hCCX := ProgStat.CCX hGU hoU hhU hGo hGh hoh
            have htot : ProgStat U
                ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                 [.CCX G co high] ++
                 [.CX a cin, .CCX G cin b, .CX a cin] ++
                 [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]])
                (gidneyAddCtrlTopCnt 1) :=
              (hFwd ++ˢ hCCX ++ˢ hUpd ++ˢ hMx).of_eq rfl
            simpa [gidneyAddCtrlTop, List.append_assoc] using htot
        | cons b' bs' =>
          cases as with
          | nil => simp at hlen'
          | cons a' as' =>
            have hrec := ih (a' :: as') cs' co
              (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) hlen' (by simpa using hcs)
            have htot : ProgStat U
                ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                 gidneyAddCtrlTop G (a' :: as') (b' :: bs') cs' co high ++
                 ([.CX a cin, .CCX G cin b, .CX a cin] ++
                  [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]]))
                (gidneyAddCtrlTopCnt (b :: b' :: bs').length) :=
              (hFwd ++ˢ hrec ++ˢ (hUpd ++ˢ hMx)).of_eq (by
                simp only [List.length_cons, gidneyAddCtrlTopCnt, Counts.add]
                cases gidneyAddCtrlTopCnt (bs'.length + 1) with | mk tc mc sl => congr 1 <;> omega)
            simpa [gidneyAddCtrlTop, List.append_assoc] using htot

theorem gidneyLtCtrlTop_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A ++ cs))
    (hlen : B.length = A.length) (hcs : B.length ≤ cs.length) :
    ProgStat U (gidneyLtCtrlTop G B A cs cin target) (gidneyLtCtrlTopCnt B.length) := by
  induction B generalizing A cs cin with
  | nil => cases A <;> (try simp [gidneyAddCtrlTop, gidneyAddCtrlTopCnt, gidneyLtCtrlTop, gidneyLtCtrlTopCnt, cuccaroAddCtrlHybrid, cuccaroAddCtrlHybridCnt, cuccaroLtCtrlHybridAux, cuccaroLtCtrlHybridAuxCnt]; exact ProgStat.nil U)
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hlen' : bs.length = as.length := by simpa using hlen
        have hFwd := fwdMaj_stat a b cin co (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hMx := measureX_maj_stat a b cin co (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at hlen'
          | nil =>
            have hGU := hctx.sub G (by simp)
            have hoU := hctx.sub co (by simp)
            have htU := hctx.sub target (by simp)
            have hGo : G ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
            have hGt : G ≠ target := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
            have hot : co ≠ target := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
            have hCCX := ProgStat.CCX hGU hoU htU hGo hGt hot
            have htot : ProgStat U
                ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                 [.CCX G co target] ++
                 [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]])
                (gidneyLtCtrlTopCnt 1) :=
              (hFwd ++ˢ hCCX ++ˢ hMx).of_eq rfl
            simpa [gidneyLtCtrlTop, List.append_assoc] using htot
        | cons b' bs' =>
          cases as with
          | nil => simp at hlen'
          | cons a' as' =>
            have hrec := ih (a' :: as') cs' co
              (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) hlen' (by simpa using hcs)
            have htot : ProgStat U
                ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                 gidneyLtCtrlTop G (b' :: bs') (a' :: as') cs' co target ++
                 [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]])
                (gidneyLtCtrlTopCnt (b :: b' :: bs').length) :=
              (hFwd ++ˢ hrec ++ˢ hMx).of_eq (by
                simp only [List.length_cons, gidneyLtCtrlTopCnt, Counts.add]
                cases gidneyLtCtrlTopCnt (bs'.length + 1) with | mk tc mc sl => congr 1 <;> omega)
            simpa [gidneyLtCtrlTop, List.append_assoc] using htot

theorem cuccaroAddCtrlHybrid_stat {U : List Wire} (G : Wire) (A B cs : List Wire) (cin high : Wire)
    (hctx : CtxOK U ([G, cin, high] ++ A ++ B ++ cs)) (hlen : A.length = B.length) :
    ProgStat U (cuccaroAddCtrlHybrid G A B cs cin high) (cuccaroAddCtrlHybridCnt A.length cs.length) := by
  induction A generalizing B cin with
  | nil => cases B <;> (try simp [cuccaroAddCtrlHybrid, cuccaroAddCtrlHybridCnt]; exact ProgStat.nil U)
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      unfold cuccaroAddCtrlHybrid cuccaroAddCtrlHybridCnt
      by_cases hle : (a :: as).length ≤ cs.length
      · have hle' : as.length + 1 ≤ cs.length := by simpa using hle
        simp only [hle, hle', ↓reduceIte, List.length_cons]
        have h := gidneyAddCtrlTop_stat G (a :: as) (b :: bs) cs cin high hctx hlen (by omega)
        rwa [← hlen] at h
      · have hle' : ¬ (as.length + 1 ≤ cs.length) := by simpa using hle
        simp only [hle, hle', ↓reduceIte, List.length_cons]
        have hMaj := cuccaroMaj_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hUma := cuccaroGUma_stat G cin b a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hrec := ih bs a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) (by simpa using hlen)
        exact ((hMaj ++ˢ hrec) ++ˢ hUma).of_eq (by simp [Counts.add]; omega)

theorem cuccaroLtCtrlHybrid_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A ++ cs)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrlHybrid G B A cs cin target) (cuccaroLtCtrlHybridCnt B.length cs.length) := by
  have hAux : ProgStat U (cuccaroLtCtrlHybridAux G B A cs cin target) (cuccaroLtCtrlHybridAuxCnt B.length cs.length) := by
    induction B generalizing A cin with
    | nil => cases A <;> (try simp [gidneyAddCtrlTop, gidneyAddCtrlTopCnt, gidneyLtCtrlTop, gidneyLtCtrlTopCnt, cuccaroAddCtrlHybrid, cuccaroAddCtrlHybridCnt, cuccaroLtCtrlHybridAux, cuccaroLtCtrlHybridAuxCnt]; exact ProgStat.nil U)
    | cons b bs ih =>
      cases A with
      | nil => simp at hlen
      | cons a as =>
        unfold cuccaroLtCtrlHybridAux cuccaroLtCtrlHybridAuxCnt
        by_cases hle : (b :: bs).length ≤ cs.length
        · have hle' : bs.length + 1 ≤ cs.length := by simpa using hle
          simp only [hle, hle', ↓reduceIte, List.length_cons]
          exact gidneyLtCtrlTop_stat G (b :: bs) (a :: as) cs cin target hctx hlen hle
        · have hle' : ¬ (bs.length + 1 ≤ cs.length) := by simpa using hle
          simp only [hle, hle', ↓reduceIte, List.length_cons]
          have hMaj := cuccaroMaj_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
          have hInv := cuccaroMajInv_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
          have hrec := ih as a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) (by simpa using hlen)
          exact ((hMaj ++ˢ hrec) ++ˢ hInv).of_eq (by
            cases cuccaroLtCtrlHybridAuxCnt bs.length cs.length with
            | mk tc mc sl => simp [Counts.add]; omega)
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  unfold cuccaroLtCtrlHybrid cuccaroLtCtrlHybridCnt
  exact (notReg_stat B hB ++ˢ hAux) ++ˢ notReg_stat B hB

theorem cuccaroLtCtrlHybridAux_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A ++ cs)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrlHybridAux G B A cs cin target) (cuccaroLtCtrlHybridAuxCnt B.length cs.length) := by
  induction B generalizing A cin with
  | nil => cases A <;> (try simp [gidneyAddCtrlTop, gidneyAddCtrlTopCnt, gidneyLtCtrlTop, gidneyLtCtrlTopCnt, cuccaroAddCtrlHybrid, cuccaroAddCtrlHybridCnt, cuccaroLtCtrlHybridAux, cuccaroLtCtrlHybridAuxCnt]; exact ProgStat.nil U)
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      unfold cuccaroLtCtrlHybridAux cuccaroLtCtrlHybridAuxCnt
      by_cases hle : (b :: bs).length ≤ cs.length
      · have hle' : bs.length + 1 ≤ cs.length := by simpa using hle
        simp only [hle, hle', ↓reduceIte, List.length_cons]
        exact gidneyLtCtrlTop_stat G (b :: bs) (a :: as) cs cin target hctx hlen hle
      · have hle' : ¬ (bs.length + 1 ≤ cs.length) := by simpa using hle
        simp only [hle, hle', ↓reduceIte, List.length_cons]
        have hMaj := cuccaroMaj_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hInv := cuccaroMajInv_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega))
        have hrec := ih as a (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) (by simpa using hlen)
        exact ((hMaj ++ˢ hrec) ++ˢ hInv).of_eq (by
          cases cuccaroLtCtrlHybridAuxCnt bs.length cs.length with
          | mk tc mc sl => simp [Counts.add]; omega)

theorem cuccaroAddCtrlHybrid0_stat {U : List Wire} (G : Wire) (A B cs : List Wire) (c0 high : Wire)
    (hctx : CtxOK U ([G, c0, high] ++ A ++ B ++ cs)) (hlen : A.length = B.length) :
    ProgStat U (cuccaroAddCtrlHybrid0 G A B cs c0 high) (cuccaroAddCtrlHybrid0Cnt A.length cs.length) := by
  cases A with
  | nil => cases B <;> (simp [cuccaroAddCtrlHybrid0, cuccaroAddCtrlHybrid0Cnt]; exact ProgStat.nil U)
  | cons a0 as =>
    cases B with
    | nil => simp at hlen
    | cons b0 bs =>
      unfold cuccaroAddCtrlHybrid0 cuccaroAddCtrlHybrid0Cnt
      dsimp only
      have h4 : CtxOK U [G, c0, a0, b0] := CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hG := h4.sub G (by simp); have hc := h4.sub c0 (by simp)
      have ha := h4.sub a0 (by simp); have hb := h4.sub b0 (by simp)
      have hab : a0 ≠ b0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hac : a0 ≠ c0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hbc : b0 ≠ c0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hGa : G ≠ a0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hGb : G ≠ b0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hrec := cuccaroAddCtrlHybrid_stat G as bs cs c0 high
        (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) (by simpa using hlen)
      have h1 : ProgStat U [.CCX a0 b0 c0] ⟨1, 0, 1⟩ := ProgStat.CCX ha hb hc hab hac hbc
      have h2 : ProgStat U [.measureX c0 [] [.CZ a0 b0]] ⟨0, 1, 2⟩ := ProgStat.measureX_CZ hc ha hb hab
      have h3 : ProgStat U [.CCX G a0 b0] ⟨1, 0, 1⟩ := ProgStat.CCX hG ha hb hGa hGb hab
      have hsp : ([.CCX a0 b0 c0] ++ cuccaroAddCtrlHybrid G as bs cs c0 high ++
          [.measureX c0 [] [.CZ a0 b0], .CCX G a0 b0] : Program) =
          [.CCX a0 b0 c0] ++ cuccaroAddCtrlHybrid G as bs cs c0 high ++
          [.measureX c0 [] [.CZ a0 b0]] ++ [.CCX G a0 b0] := by simp
      rw [hsp]
      simpa using ((h1 ++ˢ hrec) ++ˢ h2) ++ˢ h3

theorem cuccaroLtCtrlHybrid0_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (c0 target : Wire)
    (hctx : CtxOK U ([G, c0, target] ++ B ++ A ++ cs)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrlHybrid0 G B A cs c0 target) (cuccaroLtCtrlHybrid0Cnt B.length cs.length) := by
  cases B with
  | nil => cases A <;> (simp [cuccaroLtCtrlHybrid0, cuccaroLtCtrlHybrid0Cnt]; exact ProgStat.nil U)
  | cons b0 bs =>
    cases A with
    | nil => simp at hlen
    | cons a0 as =>
      unfold cuccaroLtCtrlHybrid0 cuccaroLtCtrlHybrid0Cnt
      have h4 : CtxOK U [c0, a0, b0] := CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hc := h4.sub c0 (by simp); have ha := h4.sub a0 (by simp); have hb := h4.sub b0 (by simp)
      have hab : a0 ≠ b0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hac : a0 ≠ c0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hbc : b0 ≠ c0 := CtxOK.ne_of_count_le h4 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
      have hBU : ∀ w ∈ b0 :: bs, w ∈ U := fun w hw => hctx.sub w (by simp at hw ⊢; tauto)
      have hrec := cuccaroLtCtrlHybridAux_stat G bs as cs c0 target
        (CtxOK.of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)) (by simpa using hlen)
      have h1 : ProgStat U [.CCX a0 b0 c0] ⟨1, 0, 1⟩ := ProgStat.CCX ha hb hc hab hac hbc
      have h2 : ProgStat U [.measureX c0 [] [.CZ a0 b0]] ⟨0, 1, 2⟩ := ProgStat.measureX_CZ hc ha hb hab
      have hn := notReg_stat (b0 :: bs) hBU
      simp only [List.length_cons] at hn
      exact (((hn ++ˢ h1) ++ˢ hrec) ++ˢ h2) ++ˢ hn

theorem qprogTqCtrl_stat {U : List Wire} (G : Wire) (Wlo out : List Wire) (pool : Pool)
    (hctx : CtxOK U ([G] ++ Wlo ++ out ++ pool))
    (hW : Wlo.length = 256) (hO : out.length = 256)
    (hok : (qprogTqCtrlCnt pool.length).1 = true) :
    ProgStat U (qprogTqCtrl G Wlo out pool).1 (qprogTqCtrlCnt pool.length).2.1 ∧
    (qprogTqCtrl G Wlo out pool).2.length = pool.length ∧
    ∀ w, (qprogTqCtrl G Wlo out pool).2.count w = pool.count w := by
  unfold qprogTqCtrlCnt at hok ⊢
  unfold qprogTqCtrl
  have hav2 : ¬ pool.length < 2 := by intro h; simp [h] at hok
  simp only [hav2, ↓reduceIte] at hok ⊢
  have ha2 := alloc2_spec pool (by omega)
  set high := (alloc2 pool).1; set cin := (alloc2 pool).2.1; set p1 := (alloc2 pool).2.2
  have hrel2 := release1_spec cin p1
  set p2 := release1 cin p1
  have hp2len : p2.length = pool.length - 1 := by rw [hrel2.1, ha2.1]; omega
  have hp2cnt : ∀ w, [high].count w + p2.count w = pool.count w := fun w => by
    rw [hrel2.2 w]; have h := ha2.2 w; omega
  have houtU : ∀ w ∈ out, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  have hctxA : CtxOK U ([G, cin, high] ++ Wlo ++ out ++ p1) := CtxOK.of_count_le hctx (fun w => by
    have := ha2.2 w; simp only [List.count_append, count_cons_eq, List.count_nil] at this ⊢; omega)
  have hA := ProgStat.append (notReg_stat out houtU)
    (cuccaroAddCtrlHybrid0_stat G Wlo out p1 cin high hctxA (by omega))
  rw [hW, hO, ha2.1] at hA
  have hhU : high ∈ U := hctx.sub high (by
    have h := ha2.2 high; simp at h
    have : 0 < pool.count high := by omega
    simp [List.count_pos_iff.mp this])
  have hB : ProgStat U [.X high] ⟨0, 0, 1⟩ := ProgStat.X hhU
  have hctxC : CtxOK U ([high] ++ out ++ p2) := CtxOK.of_count_le hctx (fun w => by
    have := hp2cnt w; simp only [List.count_append]; omega)
  have hC := subFlagC256_stat high out p2 hctxC hO (by rw [hp2len]; exact hok)
  rw [hp2len] at hC
  set p3 := (subFlagC256 high out p2).2
  have hD : ProgStat U [.X high] ⟨0, 0, 1⟩ := ProgStat.X hhU
  have ha1 := alloc1_spec p3 (by rw [hC.2.1]; omega)
  set cin2 := (alloc1 p3).1; set p4 := (alloc1 p3).2
  have hp4len : p4.length = pool.length - 2 := by rw [ha1.1, hC.2.1]; omega
  have hctxE : CtxOK U ([G, cin2, high] ++ out ++ Wlo ++ p4) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hp2cnt w; have h2 := hC.2.2 w; have h3 := ha1.2 w
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h3 ⊢; omega)
  have hE := cuccaroLtCtrlHybrid0_stat G out Wlo p4 cin2 high hctxE (by omega)
  rw [hO, hp4len] at hE
  have hrel5 := release_spec [cin2, high] p4
  have hFinCnt : ∀ w, (release [cin2, high] p4).count w = pool.count w := fun w => by
    rw [hrel5.2 w]
    have h1 := hp2cnt w; have h2 := hC.2.2 w; have h3 := ha1.2 w
    simp only [count_cons_eq, List.count_nil] at h1 h3 ⊢; omega
  have hFinLen : (release [cin2, high] p4).length = pool.length :=
    (List.perm_iff_count.mpr hFinCnt).length_eq
  exact ⟨(((hA ++ˢ hB) ++ˢ hC.1) ++ˢ hD) ++ˢ hE, hFinLen, hFinCnt⟩
end Mod4Stat

/-! ## Section 6: All-1s `normalizeWloModP`, `buildSPos`, `buildU`, `carryOut3Bit`, `propKbcLoop` -/

def c9FCnt (z : Bool) : Counts := if z then ⟨1, 0, 1⟩ else ⟨1, 0, 3⟩
def c9BCnt (z : Bool) : Counts := if z then ⟨0, 1, 2⟩ else ⟨0, 1, 4⟩

def carry977PeakCnt (cv : Nat) : Nat → Counts → Counts
  | 0, cb => cb
  | 1, cb => ((c9FCnt (cv % 2 == 0)).add cb).add (c9BCnt (cv % 2 == 0))
  | n + 2, cb => ((c9FCnt (cv % 2 == 0)).add (carry977PeakCnt (cv / 2) (n + 1) cb)).add (c9BCnt (cv % 2 == 0))

theorem c9Fwd_stat {U : List Wire} (z : Bool) (r cin co : Wire) (hr : r ∈ U) (hci : cin ∈ U) (hco : co ∈ U)
    (hrc : r ≠ cin) (hrco : r ≠ co) (hcico : cin ≠ co) :
    ProgStat U (c9Fwd z r cin co) (c9FCnt z) := by
  cases z
  · exact (ProgStat.append (ProgStat.CX hr hco hrco)
      (ProgStat.append (ProgStat.CX hci hco hcico) (ProgStat.CCX hr hci hco hrc hrco hcico))).of_eq rfl
  · exact ProgStat.CCX hr hci hco hrc hrco hcico

theorem c9Bwd_stat {U : List Wire} (z : Bool) (r cin co : Wire) (hr : r ∈ U) (hci : cin ∈ U) (hco : co ∈ U)
    (hrc : r ≠ cin) :
    ProgStat U (c9Bwd z r cin co) (c9BCnt z) := by
  cases z
  · exact ProgStat.measureX_ZZ_CZ hco hr hci hrc
  · exact ProgStat.measureX_CZ hco hr hci hrc

theorem carry977Peak_stat {U : List Wire} (cv : Nat) (regTail csTail : List Wire) (cin c10 : Wire)
    (body : Program) (cb : Counts) (hbody : ProgStat U body cb)
    (hctx : CtxOK U (regTail ++ csTail ++ [cin, c10])) (hc : regTail.length - 1 ≤ csTail.length) :
    ProgStat U (carry977Peak cv regTail csTail cin c10 body) (carry977PeakCnt cv regTail.length cb) := by
  induction regTail generalizing cv csTail cin with
  | nil => exact hbody
  | cons r rs ih =>
    have hrU : r ∈ U := hctx.sub r (by simp)
    have hciU : cin ∈ U := hctx.sub cin (by simp)
    have hrc : r ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by
      simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
    cases rs with
    | nil =>
      have hc10U : c10 ∈ U := hctx.sub c10 (by simp)
      have hr10 : r ≠ c10 := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      have hci10 : cin ≠ c10 := CtxOK.ne_of_count_le hctx (fun w => by
        simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
      unfold carry977Peak
      simp only [List.length_cons, List.length_nil, Nat.zero_add, carry977PeakCnt]
      exact ProgStat.append (ProgStat.append (c9Fwd_stat _ r cin c10 hrU hciU hc10U hrc hr10 hci10) hbody)
        (c9Bwd_stat _ r cin c10 hrU hciU hc10U hrc)
    | cons r' rs' =>
      cases csTail with
      | nil => simp at hc
      | cons co cs' =>
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hrco : r ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hcico : cin ≠ co := CtxOK.ne_of_count_le hctx (fun w => by
          simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hctxNext : CtxOK U ((r' :: rs') ++ cs' ++ [co, c10]) :=
          CtxOK.of_count_le hctx (fun w => by
            simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        have hrec := ih (cv / 2) cs' co hctxNext (by simp at hc ⊢; (clear * - hc; omega))
        unfold carry977Peak
        simp only [List.length_cons, carry977PeakCnt]
        simp only [List.length_cons] at hrec
        exact ProgStat.append (ProgStat.append (c9Fwd_stat _ r cin co hrU hciU hcoU hrc hrco hcico) hrec)
          (c9Bwd_stat _ r cin co hrU hciU hcoU hrc)

def toggleLoGeBodyCnt (av : Nat) : Bool × Counts :=
  if av < 9 then (false, Counts.zero)
  else
    (decide (22 ≤ av - 9),
      carry977PeakCnt (977 / 2) 9 (((⟨0, 0, 1⟩ : Counts).add (andChainFlatCnt 24)).add ⟨0, 0, 1⟩))

section
attribute [local irreducible] andChainFlatCnt carry977PeakCnt

theorem toggleLoGeBody_stat {U : List Wire} (Wlo : List Wire) (loGe : Wire) (pool : Pool)
    (hctx : CtxOK U (Wlo ++ [loGe] ++ pool)) (hW : Wlo.length = 256)
    (hok : (toggleLoGeBodyCnt pool.length).1 = true) :
    ProgStat U (toggleLoGeBody Wlo loGe pool).1 (toggleLoGeBodyCnt pool.length).2 ∧
    (toggleLoGeBody Wlo loGe pool).2.length = pool.length ∧
    ∀ w, (toggleLoGeBody Wlo loGe pool).2.count w = pool.count w := by
  unfold toggleLoGeBodyCnt at hok ⊢
  unfold toggleLoGeBody
  have hav9 : ¬ pool.length < 9 := by intro h; simp [h] at hok
  simp only [hav9, ↓reduceIte, decide_eq_true_eq] at hok ⊢
  set w32 := (Wlo.drop 32).headD 0
  set r0 := (slice Wlo 0 10).headD 0
  have hS010 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by (clear * - hW; omega))
  have hS1032 : (slice Wlo 10 32).length = 22 := slice_length_of_le Wlo 10 32 (by (clear * - hW; omega))
  have hw32U : w32 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
    have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by (clear * - hW; omega)) w
    change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
    simp only [List.count_append]; (clear * - h1; omega))
  have ha1 := alloc1_spec pool (by (clear * - hav9; omega))
  set c10 := (alloc1 pool).1; set p1 := (alloc1 pool).2
  have ha8 := alloc_spec 8 p1 (by rw [ha1.1]; (clear * - hav9; omega))
  set cs8 := (alloc 8 p1).1; set p2 := (alloc 8 p1).2
  have hWloSplit : ∀ w, [w32].count w + (slice Wlo 0 10).count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
    have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by (clear * - hW; omega)) w
    change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
    have h3 := count_slice_eq_split Wlo 0 10 32 (by (clear * -; omega)) (by (clear * -; omega)) w
    have h4 : slice Wlo 0 32 = Wlo.take 32 := by simp [slice]
    rw [h4] at h3; (clear * - h1 h3; omega)
  have hr0 := count_headD_add_tail (l := slice Wlo 0 10) (by rw [hS010]; (clear * -; omega))
  have hctxA : CtxOK U ((w32 :: c10 :: slice Wlo 10 32) ++ [loGe] ++ p2) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hWloSplit w; have h2 := ha1.2 w; have h3 := ha8.2.2 w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; (clear * - h1 h2 h3; omega))
  have hAlen : (w32 :: c10 :: slice Wlo 10 32).length = 24 := by simp [hS1032]
  have hA := andChainFlat_stat (w32 :: c10 :: slice Wlo 10 32) loGe p2 hctxA
    (by rw [hAlen, ha8.2.1, ha1.1]; (clear * - hok; omega))
  rw [hAlen] at hA
  have hbody := ProgStat.append (ProgStat.append (ProgStat.X hw32U) hA.1) (ProgStat.X hw32U)
  have hctxP : CtxOK U ((slice Wlo 0 10).tail ++ cs8 ++ [r0, c10]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hWloSplit w; have h2 := ha1.2 w; have h3 := ha8.2.2 w; have h4 := hr0 w
      change [r0].count w + (slice Wlo 0 10).tail.count w = (slice Wlo 0 10).count w at h4
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h4 ⊢; (clear * - h1 h2 h3 h4; omega))
  have hP := carry977Peak_stat (977 / 2) (slice Wlo 0 10).tail cs8 r0 c10 _ _ hbody hctxP
    (by simp [hS010, ha8.1])
  have htl : (slice Wlo 0 10).tail.length = 9 := by simp [hS010]
  rw [htl] at hP
  set p3 := (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe p2).2
  have hr1 := release_spec cs8 p3
  have hr2 := release1_spec c10 (release cs8 p3)
  have hFinCnt : ∀ w, (release1 c10 (release cs8 p3)).count w = pool.count w := fun w => by
    rw [hr2.2 w, hr1.2 w, hA.2.2 w]; have := ha8.2.2 w; have := ha1.2 w
    simp only [count_cons_eq, List.count_nil] at *; omega
  exact ⟨hP, (List.perm_iff_count.mpr hFinCnt).length_eq, hFinCnt⟩

end

/-! ## Section 6b: `buildSPos`/`unbuildSPos`, `buildU`/`unbuildU`, `carryOut3Bit`, `propKbcLoop`/`Rev` -/

section Mod2Stat
local infixl:65 " +ᶜ " => Counts.add
local infixl:65 " ++ˢ " => ProgStat.append

def sPosV2StWires (st : SPosV2State) : List Wire :=
  [st.bs0, st.bs1, st.bs2, st.s0, st.c0, st.c1] ++ st.u ++ st.v ++ st.wHi ++ st.sp

def buildSPosV2Cnt (av : Nat) : Bool × Counts × Nat :=
  (decide (33 ≤ av),
    ((((⟨3, 0, 22⟩ : Counts) +ᶜ addOutOfPlaceCnt 4 3 5) +ᶜ addOutOfPlaceCnt 5 4 6) +ᶜ addOutOfPlaceCnt 6 2 6) +ᶜ
      (((⟨0, 0, 10⟩ : Counts) +ᶜ addOutOfPlaceCnt 10 6 10) +ᶜ ⟨0, 0, 10⟩ +ᶜ ⟨0, 0, 10⟩),
    av - 33)

def unbuildSPosV2Cnt : Counts :=
  (((((⟨0, 0, 10⟩ : Counts) +ᶜ ⟨0, 0, 10⟩) +ᶜ uncomputeAddOop0TCnt 10 6 10) +ᶜ ⟨0, 0, 10⟩) +ᶜ
    uncomputeAddOop0TCnt 6 2 6 +ᶜ uncomputeAddOop0TCnt 5 4 6 +ᶜ uncomputeAddOop0TCnt 4 3 5) +ᶜ ⟨0, 3, 20⟩

theorem alloc_eq_of_len_st (n : Nat) (A R : List Wire) (h : A.length = n) : alloc n (A ++ R) = (A, R) := by
  subst h; simp [alloc]

theorem pool_decomp33_st (pool : Pool) (h : 33 ≤ pool.length) :
    ∃ a0 a1 a2 a3 a4 a5 U V Wh Sp R, U.length = 5 ∧ V.length = 6 ∧ Wh.length = 6 ∧ Sp.length = 10 ∧
      pool = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: (U ++ (V ++ (Wh ++ (Sp ++ R)))) := by
  match pool, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: rest, h =>
    simp only [List.length_cons] at h
    refine ⟨a0, a1, a2, a3, a4, a5, rest.take 5, (rest.drop 5).take 6, ((rest.drop 5).drop 6).take 6,
      (((rest.drop 5).drop 6).drop 6).take 10, (((rest.drop 5).drop 6).drop 6).drop 10,
      by simp; omega, by simp; omega, by simp; omega, by simp; omega, ?_⟩
    simp only [List.take_append_drop]

theorem buildSPosV2_eq_st (H : List Wire) (b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 : Wire) (U V Wh Sp R : List Wire)
    (hU : U.length = 5) (hV : V.length = 6) (hW : Wh.length = 6) (hS : Sp.length = 10) :
    buildSPosV2 H b1 b2 b3 b4 b5 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: (U ++ (V ++ (Wh ++ (Sp ++ R))))) =
      (buildBs5 b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 ++ addOutOfPlace (slice H 246 250) [a0, a1, a2] U ++
        addOutOfPlace U (slice H 252 256) V ++ addOutOfPlace (slice H 250 256) (slice V 4 6) Wh ++
        (notReg (slice V 0 4 ++ Wh) ++ addOutOfPlace (slice V 0 4 ++ Wh) (slice H 250 256) Sp ++
          notReg (slice V 0 4 ++ Wh) ++ notReg Sp),
       ⟨a0, a1, a2, a3, a4, a5, U, V, Wh, Sp⟩, R) := by
  unfold buildSPosV2
  simp only [alloc3, alloc1]
  rw [alloc_eq_of_len_st 5 U _ hU, alloc_eq_of_len_st 6 V _ hV, alloc_eq_of_len_st 6 Wh _ hW,
    alloc_eq_of_len_st 10 Sp _ hS]


theorem buildBs5_stat {U : List Wire} (b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1 : Wire)
    (h11 : CtxOK U [b1, b2, b3, b4, b5, bs0, bs1, bs2, s0, c0, c1]) :
    ProgStat U (buildBs5 b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1) ⟨3, 0, 22⟩ := by
  have u1 := h11.sub b1 (by simp); have u2 := h11.sub b2 (by simp); have u3 := h11.sub b3 (by simp)
  have u4 := h11.sub b4 (by simp); have u5 := h11.sub b5 (by simp); have v0 := h11.sub bs0 (by simp)
  have v1 := h11.sub bs1 (by simp); have v2 := h11.sub bs2 (by simp); have vs := h11.sub s0 (by simp)
  have vc0 := h11.sub c0 (by simp); have vc1 := h11.sub c1 (by simp)
  have e12 : b1 ≠ b2 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e14 : b1 ≠ b4 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e24 : b2 ≠ b4 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e1c0 : b1 ≠ c0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e2c0 : b2 ≠ c0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e4c0 : b4 ≠ c0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e2s : b2 ≠ s0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e4s : b4 ≠ s0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have es5 : s0 ≠ b5 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have es3 : s0 ≠ b3 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e53 : b5 ≠ b3 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e5c1 : b5 ≠ c1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e3c1 : b3 ≠ c1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have esc1 : s0 ≠ c1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have esb0 : s0 ≠ bs0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e5b0 : b5 ≠ bs0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e3b0 : b3 ≠ bs0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec01 : c0 ≠ c1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec0b2 : c0 ≠ bs2 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec1b2 : c1 ≠ bs2 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec0b1 : c0 ≠ bs1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec1b1 : c1 ≠ bs1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  unfold buildBs5 buildBs5_1 buildBs5_2 buildBs5_3
  have hA : ProgStat U [.CX b1 b2, .CX b1 b4, .CCX b2 b4 c0, .CX b1 c0, .CX b1 b4, .CX b2 s0, .CX b4 s0, .CX b1 b2]
      ⟨1, 0, 8⟩ :=
    (ProgStat.CX u1 u2 e12 ++ˢ (ProgStat.CX u1 u4 e14 ++ˢ (ProgStat.CCX u2 u4 vc0 e24 e2c0 e4c0 ++ˢ
      (ProgStat.CX u1 vc0 e1c0 ++ˢ (ProgStat.CX u1 u4 e14 ++ˢ (ProgStat.CX u2 vs e2s ++ˢ
        (ProgStat.CX u4 vs e4s ++ˢ ProgStat.CX u1 u2 e12))))))).of_eq rfl
  have hB : ProgStat U [.X b3, .CX s0 b5, .CX s0 b3, .CCX b5 b3 c1, .CX s0 c1, .CX s0 b3, .CX s0 b5,
      .CX s0 bs0, .CX b5 bs0, .CX b3 bs0, .X b3] ⟨1, 0, 11⟩ :=
    (ProgStat.X u3 ++ˢ (ProgStat.CX vs u5 es5 ++ˢ (ProgStat.CX vs u3 es3 ++ˢ
      (ProgStat.CCX u5 u3 vc1 e53 e5c1 e3c1 ++ˢ (ProgStat.CX vs vc1 esc1 ++ˢ (ProgStat.CX vs u3 es3 ++ˢ
        (ProgStat.CX vs u5 es5 ++ˢ (ProgStat.CX vs v0 esb0 ++ˢ (ProgStat.CX u5 v0 e5b0 ++ˢ
          (ProgStat.CX u3 v0 e3b0 ++ˢ ProgStat.X u3)))))))))).of_eq rfl
  have hC : ProgStat U [.CCX c0 c1 bs2, .CX c0 bs1, .CX c1 bs1] ⟨1, 0, 3⟩ :=
    (ProgStat.CCX vc0 vc1 v2 ec01 ec0b2 ec1b2 ++ˢ (ProgStat.CX vc0 v1 ec0b1 ++ˢ ProgStat.CX vc1 v1 ec1b1)).of_eq rfl
  exact ((hA ++ˢ hB) ++ˢ hC).of_eq rfl

theorem unbuildBs5_0T_stat {U : List Wire} (b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1 : Wire)
    (h11 : CtxOK U [b1, b2, b3, b4, b5, bs0, bs1, bs2, s0, c0, c1]) :
    ProgStat U (unbuildBs5_0T b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1) ⟨0, 3, 20⟩ := by
  have u1 := h11.sub b1 (by simp); have u2 := h11.sub b2 (by simp); have u3 := h11.sub b3 (by simp)
  have u4 := h11.sub b4 (by simp); have u5 := h11.sub b5 (by simp); have v0 := h11.sub bs0 (by simp)
  have v1 := h11.sub bs1 (by simp); have v2 := h11.sub bs2 (by simp); have vs := h11.sub s0 (by simp)
  have vc0 := h11.sub c0 (by simp); have vc1 := h11.sub c1 (by simp)
  have e12 : b1 ≠ b2 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e14 : b1 ≠ b4 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e24 : b2 ≠ b4 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e1s : b1 ≠ s0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e2s : b2 ≠ s0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e4s : b4 ≠ s0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have es5 : s0 ≠ b5 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have es3 : s0 ≠ b3 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e53 : b5 ≠ b3 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have esb0 : s0 ≠ bs0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e5b0 : b5 ≠ bs0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have e3b0 : b3 ≠ bs0 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec01 : c0 ≠ c1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec0b1 : c0 ≠ bs1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  have ec1b1 : c1 ≠ bs1 := by exact CtxOK.ne_of_count_le h11 (fun w => by simp only [count_cons_eq, List.count_nil]; omega)
  unfold unbuildBs5_0T unbuildBs5_1 unbuildBs5_2 unbuildBs5_3
  have hA : ProgStat U [.CX c1 bs1, .CX c0 bs1, .measureX bs2 [] [.CZ c0 c1]] ⟨0, 1, 4⟩ :=
    (ProgStat.CX vc1 v1 ec1b1 ++ˢ (ProgStat.CX vc0 v1 ec0b1 ++ˢ ProgStat.measureX_CZ v2 vc0 vc1 ec01)).of_eq rfl
  have hB : ProgStat U [.X b3, .CX b3 bs0, .CX b5 bs0, .CX s0 bs0, .measureX c1 [] [.CZ s0 b5, .CZ s0 b3, .CZ b5 b3],
      .X b3] ⟨0, 1, 9⟩ :=
    (ProgStat.X u3 ++ˢ (ProgStat.CX u3 v0 e3b0 ++ˢ (ProgStat.CX u5 v0 e5b0 ++ˢ (ProgStat.CX vs v0 esb0 ++ˢ
      (ProgStat.measureX_CZ3 vc1 vs u5 u3 es5 es3 e53 ++ˢ ProgStat.X u3))))).of_eq rfl
  have hC : ProgStat U [.CX b4 s0, .CX b2 s0, .CX b1 s0, .measureX c0 [] [.CZ b1 b2, .CZ b1 b4, .CZ b2 b4]]
      ⟨0, 1, 7⟩ :=
    (ProgStat.CX u4 vs e4s ++ˢ (ProgStat.CX u2 vs e2s ++ˢ (ProgStat.CX u1 vs e1s ++ˢ
      ProgStat.measureX_CZ3 vc0 u1 u2 u4 e12 e14 e24))).of_eq rfl
  exact ((hA ++ˢ hB) ++ˢ hC).of_eq rfl


theorem buildSPosV2_stat {U : List Wire} (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (pool : Pool)
    (hctx : CtxOK U (H ++ [b1, b2, b3, b4, b5] ++ pool)) (hH : H.length = 256)
    (hok : (buildSPosV2Cnt pool.length).1 = true) :
    ProgStat U (buildSPosV2 H b1 b2 b3 b4 b5 pool).1 (buildSPosV2Cnt pool.length).2.1 ∧
    (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.1.u.length = 5 ∧
    (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.1.v.length = 6 ∧
    (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.1.wHi.length = 6 ∧
    (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.1.sp.length = 10 ∧
    (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.2.length = (buildSPosV2Cnt pool.length).2.2 ∧
    ∀ w, (sPosV2StWires (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.1).count w +
      (buildSPosV2 H b1 b2 b3 b4 b5 pool).2.2.count w = pool.count w := by
  unfold buildSPosV2Cnt at hok ⊢
  simp only [decide_eq_true_eq] at hok
  obtain ⟨a0, a1, a2, a3, a4, a5, V0, V, Wh, Sp, R, hU, hV, hWh, hSp, rfl⟩ := pool_decomp33_st pool hok
  rw [buildSPosV2_eq_st H b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 V0 V Wh Sp R hU hV hWh hSp]
  dsimp only
  have hx_len : (slice H 246 250).length = 4 := slice_length_of_le H 246 250 (by omega)
  have hyz_len : (slice H 250 256).length = 6 := slice_length_of_le H 250 256 (by omega)
  have hz_len : (slice H 252 256).length = 4 := slice_length_of_le H 252 256 (by omega)
  have hv46_len : (slice V 4 6).length = 2 := slice_length_of_le V 4 6 (by omega)
  have hv04_len : (slice V 0 4).length = 4 := slice_length_of_le V 0 4 (by omega)
  have hw_len : (slice V 0 4 ++ Wh).length = 10 := by simp [hv04_len, hWh]
  have h11 : CtxOK U [b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5] := CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hBs := buildBs5_stat b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 h11
  have hPU := addOutOfPlace_stat (slice H 246 250) [a0, a1, a2] V0 (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hPV := addOutOfPlace_stat V0 (slice H 252 256) V (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hPW := addOutOfPlace_stat (slice H 250 256) (slice V 4 6) Wh (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hwU : ∀ q ∈ slice V 0 4 ++ Wh, q ∈ U := fun q hq => (CtxOK.of_count_le hctx (l2 := slice V 0 4 ++ Wh) (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))).sub q hq
  have hSU : ∀ q ∈ Sp, q ∈ U := fun q hq => (CtxOK.of_count_le hctx (l2 := Sp) (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))).sub q hq
  have hPS := addOutOfPlace_stat (slice V 0 4 ++ Wh) (slice H 250 256) Sp (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hn1 := notReg_stat _ hwU
  have hn2 := notReg_stat _ hSU
  rw [hx_len, hU] at hPU
  rw [hU, hz_len, hV] at hPV
  rw [hyz_len, hv46_len, hWh] at hPW
  rw [hw_len, hyz_len, hSp] at hPS
  rw [hw_len] at hn1
  rw [hSp] at hn2
  simp only [List.length_cons, List.length_nil] at hPU
  refine ⟨(((hBs ++ˢ hPU) ++ˢ hPV) ++ˢ hPW) ++ˢ (((hn1 ++ˢ hPS) ++ˢ hn1) ++ˢ hn2), hU, hV, hWh, hSp,
    by simp [hU, hV, hWh, hSp]; omega, fun w => ?_⟩
  simp only [sPosV2StWires, List.count_append, count_cons_eq, List.count_nil]
  omega

theorem unbuildSPosV2_stat {U : List Wire} (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (st : SPosV2State) (pool : Pool)
    (hctx : CtxOK U (H ++ [b1, b2, b3, b4, b5] ++ sPosV2StWires st ++ pool)) (hH : H.length = 256)
    (hUl : st.u.length = 5) (hVl : st.v.length = 6) (hWl : st.wHi.length = 6) (hSl : st.sp.length = 10) :
    ProgStat U (unbuildSPosV2_0T H b1 b2 b3 b4 b5 st pool).1 unbuildSPosV2Cnt ∧
    (unbuildSPosV2_0T H b1 b2 b3 b4 b5 st pool).2.length = pool.length + 33 ∧
    ∀ w, (unbuildSPosV2_0T H b1 b2 b3 b4 b5 st pool).2.count w =
      (sPosV2StWires st).count w + pool.count w := by
  obtain ⟨a0, a1, a2, a3, a4, a5, V0, V, Wh, Sp⟩ := st
  simp only [sPosV2StWires] at hctx ⊢
  dsimp only at hUl hVl hWl hSl
  unfold unbuildSPosV2_0T
  dsimp only
  have hx_len : (slice H 246 250).length = 4 := slice_length_of_le H 246 250 (by omega)
  have hyz_len : (slice H 250 256).length = 6 := slice_length_of_le H 250 256 (by omega)
  have hz_len : (slice H 252 256).length = 4 := slice_length_of_le H 252 256 (by omega)
  have hv46_len : (slice V 4 6).length = 2 := slice_length_of_le V 4 6 (by omega)
  have hv04_len : (slice V 0 4).length = 4 := slice_length_of_le V 0 4 (by omega)
  have hw_len : (slice V 0 4 ++ Wh).length = 10 := by simp [hv04_len, hWl]
  have h11 : CtxOK U [b1, b2, b3, b4, b5, a0, a1, a2, a3, a4, a5] := CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))
  have hBs := unbuildBs5_0T_stat b1 b2 b3 b4 b5 a0 a1 a2 a3 a4 a5 h11
  have hwU : ∀ q ∈ slice V 0 4 ++ Wh, q ∈ U := fun q hq => (CtxOK.of_count_le hctx (l2 := slice V 0 4 ++ Wh) (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))).sub q hq
  have hSU : ∀ q ∈ Sp, q ∈ U := fun q hq => (CtxOK.of_count_le hctx (l2 := Sp) (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega))).sub q hq
  have hn1 := notReg_stat _ hwU
  have hn2 := notReg_stat _ hSU
  have hQS := uncomputeAddOop0T_stat (slice V 0 4 ++ Wh) (slice H 250 256) Sp (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hQW := uncomputeAddOop0T_stat (slice H 250 256) (slice V 4 6) Wh (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hQV := uncomputeAddOop0T_stat V0 (slice H 252 256) V (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  have hQU := uncomputeAddOop0T_stat (slice H 246 250) [a0, a1, a2] V0 (CtxOK.of_count_le hctx (by (intro q; have e1 := count_slice_le H 246 250 q; have e2 := count_slice_le H 250 256 q; have e3 := count_slice_le H 252 256 q; have e4 := count_slice_le V 4 6 q; have e5 := count_slice_le V 0 4 q; simp only [List.count_append, count_cons_eq, List.count_nil] at e1 e2 e3 e4 e5 ⊢; omega)))
  rw [hw_len] at hn1
  rw [hSl] at hn2
  rw [hw_len, hyz_len, hSl] at hQS
  rw [hyz_len, hv46_len, hWl] at hQW
  rw [hUl, hz_len, hVl] at hQV
  rw [hx_len, hUl] at hQU
  simp only [List.length_cons, List.length_nil] at hQU
  refine ⟨((((((hn2 ++ˢ hn1) ++ˢ hQS) ++ˢ hn1) ++ˢ hQW) ++ˢ hQV) ++ˢ hQU) ++ˢ hBs, ?_, fun w => ?_⟩
  · simp [release, hUl, hVl, hWl, hSl]; omega
  · simp only [release, List.count_append, List.count_reverse, count_cons_eq, List.count_nil]; omega

end Mod2Stat

def buildUCnt : Counts :=
  ((((⟨0, 0, 1⟩ : Counts).add (addGidneyCnt 1 3 false false)).add
    (addGidneyCnt 1 3 false false)).add (addGidneyCnt 1 3 false false)).add (subGidneyCnt 1 3 false false)

theorem buildU_stat {U : List Wire} (u1 u2 u3 u4 u5 : Wire) (pool : Pool)
    (hctx : CtxOK U ([u1, u2, u3, u4, u5] ++ pool)) (hp : 5 ≤ pool.length) :
    ProgStat U (buildU u1 u2 u3 u4 u5 pool).1 buildUCnt ∧
    (buildU u1 u2 u3 u4 u5 pool).2.1.length = 3 ∧
    (buildU u1 u2 u3 u4 u5 pool).2.2.length = pool.length - 3 ∧
    ∀ w, (buildU u1 u2 u3 u4 u5 pool).2.1.count w + (buildU u1 u2 u3 u4 u5 pool).2.2.count w = pool.count w := by
  have ha3 := alloc_spec 3 pool (by (clear * - hp; omega))
  set Ureg := (alloc 3 pool).1; set p1 := (alloc 3 pool).2
  have ha2 := alloc_spec 2 p1 (by rw [ha3.2.1]; (clear * - hp; omega))
  set cs2 := (alloc 2 p1).1; set p2 := (alloc 2 p1).2
  have hrel := release_spec cs2 p2
  have hctx0 : CtxOK U [u1, Ureg.headD 0] := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_headD_add_tail (l := Ureg) (by (clear * - ha3; omega)) w; have h2 := ha3.2.2 w
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1 h2; omega))
  have h0 := ProgStat.CX (hctx0.sub u1 (by simp)) (hctx0.sub (Ureg.headD 0) (by simp))
    (CtxOK.ne_of_count_le hctx0 (fun w => by simp))
  have hG2 := addGidney_stat [u2] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have h1 := ha3.2.2 w; have h2 := ha2.2.2 w
    simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))) (by (clear * - ha2 ha3; omega))
  have hG4 := addGidney_stat [u4] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have h1 := ha3.2.2 w; have h2 := ha2.2.2 w
    simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))) (by (clear * - ha2 ha3; omega))
  have hG5 := addGidney_stat [u5] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have h1 := ha3.2.2 w; have h2 := ha2.2.2 w
    simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))) (by (clear * - ha2 ha3; omega))
  have hG3 := subGidney_stat [u3] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have h1 := ha3.2.2 w; have h2 := ha2.2.2 w
    simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))) (by (clear * - ha2 ha3; omega))
  rw [ha3.1] at hG2 hG4 hG5 hG3
  unfold buildU buildUCnt
  exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append h0 hG2) hG4) hG5) hG3,
    ha3.1, by rw [hrel.1, ha2.1, ha2.2.1, ha3.2.1]; (clear * - hp; omega), fun w => by rw [hrel.2 w, ha2.2.2 w, ha3.2.2 w]⟩

def unbuildUCnt : Counts :=
  ((((addGidneyCnt 1 3 false false).add (subGidneyCnt 1 3 false false)).add
    (subGidneyCnt 1 3 false false)).add (subGidneyCnt 1 3 false false)).add ⟨0, 0, 1⟩

theorem unbuildU_stat {U : List Wire} (u1 u2 u3 u4 u5 : Wire) (Ureg : List Wire) (pool : Pool)
    (hctx : CtxOK U ([u1, u2, u3, u4, u5] ++ Ureg ++ pool)) (hU : Ureg.length = 3) (hp : 2 ≤ pool.length) :
    ProgStat U (unbuildU u1 u2 u3 u4 u5 Ureg pool).1 unbuildUCnt ∧
    (unbuildU u1 u2 u3 u4 u5 Ureg pool).2.length = pool.length + 3 ∧
    ∀ w, (unbuildU u1 u2 u3 u4 u5 Ureg pool).2.count w = Ureg.count w + pool.count w := by
  have ha2 := alloc_spec 2 pool hp
  set cs2 := (alloc 2 pool).1; set p1 := (alloc 2 pool).2
  have hrel1 := release_spec cs2 p1
  have hrel2 := release_spec Ureg (release cs2 p1)
  have hG3 := addGidney_stat [u3] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have hz22 := ha2.2.2 w; simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - hz22; omega))) (by (clear * - hU ha2; omega))
  have hG5 := subGidney_stat [u5] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have hz23 := ha2.2.2 w; simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - hz23; omega))) (by (clear * - hU ha2; omega))
  have hG4 := subGidney_stat [u4] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have hz24 := ha2.2.2 w; simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - hz24; omega))) (by (clear * - hU ha2; omega))
  have hG2 := subGidney_stat [u2] Ureg cs2 none none (CtxOK.of_count_le hctx (fun w => by
    have hz25 := ha2.2.2 w; simp only [List.count_append, optL_none, count_cons_eq, List.count_nil]; (clear * - hz25; omega))) (by (clear * - hU ha2; omega))
  rw [hU] at hG3 hG5 hG4 hG2
  have hctx0 : CtxOK U [u1, Ureg.headD 0] := CtxOK.of_count_le hctx (fun w => by
    have h1 := count_headD_add_tail (l := Ureg) (by (clear * - hU; omega)) w
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; (clear * - h1; omega))
  have h0 := ProgStat.CX (hctx0.sub u1 (by simp)) (hctx0.sub (Ureg.headD 0) (by simp))
    (CtxOK.ne_of_count_le hctx0 (fun w => by simp))
  unfold unbuildU unbuildUCnt
  exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append hG3 hG5) hG4) hG2) h0,
    by rw [hrel2.1, hrel1.1, ha2.1, ha2.2.1, hU]; (clear * - hp; omega), fun w => by rw [hrel2.2 w, hrel1.2 w, ha2.2.2 w]⟩

theorem carryOut3Bit_stat {U : List Wire} (Ureg W3 cs2 : List Wire) (cout : Wire)
    (hctx : CtxOK U (Ureg ++ W3 ++ cs2 ++ [cout]))
    (hU : Ureg.length = 3) (hW : W3.length = 3) (hC : cs2.length = 2) :
    ProgStat U (carryOut3Bit Ureg W3 cs2 cout) ⟨3, 2, 19⟩ := by
  rcases Ureg with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | _⟩⟩⟩ <;> try (simp at hU; done)
  rcases W3 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hW; done)
  rcases cs2 with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> try (simp at hC; done)
  have hu0 : u0 ∈ U := hctx.sub u0 (by simp)
  have hu1 : u1 ∈ U := hctx.sub u1 (by simp)
  have hu2 : u2 ∈ U := hctx.sub u2 (by simp)
  have hw0 : w0 ∈ U := hctx.sub w0 (by simp)
  have hw1 : w1 ∈ U := hctx.sub w1 (by simp)
  have hw2 : w2 ∈ U := hctx.sub w2 (by simp)
  have hc0 : c0 ∈ U := hctx.sub c0 (by simp)
  have hc1 : c1 ∈ U := hctx.sub c1 (by simp)
  have hco : cout ∈ U := hctx.sub cout (by simp)
  have ne : ∀ a b : Wire, (∀ w, ([a, b] : List Wire).count w ≤ ([u0, u1, u2] ++ [w0, w1, w2] ++ [c0, c1] ++ [cout]).count w) → a ≠ b :=
    fun a b h => CtxOK.ne_of_count_le hctx h
  have hu0w0 := ne u0 w0 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu0c0 := ne u0 c0 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw0c0 := ne w0 c0 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc0u1 := ne c0 u1 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc0w1 := ne c0 w1 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu1w1 := ne u1 w1 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu1c1 := ne u1 c1 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw1c1 := ne w1 c1 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc0c1 := ne c0 c1 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc1u2 := ne c1 u2 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc1w2 := ne c1 w2 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu2w2 := ne u2 w2 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hu2co := ne u2 cout (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hw2co := ne w2 cout (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  have hc1co := ne c1 cout (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
  unfold carryOut3Bit
  exact (ProgStat.append (ProgStat.CCX hu0 hw0 hc0 hu0w0 hu0c0 hw0c0)
    (ProgStat.append (ProgStat.CX hc0 hu1 hc0u1)
      (ProgStat.append (ProgStat.CX hc0 hw1 hc0w1)
        (ProgStat.append (ProgStat.CCX hu1 hw1 hc1 hu1w1 hu1c1 hw1c1)
          (ProgStat.append (ProgStat.CX hc0 hc1 hc0c1)
            (ProgStat.append (ProgStat.CX hc0 hu1 hc0u1)
              (ProgStat.append (ProgStat.CX hc0 hw1 hc0w1)
                (ProgStat.append (ProgStat.CX hc1 hu2 hc1u2)
                  (ProgStat.append (ProgStat.CX hc1 hw2 hc1w2)
                    (ProgStat.append (ProgStat.CCX hu2 hw2 hco hu2w2 hu2co hw2co)
                      (ProgStat.append (ProgStat.CX hc1 hco hc1co)
                        (ProgStat.append (ProgStat.CX hc1 hu2 hc1u2)
                          (ProgStat.append (ProgStat.CX hc1 hw2 hc1w2)
                            (ProgStat.append (ProgStat.measureX_CZ3 hc1 hu1 hw1 hc0 hu1w1 hc0u1.symm hc0w1.symm)
                              (ProgStat.measureX_CZ hc0 hu0 hw0 hu0w0))))))))))))))).of_eq rfl

def propBankWires (bks : List PropBank) : List Wire :=
  bks.flatMap (fun bk => if bk.isKept then [bk.bcout] else [])

def PropBankRevInv (ext : List Wire) : List PropBank → Prop
  | [] => True
  | bk :: bks =>
      (∀ w, ([bk.bcin, bk.bcout] : List Wire).count w ≤ (ext ++ propBankWires (bk :: bks)).count w) ∧
      PropBankRevInv ext bks

theorem propBankWires_cons (bk : PropBank) (bks : List PropBank) :
    propBankWires (bk :: bks) = (if bk.isKept then [bk.bcout] else []) ++ propBankWires bks := rfl

theorem propBankWires_append (l1 l2 : List PropBank) :
    propBankWires (l1 ++ l2) = propBankWires l1 ++ propBankWires l2 := List.flatMap_append

theorem propBankWires_reverse_count (l : List PropBank) (w : Wire) :
    (propBankWires l.reverse).count w = (propBankWires l).count w := by
  induction l with
  | nil => rfl
  | cons bk bks ih =>
    rw [List.reverse_cons, propBankWires_append, propBankWires_cons, List.count_append,
      List.count_append, ih, propBankWires_cons, List.count_append]
    simp only [propBankWires, List.flatMap_nil, List.count_nil]; (clear * -; omega)

theorem PropBankRevInv_mono {e1 e2 : List Wire} {bks : List PropBank}
    (h : PropBankRevInv e1 bks) (hle : ∀ w, e1.count w ≤ e2.count w) : PropBankRevInv e2 bks := by
  induction bks with
  | nil => trivial
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h.2⟩
    have h1 := h.1 w; have h2 := hle w; simp only [List.count_append] at h1 ⊢; (clear * - h1 h2; omega)

theorem PropBankRevInv_append {ext : List Wire} {l1 l2 : List PropBank}
    (h1 : PropBankRevInv (ext ++ propBankWires l2) l1) (h2 : PropBankRevInv ext l2) :
    PropBankRevInv ext (l1 ++ l2) := by
  induction l1 with
  | nil => simpa using h2
  | cons bk rest ih =>
    refine ⟨fun w => ?_, ih h1.2⟩
    have hb := h1.1 w
    change ([bk.bcin, bk.bcout] : List Wire).count w ≤ (ext ++ propBankWires (bk :: (rest ++ l2))).count w
    rw [propBankWires_cons, propBankWires_append]
    rw [propBankWires_cons] at hb
    simp only [List.count_append] at hb ⊢; (clear * - hb; omega)

def propKbcLoopCnt : Nat → Nat → Nat → Bool × Counts × List (Nat × Nat × Bool) × Nat × Nat
  | 0, propPos, av => (true, Counts.zero, [], propPos, av)
  | n + 1, propPos, av =>
      let rem := 256 - propPos
      if rem - 1 ≤ av then
        (true, addGidneyCnt 0 rem true true, [(propPos, rem, false)], 256, av)
      else
        if av = 0 then (false, Counts.zero, [], 0, 0)
        else
          let bsz := av
          let c1 := addGidneyCnt 0 bsz true true
          let (ok2, c2, bs, finPos, av') := propKbcLoopCnt n (propPos + bsz) (av - 1)
          (ok2, c1.add c2, (propPos, bsz, true) :: bs, finPos, av')

theorem propKbcLoop_stat {U : List Wire} (n : Nat) (Wlo : List Wire) (propPos : Nat)
    (curC bHi : Wire) (pool : Pool)
    (hctx : CtxOK U (Wlo ++ [curC, bHi] ++ pool)) (hW : Wlo.length = 256) (hpos : propPos ≤ 256)
    (hok : (propKbcLoopCnt n propPos pool.length).1 = true) :
    ProgStat U (propKbcLoop n Wlo propPos curC bHi pool).1
      (propKbcLoopCnt n propPos pool.length).2.1 ∧
    (propKbcLoop n Wlo propPos curC bHi pool).2.1.map (fun b => (b.pos, b.bsz, b.isKept)) =
      (propKbcLoopCnt n propPos pool.length).2.2.1 ∧
    (propKbcLoop n Wlo propPos curC bHi pool).2.2.1 =
      (propKbcLoopCnt n propPos pool.length).2.2.2.1 ∧
    (propKbcLoop n Wlo propPos curC bHi pool).2.2.2.2.length =
      (propKbcLoopCnt n propPos pool.length).2.2.2.2 ∧
    PropBankRevInv [curC, bHi] (propKbcLoop n Wlo propPos curC bHi pool).2.1.reverse ∧
    (∀ w, [(propKbcLoop n Wlo propPos curC bHi pool).2.2.2.1].count w ≤
      ([curC] ++ propBankWires (propKbcLoop n Wlo propPos curC bHi pool).2.1).count w) ∧
    (∀ w, (propBankWires (propKbcLoop n Wlo propPos curC bHi pool).2.1).count w +
      (propKbcLoop n Wlo propPos curC bHi pool).2.2.2.2.count w = pool.count w) := by
  induction n generalizing propPos curC pool with
  | zero =>
    refine ⟨ProgStat.nil U, rfl, rfl, rfl, trivial, fun w => by simp [propKbcLoop, propBankWires],
      fun w => by simp [propKbcLoop, propBankWires]⟩
  | succ m ih =>
    unfold propKbcLoopCnt at hok ⊢
    unfold propKbcLoop
    by_cases hrem : 256 - propPos - 1 ≤ pool.length
    · simp only [hrem, ↓reduceIte]
      have ha := alloc_spec (256 - propPos - 1) pool hrem
      have hrel := release_spec (alloc (256 - propPos - 1) pool).1 (alloc (256 - propPos - 1) pool).2
      have hctxG : CtxOK U ([] ++ slice Wlo propPos 256 ++ (alloc (256 - propPos - 1) pool).1 ++
          optL (some curC) ++ optL (some bHi)) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le Wlo propPos 256 w; have h2 := ha.2.2 w
        simp only [List.count_append, optL_some, count_cons_eq, List.count_nil]; (clear * - h1 h2; omega))
      have hSlen : (slice Wlo propPos 256).length = 256 - propPos := slice_length_of_le Wlo propPos 256 (by (clear * - hW; omega))
      have hG := addGidney_stat [] (slice Wlo propPos 256) (alloc (256 - propPos - 1) pool).1
        (some curC) (some bHi) hctxG (by (clear * - hSlen ha; omega))
      rw [hSlen] at hG
      refine ⟨hG, rfl, trivial, by rw [hrel.1]; (clear * - ha hrem; omega),
        ⟨fun w => by simp [propBankWires], trivial⟩,
        fun w => by simp [propBankWires],
        fun w => by simp only [propBankWires, List.flatMap_cons, List.flatMap_nil, Bool.false_eq_true,
          ↓reduceIte, List.append_nil, List.count_nil, zero_add]; rw [hrel.2 w, ha.2.2 w]⟩
    · simp only [hrem, ↓reduceIte] at hok ⊢
      have hav : pool.length ≠ 0 := by intro h0; simp [h0] at hok
      simp only [hav, ↓reduceIte] at hok ⊢
      set bsz := pool.length
      have ha1 := alloc1_spec pool (by (clear * - hav; omega))
      set kc := (alloc1 pool).1; set p1 := (alloc1 pool).2
      have ha2 := alloc_spec (bsz - 1) p1 (by rw [ha1.1])
      set cs := (alloc (bsz - 1) p1).1; set p2 := (alloc (bsz - 1) p1).2
      have hrel := release_spec cs p2
      set p3 := release cs p2
      have hp3len : p3.length = bsz - 1 := by rw [hrel.1, ha2.1, ha2.2.1, ha1.1]; (clear * -; omega)
      have hp3cnt : ∀ w, [kc].count w + p3.count w = pool.count w := fun w => by
        rw [hrel.2 w, ha2.2.2 w, ha1.2 w]
      have hctxG : CtxOK U ([] ++ slice Wlo propPos (propPos + bsz) ++ cs ++
          optL (some curC) ++ optL (some kc)) := CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le Wlo propPos (propPos + bsz) w
        have h2 := ha1.2 w; have h3 := ha2.2.2 w
        simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at h2 ⊢; (clear * - h1 h2 h3; omega))
      have hSlen : (slice Wlo propPos (propPos + bsz)).length = bsz := by rw [slice_length]; (clear * - hW hrem; omega)
      have hG := addGidney_stat [] (slice Wlo propPos (propPos + bsz)) cs (some curC) (some kc) hctxG
        (by (clear * - hSlen ha2; omega))
      rw [hSlen] at hG
      have hctxRec : CtxOK U (Wlo ++ [kc, bHi] ++ p3) := CtxOK.of_count_le hctx (fun w => by
        have := hp3cnt w; simp only [List.count_append, count_cons_eq, List.count_nil] at this ⊢; omega)
      have hrec := ih (propPos + bsz) kc p3 hctxRec (by (clear * - hrem; omega)) (by rw [hp3len]; exact hok)
      rw [hp3len] at hrec
      refine ⟨ProgStat.append hG hrec.1, by simp only [List.map_cons, hrec.2.1], hrec.2.2.1, hrec.2.2.2.1,
        ?_, fun w => ?_, fun w => ?_⟩
      · rw [List.reverse_cons]
        apply PropBankRevInv_append
        · refine PropBankRevInv_mono hrec.2.2.2.2.1 (fun w => by
            simp only [propBankWires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil,
              List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega))
        · refine ⟨fun w => by
            simp only [propBankWires, List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil,
              List.count_append, count_cons_eq, List.count_nil]; (clear * -; omega), trivial⟩
      · have hsub := hrec.2.2.2.2.2.1 w
        rw [propBankWires_cons]
        simp only [↓reduceIte, List.count_append] at hsub ⊢
        change [(propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.2.2.1].count w ≤
          [kc].count w + (propBankWires (propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.1).count w at hsub
        change [(propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.2.2.1].count w ≤
          [curC].count w + ([kc].count w + (propBankWires (propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.1).count w)
        (clear * - hsub; omega)
      · rw [propBankWires_cons, List.count_append]
        simp only [↓reduceIte]
        have h1 := hp3cnt w; have h2 := hrec.2.2.2.2.2.2 w
        change (propBankWires (propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.1).count w +
          (propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.2.2.2.count w = p3.count w at h2
        change [kc].count w + (propBankWires (propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.1).count w +
          (propKbcLoop m Wlo (propPos + bsz) kc bHi p3).2.2.2.2.count w = pool.count w
        (clear * - h1 h2; omega)

def propKbcRevLoopCnt : List (Nat × Nat × Bool) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz, isKept) :: bks, av =>
      let ok1 := decide (bsz - 1 ≤ av ∧ pos + bsz ≤ 256)
      let c1 := subGidneyCnt 0 bsz true true
      let av' := if isKept then av + 1 else av
      let (ok2, c2, avFin) := propKbcRevLoopCnt bks av'
      (ok1 && ok2, c1.add c2, avFin)

theorem propKbcRevLoop_stat {U : List Wire} (Wlo ext : List Wire) (bks : List PropBank) (pool : Pool)
    (hctx : CtxOK U (Wlo ++ ext ++ propBankWires bks ++ pool)) (hW : Wlo.length = 256)
    (hinv : PropBankRevInv ext bks)
    (hok : (propKbcRevLoopCnt (bks.map (fun b => (b.pos, b.bsz, b.isKept))) pool.length).1 = true) :
    ProgStat U (propKbcRevLoop Wlo bks pool).1
      (propKbcRevLoopCnt (bks.map (fun b => (b.pos, b.bsz, b.isKept))) pool.length).2.1 ∧
    (propKbcRevLoop Wlo bks pool).2.length =
      (propKbcRevLoopCnt (bks.map (fun b => (b.pos, b.bsz, b.isKept))) pool.length).2.2 ∧
    ∀ w, (propKbcRevLoop Wlo bks pool).2.count w = (propBankWires bks).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [propKbcRevLoop, propKbcRevLoopCnt, List.map_nil]
    exact ⟨ProgStat.nil U, trivial, fun w => by simp [propBankWires]⟩
  | cons bk rest ih =>
    unfold propKbcRevLoopCnt at hok ⊢
    unfold propKbcRevLoop
    simp only [List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨hbsz, hbound⟩, hokRest⟩ := hok
    have ha := alloc_spec (bk.bsz - 1) pool hbsz
    set cs := (alloc (bk.bsz - 1) pool).1; set p1 := (alloc (bk.bsz - 1) pool).2
    have hrel := release_spec cs p1
    set p2 := release cs p1
    have hp2len : p2.length = pool.length := by rw [hrel.1]; (clear * - ha hbsz; omega)
    have hp2cnt : ∀ w, p2.count w = pool.count w := fun w => by rw [hrel.2 w, ha.2.2 w]
    have hctxS : CtxOK U ([] ++ slice Wlo bk.pos (bk.pos + bk.bsz) ++ cs ++
        optL (some bk.bcin) ++ optL (some bk.bcout)) := CtxOK.of_count_le hctx (fun w => by
      have h1 := count_slice_le Wlo bk.pos (bk.pos + bk.bsz) w
      have h2 := ha.2.2 w; have h3 := hinv.1 w
      simp only [List.count_append, optL_some, count_cons_eq, List.count_nil] at h3 ⊢; (clear * - h1 h2 h3; omega))
    have hSlen : (slice Wlo bk.pos (bk.pos + bk.bsz)).length = bk.bsz := by rw [slice_length]; (clear * - hW hbound; omega)
    have hS := subGidney_stat [] (slice Wlo bk.pos (bk.pos + bk.bsz)) cs (some bk.bcin) (some bk.bcout)
      hctxS (by (clear * - hSlen ha; omega))
    rw [hSlen] at hS
    set p3 : Pool := if bk.isKept then release1 bk.bcout p2 else p2
    have hp3 : p3.length = (if bk.isKept then pool.length + 1 else pool.length) ∧
        ∀ w, p3.count w = (if bk.isKept then [bk.bcout] else []).count w + pool.count w := by
      cases hk : bk.isKept
      · simp [p3, hk, hp2len, hp2cnt]
      · simp only [p3, hk, ↓reduceIte]
        have hr1 := release1_spec bk.bcout p2
        exact ⟨by rw [hr1.1, hp2len], fun w => by rw [hr1.2 w, hp2cnt w]⟩
    have hctxRec : CtxOK U (Wlo ++ ext ++ propBankWires rest ++ p3) := CtxOK.of_count_le hctx (fun w => by
      have hz26 := hp3.2 w; rw [propBankWires_cons] at *; simp only [List.count_append] at *; (clear * - hz26; omega))
    have hrec := ih p3 hctxRec hinv.2 (by rw [hp3.1]; exact hokRest)
    rw [hp3.1] at hrec
    refine ⟨ProgStat.append hS hrec.1, hrec.2.1, fun w => ?_⟩
    rw [hrec.2.2 w, hp3.2 w, propBankWires_cons, List.count_append]; (clear * -; omega)

end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
-- Section: W4_Toom4_StaticD1

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_StaticD1`: Zero-Sorry Parametric `ProgStat` & `CtxOK` Certificates
(`toom4LeavesMake`, `toom4LeavesClear`, `toom4CascadeFwd`, `toom4CascadeRev`)

Zero `sorry`, zero `decide +kernel`, zero `native_decide`.
Strict `-DwarningAsError=true -s 6144` clean.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

local infixl:65 " +ᶜ " => Counts.add
local infixl:65 " ++ˢ " => ProgStat.append

/-! ## Helper `List.count` & `Bool` Lemmas for Section 7 -/

theorem count_headD_le {l : List Wire} (hl : 0 < l.length) (w : Wire) :
    [l.headD 0].count w ≤ l.count w := by
  have h := count_headD_add_tail hl w
  (clear * - h; omega)

theorem count_tail_le (l : List Wire) (w : Wire) :
    l.tail.count w ≤ l.count w := by
  cases l with
  | nil => simp
  | cons x xs => simp [List.count_cons]

theorem count_drop_headD_le {l : List Wire} {k : Nat} (hk : k < l.length) (w : Wire) :
    [(l.drop k).headD 0].count w ≤ l.count w := by
  have h := count_drop_headD_split hk w
  (clear * - h; omega)

theorem count_split2 {l : List Wire} (hl : 2 ≤ l.length) (w : Wire) :
    [l.headD 0].count w + [(l.drop 1).headD 0].count w + (l.drop 2).count w = l.count w := by
  rcases l with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simp at hl
  · simp at hl
  · simp only [List.headD, List.drop_succ_cons, List.drop_zero, List.count_cons, List.count_nil]
    (clear * -; omega)

theorem count_take_drop_last {l : List Wire} {k : Nat} (hl : l.length = k + 1) (w : Wire) :
    (l.take k).count w + [(l.drop k).headD 0].count w = l.count w := by
  have h := count_drop_headD_split (l := l) (k := k) (by (clear * - hl; omega)) w
  have hnil : l.drop (k + 1) = [] := List.drop_eq_nil_of_le (by (clear * - hl; omega))
  rw [hnil, List.count_nil] at h
  (clear * - h; omega)

theorem count_M_split {M : List Wire} (hM : M.length = 255) (w : Wire) :
    (slice M 0 63).count w + (slice M 63 127).count w +
    (slice M 127 191).count w + (slice M 191 255).count w = M.count w := by
  have h1 := count_slice_eq_split M 0 63 127 (by (clear * -; omega)) (by (clear * -; omega)) w
  have h2 := count_slice_eq_split M 0 127 191 (by (clear * -; omega)) (by (clear * -; omega)) w
  have h3 := count_slice_eq_split M 0 191 255 (by (clear * -; omega)) (by (clear * -; omega)) w
  have hfull : slice M 0 255 = M := by
    unfold slice
    simp [List.take_of_length_le (by (clear * - hM; omega) : M.length ≤ 255)]
  rw [hfull] at h3
  (clear * - h1 h2 h3; omega)

theorem and_bool_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-! ## `LeafRegs` & `InterpRegs` Shared Shapes and Wire Packs -/

def leafRegsWires (L : LeafRegs) : List Wire :=
  L.r0Hi ++ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi

def LeafRegsLen (L : LeafRegs) : Prop :=
  L.r0Hi.length = 125 ∧ L.r1.length = 132 ∧ L.r2.length = 130 ∧
  L.r3.length = 136 ∧ L.r4.length = 135 ∧ L.r5.length = 136 ∧ L.r6Hi.length = 126

def interpRegsWires (I : InterpRegs) : List Wire :=
  I.r0Hi ++ I.c1Hi ++ I.c2 ++ I.c3 ++ I.c4 ++ I.c5Hi ++ I.r6Hi

def InterpRegsLen (I : InterpRegs) : Prop :=
  I.r0Hi.length = 125 ∧ I.c1Hi.length = 128 ∧ I.c2.length = 130 ∧
  I.c3.length = 130 ∧ I.c4.length = 130 ∧ I.c5Hi.length = 128 ∧ I.r6Hi.length = 126

/-! ## Stage 1: `toom4LeavesMake` -/

def toom4LeavesMakeCnt (av : Nat) : Bool × Counts × Nat :=
  let ok0  := decide (1 ≤ av)
  let av0  := av - 1
  let ok1  := decide (65 ≤ av0)
  let av1  := av0 - 65
  let ok2  := decide (65 ≤ av1)
  let av2  := av1 - 65
  let ok3  := decide (66 ≤ av2)
  let av3  := av2 - 66
  let cEA  := (⟨0, 0, 1⟩ : Counts) +ᶜ addOddOutOfPlaceCnt 64 64 65 +ᶜ
              addOutOfPlaceCnt 64 64 65 +ᶜ addOutOfPlaceCnt 65 65 66
  let ok4  := decide (132 ≤ av3)
  let av4  := av3 - 132
  let okR1 := decide (3 * 66 - 3 ≤ av4)
  let cR1  := directSquareMakeCnt 66 132 false
  let av5  := av4
  let cEB1 := uncomputeAddOop0TCnt 65 65 66
  let av6  := 66 + av5
  let ok7  := decide (65 ≤ av6)
  let av7  := av6 - 65
  let ok8  := decide (1 ≤ av7)
  let av8  := av7 - 1
  let rB2  := absDiffOopCnt 65 65 65 av8
  let av9  := rB2.2.2
  let ok10 := decide (130 ≤ av9)
  let av10 := av9 - 130
  let okR2 := decide (3 * 65 - 3 ≤ av10)
  let cR2  := directSquareMakeCnt 65 130 false
  let av11 := av10
  let rC1  := uncomputeAbsDiffOop0TCnt 65 65 65 65 av11
  let av12 := rC1.2
  let av13 := 65 + (av12 + 1)
  let cEC2 := uncomputeAddOop0TCnt 64 64 65 +ᶜ uncomputeAddOop0TCnt 64 64 65
  let av14 := 65 + (65 + av13)
  -- Block 3: r5
  let ok15 := decide (67 ≤ av14)
  let av15 := av14 - 67
  let ok16 := decide (67 ≤ av15)
  let av16 := av15 - 67
  let ok17 := decide (68 ≤ av16)
  let av17 := av16 - 68
  let cED  := addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ
              addShiftedOopCnt 67 67 1 68
  let ok18 := decide (136 ≤ av17)
  let av18 := av17 - 136
  let okR5 := decide (3 * 68 - 3 ≤ av18)
  let cR5  := directSquareMakeCnt 68 136 false
  let av19 := av18
  let cEE  := uncomputeAddShiftedOop0TCnt 67 67 1 68 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67
  let av20 := 67 + (67 + (68 + av19))
  -- Block 4 & 5: r3, r4
  let ok21 := decide (67 ≤ av20)
  let av21 := av20 - 67
  let ok22 := decide (67 ≤ av21)
  let av22 := av21 - 67
  let ok23 := decide (67 ≤ av22)
  let av23 := av22 - 67
  let cEF  := addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ
              addOutOfPlaceCnt 66 67 67
  let ok24 := decide (136 ≤ av23)
  let av24 := av23 - 136
  let okR3 := decide (67 - 1 ≤ av24)
  let cR3  := directSquareMakeCnt 67 136 true
  let av25 := av24
  let cEG1 := uncomputeAddOop0TCnt 66 67 67
  let av26 := 67 + av25
  let ok27 := decide (67 ≤ av26)
  let av27 := av26 - 67
  let ok28 := decide (1 ≤ av27)
  let av28 := av27 - 1
  let cEG2 := oddAbsDiffHalfMakeCnt 66 67 67
  let ok29 := decide (136 ≤ av28)
  let av29 := av28 - 136
  let okR4 := decide (67 - 1 ≤ av29)
  let cR4  := directSquareMakeCnt 67 136 true
  let av30 := av29
  let av31 := av30 + 1
  let cEH  := oddAbsDiffHalfClearCnt 66 67 67 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ (⟨0, 0, 1⟩ : Counts)
  let av32 := (67 + (67 + (67 + (av31 + 1)))) + 1
  -- Block 6: r6
  let ok33 := decide (128 ≤ av32)
  let av33 := av32 - 128
  let okR6 := decide (3 * 64 - 3 ≤ av33)
  let cR6  := directSquareMakeCnt 64 128 false +ᶜ (⟨0, 0, 1⟩ : Counts)
  let av34 := av33
  let av35 := (av34 + 1) + 1
  -- Block 7: r0
  let ok36 := decide (125 ≤ av35)
  let av36 := av35 - 125
  let okR0 := decide (63 - 1 ≤ av36)
  let cR0  := directSquareMakeCnt 63 125 true
  let av37 := av36
  let ok :=
    ok0 && ok1 && ok2 && ok3 && ok4 && okR1 && ok7 && ok8 && rB2.1 &&
    ok10 && okR2 && ok15 && ok16 && ok17 && ok18 && okR5 &&
    ok21 && ok22 && ok23 && ok24 && okR3 && ok27 && ok28 && ok29 && okR4 &&
    ok33 && okR6 && ok36 && okR0
  let cnt :=
    cEA +ᶜ cR1 +ᶜ cEB1 +ᶜ rB2.2.1 +ᶜ cR2 +ᶜ rC1.1 +ᶜ cEC2 +ᶜ
    cED +ᶜ cR5 +ᶜ cEE +ᶜ cEF +ᶜ cR3 +ᶜ cEG1 +ᶜ cEG2 +ᶜ cR4 +ᶜ cEH +ᶜ cR6 +ᶜ cR0
  (ok, cnt, av37)

/-! ## Stage 9: `toom4LeavesClear` -/

def toom4LeavesClearCnt (av : Nat) : Bool × Counts × Nat :=
  -- 7: r0
  let okR0 := decide (63 - 1 ≤ av)
  let cR0  := directSquareClearCnt 63 125 true
  let av1  := av
  let av2  := 125 + av1
  -- 6: r6
  let ok3  := decide (2 ≤ av2)
  let av3  := av2 - 2
  let okR6 := decide (3 * 64 - 3 ≤ av3)
  let cR6  := (⟨0, 0, 1⟩ : Counts) +ᶜ directSquareClearCnt 64 128 false
  let av4  := av3
  let av5  := 128 + av4
  -- one
  let ok6  := decide (1 ≤ av5)
  let av6  := av5 - 1
  -- 5 & 4: r4, r3
  let ok7  := decide (67 ≤ av6)
  let av7  := av6 - 67
  let ok8  := decide (67 ≤ av7)
  let av8  := av7 - 67
  let ok9  := decide (67 ≤ av8)
  let av9  := av8 - 67
  let ok10 := decide (1 ≤ av9)
  let av10 := av9 - 1
  let cE1  := (⟨0, 0, 1⟩ : Counts) +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ
              addShiftedOopCnt 64 64 2 67 +ᶜ oddAbsDiffHalfMakeCnt 66 67 67
  let ok11 := decide (1 ≤ av10)
  let av11 := av10 - 1
  let okR4 := decide (67 - 1 ≤ av11)
  let cR4  := directSquareClearCnt 67 136 true
  let av12 := av11
  let av13 := 136 + av12
  let cE2a := oddAbsDiffHalfClearCnt 66 67 67
  let av14 := 67 + (av13 + 1)
  let ok15 := decide (67 ≤ av14)
  let av15 := av14 - 67
  let cE2b := addOutOfPlaceCnt 66 67 67
  let okR3 := decide (67 - 1 ≤ av15)
  let cR3  := directSquareClearCnt 67 136 true
  let av16 := av15
  let av17 := 136 + av16
  let cE3  := uncomputeAddOop0TCnt 66 67 67 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67
  let av18 := 67 + (67 + (67 + av17))
  -- 3: r5
  let ok19 := decide (67 ≤ av18)
  let av19 := av18 - 67
  let ok20 := decide (67 ≤ av19)
  let av20 := av19 - 67
  let ok21 := decide (68 ≤ av20)
  let av21 := av20 - 68
  let cE4  := addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ
              addShiftedOopCnt 67 67 1 68
  let okR5 := decide (3 * 68 - 3 ≤ av21)
  let cR5  := directSquareClearCnt 68 136 false
  let av22 := av21
  let av23 := 136 + av22
  let cE5  := uncomputeAddShiftedOop0TCnt 67 67 1 68 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ
              uncomputeAddShiftedOop0TCnt 64 64 2 67
  let av24 := 67 + (67 + (68 + av23))
  -- 2 & 1: r2, r1
  let ok25 := decide (65 ≤ av24)
  let av25 := av24 - 65
  let ok26 := decide (65 ≤ av25)
  let av26 := av25 - 65
  let ok27 := decide (65 ≤ av26)
  let av27 := av26 - 65
  let ok28 := decide (1 ≤ av27)
  let av28 := av27 - 1
  let r6b  := absDiffOopCnt 65 65 65 av28
  let av29 := r6b.2.2
  let cE6  := addOddOutOfPlaceCnt 64 64 65 +ᶜ addOutOfPlaceCnt 64 64 65 +ᶜ r6b.2.1
  let okR2 := decide (3 * 65 - 3 ≤ av29)
  let cR2  := directSquareClearCnt 65 130 false
  let av30 := av29
  let av31 := 130 + av30
  let r7a  := uncomputeAbsDiffOop0TCnt 65 65 65 65 av31
  let av32 := r7a.2
  let av33 := 65 + (av32 + 1)
  let ok34 := decide (66 ≤ av33)
  let av34 := av33 - 66
  let cE7b := addOutOfPlaceCnt 65 65 66
  let okR1 := decide (3 * 66 - 3 ≤ av34)
  let cR1  := directSquareClearCnt 66 132 false
  let av35 := av34
  let av36 := 132 + av35
  let cE8  := uncomputeAddOop0TCnt 65 65 66 +ᶜ
              uncomputeAddOop0TCnt 64 64 65 +ᶜ
              uncomputeAddOop0TCnt 64 64 65 +ᶜ (⟨0, 0, 1⟩ : Counts)
  let av37 := (65 + (65 + (66 + av36))) + 1
  let ok :=
    okR0 && ok3 && okR6 && ok6 && ok7 && ok8 && ok9 && ok10 && ok11 && okR4 &&
    ok15 && okR3 && ok19 && ok20 && ok21 && okR5 &&
    ok25 && ok26 && ok27 && ok28 && r6b.1 && okR2 && ok34 && okR1
  let cnt :=
    cR0 +ᶜ cR6 +ᶜ cE1 +ᶜ cR4 +ᶜ cE2a +ᶜ cE2b +ᶜ cR3 +ᶜ cE3 +ᶜ
    cE4 +ᶜ cR5 +ᶜ cE5 +ᶜ cE6 +ᶜ cR2 +ᶜ r7a.1 +ᶜ cE7b +ᶜ cR1 +ᶜ cE8
  (ok, cnt, av37)

/-! ## Stages 3 & 7: `CascadeState` Shape, `toom4CascadeFwd`, `toom4CascadeRev` -/

structure CascadeShape where
  kc2 : List (Nat × Nat)
  kc3 : List (Nat × Nat)
  kc4 : List (Nat × Nat)
  kc5 : List (Nat × Nat)
  kc6 : List (Nat × Nat)
  deriving DecidableEq, Repr

def cascadeStateShape (C : CascadeState) : CascadeShape :=
  ⟨C.kc2.map (fun e => (e.pos, e.bsz)),
   C.kc3.map (fun e => (e.pos, e.bsz)),
   C.kc4.map (fun e => (e.pos, e.bsz)),
   C.kc5.map (fun e => (e.pos, e.bsz)),
   C.kc6.map (fun e => (e.pos, e.bsz))⟩

def cascadeStateWires (C : CascadeState) : List Wire :=
  [C.k1] ++ C.kc2.map BankEntry.kc ++ C.kc3.map BankEntry.kc ++
  C.kc4.map BankEntry.kc ++ C.kc5.map BankEntry.kc ++ C.kc6.map BankEntry.kc ++
  [C.c6_0, C.c6_1]

def CascadeInv (I : InterpRegs) (C : CascadeState) : Prop :=
  C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi

def toom4CascadeFwdCnt (av : Nat) : Bool × Counts × CascadeShape × Nat :=
  let ok1 := decide (63 ≤ av)
  let c1 := addGidneyCnt 63 63 false true
  let av1 := av - 1
  let r2 := addKBCCnt 65 130 true false av1
  let r3 := addKBCCnt 66 130 false false r2.2.2.2
  let r4 := addKBCCnt 66 130 false false r3.2.2.2
  let r5 := addKBCCnt 65 128 false false r4.2.2.2
  let ok6 := decide (2 ≤ r5.2.2.2)
  let av6 := r5.2.2.2 - 2
  let r6 := addKBCCnt 65 128 false false av6
  let ok := ok1 && r2.1 && r3.1 && r4.1 && r5.1 && ok6 && r6.1
  let cnt := c1 +ᶜ r2.2.1 +ᶜ r3.2.1 +ᶜ r4.2.1 +ᶜ r5.2.1 +ᶜ (⟨0, 0, 1⟩ : Counts) +ᶜ r6.2.1
  (ok, cnt, ⟨r2.2.2.1, r3.2.2.1, r4.2.2.1, r5.2.2.1, r6.2.2.1⟩, r6.2.2.2)

def toom4CascadeRevCnt (sh : CascadeShape) (av : Nat) : Bool × Counts × Nat :=
  let r6 := addKBCRevCnt 65 128 sh.kc6 false false av
  let av2 := 2 + r6.2.2
  let r5 := addKBCRevCnt 65 128 sh.kc5 false false av2
  let r4 := addKBCRevCnt 66 130 sh.kc4 false false r5.2.2
  let r3 := addKBCRevCnt 66 130 sh.kc3 false false r4.2.2
  let r2 := addKBCRevCnt 65 130 sh.kc2 true false r3.2.2
  let ok1 := decide (62 ≤ r2.2.2)
  let c1 := subGidneyCnt 63 63 false true
  let av7 := r2.2.2 + 1
  let ok := r6.1 && r5.1 && r4.1 && r3.1 && r2.1 && ok1
  let cnt := r6.2.1 +ᶜ (⟨0, 0, 1⟩ : Counts) +ᶜ r5.2.1 +ᶜ r4.2.1 +ᶜ r3.2.1 +ᶜ r2.2.1 +ᶜ c1
  (ok, cnt, av7)
/-! ## Proofs (with lower-level defs & `*Cnt` shadows `local irreducible` for instant elaboration) -/

section Proofs

attribute [local irreducible]
  addOutOfPlace uncomputeAddOop0T addShiftedOop uncomputeAddShiftedOop0T
  absDiffOop uncomputeAbsDiffOop0T oddAbsDiffHalfMake oddAbsDiffHalfClear
  directSquareMake directSquareClear addKBC addKBCRev
  addOutOfPlaceCnt uncomputeAddOop0TCnt addShiftedOopCnt uncomputeAddShiftedOop0TCnt
  absDiffOopCnt uncomputeAbsDiffOop0TCnt oddAbsDiffHalfMakeCnt oddAbsDiffHalfClearCnt
  directSquareMakeCnt directSquareClearCnt addKBCCnt addKBCRevCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount T4Challenge.gateSlots

theorem toom4LeavesMake_stat {U : List Wire} (M : List Wire) (pool : Pool)
    (hctx : CtxOK U (M ++ pool)) (hM : M.length = 255)
    (hok : (toom4LeavesMakeCnt pool.length).1 = true) :
    ProgStat U (toom4LeavesMake M pool).1 (toom4LeavesMakeCnt pool.length).2.1 ∧
    LeafRegsLen (toom4LeavesMake M pool).2.2.1 ∧
    (toom4LeavesMake M pool).2.2.2.length = (toom4LeavesMakeCnt pool.length).2.2 ∧
    ∀ w, (leafRegsWires (toom4LeavesMake M pool).2.2.1).count w +
      (toom4LeavesMake M pool).2.2.2.count w = pool.count w := by
  unfold toom4LeavesMakeCnt at hok ⊢
  unfold toom4LeavesMake
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok0, ok1⟩, ok2⟩, ok3⟩, ok4⟩, okR1⟩, ok7⟩, ok8⟩, okB2⟩,
    ok10⟩, okR2⟩, ok15⟩, ok16⟩, ok17⟩, ok18⟩, okR5⟩,
    ok21⟩, ok22⟩, ok23⟩, ok24⟩, okR3⟩, ok27⟩, ok28⟩, ok29⟩, okR4⟩,
    ok33⟩, okR6⟩, ok36⟩, okR0⟩ := hok
  -- Slices of M
  set y0r := slice M 0 63
  set y1 := slice M 63 127
  set y2 := slice M 127 191
  set y3 := slice M 191 255
  have hy0r : y0r.length = 63 := by rw [slice_length_of_le M 0 63 (by (clear * - hM; omega))]
  have hy1  : y1.length = 64  := by rw [slice_length_of_le M 63 127 (by (clear * - hM; omega))]
  have hy2  : y2.length = 64  := by rw [slice_length_of_le M 127 191 (by (clear * - hM; omega))]
  have hy3  : y3.length = 64  := by rw [slice_length_of_le M 191 255 (by (clear * - hM; omega))]
  have hMs  : ∀ w, y0r.count w + y1.count w + y2.count w + y3.count w = M.count w :=
    count_M_split hM
  -- one, y0
  have ha0 := alloc1_spec pool (of_decide_eq_true ok0)
  set one := (alloc1 pool).1; set p0 := (alloc1 pool).2
  set y0 := one :: y0r
  have hy0 : y0.length = 64 := by simp [y0, hy0r]
  have hy0_c : ∀ w, y0.count w = [one].count w + y0r.count w := fun w => by
    simp [y0, List.count_cons, Nat.add_comm]
  have hp0_l : p0.length = pool.length - 1 := ha0.1
  have hp0_c : ∀ w, [one].count w + p0.count w = pool.count w := ha0.2
  -- t0, t1, gP1
  have ha1 := alloc_spec 65 p0 (by rw [hp0_l]; exact of_decide_eq_true ok1)
  set t0 := (alloc 65 p0).1; set p1 := (alloc 65 p0).2
  have ha2 := alloc_spec 65 p1 (by rw [ha1.2.1, hp0_l]; exact of_decide_eq_true ok2)
  set t1 := (alloc 65 p1).1; set p2 := (alloc 65 p1).2
  have ha3 := alloc_spec 66 p2 (by rw [ha2.2.1, ha1.2.1, hp0_l]; exact of_decide_eq_true ok3)
  set gP1 := (alloc 66 p2).1; set p3 := (alloc 66 p2).2
  have hEA : ProgStat U ([.X one] ++ addOddOutOfPlace y0 y2 t0 ++ addOutOfPlace y1 y3 t1 ++ addOutOfPlace t0 t1 gP1)
      ((⟨0, 0, 1⟩ : Counts) +ᶜ addOddOutOfPlaceCnt 64 64 65 +ᶜ
        addOutOfPlaceCnt 64 64 65 +ᶜ addOutOfPlaceCnt 65 65 66) := by
    have hX := ProgStat.X (a := one) (hctx.mem_of_count_le fun w => by
      have hz1 := hp0_c w; simp only [List.count_append]; (clear * - hz1; omega))
    have hA1 : ProgStat U (addOddOutOfPlace y0 y2 t0) (addOddOutOfPlaceCnt 64 64 65) := by
      exact (addOddOutOfPlace_stat y0 y2 t0 (hctx.of_count_le fun w => by
        have hz2 := hMs w; have hz3 := hy0_c w; have hz4 := hp0_c w; have hz5 := ha1.2.2 w
        simp only [List.count_append]; (clear * - hz2 hz3 hz4 hz5; omega))).of_eq (by rw [hy0, hy2, ha1.1])
    have hA2 : ProgStat U (addOutOfPlace y1 y3 t1) (addOutOfPlaceCnt 64 64 65) := by
      exact (addOutOfPlace_stat y1 y3 t1 (hctx.of_count_le fun w => by
        have hz6 := hMs w; have hz7 := hp0_c w; have hz8 := ha1.2.2 w; have hz9 := ha2.2.2 w
        simp only [List.count_append]; (clear * - hz6 hz7 hz8 hz9; omega))).of_eq (by rw [hy1, hy3, ha2.1])
    have hA3 : ProgStat U (addOutOfPlace t0 t1 gP1) (addOutOfPlaceCnt 65 65 66) := by
      exact (addOutOfPlace_stat t0 t1 gP1 (hctx.of_count_le fun w => by
        have hz10 := hp0_c w; have hz11 := ha1.2.2 w; have hz12 := ha2.2.2 w; have hz13 := ha3.2.2 w
        simp only [List.count_append]; (clear * - hz10 hz11 hz12 hz13; omega))).of_eq (by rw [ha1.1, ha2.1, ha3.1])
    exact hX ++ˢ hA1 ++ˢ hA2 ++ˢ hA3
  -- r1, pR1
  have ha4 := alloc_spec 132 p3 (by rw [ha3.2.1, ha2.2.1, ha1.2.1, hp0_l]; exact of_decide_eq_true ok4)
  set r1 := (alloc 132 p3).1; set p4 := (alloc 132 p3).2
  have hR1 := directSquareMake_stat gP1 r1 false p4
    (hctx.of_count_le fun w => by
      have hz14 := hp0_c w; have hz15 := ha1.2.2 w; have hz16 := ha2.2.2 w; have hz17 := ha3.2.2 w; have hz18 := ha4.2.2 w
      simp only [List.count_append]; (clear * - hz14 hz15 hz16 hz17 hz18; omega))
    (by (clear * - ha3; omega)) (by dsimp; (clear * - ha3 ha4; omega)) (by dsimp; rw [ha3.1, ha4.2.1, ha3.2.1, ha2.2.1, ha1.2.1, hp0_l]; exact of_decide_eq_true okR1)
  rw [ha3.1, ha4.1] at hR1
  set p5 := (directSquareMake gP1 r1 false p4).2
  have hp5_l : p5.length = pool.length - 1 - 65 - 65 - 66 - 132 := by rw [hR1.2.1]; (clear * - ha0 ha1 ha2 ha3 ha4; omega)
  -- eB1, release gP1
  have hEB1 : ProgStat U (uncomputeAddOop0T t0 t1 gP1) (uncomputeAddOop0TCnt 65 65 66) := by
    exact (uncomputeAddOop0T_stat t0 t1 gP1 (hctx.of_count_le fun w => by
      have hz19 := hp0_c w; have hz20 := ha1.2.2 w; have hz21 := ha2.2.2 w; have hz22 := ha3.2.2 w
      simp only [List.count_append]; (clear * - hz19 hz20 hz21 hz22; omega))).of_eq (by rw [ha1.1, ha2.1, ha3.1])
  have hr6 := release_spec gP1 p5
  set p6 := release gP1 p5
  have hp6_l : p6.length = 66 + (pool.length - 1 - 65 - 65 - 66 - 132) := by
    rw [hr6.1, ha3.1, hp5_l]
  have hp6_c : ∀ w, [one].count w + t0.count w + t1.count w + r1.count w + p6.count w = pool.count w := fun w => by
    have hz23 := hp0_c w; have hz24 := ha1.2.2 w; have hz25 := ha2.2.2 w; have hz26 := ha3.2.2 w
    have hz27 := ha4.2.2 w; have hz28 := hR1.2.2 w; have hz29 := hr6.2 w; (clear * - hz23 hz24 hz25 hz26 hz27 hz28 hz29; omega)
  -- gM1, sgnM1, absDiffOop
  have ha7 := alloc_spec 65 p6 (by rw [hp6_l]; exact of_decide_eq_true ok7)
  set gM1 := (alloc 65 p6).1; set p7 := (alloc 65 p6).2
  have ha8 := alloc1_spec p7 (by rw [ha7.2.1, hp6_l]; exact of_decide_eq_true ok8)
  set sgnM1 := (alloc1 p7).1; set p8 := (alloc1 p7).2
  have hp8_l : p8.length = 66 + (pool.length - 1 - 65 - 65 - 66 - 132) - 65 - 1 := by
    rw [ha8.1, ha7.2.1, hp6_l]
  have hB2 := absDiffOop_stat t0 t1 gM1 sgnM1 p8
    (hctx.of_count_le fun w => by
      have hz30 := hp6_c w; have hz31 := ha7.2.2 w; have hz32 := ha8.2 w
      simp only [List.count_append]; (clear * - hz30 hz31 hz32; omega))
    (by rw [ha1.1, ha2.1, ha7.1, hp8_l]; exact okB2)
  rw [ha1.1, ha2.1, ha7.1, hp8_l] at hB2
  set dM1 := (absDiffOop t0 t1 gM1 sgnM1 p8).2.1
  set p9 := (absDiffOop t0 t1 gM1 sgnM1 p8).2.2
  have hdM1_l : dM1.length = 65 := by rw [hB2.2.1]; decide
  -- r2, pR2
  have ha10 := alloc_spec 130 p9 (by rw [hB2.2.2.1]; exact of_decide_eq_true ok10)
  set r2 := (alloc 130 p9).1; set p10 := (alloc 130 p9).2
  have hp10_l : p10.length = (absDiffOopCnt 65 65 65
      (66 + (pool.length - 1 - 65 - 65 - 66 - 132) - 65 - 1)).2.2 - 130 := by
    rw [ha10.2.1, hB2.2.2.1]
  have hR2 := directSquareMake_stat gM1 r2 false p10
    (hctx.of_count_le fun w => by
      have hz33 := hp6_c w; have hz34 := ha7.2.2 w; have hz35 := ha8.2 w; have hz36 := hB2.2.2.2 w; have hz37 := ha10.2.2 w
      simp only [List.count_append]; (clear * - hz33 hz34 hz35 hz36 hz37; omega))
    (by (clear * - ha7; omega)) (by dsimp; (clear * - ha10 ha7; omega)) (by dsimp; rw [ha7.1, hp10_l]; exact of_decide_eq_true okR2)
  rw [ha7.1, ha10.1] at hR2
  set p11 := (directSquareMake gM1 r2 false p10).2
  have hp11_l : p11.length = (absDiffOopCnt 65 65 65
      (66 + (pool.length - 1 - 65 - 65 - 66 - 132) - 65 - 1)).2.2 - 130 := by
    rw [hR2.2.1, hp10_l]
  -- eC1, release gM1/sgnM1, eC2, release t0/t1
  have hC1 := uncomputeAbsDiffOop0T_stat t0 t1 gM1 sgnM1 dM1 p11
    (hctx.of_count_le fun w => by
      have hz38 := hp6_c w; have hz39 := ha7.2.2 w; have hz40 := ha8.2 w; have hz41 := hB2.2.2.2 w
      have hz42 := ha10.2.2 w; have hz43 := hR2.2.2 w
      simp only [List.count_append]; (clear * - hz38 hz39 hz40 hz41 hz42 hz43; omega))
  rw [ha1.1, ha2.1, ha7.1, hdM1_l, hp11_l] at hC1
  set p12 := (uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11).2
  have hr13a := release1_spec sgnM1 p12
  have hr13b := release_spec gM1 (release1 sgnM1 p12)
  set p13 := release gM1 (release1 sgnM1 p12)
  have hEC2 : ProgStat U (uncomputeAddOop0T y1 y3 t1 ++ uncomputeAddOop0T y0 y2 t0)
      (uncomputeAddOop0TCnt 64 64 65 +ᶜ uncomputeAddOop0TCnt 64 64 65) := by
    have h1 := (uncomputeAddOop0T_stat y1 y3 t1 (hctx.of_count_le fun w => by
      have hz44 := hMs w; have hz45 := hp6_c w; simp only [List.count_append]; (clear * - hz44 hz45; omega))).of_eq (by rw [hy1, hy3, ha2.1])
    have h2 := (uncomputeAddOop0T_stat y0 y2 t0 (hctx.of_count_le fun w => by
      have hz46 := hMs w; have hz47 := hy0_c w; have hz48 := hp6_c w; simp only [List.count_append]; (clear * - hz46 hz47 hz48; omega))).of_eq (by rw [hy0, hy2, ha1.1])
    exact h1 ++ˢ h2
  have hr14a := release_spec t1 p13
  have hr14b := release_spec t0 (release t1 p13)
  set p14 := release t0 (release t1 p13)
  have hp14_l : p14.length = 65 + (65 + (65 + ((uncomputeAbsDiffOop0TCnt 65 65 65 65
      ((absDiffOopCnt 65 65 65 (66 + (pool.length - 1 - 65 - 65 - 66 - 132) - 65 - 1)).2.2 - 130)).2 + 1))) := by
    rw [hr14b.1, hr14a.1, hr13b.1, hr13a.1, ha1.1, ha2.1, ha7.1, hC1.2.1]
  have hp14_c : ∀ w, [one].count w + r1.count w + r2.count w + p14.count w = pool.count w := fun w => by
    have hz49 := hp6_c w; have hz50 := ha7.2.2 w; have hz51 := ha8.2 w; have hz52 := hB2.2.2.2 w
    have hz53 := ha10.2.2 w; have hz54 := hR2.2.2 w; have hz55 := hC1.2.2 w
    have hz56 := hr13a.2 w; have hz57 := hr13b.2 w; have hz58 := hr14a.2 w; have hz59 := hr14b.2 w; (clear * - hz49 hz50 hz51 hz52 hz53 hz54 hz55 hz56 hz57 hz58 hz59; omega)
  -- Block 3: v0, v1, gHalf, r5
  have ha15 := alloc_spec 67 p14 (by rw [hp14_l]; exact of_decide_eq_true ok15)
  set v0 := (alloc 67 p14).1; set p15 := (alloc 67 p14).2
  have ha16 := alloc_spec 67 p15 (by rw [ha15.2.1, hp14_l]; exact of_decide_eq_true ok16)
  set v1 := (alloc 67 p15).1; set p16 := (alloc 67 p15).2
  have ha17 := alloc_spec 68 p16 (by rw [ha16.2.1, ha15.2.1, hp14_l]; exact of_decide_eq_true ok17)
  set gHalf := (alloc 68 p16).1; set p17 := (alloc 68 p16).2
  have hED : ProgStat U (addShiftedOop y2 y0 2 v0 ++ addShiftedOop y3 y1 2 v1 ++ addShiftedOop v1 v0 1 gHalf)
      (addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 67 67 1 68) := by
    have hD1 : ProgStat U (addShiftedOop y2 y0 2 v0) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y2 y0 2 v0 (hctx.of_count_le fun w => by
        have hz60 := hMs w; have hz61 := hy0_c w; have hz62 := hp14_c w; have hz63 := ha15.2.2 w
        simp only [List.count_append]; (clear * - hz60 hz61 hz62 hz63; omega))).of_eq (by rw [hy2, hy0, ha15.1])
    have hD2 : ProgStat U (addShiftedOop y3 y1 2 v1) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y3 y1 2 v1 (hctx.of_count_le fun w => by
        have hz64 := hMs w; have hz65 := hp14_c w; have hz66 := ha15.2.2 w; have hz67 := ha16.2.2 w
        simp only [List.count_append]; (clear * - hz64 hz65 hz66 hz67; omega))).of_eq (by rw [hy3, hy1, ha16.1])
    have hD3 : ProgStat U (addShiftedOop v1 v0 1 gHalf) (addShiftedOopCnt 67 67 1 68) := by
      exact (addShiftedOop_stat v1 v0 1 gHalf (hctx.of_count_le fun w => by
        have hz68 := hp14_c w; have hz69 := ha15.2.2 w; have hz70 := ha16.2.2 w; have hz71 := ha17.2.2 w
        simp only [List.count_append]; (clear * - hz68 hz69 hz70 hz71; omega))).of_eq (by rw [ha16.1, ha15.1, ha17.1])
    exact hD1 ++ˢ hD2 ++ˢ hD3
  have ha18 := alloc_spec 136 p17 (by rw [ha17.2.1, ha16.2.1, ha15.2.1, hp14_l]; exact of_decide_eq_true ok18)
  set r5 := (alloc 136 p17).1; set p18 := (alloc 136 p17).2
  have hp18_l : p18.length = p14.length - 67 - 67 - 68 - 136 := by
    rw [ha18.2.1, ha17.2.1, ha16.2.1, ha15.2.1]
  have hR5 := directSquareMake_stat gHalf r5 false p18
    (hctx.of_count_le fun w => by
      have hz72 := hp14_c w; have hz73 := ha15.2.2 w; have hz74 := ha16.2.2 w; have hz75 := ha17.2.2 w; have hz76 := ha18.2.2 w
      simp only [List.count_append]; (clear * - hz72 hz73 hz74 hz75 hz76; omega))
    (by (clear * - ha17; omega)) (by dsimp; (clear * - ha17 ha18; omega)) (by dsimp; rw [ha17.1, hp18_l, hp14_l]; exact of_decide_eq_true okR5)
  rw [ha17.1, ha18.1] at hR5
  set p19 := (directSquareMake gHalf r5 false p18).2
  have hEE : ProgStat U (uncomputeAddShiftedOop0T v1 v0 1 gHalf ++
      uncomputeAddShiftedOop0T y3 y1 2 v1 ++ uncomputeAddShiftedOop0T y2 y0 2 v0)
      (uncomputeAddShiftedOop0TCnt 67 67 1 68 +ᶜ
        uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
    have hE1 : ProgStat U (uncomputeAddShiftedOop0T v1 v0 1 gHalf)
        (uncomputeAddShiftedOop0TCnt 67 67 1 68) := by
      exact (uncomputeAddShiftedOop0T_stat v1 v0 1 gHalf (hctx.of_count_le fun w => by
        have hz77 := hp14_c w; have hz78 := ha15.2.2 w; have hz79 := ha16.2.2 w; have hz80 := ha17.2.2 w
        simp only [List.count_append]; (clear * - hz77 hz78 hz79 hz80; omega))).of_eq (by rw [ha16.1, ha15.1, ha17.1])
    have hE2 : ProgStat U (uncomputeAddShiftedOop0T y3 y1 2 v1)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y3 y1 2 v1 (hctx.of_count_le fun w => by
        have hz81 := hMs w; have hz82 := hp14_c w; have hz83 := ha15.2.2 w; have hz84 := ha16.2.2 w
        simp only [List.count_append]; (clear * - hz81 hz82 hz83 hz84; omega))).of_eq (by rw [hy3, hy1, ha16.1])
    have hE3 : ProgStat U (uncomputeAddShiftedOop0T y2 y0 2 v0)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y2 y0 2 v0 (hctx.of_count_le fun w => by
        have hz85 := hMs w; have hz86 := hy0_c w; have hz87 := hp14_c w; have hz88 := ha15.2.2 w
        simp only [List.count_append]; (clear * - hz85 hz86 hz87 hz88; omega))).of_eq (by rw [hy2, hy0, ha15.1])
    exact hE1 ++ˢ hE2 ++ˢ hE3
  have hr20a := release_spec gHalf p19
  have hr20b := release_spec v1 (release gHalf p19)
  have hr20c := release_spec v0 (release v1 (release gHalf p19))
  set p20 := release v0 (release v1 (release gHalf p19))
  have hp20_l : p20.length = 67 + (67 + (68 + (p14.length - 67 - 67 - 68 - 136))) := by
    rw [hr20c.1, hr20b.1, hr20a.1, ha15.1, ha16.1, ha17.1, hR5.2.1, hp18_l]
  have hp20_c : ∀ w, [one].count w + r1.count w + r2.count w + r5.count w + p20.count w = pool.count w := fun w => by
    have hz89 := hp14_c w; have hz90 := ha15.2.2 w; have hz91 := ha16.2.2 w; have hz92 := ha17.2.2 w
    have hz93 := ha18.2.2 w; have hz94 := hR5.2.2 w; have hz95 := hr20a.2 w; have hz96 := hr20b.2 w; have hz97 := hr20c.2 w; (clear * - hz89 hz90 hz91 hz92 hz93 hz94 hz95 hz96 hz97; omega)
  -- Block 4 & 5: u0, u1, gP2r, r3, gM2r, sgnM2, r4
  have ha21 := alloc_spec 67 p20 (by rw [hp20_l, hp14_l]; exact of_decide_eq_true ok21)
  set u0 := (alloc 67 p20).1; set p21 := (alloc 67 p20).2
  have hu0t_l : u0.tail.length = 66 := by simp [ha21.1]
  have ha22 := alloc_spec 67 p21 (by rw [ha21.2.1, hp20_l, hp14_l]; exact of_decide_eq_true ok22)
  set u1 := (alloc 67 p21).1; set p22 := (alloc 67 p21).2
  have ha23 := alloc_spec 67 p22 (by rw [ha22.2.1, ha21.2.1, hp20_l, hp14_l]; exact of_decide_eq_true ok23)
  set gP2r := (alloc 67 p22).1; set p23 := (alloc 67 p22).2
  have hEF : ProgStat U (addShiftedOop y0 y2 2 u0 ++ addShiftedOop y1 y3 2 u1 ++ addOutOfPlace u0.tail u1 gP2r)
      (addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ addOutOfPlaceCnt 66 67 67) := by
    have hF1 : ProgStat U (addShiftedOop y0 y2 2 u0) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y0 y2 2 u0 (hctx.of_count_le fun w => by
        have hz98 := hMs w; have hz99 := hy0_c w; have hz100 := hp20_c w; have hz101 := ha21.2.2 w
        simp only [List.count_append]; (clear * - hz98 hz99 hz100 hz101; omega))).of_eq (by rw [hy0, hy2, ha21.1])
    have hF2 : ProgStat U (addShiftedOop y1 y3 2 u1) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y1 y3 2 u1 (hctx.of_count_le fun w => by
        have hz102 := hMs w; have hz103 := hp20_c w; have hz104 := ha21.2.2 w; have hz105 := ha22.2.2 w
        simp only [List.count_append]; (clear * - hz102 hz103 hz104 hz105; omega))).of_eq (by rw [hy1, hy3, ha22.1])
    have hF3 : ProgStat U (addOutOfPlace u0.tail u1 gP2r) (addOutOfPlaceCnt 66 67 67) := by
      exact (addOutOfPlace_stat u0.tail u1 gP2r (hctx.of_count_le fun w => by
        have hz106 := count_tail_le u0 w; have hz107 := hp20_c w
        have hz108 := ha21.2.2 w; have hz109 := ha22.2.2 w; have hz110 := ha23.2.2 w
        simp only [List.count_append]; (clear * - hz106 hz107 hz108 hz109 hz110; omega))).of_eq (by rw [hu0t_l, ha22.1, ha23.1])
    exact hF1 ++ˢ hF2 ++ˢ hF3
  have ha24 := alloc_spec 136 p23 (by rw [ha23.2.1, ha22.2.1, ha21.2.1, hp20_l, hp14_l]; exact of_decide_eq_true ok24)
  set r3 := (alloc 136 p23).1; set p24 := (alloc 136 p23).2
  have hp24_l : p24.length = p20.length - 67 - 67 - 67 - 136 := by
    rw [ha24.2.1, ha23.2.1, ha22.2.1, ha21.2.1]
  have hR3 := directSquareMake_stat gP2r r3 true p24
    (hctx.of_count_le fun w => by
      have hz111 := hp20_c w; have hz112 := ha21.2.2 w; have hz113 := ha22.2.2 w; have hz114 := ha23.2.2 w; have hz115 := ha24.2.2 w
      simp only [List.count_append]; (clear * - hz111 hz112 hz113 hz114 hz115; omega))
    (by (clear * - ha23; omega)) (by dsimp; left; (clear * - ha23 ha24; omega)) (by dsimp; rw [ha23.1, hp24_l, hp20_l, hp14_l]; exact of_decide_eq_true okR3)
  rw [ha23.1, ha24.1] at hR3
  set p25 := (directSquareMake gP2r r3 true p24).2
  have hEG1 : ProgStat U (uncomputeAddOop0T u0.tail u1 gP2r) (uncomputeAddOop0TCnt 66 67 67) := by
    exact (uncomputeAddOop0T_stat u0.tail u1 gP2r (hctx.of_count_le fun w => by
      have hz116 := count_tail_le u0 w; have hz117 := hp20_c w
      have hz118 := ha21.2.2 w; have hz119 := ha22.2.2 w; have hz120 := ha23.2.2 w
      simp only [List.count_append]; (clear * - hz116 hz117 hz118 hz119 hz120; omega))).of_eq (by rw [hu0t_l, ha22.1, ha23.1])
  have hr26 := release_spec gP2r p25
  set p26 := release gP2r p25
  have hp26_l : p26.length = 67 + (p20.length - 67 - 67 - 67 - 136) := by
    rw [hr26.1, ha23.1, hR3.2.1, hp24_l]
  have hp26_c : ∀ w, [one].count w + r1.count w + r2.count w + r5.count w +
      u0.count w + u1.count w + r3.count w + p26.count w = pool.count w := fun w => by
    have hz121 := hp20_c w; have hz122 := ha21.2.2 w; have hz123 := ha22.2.2 w; have hz124 := ha23.2.2 w
    have hz125 := ha24.2.2 w; have hz126 := hR3.2.2 w; have hz127 := hr26.2 w; (clear * - hz121 hz122 hz123 hz124 hz125 hz126 hz127; omega)
  have ha27 := alloc_spec 67 p26 (by rw [hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true ok27)
  set gM2r := (alloc 67 p26).1; set p27 := (alloc 67 p26).2
  have ha28 := alloc1_spec p27 (by rw [ha27.2.1, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true ok28)
  set sgnM2 := (alloc1 p27).1; set p28 := (alloc1 p27).2
  have hEG2 : ProgStat U (oddAbsDiffHalfMake u0.tail u1 gM2r sgnM2) (oddAbsDiffHalfMakeCnt 66 67 67) := by
    exact (oddAbsDiffHalfMake_stat u0.tail u1 gM2r sgnM2 (hctx.of_count_le fun w => by
      have hz128 := count_tail_le u0 w; have hz129 := hp26_c w; have hz130 := ha27.2.2 w; have hz131 := ha28.2 w
      simp only [List.count_append]; (clear * - hz128 hz129 hz130 hz131; omega))).of_eq (by rw [hu0t_l, ha22.1, ha27.1])
  have ha29 := alloc_spec 136 p28 (by rw [ha28.1, ha27.2.1, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true ok29)
  set r4Full := (alloc 136 p28).1; set p29 := (alloc 136 p28).2
  have hp29_l : p29.length = p26.length - 67 - 1 - 136 := by
    rw [ha29.2.1, ha28.1, ha27.2.1]
  have hR4 := directSquareMake_stat gM2r r4Full true p29
    (hctx.of_count_le fun w => by
      have hz132 := hp26_c w; have hz133 := ha27.2.2 w; have hz134 := ha28.2 w; have hz135 := ha29.2.2 w
      simp only [List.count_append]; (clear * - hz132 hz133 hz134 hz135; omega))
    (by (clear * - ha27; omega)) (by dsimp; left; (clear * - ha27 ha29; omega)) (by dsimp; rw [ha27.1, hp29_l, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true okR4)
  rw [ha27.1, ha29.1] at hR4
  set p30 := (directSquareMake gM2r r4Full true p29).2
  set r4 := r4Full.take 135
  have hr4_l : r4.length = 135 := by simp [r4, ha29.1]
  have hr31 := release1_spec ((r4Full.drop 135).headD 0) p30
  set p31 := release1 ((r4Full.drop 135).headD 0) p30
  have hEH : ProgStat U (oddAbsDiffHalfClear u0.tail u1 gM2r sgnM2 ++
      uncomputeAddShiftedOop0T y1 y3 2 u1 ++ uncomputeAddShiftedOop0T y0 y2 2 u0 ++ [.X one])
      (oddAbsDiffHalfClearCnt 66 67 67 +ᶜ uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ
        uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ (⟨0, 0, 1⟩ : Counts)) := by
    have hH1 : ProgStat U (oddAbsDiffHalfClear u0.tail u1 gM2r sgnM2)
        (oddAbsDiffHalfClearCnt 66 67 67) := by
      exact (oddAbsDiffHalfClear_stat u0.tail u1 gM2r sgnM2 (hctx.of_count_le fun w => by
        have hz136 := count_tail_le u0 w; have hz137 := hp26_c w; have hz138 := ha27.2.2 w; have hz139 := ha28.2 w
        simp only [List.count_append]; (clear * - hz136 hz137 hz138 hz139; omega))).of_eq (by rw [hu0t_l, ha22.1, ha27.1])
    have hH2 : ProgStat U (uncomputeAddShiftedOop0T y1 y3 2 u1)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y1 y3 2 u1 (hctx.of_count_le fun w => by
        have hz140 := hMs w; have hz141 := hp26_c w; simp only [List.count_append]; (clear * - hz140 hz141; omega))).of_eq (by rw [hy1, hy3, ha22.1])
    have hH3 : ProgStat U (uncomputeAddShiftedOop0T y0 y2 2 u0)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y0 y2 2 u0 (hctx.of_count_le fun w => by
        have hz142 := hMs w; have hz143 := hy0_c w; have hz144 := hp26_c w; simp only [List.count_append]; (clear * - hz142 hz143 hz144; omega))).of_eq (by rw [hy0, hy2, ha21.1])
    have hH4 := ProgStat.X (a := one) (hctx.mem_of_count_le fun w => by
      have hz145 := hp26_c w; simp only [List.count_append]; (clear * - hz145; omega))
    exact hH1 ++ˢ hH2 ++ˢ hH3 ++ˢ hH4
  have hr32a := release1_spec sgnM2 p31
  have hr32b := release_spec gM2r (release1 sgnM2 p31)
  have hr32c := release_spec u1 (release gM2r (release1 sgnM2 p31))
  have hr32d := release_spec u0 (release u1 (release gM2r (release1 sgnM2 p31)))
  have hr32e := release1_spec one (release u0 (release u1 (release gM2r (release1 sgnM2 p31))))
  set p32 := release1 one (release u0 (release u1 (release gM2r (release1 sgnM2 p31))))
  have hp32_l : p32.length = (67 + (67 + (67 + ((p26.length - 67 - 1 - 136 + 1) + 1)))) + 1 := by
    rw [hr32e.1, hr32d.1, hr32c.1, hr32b.1, hr32a.1, hr31.1, ha21.1, ha22.1, ha27.1, hR4.2.1, hp29_l]
  have hp32_c : ∀ w, r1.count w + r2.count w + r3.count w + r4.count w + r5.count w + p32.count w = pool.count w := fun w => by
    have hz146 := hp26_c w; have hz147 := ha27.2.2 w; have hz148 := ha28.2 w; have hz149 := ha29.2.2 w
    have hz150 := hR4.2.2 w; have hz151 := count_take_drop_last (l := r4Full) (k := 135) ha29.1 w
    have hz152 := hr31.2 w; have hz153 := hr32a.2 w; have hz154 := hr32b.2 w; have hz155 := hr32c.2 w
    have hz156 := hr32d.2 w; have hz157 := hr32e.2 w; dsimp only [r4]; (clear * - hz146 hz147 hz148 hz149 hz150 hz151 hz152 hz153 hz154 hz155 hz156 hz157; omega)
  -- Block 6: r6
  have ha33 := alloc_spec 128 p32 (by rw [hp32_l, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true ok33)
  set r6Full := (alloc 128 p32).1; set p33 := (alloc 128 p32).2
  have hR6a := directSquareMake_stat y3 r6Full false p33
    (hctx.of_count_le fun w => by
      have hz158 := hMs w; have hz159 := hp32_c w; have hz160 := ha33.2.2 w
      simp only [List.count_append]; (clear * - hz158 hz159 hz160; omega))
    (by (clear * - hy3; omega)) (by dsimp; (clear * - ha33 hy3; omega)) (by dsimp; rw [hy3, ha33.2.1, hp32_l, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true okR6)
  rw [hy3, ha33.1] at hR6a
  set p34 := (directSquareMake y3 r6Full false p33).2
  set r6_0 := r6Full.headD 0
  set r6_1 := (r6Full.drop 1).headD 0
  have hR6 : ProgStat U ((directSquareMake y3 r6Full false p33).1 ++ [.CX (y3.headD 0) r6_0])
      (directSquareMakeCnt 64 128 false +ᶜ (⟨0, 0, 1⟩ : Counts)) := by
    refine hR6a.1.append (ProgStat.CX ?_ ?_ ?_)
    · exact hctx.mem_of_count_le fun w => by
        have hz161 := hMs w; have hz162 := count_headD_le (l := y3) (by (clear * - hy3; omega)) w
        simp only [List.count_append]; (clear * - hz161 hz162; omega)
    · exact hctx.mem_of_count_le fun w => by
        have hz163 := hp32_c w; have hz164 := ha33.2.2 w; have hz165 := count_headD_le (l := r6Full) (by (clear * - ha33; omega)) w
        dsimp only [r6_0]; simp only [List.count_append]; (clear * - hz163 hz164 hz165; omega)
    · exact hctx.ne_of_count_le fun w => by
        have hz166 := hMs w; have hz167 := hp32_c w; have hz168 := ha33.2.2 w
        have hz169 := count_headD_le (l := y3) (by (clear * - hy3; omega)) w
        have hz170 := count_headD_le (l := r6Full) (by (clear * - ha33; omega)) w
        dsimp only [r6_0]; simp only [List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz166 hz167 hz168 hz169 hz170; omega)
  have hr35a := release1_spec r6_0 p34
  have hr35b := release1_spec r6_1 (release1 r6_0 p34)
  set p35 := release1 r6_1 (release1 r6_0 p34)
  set r6Hi := r6Full.drop 2
  have hr6Hi_l : r6Hi.length = 126 := by simp [r6Hi, ha33.1]
  have hp35_l : p35.length = ((p32.length - 128) + 1) + 1 := by
    rw [hr35b.1, hr35a.1, hR6a.2.1, ha33.2.1]
  have hp35_c : ∀ w, r1.count w + r2.count w + r3.count w + r4.count w + r5.count w +
      r6Hi.count w + p35.count w = pool.count w := fun w => by
    have hz171 := hp32_c w; have hz172 := ha33.2.2 w; have hz173 := hR6a.2.2 w
    have hz174 := count_split2 (l := r6Full) (by (clear * - ha33; omega)) w
    have hz175 := hr35a.2 w; have hz176 := hr35b.2 w; dsimp only [r6_0, r6_1, r6Hi] at *; (clear * - hz171 hz172 hz173 hz174 hz175 hz176; omega)
  -- Block 7: r0
  have ha36 := alloc_spec 125 p35 (by rw [hp35_l, hp32_l, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true ok36)
  set r0Hi := (alloc 125 p35).1; set p36 := (alloc 125 p35).2
  have hR0 := directSquareMake_stat y0r r0Hi true p36
    (hctx.of_count_le fun w => by
      have hz177 := hMs w; have hz178 := hp35_c w; have hz179 := ha36.2.2 w
      simp only [List.count_append]; (clear * - hz177 hz178 hz179; omega))
    (by (clear * - hy0r; omega)) (by dsimp; right; (clear * - ha36 hy0r; omega))
    (by dsimp; rw [hy0r, ha36.2.1, hp35_l, hp32_l, hp26_l, hp20_l, hp14_l]; exact of_decide_eq_true okR0)
  rw [hy0r, ha36.1] at hR0
  -- Assemble all 4 postconditions
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hEA ++ˢ hR1.1 ++ˢ hEB1 ++ˢ hB2.1 ++ˢ hR2.1 ++ˢ hC1.1 ++ˢ hEC2 ++ˢ
      hED ++ˢ hR5.1 ++ˢ hEE ++ˢ hEF ++ˢ hR3.1 ++ˢ hEG1 ++ˢ hEG2 ++ˢ
      hR4.1 ++ˢ hEH ++ˢ hR6 ++ˢ hR0.1
  · exact ⟨ha36.1, ha4.1, ha10.1, ha24.1, hr4_l, ha18.1, hr6Hi_l⟩
  · rw [hR0.2.1, ha36.2.1, hp35_l, hp32_l, hp26_l, hp20_l, hp14_l]
  · intro w
    have hz180 := hp35_c w; have hz181 := ha36.2.2 w; have hz182 := hR0.2.2 w
    simp only [leafRegsWires, List.count_append]
    (clear * - hz180 hz181 hz182; omega)

theorem toom4LeavesClear_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pool : Pool)
    (hctx : CtxOK U (M ++ leafRegsWires L ++ pool)) (hM : M.length = 255) (hL : LeafRegsLen L)
    (hok : (toom4LeavesClearCnt pool.length).1 = true) :
    ProgStat U (toom4LeavesClear M L pool).1 (toom4LeavesClearCnt pool.length).2.1 ∧
    (toom4LeavesClear M L pool).2.2.length = (toom4LeavesClearCnt pool.length).2.2 ∧
    ∀ w, (toom4LeavesClear M L pool).2.2.count w = (leafRegsWires L).count w + pool.count w := by
  unfold toom4LeavesClearCnt at hok ⊢
  unfold toom4LeavesClear
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okR0, ok3⟩, okR6⟩, ok6⟩, ok7⟩, ok8⟩, ok9⟩, ok10⟩, ok11⟩, okR4⟩,
    ok15⟩, okR3⟩, ok19⟩, ok20⟩, ok21⟩, okR5⟩,
    ok25⟩, ok26⟩, ok27⟩, ok28⟩, ok6b⟩, okR2⟩, ok34⟩, okR1⟩ := hok
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  set y0r := slice M 0 63
  set y1 := slice M 63 127
  set y2 := slice M 127 191
  set y3 := slice M 191 255
  have hy0r : y0r.length = 63 := by rw [slice_length_of_le M 0 63 (by (clear * - hM; omega))]
  have hy1  : y1.length = 64  := by rw [slice_length_of_le M 63 127 (by (clear * - hM; omega))]
  have hy2  : y2.length = 64  := by rw [slice_length_of_le M 127 191 (by (clear * - hM; omega))]
  have hy3  : y3.length = 64  := by rw [slice_length_of_le M 191 255 (by (clear * - hM; omega))]
  have hMs  : ∀ w, y0r.count w + y1.count w + y2.count w + y3.count w = M.count w :=
    count_M_split hM
  have hLw  : ∀ w, (leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w +
      L.r4.count w + L.r5.count w + L.r6Hi.count w := fun w => by
    simp only [leafRegsWires, List.count_append]
  -- 7: Clear r0
  have hR0 := directSquareClear_stat y0r L.r0Hi true pool
    (hctx.of_count_le fun w => by
      have hz183 := hMs w; have hz184 := hLw w; simp only [List.count_append]; (clear * - hz183 hz184; omega))
    (by (clear * - hy0r; omega)) (by dsimp; right; (clear * - hr0_l hy0r; omega)) (by dsimp; rw [hy0r]; exact of_decide_eq_true okR0)
  rw [hy0r, hr0_l] at hR0
  set p1 := (directSquareClear y0r L.r0Hi true pool).2
  have hr2 := release_spec L.r0Hi p1
  set p2 := release L.r0Hi p1
  have hp2_l : p2.length = 125 + pool.length := by rw [hr2.1, hr0_l, hR0.2.1]
  have hp2_c : ∀ w, L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + L.r6Hi.count w + p2.count w = (leafRegsWires L).count w + pool.count w := fun w => by
    have hz185 := hLw w; have hz186 := hR0.2.2 w; have hz187 := hr2.2 w; (clear * - hz185 hz186 hz187; omega)
  -- 6: Clear r6
  have ha3 := alloc2_spec p2 (by rw [hp2_l]; exact of_decide_eq_true ok3)
  set r6_0 := (alloc2 p2).1; set r6_1 := (alloc2 p2).2.1; set p3 := (alloc2 p2).2.2
  set r6Full := r6_0 :: r6_1 :: L.r6Hi
  have hr6F_l : r6Full.length = 128 := by simp [r6Full, hr6_l]
  have hr6F_c : ∀ w, r6Full.count w = [r6_0].count w + [r6_1].count w + L.r6Hi.count w := fun w => by
    simp only [r6Full, List.count_cons, List.count_nil]; (clear * -; omega)
  have hR6b := directSquareClear_stat y3 r6Full false p3
    (hctx.of_count_le fun w => by
      have hz188 := hMs w; have hz189 := hp2_c w; have hz190 := ha3.2 w; have hz191 := hr6F_c w
      simp only [List.count_append]; (clear * - hz188 hz189 hz190 hz191; omega))
    (by (clear * - hy3; omega)) (by dsimp; (clear * - hr6F_l hy3; omega)) (by dsimp; rw [hy3, ha3.1, hp2_l]; exact of_decide_eq_true okR6)
  rw [hy3, hr6F_l] at hR6b
  have hR6 : ProgStat U ([.CX (y3.headD 0) r6_0] ++ (directSquareClear y3 r6Full false p3).1)
      ((⟨0, 0, 1⟩ : Counts) +ᶜ directSquareClearCnt 64 128 false) := by
    refine (ProgStat.CX ?_ ?_ ?_).append hR6b.1
    · exact hctx.mem_of_count_le fun w => by
        have hz192 := hMs w; have hz193 := count_headD_le (l := y3) (by (clear * - hy3; omega)) w
        simp only [List.count_append]; (clear * - hz192 hz193; omega)
    · exact hctx.mem_of_count_le fun w => by
        have hz194 := hp2_c w; have hz195 := ha3.2 w; simp only [List.count_append]; (clear * - hz194 hz195; omega)
    · exact hctx.ne_of_count_le fun w => by
        have hz196 := hMs w; have hz197 := hp2_c w; have hz198 := ha3.2 w
        have hz199 := count_headD_le (l := y3) (by (clear * - hy3; omega)) w
        simp only [List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz196 hz197 hz198 hz199; omega)
  set p4 := (directSquareClear y3 r6Full false p3).2
  have hr5 := release_spec r6Full p4
  set p5 := release r6Full p4
  have hp5_l : p5.length = 128 + (125 + pool.length - 2) := by
    rw [hr5.1, hr6F_l, hR6b.2.1, ha3.1, hp2_l]
  have hp5_c : ∀ w, L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + p5.count w = (leafRegsWires L).count w + pool.count w := fun w => by
    have hz200 := hp2_c w; have hz201 := ha3.2 w; have hz202 := hr6F_c w; have hz203 := hR6b.2.2 w; have hz204 := hr5.2 w; (clear * - hz200 hz201 hz202 hz203 hz204; omega)
  -- one
  have ha6 := alloc1_spec p5 (by rw [hp5_l]; exact of_decide_eq_true ok6)
  set one := (alloc1 p5).1; set p6 := (alloc1 p5).2
  set y0 := one :: y0r
  have hy0 : y0.length = 64 := by simp [y0, hy0r]
  have hy0_c : ∀ w, y0.count w = [one].count w + y0r.count w := fun w => by
    simp [y0, List.count_cons, Nat.add_comm]
  have hp6_l : p6.length = 128 + (125 + pool.length - 2) - 1 := by rw [ha6.1, hp5_l]
  -- 5 & 4: u0, u1, gM2r, sgnM2, r4, r3
  have ha7 := alloc_spec 67 p6 (by rw [hp6_l]; exact of_decide_eq_true ok7)
  set u0 := (alloc 67 p6).1; set p7 := (alloc 67 p6).2
  have hu0t_l : u0.tail.length = 66 := by simp [ha7.1]
  have ha8 := alloc_spec 67 p7 (by rw [ha7.2.1, hp6_l]; exact of_decide_eq_true ok8)
  set u1 := (alloc 67 p7).1; set p8 := (alloc 67 p7).2
  have ha9 := alloc_spec 67 p8 (by rw [ha8.2.1, ha7.2.1, hp6_l]; exact of_decide_eq_true ok9)
  set gM2r := (alloc 67 p8).1; set p9 := (alloc 67 p8).2
  have ha10 := alloc1_spec p9 (by rw [ha9.2.1, ha8.2.1, ha7.2.1, hp6_l]; exact of_decide_eq_true ok10)
  set sgnM2 := (alloc1 p9).1; set p10 := (alloc1 p9).2
  have hE1 : ProgStat U ([.X one] ++ addShiftedOop y0 y2 2 u0 ++ addShiftedOop y1 y3 2 u1 ++
      oddAbsDiffHalfMake u0.tail u1 gM2r sgnM2)
      ((⟨0, 0, 1⟩ : Counts) +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ
        addShiftedOopCnt 64 64 2 67 +ᶜ oddAbsDiffHalfMakeCnt 66 67 67) := by
    have hX := ProgStat.X (a := one) (hctx.mem_of_count_le fun w => by
      have hz205 := hp5_c w; have hz206 := ha6.2 w; simp only [List.count_append]; (clear * - hz205 hz206; omega))
    have h1 : ProgStat U (addShiftedOop y0 y2 2 u0) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y0 y2 2 u0 (hctx.of_count_le fun w => by
        have hz207 := hMs w; have hz208 := hy0_c w; have hz209 := hp5_c w; have hz210 := ha6.2 w; have hz211 := ha7.2.2 w
        simp only [List.count_append]; (clear * - hz207 hz208 hz209 hz210 hz211; omega))).of_eq (by rw [hy0, hy2, ha7.1])
    have h2 : ProgStat U (addShiftedOop y1 y3 2 u1) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y1 y3 2 u1 (hctx.of_count_le fun w => by
        have hz212 := hMs w; have hz213 := hp5_c w; have hz214 := ha6.2 w; have hz215 := ha7.2.2 w; have hz216 := ha8.2.2 w
        simp only [List.count_append]; (clear * - hz212 hz213 hz214 hz215 hz216; omega))).of_eq (by rw [hy1, hy3, ha8.1])
    have h3 : ProgStat U (oddAbsDiffHalfMake u0.tail u1 gM2r sgnM2) (oddAbsDiffHalfMakeCnt 66 67 67) := by
      exact (oddAbsDiffHalfMake_stat u0.tail u1 gM2r sgnM2 (hctx.of_count_le fun w => by
        have hz217 := count_tail_le u0 w; have hz218 := hp5_c w; have hz219 := ha6.2 w
        have hz220 := ha7.2.2 w; have hz221 := ha8.2.2 w; have hz222 := ha9.2.2 w; have hz223 := ha10.2 w
        simp only [List.count_append]; (clear * - hz217 hz218 hz219 hz220 hz221 hz222 hz223; omega))).of_eq (by rw [hu0t_l, ha8.1, ha9.1])
    exact hX ++ˢ h1 ++ˢ h2 ++ˢ h3
  have ha11 := alloc1_spec p10 (by rw [ha10.1, ha9.2.1, ha8.2.1, ha7.2.1, hp6_l]; exact of_decide_eq_true ok11)
  set r4Top := (alloc1 p10).1; set p11 := (alloc1 p10).2
  set r4Full := L.r4 ++ [r4Top]
  have hr4F_l : r4Full.length = 136 := by simp [r4Full, hr4_l]
  have hp11_l : p11.length = p6.length - 67 - 67 - 67 - 1 - 1 := by
    rw [ha11.1, ha10.1, ha9.2.1, ha8.2.1, ha7.2.1]
  have hR4 := directSquareClear_stat gM2r r4Full true p11
    (hctx.of_count_le fun w => by
      have hz224 := hp5_c w; have hz225 := ha6.2 w; have hz226 := ha7.2.2 w; have hz227 := ha8.2.2 w
      have hz228 := ha9.2.2 w; have hz229 := ha10.2 w; have hz230 := ha11.2 w
      simp only [r4Full, List.count_append]; (clear * - hz224 hz225 hz226 hz227 hz228 hz229 hz230; omega))
    (by (clear * - ha9; omega)) (by dsimp; left; (clear * - ha9 hr4F_l; omega)) (by dsimp; rw [ha9.1, hp11_l, hp6_l]; exact of_decide_eq_true okR4)
  rw [ha9.1, hr4F_l] at hR4
  set p12 := (directSquareClear gM2r r4Full true p11).2
  have hr13 := release_spec r4Full p12
  set p13 := release r4Full p12
  have hE2a : ProgStat U (oddAbsDiffHalfClear u0.tail u1 gM2r sgnM2) (oddAbsDiffHalfClearCnt 66 67 67) := by
    exact (oddAbsDiffHalfClear_stat u0.tail u1 gM2r sgnM2 (hctx.of_count_le fun w => by
      have hz231 := count_tail_le u0 w; have hz232 := hp5_c w; have hz233 := ha6.2 w
      have hz234 := ha7.2.2 w; have hz235 := ha8.2.2 w; have hz236 := ha9.2.2 w; have hz237 := ha10.2 w
      simp only [List.count_append]; (clear * - hz231 hz232 hz233 hz234 hz235 hz236 hz237; omega))).of_eq (by rw [hu0t_l, ha8.1, ha9.1])
  have hr14a := release1_spec sgnM2 p13
  have hr14b := release_spec gM2r (release1 sgnM2 p13)
  set p14 := release gM2r (release1 sgnM2 p13)
  have hp14_l : p14.length = 67 + ((136 + (p6.length - 67 - 67 - 67 - 1 - 1)) + 1) := by
    rw [hr14b.1, hr14a.1, hr13.1, ha9.1, hr4F_l, hR4.2.1, hp11_l]
  have hp14_c : ∀ w, L.r1.count w + L.r2.count w + L.r3.count w + L.r5.count w +
      [one].count w + u0.count w + u1.count w + p14.count w = (leafRegsWires L).count w + pool.count w := fun w => by
    have hz238 := hp5_c w; have hz239 := ha6.2 w; have hz240 := ha7.2.2 w; have hz241 := ha8.2.2 w
    have hz242 := ha9.2.2 w; have hz243 := ha10.2 w; have hz244 := ha11.2 w; have hz245 := hR4.2.2 w
    have hz246 := hr13.2 w; have hz247 := hr14a.2 w; have hz248 := hr14b.2 w
    simp only [r4Full, List.count_append] at *; (clear * - hz238 hz239 hz240 hz241 hz242 hz243 hz244 hz245 hz246 hz247 hz248; omega)
  have ha15 := alloc_spec 67 p14 (by rw [hp14_l, hp6_l]; exact of_decide_eq_true ok15)
  set gP2r := (alloc 67 p14).1; set p15 := (alloc 67 p14).2
  have hE2b : ProgStat U (addOutOfPlace u0.tail u1 gP2r) (addOutOfPlaceCnt 66 67 67) := by
    exact (addOutOfPlace_stat u0.tail u1 gP2r (hctx.of_count_le fun w => by
      have hz249 := count_tail_le u0 w; have hz250 := hp14_c w; have hz251 := ha15.2.2 w
      simp only [List.count_append]; (clear * - hz249 hz250 hz251; omega))).of_eq (by rw [hu0t_l, ha8.1, ha15.1])
  have hR3 := directSquareClear_stat gP2r L.r3 true p15
    (hctx.of_count_le fun w => by
      have hz252 := hp14_c w; have hz253 := ha15.2.2 w; simp only [List.count_append]; (clear * - hz252 hz253; omega))
    (by (clear * - ha15; omega)) (by dsimp; left; (clear * - ha15 hr3_l; omega)) (by dsimp; rw [ha15.1, ha15.2.1, hp14_l, hp6_l]; exact of_decide_eq_true okR3)
  rw [ha15.1, hr3_l] at hR3
  set p16 := (directSquareClear gP2r L.r3 true p15).2
  have hr17 := release_spec L.r3 p16
  set p17 := release L.r3 p16
  have hE3 : ProgStat U (uncomputeAddOop0T u0.tail u1 gP2r ++
      uncomputeAddShiftedOop0T y1 y3 2 u1 ++ uncomputeAddShiftedOop0T y0 y2 2 u0)
      (uncomputeAddOop0TCnt 66 67 67 +ᶜ uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ
        uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
    have h1 : ProgStat U (uncomputeAddOop0T u0.tail u1 gP2r) (uncomputeAddOop0TCnt 66 67 67) := by
      exact (uncomputeAddOop0T_stat u0.tail u1 gP2r (hctx.of_count_le fun w => by
        have hz254 := count_tail_le u0 w; have hz255 := hp14_c w; have hz256 := ha15.2.2 w
        simp only [List.count_append]; (clear * - hz254 hz255 hz256; omega))).of_eq (by rw [hu0t_l, ha8.1, ha15.1])
    have h2 : ProgStat U (uncomputeAddShiftedOop0T y1 y3 2 u1)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y1 y3 2 u1 (hctx.of_count_le fun w => by
        have hz257 := hMs w; have hz258 := hp14_c w; simp only [List.count_append]; (clear * - hz257 hz258; omega))).of_eq (by rw [hy1, hy3, ha8.1])
    have h3 : ProgStat U (uncomputeAddShiftedOop0T y0 y2 2 u0)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y0 y2 2 u0 (hctx.of_count_le fun w => by
        have hz259 := hMs w; have hz260 := hy0_c w; have hz261 := hp14_c w; simp only [List.count_append]; (clear * - hz259 hz260 hz261; omega))).of_eq (by rw [hy0, hy2, ha7.1])
    exact h1 ++ˢ h2 ++ˢ h3
  have hr18a := release_spec gP2r p17
  have hr18b := release_spec u1 (release gP2r p17)
  have hr18c := release_spec u0 (release u1 (release gP2r p17))
  set p18 := release u0 (release u1 (release gP2r p17))
  have hp18_l : p18.length = 67 + (67 + (67 + (136 + (p14.length - 67)))) := by
    rw [hr18c.1, hr18b.1, hr18a.1, hr17.1, ha7.1, ha8.1, ha15.1, hr3_l, hR3.2.1, ha15.2.1]
  have hp18_c : ∀ w, L.r1.count w + L.r2.count w + L.r5.count w +
      [one].count w + p18.count w = (leafRegsWires L).count w + pool.count w := fun w => by
    have hz262 := hp14_c w; have hz263 := ha15.2.2 w; have hz264 := hR3.2.2 w
    have hz265 := hr17.2 w; have hz266 := hr18a.2 w; have hz267 := hr18b.2 w; have hz268 := hr18c.2 w; (clear * - hz262 hz263 hz264 hz265 hz266 hz267 hz268; omega)
  -- 3: Clear r5
  have ha19 := alloc_spec 67 p18 (by rw [hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok19)
  set v0 := (alloc 67 p18).1; set p19 := (alloc 67 p18).2
  have ha20 := alloc_spec 67 p19 (by rw [ha19.2.1, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok20)
  set v1 := (alloc 67 p19).1; set p20 := (alloc 67 p19).2
  have ha21 := alloc_spec 68 p20 (by rw [ha20.2.1, ha19.2.1, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok21)
  set gHalf := (alloc 68 p20).1; set p21 := (alloc 68 p20).2
  have hp21_l : p21.length = p18.length - 67 - 67 - 68 := by
    rw [ha21.2.1, ha20.2.1, ha19.2.1]
  have hE4 : ProgStat U (addShiftedOop y2 y0 2 v0 ++ addShiftedOop y3 y1 2 v1 ++ addShiftedOop v1 v0 1 gHalf)
      (addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 64 64 2 67 +ᶜ addShiftedOopCnt 67 67 1 68) := by
    have h1 : ProgStat U (addShiftedOop y2 y0 2 v0) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y2 y0 2 v0 (hctx.of_count_le fun w => by
        have hz269 := hMs w; have hz270 := hy0_c w; have hz271 := hp18_c w; have hz272 := ha19.2.2 w
        simp only [List.count_append]; (clear * - hz269 hz270 hz271 hz272; omega))).of_eq (by rw [hy2, hy0, ha19.1])
    have h2 : ProgStat U (addShiftedOop y3 y1 2 v1) (addShiftedOopCnt 64 64 2 67) := by
      exact (addShiftedOop_stat y3 y1 2 v1 (hctx.of_count_le fun w => by
        have hz273 := hMs w; have hz274 := hp18_c w; have hz275 := ha19.2.2 w; have hz276 := ha20.2.2 w
        simp only [List.count_append]; (clear * - hz273 hz274 hz275 hz276; omega))).of_eq (by rw [hy3, hy1, ha20.1])
    have h3 : ProgStat U (addShiftedOop v1 v0 1 gHalf) (addShiftedOopCnt 67 67 1 68) := by
      exact (addShiftedOop_stat v1 v0 1 gHalf (hctx.of_count_le fun w => by
        have hz277 := hp18_c w; have hz278 := ha19.2.2 w; have hz279 := ha20.2.2 w; have hz280 := ha21.2.2 w
        simp only [List.count_append]; (clear * - hz277 hz278 hz279 hz280; omega))).of_eq (by rw [ha20.1, ha19.1, ha21.1])
    exact h1 ++ˢ h2 ++ˢ h3
  have hR5 := directSquareClear_stat gHalf L.r5 false p21
    (hctx.of_count_le fun w => by
      have hz281 := hp18_c w; have hz282 := ha19.2.2 w; have hz283 := ha20.2.2 w; have hz284 := ha21.2.2 w
      simp only [List.count_append]; (clear * - hz281 hz282 hz283 hz284; omega))
    (by (clear * - ha21; omega)) (by dsimp; (clear * - ha21 hr5_l; omega)) (by dsimp; rw [ha21.1, hp21_l, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true okR5)
  rw [ha21.1, hr5_l] at hR5
  set p22 := (directSquareClear gHalf L.r5 false p21).2
  have hr23 := release_spec L.r5 p22
  set p23 := release L.r5 p22
  have hE5 : ProgStat U (uncomputeAddShiftedOop0T v1 v0 1 gHalf ++
      uncomputeAddShiftedOop0T y3 y1 2 v1 ++ uncomputeAddShiftedOop0T y2 y0 2 v0)
      (uncomputeAddShiftedOop0TCnt 67 67 1 68 +ᶜ
        uncomputeAddShiftedOop0TCnt 64 64 2 67 +ᶜ uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
    have h1 : ProgStat U (uncomputeAddShiftedOop0T v1 v0 1 gHalf)
        (uncomputeAddShiftedOop0TCnt 67 67 1 68) := by
      exact (uncomputeAddShiftedOop0T_stat v1 v0 1 gHalf (hctx.of_count_le fun w => by
        have hz285 := hp18_c w; have hz286 := ha19.2.2 w; have hz287 := ha20.2.2 w; have hz288 := ha21.2.2 w
        simp only [List.count_append]; (clear * - hz285 hz286 hz287 hz288; omega))).of_eq (by rw [ha20.1, ha19.1, ha21.1])
    have h2 : ProgStat U (uncomputeAddShiftedOop0T y3 y1 2 v1)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y3 y1 2 v1 (hctx.of_count_le fun w => by
        have hz289 := hMs w; have hz290 := hp18_c w; have hz291 := ha19.2.2 w; have hz292 := ha20.2.2 w
        simp only [List.count_append]; (clear * - hz289 hz290 hz291 hz292; omega))).of_eq (by rw [hy3, hy1, ha20.1])
    have h3 : ProgStat U (uncomputeAddShiftedOop0T y2 y0 2 v0)
        (uncomputeAddShiftedOop0TCnt 64 64 2 67) := by
      exact (uncomputeAddShiftedOop0T_stat y2 y0 2 v0 (hctx.of_count_le fun w => by
        have hz293 := hMs w; have hz294 := hy0_c w; have hz295 := hp18_c w; have hz296 := ha19.2.2 w
        simp only [List.count_append]; (clear * - hz293 hz294 hz295 hz296; omega))).of_eq (by rw [hy2, hy0, ha19.1])
    exact h1 ++ˢ h2 ++ˢ h3
  have hr24a := release_spec gHalf p23
  have hr24b := release_spec v1 (release gHalf p23)
  have hr24c := release_spec v0 (release v1 (release gHalf p23))
  set p24 := release v0 (release v1 (release gHalf p23))
  have hp24_l : p24.length = 67 + (67 + (68 + (136 + (p18.length - 67 - 67 - 68)))) := by
    rw [hr24c.1, hr24b.1, hr24a.1, hr23.1, ha19.1, ha20.1, ha21.1, hr5_l, hR5.2.1, hp21_l]
  have hp24_c : ∀ w, L.r1.count w + L.r2.count w + [one].count w + p24.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz297 := hp18_c w; have hz298 := ha19.2.2 w; have hz299 := ha20.2.2 w; have hz300 := ha21.2.2 w
    have hz301 := hR5.2.2 w; have hz302 := hr23.2 w; have hz303 := hr24a.2 w; have hz304 := hr24b.2 w; have hz305 := hr24c.2 w; (clear * - hz297 hz298 hz299 hz300 hz301 hz302 hz303 hz304 hz305; omega)
  -- 2 & 1: Clear r2, r1
  have ha25 := alloc_spec 65 p24 (by rw [hp24_l, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok25)
  set t0 := (alloc 65 p24).1; set p25 := (alloc 65 p24).2
  have ha26 := alloc_spec 65 p25 (by rw [ha25.2.1, hp24_l, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok26)
  set t1 := (alloc 65 p25).1; set p26 := (alloc 65 p25).2
  have ha27 := alloc_spec 65 p26 (by rw [ha26.2.1, ha25.2.1, hp24_l, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok27)
  set gM1 := (alloc 65 p26).1; set p27 := (alloc 65 p26).2
  have ha28 := alloc1_spec p27 (by rw [ha27.2.1, ha26.2.1, ha25.2.1, hp24_l, hp18_l, hp14_l, hp6_l]; exact of_decide_eq_true ok28)
  set sgnM1 := (alloc1 p27).1; set p28 := (alloc1 p27).2
  have hp28_l : p28.length = p24.length - 65 - 65 - 65 - 1 := by
    rw [ha28.1, ha27.2.1, ha26.2.1, ha25.2.1]
  have h6b := absDiffOop_stat t0 t1 gM1 sgnM1 p28
    (hctx.of_count_le fun w => by
      have hz306 := hp24_c w; have hz307 := ha25.2.2 w; have hz308 := ha26.2.2 w; have hz309 := ha27.2.2 w; have hz310 := ha28.2 w
      simp only [List.count_append]; (clear * - hz306 hz307 hz308 hz309 hz310; omega))
    (by rw [ha25.1, ha26.1, ha27.1, hp28_l, hp24_l, hp18_l, hp14_l, hp6_l]; exact ok6b)
  rw [ha25.1, ha26.1, ha27.1, hp28_l, hp24_l, hp18_l, hp14_l, hp6_l] at h6b
  set dM1 := (absDiffOop t0 t1 gM1 sgnM1 p28).2.1
  set p29 := (absDiffOop t0 t1 gM1 sgnM1 p28).2.2
  have hdM1_l : dM1.length = 65 := by rw [h6b.2.1]; decide
  have hE6 : ProgStat U (addOddOutOfPlace y0 y2 t0 ++ addOutOfPlace y1 y3 t1 ++ (absDiffOop t0 t1 gM1 sgnM1 p28).1)
      (addOddOutOfPlaceCnt 64 64 65 +ᶜ addOutOfPlaceCnt 64 64 65 +ᶜ
        (absDiffOopCnt 65 65 65 (67 + (67 + (68 + (136 + (67 + (67 + (67 + (136 +
          (67 + ((136 + (128 + (125 + pool.length - 2) - 1 - 67 - 67 - 67 - 1 - 1)) + 1) - 67))))
          - 67 - 67 - 68)))) - 65 - 65 - 65 - 1)).2.1) := by
    have h1 : ProgStat U (addOddOutOfPlace y0 y2 t0) (addOddOutOfPlaceCnt 64 64 65) := by
      exact (addOddOutOfPlace_stat y0 y2 t0 (hctx.of_count_le fun w => by
        have hz311 := hMs w; have hz312 := hy0_c w; have hz313 := hp24_c w; have hz314 := ha25.2.2 w
        simp only [List.count_append]; (clear * - hz311 hz312 hz313 hz314; omega))).of_eq (by rw [hy0, hy2, ha25.1])
    have h2 : ProgStat U (addOutOfPlace y1 y3 t1) (addOutOfPlaceCnt 64 64 65) := by
      exact (addOutOfPlace_stat y1 y3 t1 (hctx.of_count_le fun w => by
        have hz315 := hMs w; have hz316 := hp24_c w; have hz317 := ha25.2.2 w; have hz318 := ha26.2.2 w
        simp only [List.count_append]; (clear * - hz315 hz316 hz317 hz318; omega))).of_eq (by rw [hy1, hy3, ha26.1])
    exact h1 ++ˢ h2 ++ˢ h6b.1
  have hR2 := directSquareClear_stat gM1 L.r2 false p29
    (hctx.of_count_le fun w => by
      have hz319 := hp24_c w; have hz320 := ha25.2.2 w; have hz321 := ha26.2.2 w
      have hz322 := ha27.2.2 w; have hz323 := ha28.2 w; have hz324 := h6b.2.2.2 w
      simp only [List.count_append]; (clear * - hz319 hz320 hz321 hz322 hz323 hz324; omega))
    (by (clear * - ha27; omega)) (by dsimp; (clear * - ha27 hr2_l; omega)) (by dsimp; rw [ha27.1, h6b.2.2.1]; exact of_decide_eq_true okR2)
  rw [ha27.1, hr2_l] at hR2
  set p30 := (directSquareClear gM1 L.r2 false p29).2
  have hr31 := release_spec L.r2 p30
  set p31 := release L.r2 p30
  have hp31_l : p31.length = 130 + p29.length := by rw [hr31.1, hr2_l, hR2.2.1]
  have h7a := uncomputeAbsDiffOop0T_stat t0 t1 gM1 sgnM1 dM1 p31
    (hctx.of_count_le fun w => by
      have hz325 := hp24_c w; have hz326 := ha25.2.2 w; have hz327 := ha26.2.2 w
      have hz328 := ha27.2.2 w; have hz329 := ha28.2 w; have hz330 := h6b.2.2.2 w
      have hz331 := hR2.2.2 w; have hz332 := hr31.2 w
      simp only [List.count_append]; (clear * - hz325 hz326 hz327 hz328 hz329 hz330 hz331 hz332; omega))
  rw [ha25.1, ha26.1, ha27.1, hdM1_l, hp31_l, h6b.2.2.1] at h7a
  set p32 := (uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p31).2
  have hr33a := release1_spec sgnM1 p32
  have hr33b := release_spec gM1 (release1 sgnM1 p32)
  set p33 := release gM1 (release1 sgnM1 p32)
  have hp33_l : p33.length = 65 + (p32.length + 1) := by rw [hr33b.1, hr33a.1, ha27.1]
  have hp33_c : ∀ w, L.r1.count w + [one].count w + t0.count w + t1.count w + p33.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz333 := hp24_c w; have hz334 := ha25.2.2 w; have hz335 := ha26.2.2 w
    have hz336 := ha27.2.2 w; have hz337 := ha28.2 w; have hz338 := h6b.2.2.2 w
    have hz339 := hR2.2.2 w; have hz340 := hr31.2 w; have hz341 := h7a.2.2 w
    have hz342 := hr33a.2 w; have hz343 := hr33b.2 w; (clear * - hz333 hz334 hz335 hz336 hz337 hz338 hz339 hz340 hz341 hz342 hz343; omega)
  have ha34 := alloc_spec 66 p33 (by rw [hp33_l, h7a.2.1]; exact of_decide_eq_true ok34)
  set gP1 := (alloc 66 p33).1; set p34 := (alloc 66 p33).2
  have hE7b : ProgStat U (addOutOfPlace t0 t1 gP1) (addOutOfPlaceCnt 65 65 66) := by
    exact (addOutOfPlace_stat t0 t1 gP1 (hctx.of_count_le fun w => by
      have hz344 := hp33_c w; have hz345 := ha34.2.2 w; simp only [List.count_append]; (clear * - hz344 hz345; omega))).of_eq (by rw [ha25.1, ha26.1, ha34.1])
  have hR1 := directSquareClear_stat gP1 L.r1 false p34
    (hctx.of_count_le fun w => by
      have hz346 := hp33_c w; have hz347 := ha34.2.2 w; simp only [List.count_append]; (clear * - hz346 hz347; omega))
    (by (clear * - ha34; omega)) (by dsimp; (clear * - ha34 hr1_l; omega)) (by dsimp; rw [ha34.1, ha34.2.1, hp33_l, h7a.2.1]; exact of_decide_eq_true okR1)
  rw [ha34.1, hr1_l] at hR1
  set p35 := (directSquareClear gP1 L.r1 false p34).2
  have hr36 := release_spec L.r1 p35
  set p36 := release L.r1 p35
  have hE8 : ProgStat U (uncomputeAddOop0T t0 t1 gP1 ++ uncomputeAddOop0T y1 y3 t1 ++
      uncomputeAddOop0T y0 y2 t0 ++ [.X one])
      (uncomputeAddOop0TCnt 65 65 66 +ᶜ uncomputeAddOop0TCnt 64 64 65 +ᶜ
        uncomputeAddOop0TCnt 64 64 65 +ᶜ (⟨0, 0, 1⟩ : Counts)) := by
    have h1 : ProgStat U (uncomputeAddOop0T t0 t1 gP1) (uncomputeAddOop0TCnt 65 65 66) := by
      exact (uncomputeAddOop0T_stat t0 t1 gP1 (hctx.of_count_le fun w => by
        have hz348 := hp33_c w; have hz349 := ha34.2.2 w; simp only [List.count_append]; (clear * - hz348 hz349; omega))).of_eq (by rw [ha25.1, ha26.1, ha34.1])
    have h2 : ProgStat U (uncomputeAddOop0T y1 y3 t1) (uncomputeAddOop0TCnt 64 64 65) := by
      exact (uncomputeAddOop0T_stat y1 y3 t1 (hctx.of_count_le fun w => by
        have hz350 := hMs w; have hz351 := hp33_c w; simp only [List.count_append]; (clear * - hz350 hz351; omega))).of_eq (by rw [hy1, hy3, ha26.1])
    have h3 : ProgStat U (uncomputeAddOop0T y0 y2 t0) (uncomputeAddOop0TCnt 64 64 65) := by
      exact (uncomputeAddOop0T_stat y0 y2 t0 (hctx.of_count_le fun w => by
        have hz352 := hMs w; have hz353 := hy0_c w; have hz354 := hp33_c w; simp only [List.count_append]; (clear * - hz352 hz353 hz354; omega))).of_eq (by rw [hy0, hy2, ha25.1])
    have h4 := ProgStat.X (a := one) (hctx.mem_of_count_le fun w => by
      have hz355 := hp33_c w; simp only [List.count_append]; (clear * - hz355; omega))
    exact h1 ++ˢ h2 ++ˢ h3 ++ˢ h4
  have hr37a := release_spec gP1 p36
  have hr37b := release_spec t1 (release gP1 p36)
  have hr37c := release_spec t0 (release t1 (release gP1 p36))
  have hr37d := release1_spec one (release t0 (release t1 (release gP1 p36)))
  refine ⟨?_, ?_, ?_⟩
  · exact hR0.1 ++ˢ hR6 ++ˢ hE1 ++ˢ hR4.1 ++ˢ hE2a ++ˢ hE2b ++ˢ hR3.1 ++ˢ
      hE3 ++ˢ hE4 ++ˢ hR5.1 ++ˢ hE5 ++ˢ hE6 ++ˢ hR2.1 ++ˢ
      h7a.1 ++ˢ hE7b ++ˢ hR1.1 ++ˢ hE8
  · rw [hr37d.1, hr37c.1, hr37b.1, hr37a.1, hr36.1, ha25.1, ha26.1, ha34.1, hr1_l,
      hR1.2.1, ha34.2.1, hp33_l, h7a.2.1]
  · intro w
    have hz356 := hp33_c w; have hz357 := ha34.2.2 w; have hz358 := hR1.2.2 w; have hz359 := hr36.2 w
    have hz360 := hr37a.2 w; have hz361 := hr37b.2 w; have hz362 := hr37c.2 w; have hz363 := hr37d.2 w; (clear * - hz356 hz357 hz358 hz359 hz360 hz361 hz362 hz363; omega)

theorem toom4CascadeFwd_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ interpRegsWires I ++ pool)) (hI : InterpRegsLen I)
    (hok : (toom4CascadeFwdCnt pool.length).1 = true) :
    ProgStat U (toom4CascadeFwd y3_0 I pool).1 (toom4CascadeFwdCnt pool.length).2.1 ∧
    cascadeStateShape (toom4CascadeFwd y3_0 I pool).2.1 = (toom4CascadeFwdCnt pool.length).2.2.1 ∧
    (toom4CascadeFwd y3_0 I pool).2.2.length = (toom4CascadeFwdCnt pool.length).2.2.2 ∧
    CascadeInv I (toom4CascadeFwd y3_0 I pool).2.1 ∧
    ∀ w, (cascadeStateWires (toom4CascadeFwd y3_0 I pool).2.1).count w +
      (toom4CascadeFwd y3_0 I pool).2.2.count w = pool.count w := by
  unfold toom4CascadeFwdCnt at hok ⊢
  unfold toom4CascadeFwd
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, ok5⟩, ok6⟩, ok7⟩ := hok
  have h63 : 63 ≤ pool.length := of_decide_eq_true ok1
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [interpRegsWires, List.count_append]
  have hs1a : (slice I.r0Hi 62 125).length = 63 := slice_length_of_le _ 62 125 (by omega)
  have hs1b : (slice I.c1Hi 0 63).length = 63 := slice_length_of_le _ 0 63 (by omega)
  have hs2 : (slice I.c1Hi 63 128).length = 65 := slice_length_of_le _ 63 128 (by omega)
  have hs3 : (slice I.c2 64 130).length = 66 := slice_length_of_le _ 64 130 (by omega)
  have hs4 : (slice I.c3 64 130).length = 66 := slice_length_of_le _ 64 130 (by omega)
  have hs5 : (slice I.c4 65 130).length = 65 := slice_length_of_le _ 65 130 (by omega)
  have hs6 : (slice I.c5Hi 63 128).length = 65 := slice_length_of_le _ 63 128 (by omega)
  -- p1
  have ha1 := alloc1_spec pool (by omega)
  rcases he1 : alloc1 pool with ⟨k1, p0⟩; rw [he1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear he1
  have ha62 := alloc_spec 62 p0 (by rw [ha1.1]; omega)
  rcases he62 : alloc 62 p0 with ⟨cs62, p0a⟩; rw [he62] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear he62
  have hr62 := release_spec cs62 p0a
  obtain ⟨pool1, hpool1⟩ : ∃ z, release cs62 p0a = z := ⟨_, rfl⟩; rw [hpool1] at hr62 ⊢; clear hpool1
  have hp1_l : pool1.length = pool.length - 1 := by rw [hr62.1, ha62.1, ha62.2.1, ha1.1]; omega
  have hp1_c : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    rw [hr62.2 w]; have ha1w := ha1.2 w; have ha62w := ha62.2.2 w; omega
  have h1 := addGidney_stat (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl1 := count_slice_le I.r0Hi 62 125 w
      have hsl2 := count_slice_le I.c1Hi 0 63 w; have ha1w := ha1.2 w; have ha62w := ha62.2.2 w
      simp only [optL_none, optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hs1b, ha62.1])
  rw [hs1a, hs1b, Option.isSome_none, Option.isSome_some] at h1
  -- p2
  have h2 := addKBC_stat (slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := count_slice_le I.c1Hi 63 128 w; have hp1w := hp1_c w
      simp only [optL_none, optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hs2, hc2_l, hp1_l]; exact ok2)
  rcases he2 : addKBC (slice I.c1Hi 63 128) I.c2 (some k1) none pool1 with ⟨p2, kc2, pool2⟩
  rw [he2, hs2, hc2_l, Option.isSome_some, Option.isSome_none, hp1_l] at h2; dsimp (config := { etaStruct := .none }) only at h2 ⊢; clear he2
  -- p3
  have h3 := addKBC_stat (slice I.c2 64 130) I.c3 none none pool2
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := count_slice_le I.c2 64 130 w; have hp1w := hp1_c w; have h2w := h2.2.2.2 w
      simp only [optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs3, hc3_l, h2.2.2.1]; exact ok3)
  rcases he3 : addKBC (slice I.c2 64 130) I.c3 none none pool2 with ⟨p3, kc3, pool3⟩
  rw [he3, hs3, hc3_l, Option.isSome_none, h2.2.2.1] at h3; dsimp (config := { etaStruct := .none }) only at h3 ⊢; clear he3
  -- p4
  have h4 := addKBC_stat (slice I.c3 64 130) I.c4 none none pool3
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := count_slice_le I.c3 64 130 w; have hp1w := hp1_c w
      have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
      simp only [optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs4, hc4_l, h3.2.2.1]; exact ok4)
  rcases he4 : addKBC (slice I.c3 64 130) I.c4 none none pool3 with ⟨p4, kc4, pool4⟩
  rw [he4, hs4, hc4_l, Option.isSome_none, h3.2.2.1] at h4; dsimp (config := { etaStruct := .none }) only at h4 ⊢; clear he4
  -- p5
  have h5 := addKBC_stat (slice I.c4 65 130) I.c5Hi none none pool4
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := count_slice_le I.c4 65 130 w; have hp1w := hp1_c w
      have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w; have h4w := h4.2.2.2 w
      simp only [optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs5, hc5_l, h4.2.2.1]; exact ok5)
  rcases he5 : addKBC (slice I.c4 65 130) I.c5Hi none none pool4 with ⟨p5, kc5, pool5⟩
  rw [he5, hs5, hc5_l, Option.isSome_none, h4.2.2.1] at h5; dsimp (config := { etaStruct := .none }) only at h5 ⊢; clear he5
  -- alloc2
  have ha6 := alloc2_spec pool5 (by rw [h5.2.2.1]; exact of_decide_eq_true ok6)
  rcases he6a : alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩; rw [he6a] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear he6a
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hc6_c : ∀ w, c6.count w = [c6_0].count w + [c6_1].count w + I.r6Hi.count w := fun w => by
    simp only [c6, List.count_cons, List.count_nil]; omega
  -- p6
  have h6 := addKBC_stat (slice I.c5Hi 63 128) c6 none none pool6
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hsl := count_slice_le I.c5Hi 63 128 w; have hc6w := hc6_c w
      have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
      have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
      simp only [optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs6, hc6_l, ha6.1, h5.2.2.1]; exact ok7)
  rcases he6 : addKBC (slice I.c5Hi 63 128) c6 none none pool6 with ⟨p6, kc6, pool7⟩
  rw [he6, hs6, hc6_l, Option.isSome_none, ha6.1, h5.2.2.1] at h6; dsimp (config := { etaStruct := .none }) only at h6 ⊢; clear he6
  -- CX y3_0 c6_0
  have hCX : ProgStat U [.CX y3_0 c6_0] ⟨0, 0, 1⟩ := by
    refine ProgStat.CX
      (hctx.mem_of_count_le fun w => by simp only [List.count_append]; omega)
      (hctx.mem_of_count_le fun w => by
        have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
        have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
        simp only [List.count_append]; omega)
      (hctx.ne_of_count_le fun w => by
        have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
        have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  refine ⟨?_, ?_, h6.2.2.1, rfl, ?_⟩
  · exact h1 ++ˢ h2.1 ++ˢ h3.1 ++ˢ h4.1 ++ˢ h5.1 ++ˢ hCX ++ˢ h6.1
  · simp only [cascadeStateShape, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1]
  · intro w
    have hp1w := hp1_c w; have h2w := h2.2.2.2 w; have h3w := h3.2.2.2 w
    have h4w := h4.2.2.2 w; have h5w := h5.2.2.2 w; have ha6w := ha6.2 w; have h6w := h6.2.2.2 w
    simp only [cascadeStateWires, List.count_append, List.count_cons, List.count_nil] at *
    omega

theorem toom4CascadeRev_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs)
    (C : CascadeState) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ interpRegsWires I ++ cascadeStateWires C ++ pool))
    (hI : InterpRegsLen I) (hInv : CascadeInv I C)
    (hok : (toom4CascadeRevCnt (cascadeStateShape C) pool.length).1 = true) :
    ProgStat U (toom4CascadeRev y3_0 I C pool).1
      (toom4CascadeRevCnt (cascadeStateShape C) pool.length).2.1 ∧
    (toom4CascadeRev y3_0 I C pool).2.length =
      (toom4CascadeRevCnt (cascadeStateShape C) pool.length).2.2 ∧
    ∀ w, (toom4CascadeRev y3_0 I C pool).2.count w =
      (cascadeStateWires C).count w + pool.count w := by
  unfold toom4CascadeRevCnt cascadeStateShape at hok ⊢
  unfold toom4CascadeRev
  dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨ok6, ok5⟩, ok4⟩, ok3⟩, ok2⟩, ok1⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [interpRegsWires, List.count_append]
  have hCw : ∀ w, (cascadeStateWires C).count w =
      [C.k1].count w + (C.kc2.map BankEntry.kc).count w +
      (C.kc3.map BankEntry.kc).count w + (C.kc4.map BankEntry.kc).count w +
      (C.kc5.map BankEntry.kc).count w + (C.kc6.map BankEntry.kc).count w +
      [C.c6_0].count w + [C.c6_1].count w := fun w => by
    simp only [cascadeStateWires, List.count_append, List.count_cons, List.count_nil]; omega
  have hc6_l : C.c6.length = 128 := by rw [hInv]; simp [hr6_l]
  have hc6_c : ∀ w, C.c6.count w = [C.c6_0].count w + [C.c6_1].count w + I.r6Hi.count w := fun w => by
    rw [hInv]; simp only [List.count_cons, List.count_nil]; omega
  have hs1a : (slice I.r0Hi 62 125).length = 63 := slice_length_of_le _ 62 125 (by omega)
  have hs1b : (slice I.c1Hi 0 63).length = 63 := slice_length_of_le _ 0 63 (by omega)
  have hs2 : (slice I.c1Hi 63 128).length = 65 := slice_length_of_le _ 63 128 (by omega)
  have hs3 : (slice I.c2 64 130).length = 66 := slice_length_of_le _ 64 130 (by omega)
  have hs4 : (slice I.c3 64 130).length = 66 := slice_length_of_le _ 64 130 (by omega)
  have hs5 : (slice I.c4 65 130).length = 65 := slice_length_of_le _ 65 130 (by omega)
  have hs6 : (slice I.c5Hi 63 128).length = 65 := slice_length_of_le _ 63 128 (by omega)
  -- p6
  have h6 := addKBCRev_stat (slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hc6w := hc6_c w; have hsl := count_slice_le I.c5Hi 63 128 w
      simp only [optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hs6, hc6_l]; exact ok6)
  rw [hs6, hc6_l, Option.isSome_none] at h6
  set pool1 := (addKBCRev (slice I.c5Hi 63 128) C.c6 C.kc6 none none pool).2
  have hr2 := release_spec [C.c6_0, C.c6_1] pool1
  set pool2 := release [C.c6_0, C.c6_1] pool1
  have hp2_l : pool2.length = 2 + (addKBCRevCnt 65 128 (C.kc6.map (fun e => (e.pos, e.bsz))) false false pool.length).2.2 := by
    rw [hr2.1, h6.2.1]; rfl
  -- CX
  have hCX : ProgStat U [.CX y3_0 C.c6_0] ⟨0, 0, 1⟩ := by
    refine ProgStat.CX
      (hctx.mem_of_count_le fun w => by simp only [List.count_append]; omega)
      (hctx.mem_of_count_le fun w => by have h := hCw w; simp only [List.count_append]; omega)
      (hctx.ne_of_count_le fun w => by have h := hCw w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  -- p5
  have h5 := addKBCRev_stat (slice I.c4 65 130) I.c5Hi C.kc5 none none pool2
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := count_slice_le I.c4 65 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs5, hc5_l, hp2_l]; exact ok5)
  rw [hs5, hc5_l, Option.isSome_none, hp2_l] at h5
  set pool3 := (addKBCRev (slice I.c4 65 130) I.c5Hi C.kc5 none none pool2).2
  -- p4
  have h4 := addKBCRev_stat (slice I.c3 64 130) I.c4 C.kc4 none none pool3
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := count_slice_le I.c3 64 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs4, hc4_l, h5.2.1]; exact ok4)
  rw [hs4, hc4_l, Option.isSome_none, h5.2.1] at h4
  set pool4 := (addKBCRev (slice I.c3 64 130) I.c4 C.kc4 none none pool3).2
  -- p3
  have h3 := addKBCRev_stat (slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := count_slice_le I.c2 64 130 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have h4w := h4.2.2 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs3, hc3_l, h4.2.1]; exact ok3)
  rw [hs3, hc3_l, Option.isSome_none, h4.2.1] at h3
  set pool5 := (addKBCRev (slice I.c2 64 130) I.c3 C.kc3 none none pool4).2
  -- p2
  have h2 := addKBCRev_stat (slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w; have hsl := count_slice_le I.c1Hi 63 128 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have h4w := h4.2.2 w; have h3w := h3.2.2 w
      simp only [optL_none, optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs2, hc2_l, h3.2.1]; exact ok2)
  rw [hs2, hc2_l, Option.isSome_some, Option.isSome_none, h3.2.1] at h2
  set pool6 := (addKBCRev (slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5).2
  -- p1
  have ha62 := alloc_spec 62 pool6 (by rw [h2.2.1]; exact of_decide_eq_true ok1)
  set cs62 := (alloc 62 pool6).1; set pool6a := (alloc 62 pool6).2
  have h1 := subGidney_stat (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some C.k1)
    (hctx.of_count_le fun w => by
      have hiw := hIw w; have hcw := hCw w
      have hsl1 := count_slice_le I.r0Hi 62 125 w; have hsl2 := count_slice_le I.c1Hi 0 63 w
      have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w; have h4w := h4.2.2 w
      have h3w := h3.2.2 w; have h2w := h2.2.2 w; have ha62w := ha62.2.2 w
      simp only [optL_none, optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs1b, ha62.1])
  rw [hs1a, hs1b, Option.isSome_none, Option.isSome_some] at h1
  have hr62 := release_spec cs62 pool6a
  have hrk1 := release1_spec C.k1 (release cs62 pool6a)
  refine ⟨h6.1 ++ˢ hCX ++ˢ h5.1 ++ˢ h4.1 ++ˢ h3.1 ++ˢ h2.1 ++ˢ h1, ?_, ?_⟩
  · rw [hrk1.1, hr62.1, ha62.1, ha62.2.1, h2.2.1]; have := of_decide_eq_true ok1; omega
  · intro w
    rw [hrk1.2 w, hr62.2 w]
    have hcw := hCw w; have h6w := h6.2.2 w; have hr2w := hr2.2 w; have h5w := h5.2.2 w
    have h4w := h4.2.2 w; have h3w := h3.2.2 w; have h2w := h2.2.2 w; have ha62w := ha62.2.2 w
    simp only [List.count_cons, List.count_nil] at *; omega
end Proofs

end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
-- Section: W4_Toom4_StaticD2

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_StaticD2`: Zero-Sorry Parametric `ProgStat` & `CtxOK` Certificates
(`toom4InterpFwd` & `toom4InterpRev`)

Zero `sorry`, zero `decide +kernel`, zero `native_decide`.
Strict `-DwarningAsError=true -s 6144` clean.
Uses linear `O(N)` `match`-peeling (`rcases`) so compile time is `< 20s` and RSS `< 6 GB`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

local infixl:65 " +ᶜ " => Counts.add
local infixl:65 " ++ˢ " => ProgStat.append

/-! ## `InterpKept` Shape & Wire Pack -/

structure InterpKeptShape where
  k01 : List (Nat × Nat)
  k02 : List (Nat × Nat)
  k03 : List (Nat × Nat)
  k04 : List (Nat × Nat)
  k05 : List (Nat × Nat)
  k06 : List (Nat × Nat)
  k07 : List (Nat × Nat)
  k08 : List (Nat × Nat)
  k09 : List (Nat × Nat)
  k10 : List (Nat × Nat)
  k11 : List (Nat × Nat)
  k12 : List (Nat × Nat)
  k13 : List (Nat × Nat)
  k14 : List (Nat × Nat)
  k15 : List (Nat × Nat)
  k16 : List (Nat × Nat)
  k17 : List (Nat × Nat)
  k18 : List (Nat × Nat)
  k19 : List (Nat × Nat)
  k20 : List (Nat × Nat)
  k21 : List (Nat × Nat)
  k22 : List (Nat × Nat)
  k23 : List (Nat × Nat)
  deriving DecidableEq, Repr

private def bkSh (ks : List BankEntry) : List (Nat × Nat) :=
  ks.map (fun e => (e.pos, e.bsz))

def interpKeptShape (K : InterpKept) : InterpKeptShape :=
  ⟨bkSh K.k01, bkSh K.k02, bkSh K.k03, bkSh K.k04, bkSh K.k05, bkSh K.k06, bkSh K.k07,
   bkSh K.k08, bkSh K.k09, bkSh K.k10, bkSh K.k11, bkSh K.k12, bkSh K.k13, bkSh K.k14,
   bkSh K.k15, bkSh K.k16, bkSh K.k17, bkSh K.k18, bkSh K.k19, bkSh K.k20, bkSh K.k21,
   bkSh K.k22, bkSh K.k23⟩

def interpKeptWires (K : InterpKept) : List Wire :=
  K.k01.map BankEntry.kc ++ K.k02.map BankEntry.kc ++ K.k03.map BankEntry.kc ++
  K.k04.map BankEntry.kc ++ K.k05.map BankEntry.kc ++ K.k06.map BankEntry.kc ++
  K.k07.map BankEntry.kc ++ K.k08.map BankEntry.kc ++ K.k09.map BankEntry.kc ++
  K.k10.map BankEntry.kc ++ K.k11.map BankEntry.kc ++ K.k12.map BankEntry.kc ++
  K.k13.map BankEntry.kc ++ K.k14.map BankEntry.kc ++ K.k15.map BankEntry.kc ++
  K.k16.map BankEntry.kc ++ K.k17.map BankEntry.kc ++ K.k18.map BankEntry.kc ++
  K.k19.map BankEntry.kc ++ K.k20.map BankEntry.kc ++ K.k21.map BankEntry.kc ++
  K.k22.map BankEntry.kc ++ K.k23.map BankEntry.kc

/-! ## Pure-`Nat` Shadows (pattern-matched `O(N)` DAG, zero zeta blowup) -/

def toom4InterpFwdCnt (av : Nat) : Bool × Counts × InterpKeptShape × Nat :=
  let (ok01, c01, sh01, av2)  := rsubKBCCnt 132 132 (av - 2)
  let (ok02, c02, sh02, av4)  := subKBCCnt 131 132 false false (av2 + 1)
  let (ok03, c03, sh03, av7)  := rsubKBCCnt 136 136 (av4 + 1 - 1)
  let (ok04, c04, sh04, av9)  := subKBCCnt 134 135 false false (av7 + 2)
  let (ok05, c05, sh05, av12) := subKBCCnt 128 131 false false (av9 + 1 - 1)
  let (ok06, c06, sh06, av15) := subKBCCnt 128 129 false false (av12 + 1 - 1)
  let (ok07, c07, sh07, av18) := subKBCCnt 131 134 false false (av15 + 1 + 1)
  let (ok08, c08, sh08, av20) := subKBCCnt 128 131 false false (av18 - 3)
  let (ok09, c09, sh09, av22) := exactDiv2kp1KBCCnt 134 1 (3 + av20)
  let (ok10, c10, sh10, av24) := subKBCCnt 131 133 false false (av22 + 1)
  let (ok11, c11, sh11, av27) := subKBCCnt 130 131 false false (av24 + 2 + 1)
  let (ok12, c12, sh12, av30) := subKBCCnt 128 136 false false (av27 + 1 - 1)
  let (ok13, c13, sh13, av33) := subKBCCnt 130 134 false false (av30 + 1 + 1)
  let (ok14, c14, sh14, av34) := subKBCCnt 130 132 false false av33
  let (ok15, c15, sh15, av36) := subKBCCnt 128 130 false false (av34 - 3)
  let (ok16, c16, sh16, av40) := addKBCCnt 134 135 false false (3 + av36 + 1 - 1)
  let (ok17, c17, sh17, av42) := subKBCCnt 135 135 false false (av40 - 1)
  let (ok18, c18, sh18, av43) := exactDiv2km1KBCCnt 135 4 av42
  let (ok19, c19, sh19, av45) := subKBCCnt 131 132 false false (av43 + 4)
  let (ok20, c20, sh20, av47) := exactDiv2kp1KBCCnt 134 3 (av45 + 1)
  let (ok21, c21, sh21, av49) := subKBCCnt 130 131 false false (av47 + 4)
  let (ok22, c22, sh22, av52) := addKBCCnt 131 131 false false (av49 + 1 - 1)
  let (ok23, c23, sh23, av56) := rsubKBCCnt 129 131 (av52 + 2 + 1 - 1)
  let ok :=
    decide (2 ≤ av) && ok01 && ok02 && decide (1 ≤ av4 + 1) && ok03 && ok04 &&
    decide (1 ≤ av9 + 1) && ok05 && decide (1 ≤ av12 + 1) && ok06 && ok07 &&
    decide (3 ≤ av18) && ok08 && ok09 && ok10 && ok11 &&
    decide (1 ≤ av27 + 1) && ok12 && ok13 && ok14 && decide (3 ≤ av34) && ok15 &&
    decide (1 ≤ 3 + av36 + 1) && ok16 && decide (1 ≤ av40) && ok17 && ok18 &&
    ok19 && ok20 && ok21 && decide (1 ≤ av49 + 1) && ok22 &&
    decide (1 ≤ av52 + 2 + 1) && ok23
  let cnt :=
    c01 +ᶜ c02 +ᶜ c03 +ᶜ c04 +ᶜ c05 +ᶜ c06 +ᶜ c07 +ᶜ
    ((⟨0, 0, 1⟩ : Counts) +ᶜ c08 +ᶜ (⟨0, 0, 1⟩ : Counts)) +ᶜ
    c09 +ᶜ c10 +ᶜ c11 +ᶜ c12 +ᶜ c13 +ᶜ c14 +ᶜ
    ((⟨0, 0, 1⟩ : Counts) +ᶜ c15 +ᶜ (⟨0, 0, 1⟩ : Counts)) +ᶜ c16 +ᶜ
    c17 +ᶜ (c18 +ᶜ (⟨0, 0, 4⟩ : Counts)) +ᶜ c19 +ᶜ c20 +ᶜ c21 +ᶜ c22 +ᶜ c23
  let sh : InterpKeptShape :=
    ⟨sh01, sh02, sh03, sh04, sh05, sh06, sh07, sh08, sh09, sh10, sh11, sh12,
     sh13, sh14, sh15, sh16, sh17, sh18, sh19, sh20, sh21, sh22, sh23⟩
  (ok, cnt, sh, av56 + 1 + 1 + 2)

def toom4InterpRevCnt (sh : InterpKeptShape) (av : Nat) : Bool × Counts × Nat :=
  let (ok23, c23, av4)  := rsubKBCRevCnt 129 131 sh.k23 (av - 2 - 1 - 1)
  let (ok22, c22, av8)  := addKBCRevCnt 131 131 sh.k22 false false (av4 + 1 - 1 - 2)
  let (ok21, c21, av11) := subKBCRevCnt 130 131 sh.k21 false false (av8 + 1 - 1)
  let (ok20, c20, av13) := exactMul2kp1KBCCnt 134 3 sh.k20 (av11 - 4)
  let (ok19, c19, av15) := subKBCRevCnt 131 132 sh.k19 false false (av13 - 1)
  let (ok18, c18, av17) := exactMul2km1KBCCnt 135 4 sh.k18 (av15 - 4)
  let (ok17, c17, av18) := subKBCRevCnt 135 135 sh.k17 false false av17
  let (ok16, c16, av20) := addKBCRevCnt 134 135 sh.k16 false false (av18 + 1)
  let (ok15, c15, av24) := subKBCRevCnt 128 130 sh.k15 false false (av20 + 1 - 1 - 3)
  let (ok14, c14, av26) := subKBCRevCnt 130 132 sh.k14 false false (3 + av24)
  let (ok13, c13, av27) := subKBCRevCnt 130 134 sh.k13 false false av26
  let (ok12, c12, av30) := subKBCRevCnt 128 136 sh.k12 false false (av27 - 1 - 1)
  let (ok11, c11, av33) := subKBCRevCnt 130 131 sh.k11 false false (av30 + 1 - 1)
  let (ok10, c10, av36) := subKBCRevCnt 131 133 sh.k10 false false (av33 - 1 - 2)
  let (ok09, c09, av38) := exactMul2kp1KBCCnt 134 1 sh.k09 (av36 - 1)
  let (ok08, c08, av40) := subKBCRevCnt 128 131 sh.k08 false false (av38 - 3)
  let (ok07, c07, av42) := subKBCRevCnt 131 134 sh.k07 false false (3 + av40)
  let (ok06, c06, av45) := subKBCRevCnt 128 129 sh.k06 false false (av42 - 1 - 1)
  let (ok05, c05, av48) := subKBCRevCnt 128 131 sh.k05 false false (av45 + 1 - 1)
  let (ok04, c04, av51) := subKBCRevCnt 134 135 sh.k04 false false (av48 + 1 - 1)
  let (ok03, c03, av53) := rsubKBCRevCnt 136 136 sh.k03 (av51 - 2)
  let (ok02, c02, av56) := subKBCRevCnt 131 132 sh.k02 false false (av53 + 1 - 1)
  let (ok01, c01, av58) := rsubKBCRevCnt 132 132 sh.k01 (av56 - 1)
  let ok :=
    decide (2 ≤ av) && decide (1 ≤ av - 2) && decide (1 ≤ av - 2 - 1) && ok23 &&
    decide (1 ≤ av4 + 1) && decide (2 ≤ av4 + 1 - 1) && ok22 &&
    decide (1 ≤ av8 + 1) && ok21 && decide (4 ≤ av11) && ok20 &&
    decide (1 ≤ av13) && ok19 && decide (4 ≤ av15) && ok18 && ok17 && ok16 &&
    decide (1 ≤ av20 + 1) && decide (3 ≤ av20 + 1 - 1) && ok15 && ok14 && ok13 &&
    decide (1 ≤ av27) && decide (1 ≤ av27 - 1) && ok12 &&
    decide (1 ≤ av30 + 1) && ok11 &&
    decide (1 ≤ av33) && decide (2 ≤ av33 - 1) && ok10 &&
    decide (1 ≤ av36) && ok09 && decide (3 ≤ av38) && ok08 && ok07 &&
    decide (1 ≤ av42) && decide (1 ≤ av42 - 1) && ok06 &&
    decide (1 ≤ av45 + 1) && ok05 && decide (1 ≤ av48 + 1) && ok04 &&
    decide (2 ≤ av51) && ok03 && decide (1 ≤ av53 + 1) && ok02 &&
    decide (1 ≤ av56) && ok01
  let cnt :=
    c23 +ᶜ c22 +ᶜ c21 +ᶜ c20 +ᶜ c19 +ᶜ (⟨0, 0, 4⟩ : Counts) +ᶜ c18 +ᶜ c17 +ᶜ c16 +ᶜ
    ((⟨0, 0, 1⟩ : Counts) +ᶜ c15 +ᶜ (⟨0, 0, 1⟩ : Counts)) +ᶜ c14 +ᶜ c13 +ᶜ c12 +ᶜ c11 +ᶜ c10 +ᶜ c09 +ᶜ
    ((⟨0, 0, 1⟩ : Counts) +ᶜ c08 +ᶜ (⟨0, 0, 1⟩ : Counts)) +ᶜ
    c07 +ᶜ c06 +ᶜ c05 +ᶜ c04 +ᶜ c03 +ᶜ c02 +ᶜ c01
  (ok, cnt, av58 + 2)

/-! ## Proofs -/

section Proofs

attribute [local irreducible]
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv2kp1KBC exactMul2kp1KBC exactDiv2km1KBC exactMul2km1KBC fanOut
  addKBCCnt addKBCRevCnt subKBCCnt subKBCRevCnt rsubKBCCnt rsubKBCRevCnt
  exactDiv2kp1KBCCnt exactMul2kp1KBCCnt exactDiv2km1KBCCnt exactMul2km1KBCCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount T4Challenge.gateSlots

private theorem fanOut_r5_130_stat {U : List Wire} (r5 : List Wire)
    (hctx : CtxOK U r5) (hr5 : r5.length = 135) :
    ProgStat U (fanOut ((r5.drop 130).headD 0) (slice r5 131 135)) ⟨0, 0, 4⟩ := by
  have hs : (slice r5 131 135).length = 4 := by rw [slice_length_of_le r5 131 135 (by (clear * - hr5; omega))]
  have hctxF : CtxOK U (((r5.drop 130).headD 0) :: slice r5 131 135) :=
    hctx.of_count_le fun w => by
      have h1 := count_drop_headD_split (l := r5) (k := 130) (by (clear * - hr5; omega)) w
      have h2 : (slice r5 131 135).count w ≤ (r5.drop 131).count w := by
        unfold slice; exact count_take_le (r5.drop 131) (135 - 131) w
      simp only [Nat.reduceAdd, List.count_cons, List.count_nil] at h1 ⊢; (clear * - h1 h2; omega)
  exact (fanOut_stat _ _ hctxF).of_eq (by simp [hs])

private def InterpFwdPost_StaticD2 (U : List Wire) (L : LeafRegs) (pool : Pool)
    (res : Program × InterpRegs × InterpKept × Pool)
    (sh : Bool × Counts × InterpKeptShape × Nat) : Prop :=
  ProgStat U res.1 sh.2.1 ∧
  InterpRegsLen res.2.1 ∧
  interpKeptShape res.2.2.1 = sh.2.2.1 ∧
  res.2.2.2.length = sh.2.2.2 ∧
  ∀ w, (interpRegsWires res.2.1).count w +
    (interpKeptWires res.2.2.1).count w +
    res.2.2.2.count w =
    (leafRegsWires L).count w + pool.count w

private def InterpRevPost_StaticD2 (U : List Wire) (I : InterpRegs) (K : InterpKept) (pool : Pool)
    (res : Program × LeafRegs × Pool)
    (sh : Bool × Counts × Nat) : Prop :=
  ProgStat U res.1 sh.2.1 ∧
  LeafRegsLen res.2.1 ∧
  res.2.2.length = sh.2.2 ∧
  ∀ w, (leafRegsWires res.2.1).count w + res.2.2.count w =
    (interpRegsWires I).count w + (interpKeptWires K).count w + pool.count w

theorem toom4InterpFwd_stat {U : List Wire} (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ leafRegsWires L ++ pool)) (hL : LeafRegsLen L)
    (hok : (toom4InterpFwdCnt pool.length).1 = true) :
    ProgStat U (toom4InterpFwd y3_0 L pool).1 (toom4InterpFwdCnt pool.length).2.1 ∧
    InterpRegsLen (toom4InterpFwd y3_0 L pool).2.1 ∧
    interpKeptShape (toom4InterpFwd y3_0 L pool).2.2.1 = (toom4InterpFwdCnt pool.length).2.2.1 ∧
    (toom4InterpFwd y3_0 L pool).2.2.2.length = (toom4InterpFwdCnt pool.length).2.2.2 ∧
    ∀ w, (interpRegsWires (toom4InterpFwd y3_0 L pool).2.1).count w +
      (interpKeptWires (toom4InterpFwd y3_0 L pool).2.2.1).count w +
      (toom4InterpFwd y3_0 L pool).2.2.2.count w =
      (leafRegsWires L).count w + pool.count w := by
  change InterpFwdPost_StaticD2 U L pool (toom4InterpFwd y3_0 L pool) (toom4InterpFwdCnt pool.length)
  unfold toom4InterpFwdCnt at hok ⊢
  -- Peel all 23 shadow steps linearly (each is O(1)!)
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCCnt 132 132 (pool.length - 2) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, sh01, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCCnt 131 132 false false (av2 + 1) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, sh02, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, rsubKBCCnt 136 136 (av4 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, sh03, av7⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCCnt 134 135 false false (av7 + 2) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, sh04, av9⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCCnt 128 131 false false (av9 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, sh05, av12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCCnt 128 129 false false (av12 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, sh06, av15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, subKBCCnt 131 134 false false (av15 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, sh07, av18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, subKBCCnt 128 131 false false (av18 - 3) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, sh08, av20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, exactDiv2kp1KBCCnt 134 1 (3 + av20) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, sh09, av22⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCCnt 131 133 false false (av22 + 1) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, sh10, av24⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, subKBCCnt 130 131 false false (av24 + 2 + 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, sh11, av27⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, subKBCCnt 128 136 false false (av27 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, sh12, av30⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, subKBCCnt 130 134 false false (av30 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, sh13, av33⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCCnt 130 132 false false av33 = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, sh14, av34⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCCnt 128 130 false false (av34 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, sh15, av36⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, addKBCCnt 134 135 false false (3 + av36 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, sh16, av40⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCCnt 135 135 false false (av40 - 1) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, sh17, av42⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, exactDiv2km1KBCCnt 135 4 av42 = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, sh18, av43⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, subKBCCnt 131 132 false false (av43 + 4) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, sh19, av45⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactDiv2kp1KBCCnt 134 3 (av45 + 1) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, sh20, av47⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCCnt 130 131 false false (av47 + 4) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, sh21, av49⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs22⟩ : ∃ z, addKBCCnt 131 131 false false (av49 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs22] at hok ⊢; rcases _r with ⟨ok22, c22, sh22, av52⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs23⟩ : ∃ z, rsubKBCCnt 129 131 (av52 + 2 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs23] at hok ⊢; rcases _r with ⟨ok23, c23, sh23, av56⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok01⟩, ok02⟩, ok6⟩, ok03⟩, ok04⟩, ok11⟩, ok05⟩,
    ok14⟩, ok06⟩, ok07⟩, ok19⟩, ok08⟩, ok09⟩, ok10⟩, ok11'⟩,
    ok29⟩, ok12⟩, ok13⟩, ok14'⟩, ok35⟩, ok15⟩, ok39⟩, ok16⟩,
    ok41⟩, ok17⟩, ok18⟩, ok19'⟩, ok20⟩, ok21⟩, ok51⟩, ok22⟩, ok55⟩, ok23⟩ := hok
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  unfold toom4InterpFwd exactDiv3KBC exactDiv9KBC exactDiv15KBC
  dsimp (config := { etaStruct := .none }) only
  have hInv : ∀ w, L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w +
      L.r4.count w + L.r5.count w + L.r6Hi.count w + pool.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    simp only [leafRegsWires, List.count_append]
  -- Op01
  have hg := grow_spec L.r2 2 pool (of_decide_eq_true ok1)
  rcases he : grow L.r2 2 pool with ⟨r2_1, p1⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have h01 := rsubKBC_stat L.r1 r2_1 p1
    (hctx.of_count_le fun w => by have hz1 := hInv w; have hz2 := hg.2.2 w; simp only [List.count_append]; (clear * - hz1 hz2; omega))
    (by rw [hr1_l, hg.1, hr2_l, hg.2.1, hs01]; exact ok01)
  rcases he : rsubKBC L.r1 r2_1 p1 with ⟨p01, k01, p2⟩
  rw [he, hr1_l, hg.1, hr2_l, hg.2.1, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hs := rshiftRelease_spec r2_1 1 p2 (by (clear * - hg; omega))
  rcases he : rshiftRelease r2_1 1 p2 with ⟨r2_2, p3⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr2_2 : r2_2.length = 131 := by (clear * - hg hr2_l hs; omega)
  have hp3_l : p3.length = av2 + 1 := by (clear * - h01 hs; omega)
  have hInv1 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + L.r6Hi.count w + (k01.map BankEntry.kc).count w + p3.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz3 := hInv w; have hz4 := hg.2.2 w; have hz5 := h01.2.2.2 w; have hz6 := hs.2.2 w; (clear * - hz3 hz4 hz5 hz6; omega)
  obtain ⟨hP01, hS01, _, _⟩ := h01; clear hg hs hInv hs01
  -- Op02
  have h02 := subKBC_stat r2_2 L.r1 none none p3
    (hctx.of_count_le fun w => by have hz7 := hInv1 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz7; omega))
    (by rw [hr2_2, hr1_l, hp3_l, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBC r2_2 L.r1 none none p3 with ⟨p02, k02, p4⟩
  rw [he, hr2_2, hr1_l, Option.isSome_none, hp3_l, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  have hs := shrinkTop_spec L.r1 1 p4 (by (clear * - hr1_l; omega))
  rcases he : shrinkTop L.r1 1 p4 with ⟨r1_1, p5⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr1_1 : r1_1.length = 131 := by (clear * - hr1_l hs; omega)
  have hp5_l : p5.length = av4 + 1 := by (clear * - h02 hs; omega)
  have hInv2 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + L.r6Hi.count w + ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w) + p5.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz8 := hInv1 w; have hz9 := h02.2.2.2 w; have hz10 := hs.2.2 w; (clear * - hz8 hz9 hz10; omega)
  obtain ⟨hP02, hS02, _, _⟩ := h02; clear hs hInv1 hs02
  -- Op03
  have hg := grow_spec L.r4 1 p5 (by rw [hp5_l]; exact of_decide_eq_true ok6)
  rcases he : grow L.r4 1 p5 with ⟨r4_1, p6⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have h03 := rsubKBC_stat L.r3 r4_1 p6
    (hctx.of_count_le fun w => by have hz11 := hInv2 w; have hz12 := hg.2.2 w; simp only [List.count_append]; (clear * - hz11 hz12; omega))
    (by rw [hr3_l, hg.1, hr4_l, hg.2.1, hp5_l, hs03]; exact ok03)
  rcases he : rsubKBC L.r3 r4_1 p6 with ⟨p03, k03, p7⟩
  rw [he, hr3_l, hg.1, hr4_l, hg.2.1, hp5_l, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hs := rshiftRelease_spec r4_1 2 p7 (by (clear * - hg hr4_l; omega))
  rcases he : rshiftRelease r4_1 2 p7 with ⟨r4_2, p8⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr4_2 : r4_2.length = 134 := by (clear * - hg hr4_l hs; omega)
  have hp8_l : p8.length = av7 + 2 := by (clear * - h03 hs; omega)
  have hInv3 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + L.r3.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w) + p8.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz13 := hInv2 w; have hz14 := hg.2.2 w; have hz15 := h03.2.2.2 w; have hz16 := hs.2.2 w; (clear * - hz13 hz14 hz15 hz16; omega)
  obtain ⟨hP03, hS03, _, _⟩ := h03; clear hg hs hInv2 hs03
  -- Op04
  have htl : L.r3.tail.length = 135 := by simp [hr3_l]
  have h04 := subKBC_stat r4_2 L.r3.tail none none p8
    (hctx.of_count_le fun w => by
      have hz17 := hInv3 w; have hz18 := count_tail_le L.r3 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz17 hz18; omega))
    (by rw [hr4_2, htl, hp8_l, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBC r4_2 L.r3.tail none none p8 with ⟨p04, k04, p9⟩
  rw [he, hr4_2, htl, Option.isSome_none, hp8_l, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hs := shrinkTop_spec L.r3 1 p9 (by (clear * - hr3_l; omega))
  rcases he : shrinkTop L.r3 1 p9 with ⟨r3_1, p10⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr3_1 : r3_1.length = 135 := by (clear * - hr3_l hs; omega)
  have hp10_l : p10.length = av9 + 1 := by (clear * - h04 hs; omega)
  have hInv4 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_1.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w +
       (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w) + p10.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz19 := hInv3 w; have hz20 := h04.2.2.2 w; have hz21 := hs.2.2 w; (clear * - hz19 hz20 hz21; omega)
  obtain ⟨hP04, hS04, _, _⟩ := h04; clear hs htl hInv3 hs04
  -- Op05
  have ha := alloc1_spec p10 (by rw [hp10_l]; exact of_decide_eq_true ok11)
  rcases he : alloc1 p10 with ⟨z1, p11⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (y3_0 :: z1 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h05 := subKBC_stat (y3_0 :: z1 :: L.r6Hi) r1_1 none none p11
    (hctx.of_count_le fun w => by
      have hz22 := hInv4 w; have hz23 := ha.2 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz22 hz23; omega))
    (by rw [hsrc, hr1_1, ha.1, hp10_l, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBC (y3_0 :: z1 :: L.r6Hi) r1_1 none none p11 with ⟨p05, k05, p12⟩
  rw [he, hsrc, hr1_1, Option.isSome_none, ha.1, hp10_l, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  have hr := release1_spec z1 p12
  obtain ⟨p13, he⟩ : ∃ z, release1 z1 p12 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp13_l : p13.length = av12 + 1 := by (clear * - h05 hr; omega)
  have hInv5 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_1.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w +
       (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w +
       (k05.map BankEntry.kc).count w) + p13.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz24 := hInv4 w; have hz25 := ha.2 w; have hz26 := h05.2.2.2 w; have hz27 := hr.2 w; (clear * - hz24 hz25 hz26 hz27; omega)
  obtain ⟨hP05, hS05, _, _⟩ := h05; clear ha hr hsrc hInv4 hs05
  -- Op06
  have ha := alloc1_spec p13 (by rw [hp13_l]; exact of_decide_eq_true ok14)
  rcases he : alloc1 p13 with ⟨z1b, p14⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (y3_0 :: z1b :: L.r6Hi).length = 128 := by simp [hr6_l]
  have hdst : (r3_1.drop 6).length = 129 := by simp [hr3_1]
  have h06 := subKBC_stat (y3_0 :: z1b :: L.r6Hi) (r3_1.drop 6) none none p14
    (hctx.of_count_le fun w => by
      have hz28 := hInv5 w; have hz29 := ha.2 w; have hz30 := count_drop_le r3_1 6 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz28 hz29 hz30; omega))
    (by rw [hsrc, hdst, ha.1, hp13_l, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBC (y3_0 :: z1b :: L.r6Hi) (r3_1.drop 6) none none p14 with ⟨p06, k06, p15⟩
  rw [he, hsrc, hdst, Option.isSome_none, ha.1, hp13_l, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hr := release1_spec z1b p15
  obtain ⟨p16, he⟩ : ∃ z, release1 z1b p15 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hs := shrinkTop_spec r3_1 1 p16 (by (clear * - hr3_1; omega))
  rcases he : shrinkTop r3_1 1 p16 with ⟨r3_2, p17⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr3_2 : r3_2.length = 134 := by (clear * - hr3_1 hs; omega)
  have hp17_l : p17.length = av15 + 1 + 1 := by (clear * - h06 hr hs; omega)
  have hInv6 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_2.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w +
       (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w +
       (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w) + p17.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz31 := hInv5 w; have hz32 := ha.2 w; have hz33 := h06.2.2.2 w; have hz34 := hr.2 w; have hz35 := hs.2.2 w; (clear * - hz31 hz32 hz33 hz34 hz35; omega)
  obtain ⟨hP06, hS06, _, _⟩ := h06; clear ha hr hs hsrc hdst hInv5 hs06
  -- Op07
  have h07 := subKBC_stat r1_1 r3_2 none none p17
    (hctx.of_count_le fun w => by have hz36 := hInv6 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz36; omega))
    (by rw [hr1_1, hr3_2, hp17_l, Option.isSome_none, hs07]; exact ok07)
  rcases he : subKBC r1_1 r3_2 none none p17 with ⟨p07, k07, p18⟩
  rw [he, hr1_1, hr3_2, Option.isSome_none, hp17_l, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  have hp18_l : p18.length = av18 := h07.2.2.1
  have hInv7 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_2.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w +
       (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w +
       (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w) + p18.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz37 := hInv6 w; have hz38 := h07.2.2.2 w; (clear * - hz37 hz38; omega)
  obtain ⟨hP07, hS07, _, _⟩ := h07; clear hInv6 hs07
  -- Op08
  have ha := alloc3_spec p18 (by rw [hp18_l]; exact of_decide_eq_true ok19)
  rcases he : alloc3 p18 with ⟨w1, z1c, z2c, p19⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (w1 :: z1c :: z2c :: L.r0Hi).length = 128 := by simp [hr0_l]
  have h08 := subKBC_stat (w1 :: z1c :: z2c :: L.r0Hi) r1_1 none none p19
    (hctx.of_count_le fun w => by
      have hz39 := hInv7 w; have hz40 := ha.2 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz39 hz40; omega))
    (by rw [hsrc, hr1_1, ha.1, hp18_l, Option.isSome_none, hs08]; exact ok08)
  rcases he : subKBC (w1 :: z1c :: z2c :: L.r0Hi) r1_1 none none p19 with ⟨p08b, k08, p20⟩
  rw [he, hsrc, hr1_1, Option.isSome_none, ha.1, hp18_l, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hXw1 := ProgStat.X (a := w1) (hctx.mem_of_count_le fun w => by
    have hz41 := hInv7 w; have hz42 := ha.2 w; simp only [List.count_append]; (clear * - hz41 hz42; omega))
  have hP08 := hXw1 ++ˢ h08.1 ++ˢ hXw1
  have hr := release_spec [w1, z1c, z2c] p20
  obtain ⟨p21, he⟩ : ∃ z, release [w1, z1c, z2c] p20 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp21_l : p21.length = 3 + av20 := by rw [hr.1, h08.2.2.1]; rfl
  let kw1 := fun w =>
    (k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w +
    (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w +
    (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
    (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w
  have hInv8 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_2.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w + kw1 w + p21.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz43 := hInv7 w; have hz44 := ha.2 w; have hz45 := h08.2.2.2 w; have hz46 := hr.2 w
    dsimp only [kw1]; simp only [List.count_cons, List.count_nil] at *; (clear * - hz43 hz44 hz45 hz46; omega)
  have hS08 := h08.2.1; clear h08 hXw1 ha hr hsrc hInv7 hs08
  -- Op09
  have h09 := exactDiv2kp1KBC_stat r3_2 1 p21
    (hctx.of_count_le fun w => by have hz47 := hInv8 w; simp only [List.count_append]; (clear * - hz47; omega))
    (by (clear * -; omega)) (by rw [hr3_2, hp21_l, hs09]; exact ok09)
  rcases he : exactDiv2kp1KBC r3_2 1 p21 with ⟨p09, k09, p22⟩
  rw [he, hr3_2, hp21_l, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have hs := shrinkTop_spec r3_2 1 p22 (by (clear * - hr3_2; omega))
  rcases he : shrinkTop r3_2 1 p22 with ⟨r3_3, p23⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr3_3 : r3_3.length = 133 := by (clear * - hr3_2 hs; omega)
  have hp23_l : p23.length = av22 + 1 := by (clear * - h09 hs; omega)
  have hInv9 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_3.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w + kw1 w + (k09.map BankEntry.kc).count w + p23.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz48 := hInv8 w; have hz49 := h09.2.2.2 w; have hz50 := hs.2.2 w; (clear * - hz48 hz49 hz50; omega)
  obtain ⟨hP09, hS09, _, _⟩ := h09; clear hs hInv8 hs09
  -- Op10
  have h10 := subKBC_stat r1_1 r3_3 none none p23
    (hctx.of_count_le fun w => by have hz51 := hInv9 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz51; omega))
    (by rw [hr1_1, hr3_3, hp23_l, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBC r1_1 r3_3 none none p23 with ⟨p10g, k10, p24⟩
  rw [he, hr1_1, hr3_3, Option.isSome_none, hp23_l, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  have hs1 := rshiftRelease_spec r3_3 2 p24 (by (clear * - hr3_3; omega))
  rcases he : rshiftRelease r3_3 2 p24 with ⟨r3_4, p25⟩; rw [he] at hs1; dsimp (config := { etaStruct := .none }) only at hs1 ⊢; clear he
  have hs2 := shrinkTop_spec r3_4 1 p25 (by (clear * - hr3_3 hs1; omega))
  rcases he : shrinkTop r3_4 1 p25 with ⟨r3_5, p26⟩; rw [he] at hs2; dsimp (config := { etaStruct := .none }) only at hs2 ⊢; clear he
  have hr3_5 : r3_5.length = 130 := by (clear * - hr3_3 hs1 hs2; omega)
  have hp26_l : p26.length = av24 + 2 + 1 := by (clear * - h10 hs1 hs2; omega)
  have hInv10 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_5.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w + kw1 w +
      ((k09.map BankEntry.kc).count w + (k10.map BankEntry.kc).count w) + p26.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz52 := hInv9 w; have hz53 := h10.2.2.2 w; have hz54 := hs1.2.2 w; have hz55 := hs2.2.2 w; (clear * - hz52 hz53 hz54 hz55; omega)
  obtain ⟨hP10, hS10, _, _⟩ := h10; clear hs1 hs2 hInv9 hs10
  -- Op11
  have h11 := subKBC_stat r3_5 r1_1 none none p26
    (hctx.of_count_le fun w => by have hz56 := hInv10 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz56; omega))
    (by rw [hr3_5, hr1_1, hp26_l, Option.isSome_none, hs11]; exact ok11')
  rcases he : subKBC r3_5 r1_1 none none p26 with ⟨p11g, k11, p27⟩
  rw [he, hr3_5, hr1_1, Option.isSome_none, hp26_l, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hs := shrinkTop_spec r1_1 1 p27 (by (clear * - hr1_1; omega))
  rcases he : shrinkTop r1_1 1 p27 with ⟨r1_2, p28⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr1_2 : r1_2.length = 130 := by (clear * - hr1_1 hs; omega)
  have hp28_l : p28.length = av27 + 1 := by (clear * - h11 hs; omega)
  have hInv11 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_2.count w +
      L.r5.count w + L.r6Hi.count w + kw1 w +
      ((k09.map BankEntry.kc).count w + (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w) + p28.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz57 := hInv10 w; have hz58 := h11.2.2.2 w; have hz59 := hs.2.2 w; (clear * - hz57 hz58 hz59; omega)
  obtain ⟨hP11, hS11, _, _⟩ := h11; clear hs hInv10 hs11
  -- Op12
  have ha := alloc1_spec p28 (by rw [hp28_l]; exact of_decide_eq_true ok29)
  rcases he : alloc1 p28 with ⟨z1d, p29⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (y3_0 :: z1d :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h12 := subKBC_stat (y3_0 :: z1d :: L.r6Hi) L.r5 none none p29
    (hctx.of_count_le fun w => by
      have hz60 := hInv11 w; have hz61 := ha.2 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz60 hz61; omega))
    (by rw [hsrc, hr5_l, ha.1, hp28_l, Option.isSome_none, hs12]; exact ok12)
  rcases he : subKBC (y3_0 :: z1d :: L.r6Hi) L.r5 none none p29 with ⟨p12g, k12, p30⟩
  rw [he, hsrc, hr5_l, Option.isSome_none, ha.1, hp28_l, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  have hr := release1_spec z1d p30
  obtain ⟨p31, he⟩ : ∃ z, release1 z1d p30 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hs := rshiftRelease_spec L.r5 1 p31 (by (clear * - hr5_l; omega))
  rcases he : rshiftRelease L.r5 1 p31 with ⟨r5_1, p32⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr5_1 : r5_1.length = 135 := by (clear * - hr5_l hs; omega)
  have hp32_l : p32.length = av30 + 1 + 1 := by (clear * - h12 hr hs; omega)
  have hInv12 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_2.count w +
      r5_1.count w + L.r6Hi.count w + kw1 w +
      ((k09.map BankEntry.kc).count w + (k10.map BankEntry.kc).count w +
       (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w) + p32.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz62 := hInv11 w; have hz63 := ha.2 w; have hz64 := h12.2.2.2 w; have hz65 := hr.2 w; have hz66 := hs.2.2 w; (clear * - hz62 hz63 hz64 hz65 hz66; omega)
  obtain ⟨hP12, hS12, _, _⟩ := h12; clear ha hr hs hsrc hInv11 hs12
  -- Op13
  have hdst : (r5_1.drop 1).length = 134 := by simp [hr5_1]
  have h13 := subKBC_stat r3_5 (r5_1.drop 1) none none p32
    (hctx.of_count_le fun w => by
      have hz67 := hInv12 w; have hz68 := count_drop_le r5_1 1 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz67 hz68; omega))
    (by rw [hr3_5, hdst, hp32_l, Option.isSome_none, hs13]; exact ok13)
  rcases he : subKBC r3_5 (r5_1.drop 1) none none p32 with ⟨p13g, k13, p33⟩
  rw [he, hr3_5, hdst, Option.isSome_none, hp32_l, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  have hp33_l : p33.length = av33 := h13.2.2.1
  have hInv13 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_2.count w +
      r5_1.count w + L.r6Hi.count w + kw1 w +
      ((k09.map BankEntry.kc).count w + (k10.map BankEntry.kc).count w +
       (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w) + p33.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz69 := hInv12 w; have hz70 := h13.2.2.2 w; (clear * - hz69 hz70; omega)
  obtain ⟨hP13, hS13, _, _⟩ := h13; clear hdst hInv12 hs13
  -- Op14
  have hdst : (r5_1.drop 3).length = 132 := by simp [hr5_1]
  have h14 := subKBC_stat r1_2 (r5_1.drop 3) none none p33
    (hctx.of_count_le fun w => by
      have hz71 := hInv13 w; have hz72 := count_drop_le r5_1 3 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz71 hz72; omega))
    (by rw [hr1_2, hdst, hp33_l, Option.isSome_none, hs14]; exact ok14')
  rcases he : subKBC r1_2 (r5_1.drop 3) none none p33 with ⟨p14g, k14, p34⟩
  rw [he, hr1_2, hdst, Option.isSome_none, hp33_l, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hp34_l : p34.length = av34 := h14.2.2.1
  have hInv14 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_2.count w +
      r5_1.count w + L.r6Hi.count w + kw1 w +
      ((k09.map BankEntry.kc).count w + (k10.map BankEntry.kc).count w +
       (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w + (k14.map BankEntry.kc).count w) + p34.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz73 := hInv13 w; have hz74 := h14.2.2.2 w; (clear * - hz73 hz74; omega)
  obtain ⟨hP14, hS14, _, _⟩ := h14; clear hdst hInv13 hs14
  -- Op15
  have ha := alloc3_spec p34 (by rw [hp34_l]; exact of_decide_eq_true ok35)
  rcases he : alloc3 p34 with ⟨w1b, z1e, z2e, p35⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (w1b :: z1e :: z2e :: L.r0Hi).length = 128 := by simp [hr0_l]
  have hdst : (r5_1.drop 5).length = 130 := by simp [hr5_1]
  have h15 := subKBC_stat (w1b :: z1e :: z2e :: L.r0Hi) (r5_1.drop 5) none none p35
    (hctx.of_count_le fun w => by
      have hz75 := hInv14 w; have hz76 := ha.2 w; have hz77 := count_drop_le r5_1 5 w
      simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz75 hz76 hz77; omega))
    (by rw [hsrc, hdst, ha.1, hp34_l, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBC (w1b :: z1e :: z2e :: L.r0Hi) (r5_1.drop 5) none none p35 with ⟨p15b, k15, p36⟩
  rw [he, hsrc, hdst, Option.isSome_none, ha.1, hp34_l, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hXw1b := ProgStat.X (a := w1b) (hctx.mem_of_count_le fun w => by
    have hz78 := hInv14 w; have hz79 := ha.2 w; simp only [List.count_append]; (clear * - hz78 hz79; omega))
  have hP15 := hXw1b ++ˢ h15.1 ++ˢ hXw1b
  have hr := release_spec [w1b, z1e, z2e] p36
  obtain ⟨p37, he⟩ : ∃ z, release [w1b, z1e, z2e] p36 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hs := shrinkTop_spec r5_1 1 p37 (by (clear * - hr5_1; omega))
  rcases he : shrinkTop r5_1 1 p37 with ⟨r5_2, p38⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr5_2 : r5_2.length = 134 := by (clear * - hr5_1 hs; omega)
  have hp38_l : p38.length = 3 + av36 + 1 := by rw [hs.2.1, hr.1, h15.2.2.1]; rfl
  let kw2 := fun w => kw1 w +
    ((k09.map BankEntry.kc).count w + (k10.map BankEntry.kc).count w +
     (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
     (k13.map BankEntry.kc).count w + (k14.map BankEntry.kc).count w +
     (k15.map BankEntry.kc).count w)
  have hInv15 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_2.count w +
      r5_2.count w + L.r6Hi.count w + kw2 w + p38.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz80 := hInv14 w; have hz81 := ha.2 w; have hz82 := h15.2.2.2 w; have hz83 := hr.2 w; have hz84 := hs.2.2 w
    dsimp only [kw2]; simp only [List.count_cons, List.count_nil] at *; (clear * - hz80 hz81 hz82 hz83 hz84; omega)
  have hS15 := h15.2.1; clear h15 hXw1b ha hr hs hsrc hdst hInv14 hs15
  -- Op16
  have hg := grow_spec r4_2 1 p38 (by rw [hp38_l]; exact of_decide_eq_true ok39)
  rcases he : grow r4_2 1 p38 with ⟨r4_3, p39⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have h16 := addKBC_stat r5_2 r4_3 none none p39
    (hctx.of_count_le fun w => by
      have hz85 := hInv15 w; have hz86 := hg.2.2 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz85 hz86; omega))
    (by rw [hr5_2, hg.1, hr4_2, hg.2.1, hp38_l, Option.isSome_none, hs16]; exact ok16)
  rcases he : addKBC r5_2 r4_3 none none p39 with ⟨p16g, k16, p40⟩
  rw [he, hr5_2, hg.1, hr4_2, Option.isSome_none, hg.2.1, hp38_l, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hr4_3 : r4_3.length = 135 := by (clear * - hg hr4_2; omega)
  have hp40_l : p40.length = av40 := h16.2.2.1
  have hInv16 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_3.count w +
      r5_2.count w + L.r6Hi.count w + kw2 w + (k16.map BankEntry.kc).count w + p40.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz87 := hInv15 w; have hz88 := hg.2.2 w; have hz89 := h16.2.2.2 w; (clear * - hz87 hz88 hz89; omega)
  obtain ⟨hP16, hS16, _, _⟩ := h16; clear hg hInv15 hs16
  -- Op17
  have hl := lshiftAlloc_spec r5_2 1 p40 (by rw [hp40_l]; exact of_decide_eq_true ok41)
  rcases he : lshiftAlloc r5_2 1 p40 with ⟨r5_3, p41⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have h17 := subKBC_stat r4_3 r5_3 none none p41
    (hctx.of_count_le fun w => by
      have hz90 := hInv16 w; have hz91 := hl.2.2 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz90 hz91; omega))
    (by rw [hr4_3, hl.1, hr5_2, hl.2.1, hp40_l, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBC r4_3 r5_3 none none p41 with ⟨p17g, k17, p42⟩
  rw [he, hr4_3, hl.1, hr5_2, Option.isSome_none, hl.2.1, hp40_l, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hr5_3 : r5_3.length = 135 := by (clear * - hl hr5_2; omega)
  have hp42_l : p42.length = av42 := h17.2.2.1
  have hInv17 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_3.count w +
      r5_3.count w + L.r6Hi.count w + kw2 w +
      ((k16.map BankEntry.kc).count w + (k17.map BankEntry.kc).count w) + p42.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz92 := hInv16 w; have hz93 := hl.2.2 w; have hz94 := h17.2.2.2 w; (clear * - hz92 hz93 hz94; omega)
  obtain ⟨hP17, hS17, _, _⟩ := h17; clear hl hInv16 hs17
  -- Op18
  have h18 := exactDiv2km1KBC_stat r5_3 4 p42
    (hctx.of_count_le fun w => by have hz95 := hInv17 w; simp only [List.count_append]; (clear * - hz95; omega))
    (by (clear * -; omega)) (by rw [hr5_3, hp42_l, hs18]; exact ok18)
  rcases he : exactDiv2km1KBC r5_3 4 p42 with ⟨p18a, k18, p43⟩
  rw [he, hr5_3, hp42_l, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  have hF18 := fanOut_r5_130_stat r5_3
    (hctx.of_count_le fun w => by have hz96 := hInv17 w; simp only [List.count_append]; (clear * - hz96; omega)) hr5_3
  have hP18 := h18.1 ++ˢ hF18
  have hs := shrinkTop_spec r5_3 4 p43 (by (clear * - hr5_3; omega))
  rcases he : shrinkTop r5_3 4 p43 with ⟨r5_4, p44⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr5_4 : r5_4.length = 131 := by (clear * - hr5_3 hs; omega)
  have hp44_l : p44.length = av43 + 4 := by (clear * - h18 hs; omega)
  have hInv18 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_3.count w +
      r5_4.count w + L.r6Hi.count w + kw2 w +
      ((k16.map BankEntry.kc).count w + (k17.map BankEntry.kc).count w + (k18.map BankEntry.kc).count w) + p44.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz97 := hInv17 w; have hz98 := h18.2.2.2 w; have hz99 := hs.2.2 w; (clear * - hz97 hz98 hz99; omega)
  have hS18 := h18.2.1; clear h18 hF18 hs hInv17 hs18
  -- Op19
  have hdst : (r4_3.drop 3).length = 132 := by simp [hr4_3]
  have h19 := subKBC_stat r2_2 (r4_3.drop 3) none none p44
    (hctx.of_count_le fun w => by
      have hz100 := hInv18 w; have hz101 := count_drop_le r4_3 3 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz100 hz101; omega))
    (by rw [hr2_2, hdst, hp44_l, Option.isSome_none, hs19]; exact ok19')
  rcases he : subKBC r2_2 (r4_3.drop 3) none none p44 with ⟨p19g, k19, p45⟩
  rw [he, hr2_2, hdst, Option.isSome_none, hp44_l, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hs := shrinkTop_spec r4_3 1 p45 (by (clear * - hr4_3; omega))
  rcases he : shrinkTop r4_3 1 p45 with ⟨r4_4, p46⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr4_4 : r4_4.length = 134 := by (clear * - hr4_3 hs; omega)
  have hp46_l : p46.length = av45 + 1 := by (clear * - h19 hs; omega)
  have hInv19 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_4.count w +
      r5_4.count w + L.r6Hi.count w + kw2 w +
      ((k16.map BankEntry.kc).count w + (k17.map BankEntry.kc).count w +
       (k18.map BankEntry.kc).count w + (k19.map BankEntry.kc).count w) + p46.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz102 := hInv18 w; have hz103 := h19.2.2.2 w; have hz104 := hs.2.2 w; (clear * - hz102 hz103 hz104; omega)
  obtain ⟨hP19, hS19, _, _⟩ := h19; clear hs hdst hInv18 hs19
  -- Op20
  have h20 := exactDiv2kp1KBC_stat r4_4 3 p46
    (hctx.of_count_le fun w => by have hz105 := hInv19 w; simp only [List.count_append]; (clear * - hz105; omega))
    (by (clear * -; omega)) (by rw [hr4_4, hp46_l, hs20]; exact ok20)
  rcases he : exactDiv2kp1KBC r4_4 3 p46 with ⟨p20g, k20, p47⟩
  rw [he, hr4_4, hp46_l, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hs := shrinkTop_spec r4_4 4 p47 (by (clear * - hr4_4; omega))
  rcases he : shrinkTop r4_4 4 p47 with ⟨r4_5, p48⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr4_5 : r4_5.length = 130 := by (clear * - hr4_4 hs; omega)
  have hp48_l : p48.length = av47 + 4 := by (clear * - h20 hs; omega)
  have hInv20 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_5.count w + r4_5.count w +
      r5_4.count w + L.r6Hi.count w + kw2 w +
      ((k16.map BankEntry.kc).count w + (k17.map BankEntry.kc).count w +
       (k18.map BankEntry.kc).count w + (k19.map BankEntry.kc).count w +
       (k20.map BankEntry.kc).count w) + p48.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz106 := hInv19 w; have hz107 := h20.2.2.2 w; have hz108 := hs.2.2 w; (clear * - hz106 hz107 hz108; omega)
  obtain ⟨hP20, hS20, _, _⟩ := h20; clear hs hInv19 hs20
  -- Op21
  have h21 := subKBC_stat r4_5 r2_2 none none p48
    (hctx.of_count_le fun w => by have hz109 := hInv20 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz109; omega))
    (by rw [hr4_5, hr2_2, hp48_l, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBC r4_5 r2_2 none none p48 with ⟨p21g, k21, p49⟩
  rw [he, hr4_5, hr2_2, Option.isSome_none, hp48_l, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hs := shrinkTop_spec r2_2 1 p49 (by (clear * - hr2_2; omega))
  rcases he : shrinkTop r2_2 1 p49 with ⟨r2_3, p50⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr2_3 : r2_3.length = 130 := by (clear * - hr2_2 hs; omega)
  have hp50_l : p50.length = av49 + 1 := by (clear * - h21 hs; omega)
  have hInv21 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_3.count w + r3_5.count w + r4_5.count w +
      r5_4.count w + L.r6Hi.count w + kw2 w +
      ((k16.map BankEntry.kc).count w + (k17.map BankEntry.kc).count w +
       (k18.map BankEntry.kc).count w + (k19.map BankEntry.kc).count w +
       (k20.map BankEntry.kc).count w + (k21.map BankEntry.kc).count w) + p50.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz110 := hInv20 w; have hz111 := h21.2.2.2 w; have hz112 := hs.2.2 w; (clear * - hz110 hz111 hz112; omega)
  obtain ⟨hP21, hS21, _, _⟩ := h21; clear hs hInv20 hs21
  -- Op22
  have hg := grow_spec r4_5 1 p50 (by rw [hp50_l]; exact of_decide_eq_true ok51)
  rcases he : grow r4_5 1 p50 with ⟨r4_6, p51⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have h22 := addKBC_stat r5_4 r4_6 none none p51
    (hctx.of_count_le fun w => by
      have hz113 := hInv21 w; have hz114 := hg.2.2 w; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz113 hz114; omega))
    (by rw [hr5_4, hg.1, hr4_5, hg.2.1, hp50_l, Option.isSome_none, hs22]; exact ok22)
  rcases he : addKBC r5_4 r4_6 none none p51 with ⟨p22g, k22, p52⟩
  rw [he, hr5_4, hg.1, hr4_5, Option.isSome_none, hg.2.1, hp50_l, hs22] at h22; dsimp (config := { etaStruct := .none }) only at h22 ⊢; clear he
  have hs1 := rshiftRelease_spec r4_6 2 p52 (by (clear * - hg hr4_5; omega))
  rcases he : rshiftRelease r4_6 2 p52 with ⟨r4_7, p53⟩; rw [he] at hs1; dsimp (config := { etaStruct := .none }) only at hs1 ⊢; clear he
  have hs2 := shrinkTop_spec r4_7 1 p53 (by (clear * - hg hr4_5 hs1; omega))
  rcases he : shrinkTop r4_7 1 p53 with ⟨r4_8, p54⟩; rw [he] at hs2; dsimp (config := { etaStruct := .none }) only at hs2 ⊢; clear he
  have hr4_8 : r4_8.length = 128 := by (clear * - hg hr4_5 hs1 hs2; omega)
  have hp54_l : p54.length = av52 + 2 + 1 := by (clear * - h22 hs1 hs2; omega)
  have hInv22 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_3.count w + r3_5.count w + r4_8.count w +
      r5_4.count w + L.r6Hi.count w + kw2 w +
      ((k16.map BankEntry.kc).count w + (k17.map BankEntry.kc).count w +
       (k18.map BankEntry.kc).count w + (k19.map BankEntry.kc).count w +
       (k20.map BankEntry.kc).count w + (k21.map BankEntry.kc).count w +
       (k22.map BankEntry.kc).count w) + p54.count w =
      (leafRegsWires L).count w + pool.count w := fun w => by
    have hz115 := hInv21 w; have hz116 := hg.2.2 w; have hz117 := h22.2.2.2 w; have hz118 := hs1.2.2 w; have hz119 := hs2.2.2 w; (clear * - hz115 hz116 hz117 hz118 hz119; omega)
  obtain ⟨hP22, hS22, _, _⟩ := h22; clear hg hs1 hs2 hInv21 hs22
  -- Op23
  have ha := alloc1_spec p54 (by rw [hp54_l]; exact of_decide_eq_true ok55)
  rcases he : alloc1 p54 with ⟨z0, p55⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (z0 :: r4_8).length = 129 := by simp [hr4_8]
  have h23 := rsubKBC_stat (z0 :: r4_8) r5_4 p55
    (hctx.of_count_le fun w => by
      have hz120 := hInv22 w; have hz121 := ha.2 w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz120 hz121; omega))
    (by rw [hsrc, hr5_4, ha.1, hp54_l, hs23]; exact ok23)
  rcases he : rsubKBC (z0 :: r4_8) r5_4 p55 with ⟨p23g, k23, p56⟩
  rw [he, hsrc, hr5_4, ha.1, hp54_l, hs23] at h23; dsimp (config := { etaStruct := .none }) only at h23 ⊢; clear he
  have hr := release1_spec z0 p56
  obtain ⟨p57, he⟩ : ∃ z, release1 z0 p56 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hs1 := rshiftRelease_spec r5_4 1 p57 (by (clear * - hr5_4; omega))
  rcases he : rshiftRelease r5_4 1 p57 with ⟨r5_5, p58⟩; rw [he] at hs1; dsimp (config := { etaStruct := .none }) only at hs1 ⊢; clear he
  have hs2 := shrinkTop_spec r5_5 2 p58 (by (clear * - hr5_4 hs1; omega))
  rcases he : shrinkTop r5_5 2 p58 with ⟨r5_6, p59⟩; rw [he] at hs2; dsimp (config := { etaStruct := .none }) only at hs2 ⊢; clear he
  -- Final assembly (all atoms are free variables!)
  dsimp only [InterpFwdPost_StaticD2, InterpRegsLen]
  refine ⟨?_, ?_, ?_, by (clear * - h23 hr hs1 hs2; omega), fun w => ?_⟩
  · exact hP01 ++ˢ hP02 ++ˢ hP03 ++ˢ hP04 ++ˢ hP05 ++ˢ hP06 ++ˢ hP07 ++ˢ hP08 ++ˢ
      hP09 ++ˢ hP10 ++ˢ hP11 ++ˢ hP12 ++ˢ hP13 ++ˢ hP14 ++ˢ hP15 ++ˢ hP16 ++ˢ
      hP17 ++ˢ hP18 ++ˢ hP19 ++ˢ hP20 ++ˢ hP21 ++ˢ hP22 ++ˢ h23.1
  · exact ⟨hr0_l, hr4_8, hr1_2, hr2_3, hr3_5, by (clear * - hr5_4 hs1 hs2; omega), hr6_l⟩
  · simp only [interpKeptShape, bkSh,
      hS01, hS02, hS03, hS04, hS05, hS06, hS07, hS08, hS09, hS10, hS11, hS12,
      hS13, hS14, hS15, hS16, hS17, hS18, hS19, hS20, hS21, hS22, h23.2.1]
  · have hfin := hInv22 w; have hz122 := ha.2 w; have hz123 := h23.2.2.2 w; have hz124 := hr.2 w
    have hz125 := hs1.2.2 w; have hz126 := hs2.2.2 w
    dsimp only [kw2, kw1] at hfin
    simp only [interpRegsWires, interpKeptWires, List.count_append]
    (clear * - hfin hz122 hz123 hz124 hz125 hz126; omega)

theorem toom4InterpRev_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs)
    (K : InterpKept) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ interpRegsWires I ++ interpKeptWires K ++ pool))
    (hI : InterpRegsLen I)
    (hok : (toom4InterpRevCnt (interpKeptShape K) pool.length).1 = true) :
    ProgStat U (toom4InterpRev y3_0 I K pool).1
      (toom4InterpRevCnt (interpKeptShape K) pool.length).2.1 ∧
    LeafRegsLen (toom4InterpRev y3_0 I K pool).2.1 ∧
    (toom4InterpRev y3_0 I K pool).2.2.length =
      (toom4InterpRevCnt (interpKeptShape K) pool.length).2.2 ∧
    ∀ w, (leafRegsWires (toom4InterpRev y3_0 I K pool).2.1).count w +
      (toom4InterpRev y3_0 I K pool).2.2.count w =
      (interpRegsWires I).count w + (interpKeptWires K).count w + pool.count w := by
  change InterpRevPost_StaticD2 U I K pool (toom4InterpRev y3_0 I K pool)
    (toom4InterpRevCnt (interpKeptShape K) pool.length)
  unfold toom4InterpRevCnt interpKeptShape bkSh at hok ⊢
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  -- Peel all 23 shadow steps linearly (each is O(1)!)
  obtain ⟨_r, hs23⟩ : ∃ z, rsubKBCRevCnt 129 131 (K.k23.map (fun e => (e.pos, e.bsz))) (pool.length - 2 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs23] at hok ⊢; rcases _r with ⟨ok23, c23, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs22⟩ : ∃ z, addKBCRevCnt 131 131 (K.k22.map (fun e => (e.pos, e.bsz))) false false (av4 + 1 - 1 - 2) = z := ⟨_, rfl⟩; rw [hs22] at hok ⊢; rcases _r with ⟨ok22, c22, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCRevCnt 130 131 (K.k21.map (fun e => (e.pos, e.bsz))) false false (av8 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, av11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactMul2kp1KBCCnt 134 3 (K.k20.map (fun e => (e.pos, e.bsz))) (av11 - 4) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, av13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, subKBCRevCnt 131 132 (K.k19.map (fun e => (e.pos, e.bsz))) false false (av13 - 1) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, av15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, exactMul2km1KBCCnt 135 4 (K.k18.map (fun e => (e.pos, e.bsz))) (av15 - 4) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, av17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCRevCnt 135 135 (K.k17.map (fun e => (e.pos, e.bsz))) false false av17 = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, av18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, addKBCRevCnt 134 135 (K.k16.map (fun e => (e.pos, e.bsz))) false false (av18 + 1) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, av20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCRevCnt 128 130 (K.k15.map (fun e => (e.pos, e.bsz))) false false (av20 + 1 - 1 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, av24⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCRevCnt 130 132 (K.k14.map (fun e => (e.pos, e.bsz))) false false (3 + av24) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, av26⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, subKBCRevCnt 130 134 (K.k13.map (fun e => (e.pos, e.bsz))) false false av26 = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, av27⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, subKBCRevCnt 128 136 (K.k12.map (fun e => (e.pos, e.bsz))) false false (av27 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, av30⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, subKBCRevCnt 130 131 (K.k11.map (fun e => (e.pos, e.bsz))) false false (av30 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, av33⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCRevCnt 131 133 (K.k10.map (fun e => (e.pos, e.bsz))) false false (av33 - 1 - 2) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, av36⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, exactMul2kp1KBCCnt 134 1 (K.k09.map (fun e => (e.pos, e.bsz))) (av36 - 1) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, av38⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, subKBCRevCnt 128 131 (K.k08.map (fun e => (e.pos, e.bsz))) false false (av38 - 3) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, av40⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, subKBCRevCnt 131 134 (K.k07.map (fun e => (e.pos, e.bsz))) false false (3 + av40) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, av42⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCRevCnt 128 129 (K.k06.map (fun e => (e.pos, e.bsz))) false false (av42 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, av45⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCRevCnt 128 131 (K.k05.map (fun e => (e.pos, e.bsz))) false false (av45 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, av48⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCRevCnt 134 135 (K.k04.map (fun e => (e.pos, e.bsz))) false false (av48 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, av51⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, rsubKBCRevCnt 136 136 (K.k03.map (fun e => (e.pos, e.bsz))) (av51 - 2) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, av53⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCRevCnt 131 132 (K.k02.map (fun e => (e.pos, e.bsz))) false false (av53 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, av56⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCRevCnt 132 132 (K.k01.map (fun e => (e.pos, e.bsz))) (av56 - 1) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, av58⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok23⟩,
    ok6⟩, ok7⟩, ok22⟩, ok10⟩, ok21⟩, ok12⟩, ok20⟩, ok14⟩, ok19⟩, ok16⟩, ok18⟩, ok17⟩, ok16'⟩,
    ok22'⟩, ok23'⟩, ok15⟩, ok14'⟩, ok13⟩, ok28⟩, ok29⟩, ok12'⟩,
    ok32⟩, ok11⟩, ok34⟩, ok35⟩, ok10'⟩, ok37⟩, ok09⟩,
    ok39⟩, ok08⟩, ok07⟩, ok43⟩, ok44⟩, ok06⟩, ok47⟩, ok05⟩,
    ok50⟩, ok04⟩, ok52⟩, ok03⟩, ok55⟩, ok02⟩, ok57⟩, ok01⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  unfold toom4InterpRev exactMul3KBC exactMul9KBC exactMul15KBC
  dsimp (config := { etaStruct := .none }) only
  let kg1 := fun w =>
    (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
    (K.k03.map BankEntry.kc).count w + (K.k04.map BankEntry.kc).count w +
    (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
    (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w
  let kg2 := fun w =>
    (K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w +
    (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
    (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w +
    (K.k15.map BankEntry.kc).count w
  let tot := fun w => (interpRegsWires I).count w + (interpKeptWires K).count w + pool.count w
  have hInv : ∀ w, I.r0Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c1Hi.count w +
      I.c5Hi.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w +
       (K.k18.map BankEntry.kc).count w + (K.k19.map BankEntry.kc).count w +
       (K.k20.map BankEntry.kc).count w + (K.k21.map BankEntry.kc).count w +
       (K.k22.map BankEntry.kc).count w + (K.k23.map BankEntry.kc).count w) + pool.count w = tot w := fun w => by
    dsimp only [tot, kg1, kg2]; simp only [interpRegsWires, interpKeptWires, List.count_append]; (clear * -; omega)
  -- Op23 rev
  have hg := grow_spec I.c5Hi 2 pool (of_decide_eq_true ok1)
  rcases he : grow I.c5Hi 2 pool with ⟨r5_1, p1⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hl := lshiftAlloc_spec r5_1 1 p1 (by rw [hg.2.1]; exact of_decide_eq_true ok2)
  rcases he : lshiftAlloc r5_1 1 p1 with ⟨r5_2, p2⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have ha := alloc1_spec p2 (by rw [hl.2.1, hg.2.1]; exact of_decide_eq_true ok3)
  rcases he : alloc1 p2 with ⟨z0, p3⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (z0 :: I.c1Hi).length = 129 := by simp [hc1_l]
  have hr5_2 : r5_2.length = 131 := by (clear * - hc5_l hg hl; omega)
  have h23 := rsubKBCRev_stat (z0 :: I.c1Hi) r5_2 K.k23 p3
    (hctx.of_count_le fun w => by
      have hz127 := hInv w; have hz128 := hg.2.2 w; have hz129 := hl.2.2 w; have hz130 := ha.2 w
      dsimp only [tot] at *; simp only [List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz127 hz128 hz129 hz130; omega))
    (by rw [hsrc, hr5_2, ha.1, hl.2.1, hg.2.1, hs23]; exact ok23)
  rcases he : rsubKBCRev (z0 :: I.c1Hi) r5_2 K.k23 p3 with ⟨p23g, p4⟩
  rw [he, hsrc, hr5_2, ha.1, hl.2.1, hg.2.1, hs23] at h23; dsimp (config := { etaStruct := .none }) only at h23 ⊢; clear he
  have hr := release1_spec z0 p4
  obtain ⟨p5, he⟩ : ∃ z, release1 z0 p4 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp5_l : p5.length = av4 + 1 := by (clear * - h23 hr; omega)
  have hInv23 : ∀ w, I.r0Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c1Hi.count w +
      r5_2.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w +
       (K.k18.map BankEntry.kc).count w + (K.k19.map BankEntry.kc).count w +
       (K.k20.map BankEntry.kc).count w + (K.k21.map BankEntry.kc).count w +
       (K.k22.map BankEntry.kc).count w) + p5.count w = tot w := fun w => by
    have hz131 := hInv w; have hz132 := hg.2.2 w; have hz133 := hl.2.2 w; have hz134 := ha.2 w
    have hz135 := h23.2.2 w; have hz136 := hr.2 w; (clear * - hz131 hz132 hz133 hz134 hz135 hz136; omega)
  have hP23 := h23.1; clear h23 hg hl ha hr hsrc hInv hs23
  -- Op22 rev
  have hg := grow_spec I.c1Hi 1 p5 (by rw [hp5_l]; exact of_decide_eq_true ok6)
  rcases he : grow I.c1Hi 1 p5 with ⟨r4_1, p6⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hl := lshiftAlloc_spec r4_1 2 p6 (by rw [hg.2.1, hp5_l]; exact of_decide_eq_true ok7)
  rcases he : lshiftAlloc r4_1 2 p6 with ⟨r4_2, p7⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have hr4_2 : r4_2.length = 131 := by (clear * - hc1_l hg hl; omega)
  have h22 := addKBCRev_stat r5_2 r4_2 K.k22 none none p7
    (hctx.of_count_le fun w => by
      have hz137 := hInv23 w; have hz138 := hg.2.2 w; have hz139 := hl.2.2 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz137 hz138 hz139; omega))
    (by rw [hr5_2, hr4_2, hl.2.1, hg.2.1, hp5_l, Option.isSome_none, hs22]; exact ok22)
  rcases he : addKBCRev r5_2 r4_2 K.k22 none none p7 with ⟨p22g, p8⟩
  rw [he, hr5_2, hr4_2, Option.isSome_none, hl.2.1, hg.2.1, hp5_l, hs22] at h22; dsimp (config := { etaStruct := .none }) only at h22 ⊢; clear he
  have hs := shrinkTop_spec r4_2 1 p8 (by (clear * - hl; omega))
  rcases he : shrinkTop r4_2 1 p8 with ⟨r4_3, p9⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr4_3 : r4_3.length = 130 := by (clear * - hc1_l hg hl hs; omega)
  have hp9_l : p9.length = av8 + 1 := by (clear * - h22 hs; omega)
  have hInv22 : ∀ w, I.r0Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + r4_3.count w +
      r5_2.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w +
       (K.k18.map BankEntry.kc).count w + (K.k19.map BankEntry.kc).count w +
       (K.k20.map BankEntry.kc).count w + (K.k21.map BankEntry.kc).count w) + p9.count w = tot w := fun w => by
    have hz140 := hInv23 w; have hz141 := hg.2.2 w; have hz142 := hl.2.2 w; have hz143 := h22.2.2 w; have hz144 := hs.2.2 w; (clear * - hz140 hz141 hz142 hz143 hz144; omega)
  have hP22 := h22.1; clear h22 hg hl hs hr4_2 hInv23 hs22
  -- Op21 rev
  have hg := grow_spec I.c3 1 p9 (by rw [hp9_l]; exact of_decide_eq_true ok10)
  rcases he : grow I.c3 1 p9 with ⟨r2_1, p10⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr2_1 : r2_1.length = 131 := by (clear * - hc3_l hg; omega)
  have h21 := subKBCRev_stat r4_3 r2_1 K.k21 none none p10
    (hctx.of_count_le fun w => by
      have hz145 := hInv22 w; have hz146 := hg.2.2 w; dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz145 hz146; omega))
    (by rw [hr4_3, hr2_1, hg.2.1, hp9_l, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBCRev r4_3 r2_1 K.k21 none none p10 with ⟨p21g, p11⟩
  rw [he, hr4_3, hr2_1, Option.isSome_none, hg.2.1, hp9_l, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hp11_l : p11.length = av11 := h21.2.1
  have hInv21 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_3.count w +
      r5_2.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w +
       (K.k18.map BankEntry.kc).count w + (K.k19.map BankEntry.kc).count w +
       (K.k20.map BankEntry.kc).count w) + p11.count w = tot w := fun w => by
    have hz147 := hInv22 w; have hz148 := hg.2.2 w; have hz149 := h21.2.2 w; (clear * - hz147 hz148 hz149; omega)
  have hP21 := h21.1; clear h21 hg hInv22 hs21
  -- Op20 rev
  have hg := grow_spec r4_3 4 p11 (by rw [hp11_l]; exact of_decide_eq_true ok12)
  rcases he : grow r4_3 4 p11 with ⟨r4_4, p12⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr4_4 : r4_4.length = 134 := by (clear * - hg hr4_3; omega)
  have h20 := exactMul2kp1KBC_stat r4_4 3 K.k20 p12
    (hctx.of_count_le fun w => by
      have hz150 := hInv21 w; have hz151 := hg.2.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz150 hz151; omega))
    (by (clear * -; omega)) (by rw [hr4_4, hg.2.1, hp11_l, hs20]; exact ok20)
  rcases he : exactMul2kp1KBC r4_4 3 K.k20 p12 with ⟨p20g, p13⟩
  rw [he, hr4_4, hg.2.1, hp11_l, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hp13_l : p13.length = av13 := h20.2.1
  have hInv20 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_4.count w +
      r5_2.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w +
       (K.k18.map BankEntry.kc).count w + (K.k19.map BankEntry.kc).count w) + p13.count w = tot w := fun w => by
    have hz152 := hInv21 w; have hz153 := hg.2.2 w; have hz154 := h20.2.2 w; (clear * - hz152 hz153 hz154; omega)
  have hP20 := h20.1; clear h20 hg hInv21 hs20
  -- Op19 rev
  have hg := grow_spec r4_4 1 p13 (by rw [hp13_l]; exact of_decide_eq_true ok14)
  rcases he : grow r4_4 1 p13 with ⟨r4_5, p14⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr4_5 : r4_5.length = 135 := by (clear * - hg hr4_4; omega)
  have hdst : (r4_5.drop 3).length = 132 := by simp [hr4_5]
  have h19 := subKBCRev_stat r2_1 (r4_5.drop 3) K.k19 none none p14
    (hctx.of_count_le fun w => by
      have hz155 := hInv20 w; have hz156 := hg.2.2 w; have hz157 := count_drop_le r4_5 3 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz155 hz156 hz157; omega))
    (by rw [hr2_1, hdst, hg.2.1, hp13_l, Option.isSome_none, hs19]; exact ok19)
  rcases he : subKBCRev r2_1 (r4_5.drop 3) K.k19 none none p14 with ⟨p19g, p15⟩
  rw [he, hr2_1, hdst, Option.isSome_none, hg.2.1, hp13_l, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hp15_l : p15.length = av15 := h19.2.1
  have hInv19 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_5.count w +
      r5_2.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w +
       (K.k18.map BankEntry.kc).count w) + p15.count w = tot w := fun w => by
    have hz158 := hInv20 w; have hz159 := hg.2.2 w; have hz160 := h19.2.2 w; (clear * - hz158 hz159 hz160; omega)
  have hP19 := h19.1; clear h19 hg hdst hInv20 hs19
  -- Op18 rev
  have hg := grow_spec r5_2 4 p15 (by rw [hp15_l]; exact of_decide_eq_true ok16)
  rcases he : grow r5_2 4 p15 with ⟨r5_3, p16⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr5_3 : r5_3.length = 135 := by (clear * - hg hr5_2; omega)
  have hP18a := fanOut_r5_130_stat r5_3
    (hctx.of_count_le fun w => by
      have hz161 := hInv19 w; have hz162 := hg.2.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz161 hz162; omega)) hr5_3
  have h18 := exactMul2km1KBC_stat r5_3 4 K.k18 p16
    (hctx.of_count_le fun w => by
      have hz163 := hInv19 w; have hz164 := hg.2.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz163 hz164; omega))
    (by (clear * -; omega)) (by rw [hr5_3, hg.2.1, hp15_l, hs18]; exact ok18)
  rcases he : exactMul2km1KBC r5_3 4 K.k18 p16 with ⟨p18b, p17⟩
  rw [he, hr5_3, hg.2.1, hp15_l, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  have hp17_l : p17.length = av17 := h18.2.1
  have hInv18 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_5.count w +
      r5_3.count w + I.r6Hi.count w + kg1 w + kg2 w +
      ((K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w) + p17.count w = tot w := fun w => by
    have hz165 := hInv19 w; have hz166 := hg.2.2 w; have hz167 := h18.2.2 w; (clear * - hz165 hz166 hz167; omega)
  have hP18b := h18.1; clear h18 hg hInv19 hs18
  -- Op17 rev
  have h17 := subKBCRev_stat r4_5 r5_3 K.k17 none none p17
    (hctx.of_count_le fun w => by
      have hz168 := hInv18 w; dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz168; omega))
    (by rw [hr4_5, hr5_3, hp17_l, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBCRev r4_5 r5_3 K.k17 none none p17 with ⟨p17g, p18⟩
  rw [he, hr4_5, hr5_3, Option.isSome_none, hp17_l, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hs := rshiftRelease_spec r5_3 1 p18 (by (clear * - hr5_3; omega))
  rcases he : rshiftRelease r5_3 1 p18 with ⟨r5_4, p19⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr5_4 : r5_4.length = 134 := by (clear * - hr5_3 hs; omega)
  have hp19_l : p19.length = av18 + 1 := by (clear * - h17 hs; omega)
  have hInv17 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_5.count w +
      r5_4.count w + I.r6Hi.count w + kg1 w + kg2 w +
      (K.k16.map BankEntry.kc).count w + p19.count w = tot w := fun w => by
    have hz169 := hInv18 w; have hz170 := h17.2.2 w; have hz171 := hs.2.2 w; (clear * - hz169 hz170 hz171; omega)
  have hP17 := h17.1; clear h17 hs hInv18 hs17
  -- Op16 rev
  have h16 := addKBCRev_stat r5_4 r4_5 K.k16 none none p19
    (hctx.of_count_le fun w => by
      have hz172 := hInv17 w; dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz172; omega))
    (by rw [hr5_4, hr4_5, hp19_l, Option.isSome_none, hs16]; exact ok16')
  rcases he : addKBCRev r5_4 r4_5 K.k16 none none p19 with ⟨p16g, p20⟩
  rw [he, hr5_4, hr4_5, Option.isSome_none, hp19_l, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hs := shrinkTop_spec r4_5 1 p20 (by (clear * - hr4_5; omega))
  rcases he : shrinkTop r4_5 1 p20 with ⟨r4_6, p21⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr4_6 : r4_6.length = 134 := by (clear * - hr4_5 hs; omega)
  have hp21_l : p21.length = av20 + 1 := by (clear * - h16 hs; omega)
  have hInv16 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_6.count w +
      r5_4.count w + I.r6Hi.count w + kg1 w +
      ((K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w +
       (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
       (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w +
       (K.k15.map BankEntry.kc).count w) + p21.count w = tot w := fun w => by
    have hprev := hInv17 w; have hz173 := h16.2.2 w; have hz174 := hs.2.2 w; dsimp only [kg2] at hprev; (clear * - hprev hz173 hz174; omega)
  have hP16 := h16.1; clear h16 hs hInv17 hs16
  -- Op15 rev
  have hg := grow_spec r5_4 1 p21 (by rw [hp21_l]; exact of_decide_eq_true ok22')
  rcases he : grow r5_4 1 p21 with ⟨r5_5, p22⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have ha := alloc3_spec p22 (by rw [hg.2.1, hp21_l]; exact of_decide_eq_true ok23')
  rcases he : alloc3 p22 with ⟨w1, z1, z2, p23p⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hr5_5 : r5_5.length = 135 := by (clear * - hg hr5_4; omega)
  have hsrc : (w1 :: z1 :: z2 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hdst : (r5_5.drop 5).length = 130 := by simp [hr5_5]
  have h15 := subKBCRev_stat (w1 :: z1 :: z2 :: I.r0Hi) (r5_5.drop 5) K.k15 none none p23p
    (hctx.of_count_le fun w => by
      have hz175 := hInv16 w; have hz176 := hg.2.2 w; have hz177 := ha.2 w; have hz178 := count_drop_le r5_5 5 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz175 hz176 hz177 hz178; omega))
    (by rw [hsrc, hdst, ha.1, hg.2.1, hp21_l, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBCRev (w1 :: z1 :: z2 :: I.r0Hi) (r5_5.drop 5) K.k15 none none p23p with ⟨p15b, p24⟩
  rw [he, hsrc, hdst, Option.isSome_none, ha.1, hg.2.1, hp21_l, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hXw1 := ProgStat.X (a := w1) (hctx.mem_of_count_le fun w => by
    have hz179 := hInv16 w; have hz180 := hg.2.2 w; have hz181 := ha.2 w
    dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz179 hz180 hz181; omega))
  have hP15 := hXw1 ++ˢ h15.1 ++ˢ hXw1
  have hr := release_spec [w1, z1, z2] p24
  obtain ⟨p25, he⟩ : ∃ z, release [w1, z1, z2] p24 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp25_l : p25.length = 3 + av24 := by rw [hr.1, h15.2.1]; rfl
  have hInv15 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_6.count w +
      r5_5.count w + I.r6Hi.count w + kg1 w +
      ((K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w +
       (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
       (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w) + p25.count w = tot w := fun w => by
    have hz182 := hInv16 w; have hz183 := hg.2.2 w; have hz184 := ha.2 w; have hz185 := h15.2.2 w; have hz186 := hr.2 w
    simp only [List.count_cons, List.count_nil] at *; (clear * - hz182 hz183 hz184 hz185 hz186; omega)
  clear h15 hXw1 hg ha hr hsrc hdst hInv16 hs15
  -- Op14 rev
  have hdst : (r5_5.drop 3).length = 132 := by simp [hr5_5]
  have h14 := subKBCRev_stat I.c2 (r5_5.drop 3) K.k14 none none p25
    (hctx.of_count_le fun w => by
      have hz187 := hInv15 w; have hz188 := count_drop_le r5_5 3 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz187 hz188; omega))
    (by rw [hc2_l, hdst, hp25_l, Option.isSome_none, hs14]; exact ok14')
  rcases he : subKBCRev I.c2 (r5_5.drop 3) K.k14 none none p25 with ⟨p14g, p26⟩
  rw [he, hc2_l, hdst, Option.isSome_none, hp25_l, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hp26_l : p26.length = av26 := h14.2.1
  have hInv14 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_6.count w +
      r5_5.count w + I.r6Hi.count w + kg1 w +
      ((K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w +
       (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
       (K.k13.map BankEntry.kc).count w) + p26.count w = tot w := fun w => by
    have hz189 := hInv15 w; have hz190 := h14.2.2 w; (clear * - hz189 hz190; omega)
  have hP14 := h14.1; clear h14 hdst hInv15 hs14
  -- Op13 rev
  have hdst : (r5_5.drop 1).length = 134 := by simp [hr5_5]
  have h13 := subKBCRev_stat I.c4 (r5_5.drop 1) K.k13 none none p26
    (hctx.of_count_le fun w => by
      have hz191 := hInv14 w; have hz192 := count_drop_le r5_5 1 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz191 hz192; omega))
    (by rw [hc4_l, hdst, hp26_l, Option.isSome_none, hs13]; exact ok13)
  rcases he : subKBCRev I.c4 (r5_5.drop 1) K.k13 none none p26 with ⟨p13g, p27⟩
  rw [he, hc4_l, hdst, Option.isSome_none, hp26_l, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  have hp27_l : p27.length = av27 := h13.2.1
  have hInv13 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_6.count w +
      r5_5.count w + I.r6Hi.count w + kg1 w +
      ((K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w +
       (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w) + p27.count w = tot w := fun w => by
    have hz193 := hInv14 w; have hz194 := h13.2.2 w; (clear * - hz193 hz194; omega)
  have hP13 := h13.1; clear h13 hdst hInv14 hs13
  -- Op12 rev
  have hl := lshiftAlloc_spec r5_5 1 p27 (by rw [hp27_l]; exact of_decide_eq_true ok28)
  rcases he : lshiftAlloc r5_5 1 p27 with ⟨r5_6, p28⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have ha := alloc1_spec p28 (by rw [hl.2.1, hp27_l]; exact of_decide_eq_true ok29)
  rcases he : alloc1 p28 with ⟨z1b, p29⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hr5_6 : r5_6.length = 136 := by (clear * - hl hr5_5; omega)
  have hsrc : (y3_0 :: z1b :: I.r6Hi).length = 128 := by simp [hr6_l]
  have h12 := subKBCRev_stat (y3_0 :: z1b :: I.r6Hi) r5_6 K.k12 none none p29
    (hctx.of_count_le fun w => by
      have hz195 := hInv13 w; have hz196 := hl.2.2 w; have hz197 := ha.2 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz195 hz196 hz197; omega))
    (by rw [hsrc, hr5_6, ha.1, hl.2.1, hp27_l, Option.isSome_none, hs12]; exact ok12')
  rcases he : subKBCRev (y3_0 :: z1b :: I.r6Hi) r5_6 K.k12 none none p29 with ⟨p12g, p30⟩
  rw [he, hsrc, hr5_6, Option.isSome_none, ha.1, hl.2.1, hp27_l, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  have hr := release1_spec z1b p30
  obtain ⟨p31, he⟩ : ∃ z, release1 z1b p30 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp31_l : p31.length = av30 + 1 := by (clear * - h12 hr; omega)
  have hInv12 : ∀ w, I.r0Hi.count w + I.c2.count w + r2_1.count w + I.c4.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w + kg1 w +
      ((K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w +
       (K.k11.map BankEntry.kc).count w) + p31.count w = tot w := fun w => by
    have hz198 := hInv13 w; have hz199 := hl.2.2 w; have hz200 := ha.2 w; have hz201 := h12.2.2 w; have hz202 := hr.2 w; (clear * - hz198 hz199 hz200 hz201 hz202; omega)
  have hP12 := h12.1; clear h12 hl ha hr hsrc hInv13 hs12
  -- Op11 rev
  have hg := grow_spec I.c2 1 p31 (by rw [hp31_l]; exact of_decide_eq_true ok32)
  rcases he : grow I.c2 1 p31 with ⟨r1_1, p32⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr1_1 : r1_1.length = 131 := by (clear * - hc2_l hg; omega)
  have h11 := subKBCRev_stat I.c4 r1_1 K.k11 none none p32
    (hctx.of_count_le fun w => by
      have hz203 := hInv12 w; have hz204 := hg.2.2 w; dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz203 hz204; omega))
    (by rw [hc4_l, hr1_1, hg.2.1, hp31_l, Option.isSome_none, hs11]; exact ok11)
  rcases he : subKBCRev I.c4 r1_1 K.k11 none none p32 with ⟨p11g, p33⟩
  rw [he, hc4_l, hr1_1, Option.isSome_none, hg.2.1, hp31_l, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hp33_l : p33.length = av33 := h11.2.1
  have hInv11 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + I.c4.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w + kg1 w +
      ((K.k09.map BankEntry.kc).count w + (K.k10.map BankEntry.kc).count w) + p33.count w = tot w := fun w => by
    have hz205 := hInv12 w; have hz206 := hg.2.2 w; have hz207 := h11.2.2 w; (clear * - hz205 hz206 hz207; omega)
  have hP11 := h11.1; clear h11 hg hInv12 hs11
  -- Op10 rev
  have hg := grow_spec I.c4 1 p33 (by rw [hp33_l]; exact of_decide_eq_true ok34)
  rcases he : grow I.c4 1 p33 with ⟨r3_1, p34⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hl := lshiftAlloc_spec r3_1 2 p34 (by rw [hg.2.1, hp33_l]; exact of_decide_eq_true ok35)
  rcases he : lshiftAlloc r3_1 2 p34 with ⟨r3_2, p35⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have hr3_2 : r3_2.length = 133 := by (clear * - hc4_l hg hl; omega)
  have h10 := subKBCRev_stat r1_1 r3_2 K.k10 none none p35
    (hctx.of_count_le fun w => by
      have hz208 := hInv11 w; have hz209 := hg.2.2 w; have hz210 := hl.2.2 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz208 hz209 hz210; omega))
    (by rw [hr1_1, hr3_2, hl.2.1, hg.2.1, hp33_l, Option.isSome_none, hs10]; exact ok10')
  rcases he : subKBCRev r1_1 r3_2 K.k10 none none p35 with ⟨p10g, p36⟩
  rw [he, hr1_1, hr3_2, Option.isSome_none, hl.2.1, hg.2.1, hp33_l, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  have hp36_l : p36.length = av36 := h10.2.1
  have hInv10 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_2.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w + kg1 w + (K.k09.map BankEntry.kc).count w + p36.count w = tot w := fun w => by
    have hz211 := hInv11 w; have hz212 := hg.2.2 w; have hz213 := hl.2.2 w; have hz214 := h10.2.2 w; (clear * - hz211 hz212 hz213 hz214; omega)
  have hP10 := h10.1; clear h10 hg hl hInv11 hs10
  -- Op09 rev
  have hg := grow_spec r3_2 1 p36 (by rw [hp36_l]; exact of_decide_eq_true ok37)
  rcases he : grow r3_2 1 p36 with ⟨r3_3, p37⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr3_3 : r3_3.length = 134 := by (clear * - hg hr3_2; omega)
  have h09 := exactMul2kp1KBC_stat r3_3 1 K.k09 p37
    (hctx.of_count_le fun w => by
      have hz215 := hInv10 w; have hz216 := hg.2.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz215 hz216; omega))
    (by (clear * -; omega)) (by rw [hr3_3, hg.2.1, hp36_l, hs09]; exact ok09)
  rcases he : exactMul2kp1KBC r3_3 1 K.k09 p37 with ⟨p09g, p38⟩
  rw [he, hr3_3, hg.2.1, hp36_l, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have hp38_l : p38.length = av38 := h09.2.1
  have hInv09 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_3.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
       (K.k03.map BankEntry.kc).count w + (K.k04.map BankEntry.kc).count w +
       (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
       (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w) + p38.count w = tot w := fun w => by
    have hprev := hInv10 w; have hz217 := hg.2.2 w; have hz218 := h09.2.2 w; dsimp only [kg1] at hprev; (clear * - hprev hz217 hz218; omega)
  have hP09 := h09.1; clear h09 hg hInv10 hs09
  -- Op08 rev
  have ha := alloc3_spec p38 (by rw [hp38_l]; exact of_decide_eq_true ok39)
  rcases he : alloc3 p38 with ⟨w1b, z1c, z2c, p39⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (w1b :: z1c :: z2c :: I.r0Hi).length = 128 := by simp [hr0_l]
  have h08 := subKBCRev_stat (w1b :: z1c :: z2c :: I.r0Hi) r1_1 K.k08 none none p39
    (hctx.of_count_le fun w => by
      have hz219 := hInv09 w; have hz220 := ha.2 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz219 hz220; omega))
    (by rw [hsrc, hr1_1, ha.1, hp38_l, Option.isSome_none, hs08]; exact ok08)
  rcases he : subKBCRev (w1b :: z1c :: z2c :: I.r0Hi) r1_1 K.k08 none none p39 with ⟨p08b, p40⟩
  rw [he, hsrc, hr1_1, Option.isSome_none, ha.1, hp38_l, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hXw1b := ProgStat.X (a := w1b) (hctx.mem_of_count_le fun w => by
    have hz221 := hInv09 w; have hz222 := ha.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz221 hz222; omega))
  have hP08 := hXw1b ++ˢ h08.1 ++ˢ hXw1b
  have hr := release_spec [w1b, z1c, z2c] p40
  obtain ⟨p41, he⟩ : ∃ z, release [w1b, z1c, z2c] p40 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp41_l : p41.length = 3 + av40 := by rw [hr.1, h08.2.1]; rfl
  have hInv08 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_3.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
       (K.k03.map BankEntry.kc).count w + (K.k04.map BankEntry.kc).count w +
       (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
       (K.k07.map BankEntry.kc).count w) + p41.count w = tot w := fun w => by
    have hz223 := hInv09 w; have hz224 := ha.2 w; have hz225 := h08.2.2 w; have hz226 := hr.2 w
    simp only [List.count_cons, List.count_nil] at *; (clear * - hz223 hz224 hz225 hz226; omega)
  clear h08 hXw1b ha hr hsrc hInv09 hs08
  -- Op07 rev
  have h07 := subKBCRev_stat r1_1 r3_3 K.k07 none none p41
    (hctx.of_count_le fun w => by
      have hz227 := hInv08 w; dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz227; omega))
    (by rw [hr1_1, hr3_3, hp41_l, Option.isSome_none, hs07]; exact ok07)
  rcases he : subKBCRev r1_1 r3_3 K.k07 none none p41 with ⟨p07g, p42⟩
  rw [he, hr1_1, hr3_3, Option.isSome_none, hp41_l, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  have hp42_l : p42.length = av42 := h07.2.1
  have hInv07 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_3.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
       (K.k03.map BankEntry.kc).count w + (K.k04.map BankEntry.kc).count w +
       (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w) + p42.count w = tot w := fun w => by
    have hz228 := hInv08 w; have hz229 := h07.2.2 w; (clear * - hz228 hz229; omega)
  have hP07 := h07.1; clear h07 hInv08 hs07
  -- Op06 rev
  have hg := grow_spec r3_3 1 p42 (by rw [hp42_l]; exact of_decide_eq_true ok43)
  rcases he : grow r3_3 1 p42 with ⟨r3_4, p43⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have ha := alloc1_spec p43 (by rw [hg.2.1, hp42_l]; exact of_decide_eq_true ok44)
  rcases he : alloc1 p43 with ⟨z1d, p44⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hr3_4 : r3_4.length = 135 := by (clear * - hg hr3_3; omega)
  have hsrc : (y3_0 :: z1d :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hdst : (r3_4.drop 6).length = 129 := by simp [hr3_4]
  have h06 := subKBCRev_stat (y3_0 :: z1d :: I.r6Hi) (r3_4.drop 6) K.k06 none none p44
    (hctx.of_count_le fun w => by
      have hz230 := hInv07 w; have hz231 := hg.2.2 w; have hz232 := ha.2 w; have hz233 := count_drop_le r3_4 6 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz230 hz231 hz232 hz233; omega))
    (by rw [hsrc, hdst, ha.1, hg.2.1, hp42_l, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBCRev (y3_0 :: z1d :: I.r6Hi) (r3_4.drop 6) K.k06 none none p44 with ⟨p06g, p45⟩
  rw [he, hsrc, hdst, Option.isSome_none, ha.1, hg.2.1, hp42_l, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hr := release1_spec z1d p45
  obtain ⟨p46, he⟩ : ∃ z, release1 z1d p45 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp46_l : p46.length = av45 + 1 := by (clear * - h06 hr; omega)
  have hInv06 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_4.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
       (K.k03.map BankEntry.kc).count w + (K.k04.map BankEntry.kc).count w +
       (K.k05.map BankEntry.kc).count w) + p46.count w = tot w := fun w => by
    have hz234 := hInv07 w; have hz235 := hg.2.2 w; have hz236 := ha.2 w; have hz237 := h06.2.2 w; have hz238 := hr.2 w; (clear * - hz234 hz235 hz236 hz237 hz238; omega)
  have hP06 := h06.1; clear h06 hg ha hr hsrc hdst hInv07 hs06
  -- Op05 rev
  have ha := alloc1_spec p46 (by rw [hp46_l]; exact of_decide_eq_true ok47)
  rcases he : alloc1 p46 with ⟨z1e, p47⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hsrc : (y3_0 :: z1e :: I.r6Hi).length = 128 := by simp [hr6_l]
  have h05 := subKBCRev_stat (y3_0 :: z1e :: I.r6Hi) r1_1 K.k05 none none p47
    (hctx.of_count_le fun w => by
      have hz239 := hInv06 w; have hz240 := ha.2 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz239 hz240; omega))
    (by rw [hsrc, hr1_1, ha.1, hp46_l, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBCRev (y3_0 :: z1e :: I.r6Hi) r1_1 K.k05 none none p47 with ⟨p05g, p48⟩
  rw [he, hsrc, hr1_1, Option.isSome_none, ha.1, hp46_l, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  have hr := release1_spec z1e p48
  obtain ⟨p49, he⟩ : ∃ z, release1 z1e p48 = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp49_l : p49.length = av48 + 1 := by (clear * - h05 hr; omega)
  have hInv05 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_4.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
       (K.k03.map BankEntry.kc).count w + (K.k04.map BankEntry.kc).count w) + p49.count w = tot w := fun w => by
    have hz241 := hInv06 w; have hz242 := ha.2 w; have hz243 := h05.2.2 w; have hz244 := hr.2 w; (clear * - hz241 hz242 hz243 hz244; omega)
  have hP05 := h05.1; clear h05 ha hr hsrc hInv06 hs05
  -- Op04 rev
  have hg := grow_spec r3_4 1 p49 (by rw [hp49_l]; exact of_decide_eq_true ok50)
  rcases he : grow r3_4 1 p49 with ⟨r3_5, p50⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr3_5 : r3_5.length = 136 := by (clear * - hg hr3_4; omega)
  have htl : r3_5.tail.length = 135 := by simp [hr3_5]
  have h04 := subKBCRev_stat r4_6 r3_5.tail K.k04 none none p50
    (hctx.of_count_le fun w => by
      have hz245 := hInv05 w; have hz246 := hg.2.2 w; have hz247 := count_tail_le r3_5 w
      dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz245 hz246 hz247; omega))
    (by rw [hr4_6, htl, hg.2.1, hp49_l, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBCRev r4_6 r3_5.tail K.k04 none none p50 with ⟨p04g, p51⟩
  rw [he, hr4_6, htl, Option.isSome_none, hg.2.1, hp49_l, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hp51_l : p51.length = av51 := h04.2.1
  have hInv04 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_5.count w + r4_6.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w +
       (K.k03.map BankEntry.kc).count w) + p51.count w = tot w := fun w => by
    have hz248 := hInv05 w; have hz249 := hg.2.2 w; have hz250 := h04.2.2 w; (clear * - hz248 hz249 hz250; omega)
  have hP04 := h04.1; clear h04 hg htl hInv05 hs04
  -- Op03 rev
  have hl := lshiftAlloc_spec r4_6 2 p51 (by rw [hp51_l]; exact of_decide_eq_true ok52)
  rcases he : lshiftAlloc r4_6 2 p51 with ⟨r4_7, p52⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have hr4_7 : r4_7.length = 136 := by (clear * - hl hr4_6; omega)
  have h03 := rsubKBCRev_stat r3_5 r4_7 K.k03 p52
    (hctx.of_count_le fun w => by
      have hz251 := hInv04 w; have hz252 := hl.2.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz251 hz252; omega))
    (by rw [hr3_5, hr4_7, hl.2.1, hp51_l, hs03]; exact ok03)
  rcases he : rsubKBCRev r3_5 r4_7 K.k03 p52 with ⟨p03g, p53⟩
  rw [he, hr3_5, hr4_7, hl.2.1, hp51_l, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hs := shrinkTop_spec r4_7 1 p53 (by (clear * - hl; omega))
  rcases he : shrinkTop r4_7 1 p53 with ⟨r4_8, p54⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  have hr4_8 : r4_8.length = 135 := by (clear * - hl hr4_6 hs; omega)
  have hp54_l : p54.length = av53 + 1 := by (clear * - h03 hs; omega)
  have hInv03 : ∀ w, I.r0Hi.count w + r1_1.count w + r2_1.count w + r3_5.count w + r4_8.count w +
      r5_6.count w + I.r6Hi.count w +
      ((K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w) + p54.count w = tot w := fun w => by
    have hz253 := hInv04 w; have hz254 := hl.2.2 w; have hz255 := h03.2.2 w; have hz256 := hs.2.2 w; (clear * - hz253 hz254 hz255 hz256; omega)
  have hP03 := h03.1; clear h03 hl hs hInv04 hs03
  -- Op02 rev
  have hg := grow_spec r1_1 1 p54 (by rw [hp54_l]; exact of_decide_eq_true ok55)
  rcases he : grow r1_1 1 p54 with ⟨r1_2, p55⟩; rw [he] at hg; dsimp (config := { etaStruct := .none }) only at hg ⊢; clear he
  have hr1_2 : r1_2.length = 132 := by (clear * - hg hr1_1; omega)
  have h02 := subKBCRev_stat r2_1 r1_2 K.k02 none none p55
    (hctx.of_count_le fun w => by
      have hz257 := hInv03 w; have hz258 := hg.2.2 w; dsimp only [tot] at *; simp only [optL_none, List.count_append, List.count_nil]; (clear * - hz257 hz258; omega))
    (by rw [hr2_1, hr1_2, hg.2.1, hp54_l, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBCRev r2_1 r1_2 K.k02 none none p55 with ⟨p02g, p56⟩
  rw [he, hr2_1, hr1_2, Option.isSome_none, hg.2.1, hp54_l, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  have hp56_l : p56.length = av56 := h02.2.1
  have hInv02 : ∀ w, I.r0Hi.count w + r1_2.count w + r2_1.count w + r3_5.count w + r4_8.count w +
      r5_6.count w + I.r6Hi.count w + (K.k01.map BankEntry.kc).count w + p56.count w = tot w := fun w => by
    have hz259 := hInv03 w; have hz260 := hg.2.2 w; have hz261 := h02.2.2 w; (clear * - hz259 hz260 hz261; omega)
  have hP02 := h02.1; clear h02 hg hInv03 hs02
  -- Op01 rev
  have hl := lshiftAlloc_spec r2_1 1 p56 (by rw [hp56_l]; exact of_decide_eq_true ok57)
  rcases he : lshiftAlloc r2_1 1 p56 with ⟨r2_2, p57⟩; rw [he] at hl; dsimp (config := { etaStruct := .none }) only at hl ⊢; clear he
  have hr2_2 : r2_2.length = 132 := by (clear * - hl hr2_1; omega)
  have h01 := rsubKBCRev_stat r1_2 r2_2 K.k01 p57
    (hctx.of_count_le fun w => by
      have hz262 := hInv02 w; have hz263 := hl.2.2 w; dsimp only [tot] at *; simp only [List.count_append]; (clear * - hz262 hz263; omega))
    (by rw [hr1_2, hr2_2, hl.2.1, hp56_l, hs01]; exact ok01)
  rcases he : rsubKBCRev r1_2 r2_2 K.k01 p57 with ⟨p01g, p58⟩
  rw [he, hr1_2, hr2_2, hl.2.1, hp56_l, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hs := shrinkTop_spec r2_2 2 p58 (by (clear * - hl hr2_1; omega))
  rcases he : shrinkTop r2_2 2 p58 with ⟨r2_3, p59⟩; rw [he] at hs; dsimp (config := { etaStruct := .none }) only at hs ⊢; clear he
  -- Final assembly
  dsimp only [InterpRevPost_StaticD2, LeafRegsLen]
  refine ⟨?_, ?_, by (clear * - h01 hs; omega), fun w => ?_⟩
  · exact hP23 ++ˢ hP22 ++ˢ hP21 ++ˢ hP20 ++ˢ hP19 ++ˢ hP18a ++ˢ hP18b ++ˢ
      hP17 ++ˢ hP16 ++ˢ hP15 ++ˢ hP14 ++ˢ hP13 ++ˢ hP12 ++ˢ hP11 ++ˢ
      hP10 ++ˢ hP09 ++ˢ hP08 ++ˢ hP07 ++ˢ hP06 ++ˢ hP05 ++ˢ hP04 ++ˢ
      hP03 ++ˢ hP02 ++ˢ h01.1
  · exact ⟨hr0_l, hr1_2, by (clear * - hl hr2_1 hs; omega), hr3_5, hr4_8, hr5_6, hr6_l⟩
  · have hfin := hInv02 w; have hz264 := hl.2.2 w; have hz265 := h01.2.2 w; have hz266 := hs.2.2 w
    dsimp only [tot] at hfin
    simp only [leafRegsWires, List.count_append]
    (clear * - hfin hz264 hz265 hz266; omega)

end Proofs

end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
-- Section: W4_Toom4_StaticD3

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# `W4_Toom4_StaticD3`: Zero-Sorry Parametric `ProgStat` & `CtxOK` Certificates
(`toom4FoldFwd`, `toom4FoldRev`, `buildToom4Core`, `coreO24_Toom4`, and `coreToom4_static`)

Zero `sorry`, zero `decide +kernel` on gate lists, zero `native_decide`.
Strict `-DwarningAsError=true -s 6144` clean.
Uses linear `O(N)` `match`-peeling (`rcases`) so compile time is `< 30s` and RSS `< 6.5 GB`.
Axioms used: ONLY standard Lean `[propext, Classical.choice, Quot.sound]`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

local infixl:65 " +ᶜ " => Counts.add
local infixl:65 " ++ˢ " => ProgStat.append

/-! ### Fused `bHi + norm` (`fusedBhiNormFwd/Rev`) static counts -/

def fusedBhiNormFwdCnt (av : Nat) : Bool × Counts × AndChainShape × Nat :=
  let (okLo, cLo) := toggleLoGeBodyCnt (av - 2)
  let (okHi, cHi, shHi, av3) := andChainKbankCnt 224 (av - 2)
  let ok := decide (2 ≤ av) && okLo && okHi && decide (23 ≤ av3)
  let cnt :=
    (⟨0, 0, 1⟩ : Counts) +ᶜ cLo +ᶜ cHi +ᶜ (⟨0, 0, 224⟩ : Counts) +ᶜ
    ((⟨0, 0, 1⟩ : Counts) +ᶜ (addFlagConstKCnt 977 10 true +ᶜ addGidneyCnt 0 22 true true) +ᶜ
      (⟨0, 0, 1⟩ : Counts)) +ᶜ
    ((⟨1, 0, 4⟩ : Counts) +ᶜ (addGidneyCnt 1 17 true true +ᶜ addGidneyCnt 0 16 true false) +ᶜ
      (⟨0, 1, 2⟩ : Counts))
  (ok, cnt, shHi, av3 - 3)

def fusedBhiNormRevCnt (sh : AndChainShape) (av : Nat) : Bool × Counts × Nat :=
  let (okR, cR, avR) := andChainKbankRevCnt sh (av + 3)
  let (okLo, cLo) := toggleLoGeBodyCnt avR
  let ok := decide (20 ≤ av) && okR && okLo
  let cnt :=
    ((⟨1, 0, 1⟩ : Counts) +ᶜ (subGidneyCnt 0 16 true false +ᶜ subGidneyCnt 1 17 true true) +ᶜ
      (⟨0, 1, 5⟩ : Counts)) +ᶜ
    ((⟨0, 0, 1⟩ : Counts) +ᶜ (subGidneyCnt 0 22 true true +ᶜ subFlagConstKCnt 977 10 true) +ᶜ
      (⟨0, 0, 1⟩ : Counts)) +ᶜ
    (⟨0, 0, 224⟩ : Counts) +ᶜ cR +ᶜ cLo +ᶜ (⟨0, 0, 1⟩ : Counts)
  (ok, cnt, avR + 2)

def fusedNormStWires (st : FusedNormState) : List Wire :=
  [st.f, st.loGe, st.c32, st.c10, st.kc] ++ andChainStateWires st.stHi

def FusedFwdPost (U Wlo : List Wire) (pool : Pool) (res : Program × FusedNormState × Pool)
    (sh : Bool × Counts × AndChainShape × Nat) : Prop :=
  ProgStat U res.1 sh.2.1 ∧
  andChainStateShape res.2.1.stHi = sh.2.2.1 ∧
  res.2.2.length = sh.2.2.2 ∧
  AndChainInv (res.2.1.loGe :: slice Wlo 33 256) res.2.1.stHi ∧
  ∀ w, (fusedNormStWires res.2.1).count w + res.2.2.count w = pool.count w

section FusedStat
attribute [local irreducible] toggleLoGeBody andChainKbank andChainKbankRev addGidney subGidney
  addFlagConstK subFlagConstK toggleLoGeBodyCnt andChainKbankCnt andChainKbankRevCnt
  addGidneyCnt subGidneyCnt addFlagConstKCnt subFlagConstKCnt fanOut

theorem fusedBhiNormFwd_stat {U : List Wire} (Wlo : List Wire) (bHi : Wire) (pool : Pool)
    (hctx : CtxOK U (Wlo ++ [bHi] ++ pool)) (hW : Wlo.length = 256)
    (hok : (fusedBhiNormFwdCnt pool.length).1 = true) :
    FusedFwdPost U Wlo pool (fusedBhiNormFwd Wlo bHi pool) (fusedBhiNormFwdCnt pool.length) := by
  unfold fusedBhiNormFwdCnt at hok ⊢
  obtain ⟨_r, hsLo⟩ : ∃ z, toggleLoGeBodyCnt (pool.length - 2) = z := ⟨_, rfl⟩; rw [hsLo] at hok ⊢; rcases _r with ⟨okLo, cLo⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsHi⟩ : ∃ z, andChainKbankCnt 224 (pool.length - 2) = z := ⟨_, rfl⟩; rw [hsHi] at hok ⊢; rcases _r with ⟨okHi, cHi, shHi, av3⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hav2, okLo⟩, okHi⟩, hav3⟩ := hok
  unfold fusedBhiNormFwd
  dsimp (config := { etaStruct := .none }) only
  set w32 := (Wlo.drop 32).headD 0 with hw32_def
  have hw32 : ∀ w, [w32].count w ≤ Wlo.count w := fun w =>
    count_drop_headD_le (l := Wlo) (k := 32) (by clear * - hW; omega) w
  have hS010 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by clear * - hW; omega)
  have hS1032 : (slice Wlo 10 32).length = 22 := slice_length_of_le Wlo 10 32 (by clear * - hW; omega)
  have hS33 : (slice Wlo 33 256).length = 223 := slice_length_of_le Wlo 33 256 (by clear * - hW; omega)
  have hS3249 : (slice Wlo 32 49).length = 17 := slice_length_of_le Wlo 32 49 (by clear * - hW; omega)
  have hS4965 : (slice Wlo 49 65).length = 16 := slice_length_of_le Wlo 49 65 (by clear * - hW; omega)
  have hLoSplit : ∀ w, (slice Wlo 0 10).count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
    have h1 := count_slice_eq_split Wlo 0 10 32 (by omega) (by omega) w
    have h2 := count_slice_le Wlo 0 32 w; clear * - h1 h2; omega
  -- alloc f, loGe
  have ha := alloc2_spec pool hav2
  rcases he : alloc2 pool with ⟨f, loGe, p1⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  obtain ⟨hp1_l, hp1_c⟩ := ha
  -- toggleLoGeBody
  have hT := toggleLoGeBody_stat Wlo loGe p1
    (hctx.of_count_le fun w => by
      have hz1 := hp1_c w; simp only [List.count_append] at hz1 ⊢; clear * - hz1; omega)
    hW (by rw [hp1_l, hsLo]; exact okLo)
  rcases he : toggleLoGeBody Wlo loGe p1 with ⟨pLo, p2⟩
  rw [he, hp1_l, hsLo] at hT; dsimp (config := { etaStruct := .none }) only at hT ⊢; clear he
  obtain ⟨hPLo, hp2_l, hp2_c⟩ := hT
  -- andChainKbank (hi)
  have hBl : (loGe :: slice Wlo 33 256).length = 224 := by simp [hS33]
  have hA := andChainKbank_stat (loGe :: slice Wlo 33 256) f p2
    (hctx.of_count_le fun w => by
      have hz1 := hp1_c w; have hz2 := hp2_c w; have hz3 := count_slice_le Wlo 33 256 w
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3; omega)
    (by rw [hBl, hp2_l, hsHi]; exact okHi)
  rcases he : andChainKbank (loGe :: slice Wlo 33 256) f p2 with ⟨pHi, stHi, p3⟩
  rw [he, hBl, hp2_l, hsHi] at hA; dsimp (config := { etaStruct := .none }) only at hA ⊢; clear he
  obtain ⟨hPHi, hShHi, hp3_l, hInvHi, hp3_c⟩ := hA
  -- c32, c10, cs9
  have ha := alloc1_spec p3 (by rw [hp3_l]; clear * - hav3; omega)
  rcases he : alloc1 p3 with ⟨c32, p4⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  obtain ⟨hp4_l, hp4_c⟩ := ha
  have ha := alloc1_spec p4 (by rw [hp4_l, hp3_l]; clear * - hav3; omega)
  rcases he : alloc1 p4 with ⟨c10, p4a⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  obtain ⟨hp4a_l, hp4a_c⟩ := ha
  -- base count: everything allocated so far
  have hB : ∀ w, [f].count w + [loGe].count w + (andChainStateWires stHi).count w +
      [c32].count w + [c10].count w + p4a.count w = pool.count w := fun w => by
    have hz1 := hp1_c w; have hz2 := hp2_c w; have hz3 := hp3_c w; have hz4 := hp4_c w; have hz5 := hp4a_c w
    clear * - hz1 hz2 hz3 hz4 hz5; omega
  have hp4a_len : p4a.length = av3 - 2 := by rw [hp4a_l, hp4_l, hp3_l]; clear * - hav3; omega
  clear hp1_c hp2_c hp3_c hp4_c hp4a_c hp4a_l hp4_l
  have ha9 := alloc_spec 9 p4a (by rw [hp4a_len]; clear * - hav3; omega)
  rcases he : alloc 9 p4a with ⟨cs9, p4b⟩; rw [he] at ha9; dsimp (config := { etaStruct := .none }) only at ha9 ⊢; clear he
  have hL10 := addFlagConstK_stat f 977 (slice Wlo 0 10) cs9 (some c10)
    (hctx.of_count_le fun w => by
      have hz1 := hB w; have hz2 := ha9.2.2 w; have hz3 := hLoSplit w
      simp only [optL, List.count_append] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3; omega)
    (by rw [hS010, ha9.1])
  rw [hS010, Option.isSome_some] at hL10
  have hr := release_spec cs9 p4b
  obtain ⟨p4c, he⟩ : ∃ z, release cs9 p4b = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp4c_l : p4c.length = av3 - 2 := by rw [hr.1, ha9.1, ha9.2.1, hp4a_len]; clear * - hav3; omega
  have hp4c_c : ∀ w, p4c.count w = p4a.count w := fun w => by rw [hr.2 w, ha9.2.2 w]
  clear hr ha9
  have ha21 := alloc_spec 21 p4c (by rw [hp4c_l]; clear * - hav3; omega)
  rcases he : alloc 21 p4c with ⟨cs21, p4d⟩; rw [he] at ha21; dsimp (config := { etaStruct := .none }) only at ha21 ⊢; clear he
  have hL22 := addGidney_stat [] (slice Wlo 10 32) cs21 (some c10) (some c32)
    (hctx.of_count_le fun w => by
      have hz1 := hB w; have hz2 := ha21.2.2 w; have hz3 := hLoSplit w; have hz4 := hp4c_c w
      simp only [optL, List.count_append, List.nil_append, List.count_nil] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hS1032, ha21.1])
  rw [List.length_nil, hS1032, Option.isSome_some] at hL22
  have hr := release_spec cs21 p4d
  obtain ⟨p5, he⟩ : ∃ z, release cs21 p4d = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp5_l : p5.length = av3 - 2 := by rw [hr.1, ha21.1, ha21.2.1, hp4c_l]; clear * - hav3; omega
  have hp5_c : ∀ w, p5.count w = p4a.count w := fun w => by rw [hr.2 w, ha21.2.2 w, hp4c_c w]
  clear hr ha21 hp4c_c hp4c_l
  -- c32b, kc
  have ha := alloc1_spec p5 (by rw [hp5_l]; clear * - hav3; omega)
  rcases he : alloc1 p5 with ⟨c32b, p5a⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  obtain ⟨hp5a_l, hp5a_c⟩ := ha
  have ha := alloc1_spec p5a (by rw [hp5a_l, hp5_l]; clear * - hav3; omega)
  rcases he : alloc1 p5a with ⟨kc, p5b⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  obtain ⟨hp5b_l, hp5b_c⟩ := ha
  have hB2 : ∀ w, [f].count w + [loGe].count w + (andChainStateWires stHi).count w +
      [c32].count w + [c10].count w + [c32b].count w + [kc].count w + p5b.count w = pool.count w := fun w => by
    have hz1 := hB w; have hz2 := hp5_c w; have hz3 := hp5a_c w; have hz4 := hp5b_c w
    clear * - hz1 hz2 hz3 hz4; omega
  have hp5b_len : p5b.length = av3 - 4 := by rw [hp5b_l, hp5a_l, hp5_l]; clear * - hav3; omega
  clear hp5a_c hp5b_c hp5a_l hp5b_l
  have ha16 := alloc_spec 16 p5b (by rw [hp5b_len]; clear * - hav3; omega)
  rcases he : alloc 16 p5b with ⟨cs16, p5c⟩; rw [he] at ha16; dsimp (config := { etaStruct := .none }) only at ha16 ⊢; clear he
  have hHA := addGidney_stat [bHi] (slice Wlo 32 49) cs16 (some c32b) (some kc)
    (hctx.of_count_le fun w => by
      have hz1 := hB2 w; have hz2 := ha16.2.2 w; have hz3 := count_slice_le Wlo 32 49 w
      simp only [optL, List.count_append] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3; omega)
    (by rw [hS3249, ha16.1])
  rw [List.length_singleton, hS3249, Option.isSome_some] at hHA
  have hr := release_spec cs16 p5c
  obtain ⟨p5d, he⟩ : ∃ z, release cs16 p5c = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp5d_l : p5d.length = av3 - 4 := by rw [hr.1, ha16.1, ha16.2.1, hp5b_len]; clear * - hav3; omega
  have hp5d_c : ∀ w, p5d.count w = p5b.count w := fun w => by rw [hr.2 w, ha16.2.2 w]
  clear hr ha16
  have ha15 := alloc_spec 15 p5d (by rw [hp5d_l]; clear * - hav3; omega)
  rcases he : alloc 15 p5d with ⟨cs15, p5e⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hHB := addGidney_stat [] (slice Wlo 49 65) cs15 (some kc) none
    (hctx.of_count_le fun w => by
      have hz1 := hB2 w; have hz2 := ha15.2.2 w; have hz3 := count_slice_le Wlo 49 65 w; have hz4 := hp5d_c w
      simp only [optL, List.count_append, List.nil_append, List.count_nil] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hS4965, ha15.1])
  rw [List.length_nil, hS4965, Option.isSome_some, Option.isSome_none] at hHB
  have hr := release_spec cs15 p5e
  obtain ⟨p5f, he⟩ : ∃ z, release cs15 p5e = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp5f_l : p5f.length = av3 - 4 := by rw [hr.1, ha15.1, ha15.2.1, hp5d_l]; clear * - hav3; omega
  have hp5f_c : ∀ w, p5f.count w = p5b.count w := fun w => by rw [hr.2 w, ha15.2.2 w, hp5d_c w]
  clear hr ha15 hp5d_c hp5d_l
  -- single gates
  have h6 : CtxOK U [bHi, c32, c32b, w32, f] := hctx.of_count_le fun w => by
    have hz1 := hB2 w; have hz2 := hw32 w
    simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2; omega
  have hnd := h6.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hb_c32, hb_c32b, hb_w32, hb_f⟩, ⟨hc32_c32b, hc32_w32, hc32_f⟩, ⟨hc32b_w32, hc32b_f⟩, hw32_f, -⟩ := hnd
  have hbU := h6.sub bHi (by simp); have hc32U := h6.sub c32 (by simp)
  have hc32bU := h6.sub c32b (by simp); have hw32U := h6.sub w32 (by simp); have hfU := h6.sub f (by simp)
  have hloGeU : loGe ∈ U := hctx.mem_of_count_le fun w => by
    have hz1 := hB2 w; simp only [List.count_append] at hz1 ⊢; clear * - hz1; omega
  have hloGe_w32 : w32 ≠ loGe := CtxOK.ne_of_count_le hctx fun w => by
    have hz1 := hB2 w; have hz2 := hw32 w
    simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2; omega
  have hP1g : ProgStat U [.CX w32 loGe] ⟨0, 0, 1⟩ := ProgStat.CX hw32U hloGeU hloGe_w32
  have hFan := fanOut_stat f (slice Wlo 33 256) (hctx.of_count_le fun w => by
    have hz1 := hB2 w; have hz3 := count_slice_le Wlo 33 256 w
    simp only [List.count_append] at hz1 hz3 ⊢; rw [count_cons_eq]
    simp only [List.count_cons, List.count_nil] at hz1 ⊢; clear * - hz1 hz3; omega)
  rw [hS33] at hFan
  have hSubTop : ProgStat U (fanOut f (slice Wlo 33 256) ++ [.CX f w32]) ⟨0, 0, 224⟩ :=
    (hFan ++ˢ ProgStat.CX hfU hw32U (Ne.symm hw32_f)).of_eq rfl
  have hBf : ProgStat U [.CX bHi f] ⟨0, 0, 1⟩ := ProgStat.CX hbU hfU hb_f
  have hPre : ProgStat U [.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] ⟨1, 0, 4⟩ :=
    (ProgStat.CCX hbU hc32U hc32bU hb_c32 hb_c32b hc32_c32b ++ˢ ProgStat.CX hc32bU hc32U (Ne.symm hc32_c32b) ++ˢ
      ProgStat.CX hc32U hw32U hc32_w32 ++ˢ ProgStat.CX hc32bU hc32U (Ne.symm hc32_c32b)).of_eq rfl
  have hMeas : ProgStat U [.measureX c32b [] [.CZ bHi c32]] ⟨0, 1, 2⟩ :=
    ProgStat.measureX_CZ hc32bU hbU hc32U hb_c32
  have hr := release1_spec c32b p5f
  refine ⟨hP1g ++ˢ hPLo ++ˢ hPHi ++ˢ hSubTop ++ˢ (hBf ++ˢ (hL10 ++ˢ hL22) ++ˢ hBf) ++ˢ
      (hPre ++ˢ (hHA ++ˢ hHB) ++ˢ hMeas), hShHi, ?_, hInvHi, fun w => ?_⟩
  · show (release1 c32b p5f).length = av3 - 3
    rw [hr.1, hp5f_l]; clear * - hav3; omega
  · have hz1 := hB2 w; have hz2 := hr.2 w; have hz3 := hp5f_c w
    simp only [fusedNormStWires, List.count_append] at hz1 hz2 hz3 ⊢
    rw [count_cons_eq, count_cons_eq, count_cons_eq, count_cons_eq, count_cons_eq, List.count_nil]
    simp only [List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2 hz3; omega

theorem fusedBhiNormRev_stat {U : List Wire} (Wlo : List Wire) (bHi : Wire) (st : FusedNormState)
    (pool : Pool)
    (hctx : CtxOK U (Wlo ++ [bHi] ++ fusedNormStWires st ++ pool)) (hW : Wlo.length = 256)
    (hInv : AndChainInv (st.loGe :: slice Wlo 33 256) st.stHi)
    (hok : (fusedBhiNormRevCnt (andChainStateShape st.stHi) pool.length).1 = true) :
    ProgStat U (fusedBhiNormRev Wlo bHi st pool).1
      (fusedBhiNormRevCnt (andChainStateShape st.stHi) pool.length).2.1 ∧
    (fusedBhiNormRev Wlo bHi st pool).2.length =
      (fusedBhiNormRevCnt (andChainStateShape st.stHi) pool.length).2.2 ∧
    ∀ w, (fusedBhiNormRev Wlo bHi st pool).2.count w =
      (fusedNormStWires st).count w + pool.count w := by
  obtain ⟨f, loGe, stHi, c32, c10, kc⟩ := st
  dsimp only at hInv hok ⊢
  unfold fusedBhiNormRevCnt at hok ⊢
  obtain ⟨_r, hsR⟩ : ∃ z, andChainKbankRevCnt (andChainStateShape stHi) (pool.length + 3) = z := ⟨_, rfl⟩; rw [hsR] at hok ⊢; rcases _r with ⟨okR, cR, avR⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsLo⟩ : ∃ z, toggleLoGeBodyCnt avR = z := ⟨_, rfl⟩; rw [hsLo] at hok ⊢; rcases _r with ⟨okLo, cLo⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hav, okR⟩, okLo⟩ := hok
  have hFW : ∀ w, (fusedNormStWires ⟨f, loGe, stHi, c32, c10, kc⟩).count w =
      [f].count w + [loGe].count w + [c32].count w + [c10].count w + [kc].count w +
      (andChainStateWires stHi).count w := fun w => by
    simp only [fusedNormStWires, List.count_append, List.count_cons, List.count_nil]; clear * -; omega
  have hctxB : CtxOK U (Wlo ++ [bHi] ++ [f, loGe, c32, c10, kc] ++ andChainStateWires stHi ++ pool) :=
    hctx.of_count_le fun w => by
      have hz := hFW w; simp only [List.count_append] at hz ⊢
      simp only [List.count_cons, List.count_nil] at hz ⊢; clear * - hz; omega
  clear hctx
  unfold fusedBhiNormRev
  dsimp (config := { etaStruct := .none }) only
  set w32 := (Wlo.drop 32).headD 0 with hw32_def
  have hw32 : ∀ w, [w32].count w ≤ Wlo.count w := fun w =>
    count_drop_headD_le (l := Wlo) (k := 32) (by clear * - hW; omega) w
  have hS010 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by clear * - hW; omega)
  have hS1032 : (slice Wlo 10 32).length = 22 := slice_length_of_le Wlo 10 32 (by clear * - hW; omega)
  have hS33 : (slice Wlo 33 256).length = 223 := slice_length_of_le Wlo 33 256 (by clear * - hW; omega)
  have hS3249 : (slice Wlo 32 49).length = 17 := slice_length_of_le Wlo 32 49 (by clear * - hW; omega)
  have hS4965 : (slice Wlo 49 65).length = 16 := slice_length_of_le Wlo 49 65 (by clear * - hW; omega)
  have hLoSplit : ∀ w, (slice Wlo 0 10).count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
    have h1 := count_slice_eq_split Wlo 0 10 32 (by omega) (by omega) w
    have h2 := count_slice_le Wlo 0 32 w; clear * - h1 h2; omega
  -- c32b, hi split reverse
  have ha := alloc1_spec pool (by clear * - hav; omega)
  rcases he : alloc1 pool with ⟨c32b, p0a⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  obtain ⟨hp0a_l, hp0a_c⟩ := ha
  have ha15 := alloc_spec 15 p0a (by rw [hp0a_l]; clear * - hav; omega)
  rcases he : alloc 15 p0a with ⟨cs15, p0b⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hHB := subGidney_stat [] (slice Wlo 49 65) cs15 (some kc) none
    (hctxB.of_count_le fun w => by
      have hz1 := hp0a_c w; have hz2 := ha15.2.2 w; have hz3 := count_slice_le Wlo 49 65 w
      simp only [optL, List.count_append, List.nil_append, List.count_nil] at hz1 hz2 hz3 ⊢
      simp only [List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2 hz3; omega)
    (by rw [hS4965, ha15.1])
  rw [List.length_nil, hS4965, Option.isSome_some, Option.isSome_none] at hHB
  have hr := release_spec cs15 p0b
  obtain ⟨p0c, he⟩ : ∃ z, release cs15 p0b = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp0c_l : p0c.length = pool.length - 1 := by rw [hr.1, ha15.1, ha15.2.1, hp0a_l]; clear * - hav; omega
  have hp0c_c : ∀ w, p0c.count w = p0a.count w := fun w => by rw [hr.2 w, ha15.2.2 w]
  clear hr ha15
  have ha16 := alloc_spec 16 p0c (by rw [hp0c_l]; clear * - hav; omega)
  rcases he : alloc 16 p0c with ⟨cs16, p0d⟩; rw [he] at ha16; dsimp (config := { etaStruct := .none }) only at ha16 ⊢; clear he
  have hHA := subGidney_stat [bHi] (slice Wlo 32 49) cs16 (some c32b) (some kc)
    (hctxB.of_count_le fun w => by
      have hz1 := hp0a_c w; have hz2 := ha16.2.2 w; have hz3 := count_slice_le Wlo 32 49 w; have hz4 := hp0c_c w
      simp only [optL, List.count_append] at hz1 hz2 hz3 ⊢
      simp only [List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hS3249, ha16.1])
  rw [List.length_singleton, hS3249, Option.isSome_some] at hHA
  have hr := release_spec cs16 p0d
  obtain ⟨p0e, he⟩ : ∃ z, release cs16 p0d = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp0e_l : p0e.length = pool.length - 1 := by rw [hr.1, ha16.1, ha16.2.1, hp0c_l]; clear * - hav; omega
  have hp0e_c : ∀ w, p0e.count w = p0a.count w := fun w => by rw [hr.2 w, ha16.2.2 w, hp0c_c w]
  clear hr ha16 hp0c_c hp0c_l
  have h6 : CtxOK U [bHi, c32, c32b, w32, f] := hctxB.of_count_le fun w => by
    have hz1 := hp0a_c w; have hz2 := hw32 w
    simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2; omega
  have hnd := h6.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hb_c32, hb_c32b, hb_w32, hb_f⟩, ⟨hc32_c32b, hc32_w32, hc32_f⟩, ⟨hc32b_w32, hc32b_f⟩, hw32_f, -⟩ := hnd
  have hbU := h6.sub bHi (by simp); have hc32U := h6.sub c32 (by simp)
  have hc32bU := h6.sub c32b (by simp); have hw32U := h6.sub w32 (by simp); have hfU := h6.sub f (by simp)
  have hPre : ProgStat U [.CCX bHi c32 c32b] ⟨1, 0, 1⟩ :=
    ProgStat.CCX hbU hc32U hc32bU hb_c32 hb_c32b hc32_c32b
  have hPost : ProgStat U [.CX c32b c32, .CX c32 w32, .CX c32b c32, .measureX c32b [] [.CZ bHi c32]] ⟨0, 1, 5⟩ :=
    (ProgStat.CX hc32bU hc32U (Ne.symm hc32_c32b) ++ˢ ProgStat.CX hc32U hw32U hc32_w32 ++ˢ
      ProgStat.CX hc32bU hc32U (Ne.symm hc32_c32b) ++ˢ ProgStat.measureX_CZ hc32bU hbU hc32U hb_c32).of_eq rfl
  have hr1 := release1_spec c32b p0e
  have hr2 := release1_spec kc (release1 c32b p0e)
  obtain ⟨p1, he⟩ : ∃ z, release1 kc (release1 c32b p0e) = z := ⟨_, rfl⟩; rw [he] at hr2 ⊢; clear he
  have hp1_l : p1.length = pool.length + 1 := by rw [hr2.1, hr1.1, hp0e_l]; clear * - hav; omega
  have hp1_c : ∀ w, p1.count w = [kc].count w + pool.count w := fun w => by
    have hz1 := hr2.2 w; have hz2 := hr1.2 w; have hz3 := hp0e_c w; have hz4 := hp0a_c w
    clear * - hz1 hz2 hz3 hz4; omega
  clear hr1 hr2 hp0e_c hp0e_l hp0a_c hp0a_l
  -- lo 977 reverse
  have ha21 := alloc_spec 21 p1 (by rw [hp1_l]; clear * - hav; omega)
  rcases he : alloc 21 p1 with ⟨cs21, p1a⟩; rw [he] at ha21; dsimp (config := { etaStruct := .none }) only at ha21 ⊢; clear he
  have hL22 := subGidney_stat [] (slice Wlo 10 32) cs21 (some c10) (some c32)
    (hctxB.of_count_le fun w => by
      have hz1 := hp1_c w; have hz2 := ha21.2.2 w; have hz3 := hLoSplit w
      simp only [optL, List.count_append, List.nil_append, List.count_nil] at hz1 hz2 hz3 ⊢
      simp only [List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2 hz3; omega)
    (by rw [hS1032, ha21.1])
  rw [List.length_nil, hS1032, Option.isSome_some] at hL22
  have hr := release_spec cs21 p1a
  obtain ⟨p1b, he⟩ : ∃ z, release cs21 p1a = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp1b_l : p1b.length = pool.length + 1 := by rw [hr.1, ha21.1, ha21.2.1, hp1_l]; clear * - hav; omega
  have hp1b_c : ∀ w, p1b.count w = p1.count w := fun w => by rw [hr.2 w, ha21.2.2 w]
  clear hr ha21
  have ha9 := alloc_spec 9 p1b (by rw [hp1b_l]; clear * - hav; omega)
  rcases he : alloc 9 p1b with ⟨cs9, p1c⟩; rw [he] at ha9; dsimp (config := { etaStruct := .none }) only at ha9 ⊢; clear he
  have hL10 := subFlagConstK_stat f 977 (slice Wlo 0 10) cs9 (some c10)
    (hctxB.of_count_le fun w => by
      have hz1 := hp1_c w; have hz2 := ha9.2.2 w; have hz3 := hLoSplit w; have hz4 := hp1b_c w
      simp only [optL, List.count_append] at hz1 hz2 hz3 ⊢
      simp only [List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hS010, ha9.1])
  rw [hS010, Option.isSome_some] at hL10
  have hr := release_spec cs9 p1c
  obtain ⟨p1d, he⟩ : ∃ z, release cs9 p1c = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp1d_l : p1d.length = pool.length + 1 := by rw [hr.1, ha9.1, ha9.2.1, hp1b_l]; clear * - hav; omega
  have hp1d_c : ∀ w, p1d.count w = p1.count w := fun w => by rw [hr.2 w, ha9.2.2 w, hp1b_c w]
  clear hr ha9 hp1b_c hp1b_l
  have hBf : ProgStat U [.CX bHi f] ⟨0, 0, 1⟩ := ProgStat.CX hbU hfU hb_f
  have hr1 := release1_spec c10 p1d
  have hr2 := release1_spec c32 (release1 c10 p1d)
  obtain ⟨p2, he⟩ : ∃ z, release1 c32 (release1 c10 p1d) = z := ⟨_, rfl⟩; rw [he] at hr2 ⊢; clear he
  have hp2_l : p2.length = pool.length + 3 := by rw [hr2.1, hr1.1, hp1d_l]
  have hp2_c : ∀ w, p2.count w = [c32].count w + [c10].count w + [kc].count w + pool.count w := fun w => by
    have hz1 := hr2.2 w; have hz2 := hr1.2 w; have hz3 := hp1d_c w; have hz4 := hp1_c w
    clear * - hz1 hz2 hz3 hz4; omega
  clear hr1 hr2 hp1d_c hp1d_l hp1_c hp1_l
  -- add top
  have hFan := fanOut_stat f (slice Wlo 33 256) (hctxB.of_count_le fun w => by
    have hz3 := count_slice_le Wlo 33 256 w
    simp only [List.count_append] at hz3 ⊢; rw [count_cons_eq]
    simp only [List.count_cons, List.count_nil] at ⊢; clear * - hz3; omega)
  rw [hS33] at hFan
  have hAddTop : ProgStat U ([.CX f w32] ++ fanOut f (slice Wlo 33 256)) ⟨0, 0, 224⟩ :=
    (ProgStat.CX hfU hw32U (Ne.symm hw32_f) ++ˢ hFan).of_eq rfl
  -- and-chain reverse
  have hA := andChainKbankRev_stat (loGe :: slice Wlo 33 256) stHi f p2
    (hctxB.of_count_le fun w => by
      have hz1 := hp2_c w; have hz3 := count_slice_le Wlo 33 256 w
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz3 ⊢; clear * - hz1 hz3; omega)
    hInv (by rw [hp2_l, hsR]; exact okR)
  rcases he : andChainKbankRev stHi f p2 with ⟨pHiR, p3⟩
  rw [he, hp2_l, hsR] at hA; dsimp (config := { etaStruct := .none }) only at hA ⊢; clear he
  obtain ⟨hPHiR, hp3_l, hp3_c⟩ := hA
  -- toggle lo
  have hT := toggleLoGeBody_stat Wlo loGe p3
    (hctxB.of_count_le fun w => by
      have hz1 := hp3_c w; have hz2 := hp2_c w
      simp only [List.count_append] at hz1 hz2 ⊢
      simp only [List.count_cons, List.count_nil] at hz2 ⊢; clear * - hz1 hz2; omega)
    hW (by rw [hp3_l, hsLo]; exact okLo)
  rcases he : toggleLoGeBody Wlo loGe p3 with ⟨pLoR, p4⟩
  rw [he, hp3_l, hsLo] at hT; dsimp (config := { etaStruct := .none }) only at hT ⊢; clear he
  obtain ⟨hPLoR, hp4_l, hp4_c⟩ := hT
  have hloGeU : loGe ∈ U := hctxB.mem_of_count_le fun w => by
    simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega
  have hloGe_w32 : w32 ≠ loGe := CtxOK.ne_of_count_le hctxB fun w => by
    have hz2 := hw32 w
    simp only [List.count_append, List.count_cons, List.count_nil] at hz2 ⊢; clear * - hz2; omega
  have hr := release_spec [f, loGe] p4
  refine ⟨(hPre ++ˢ (hHB ++ˢ hHA) ++ˢ hPost) ++ˢ (hBf ++ˢ (hL22 ++ˢ hL10) ++ˢ hBf) ++ˢ hAddTop ++ˢ
      hPHiR ++ˢ hPLoR ++ˢ ProgStat.CX hw32U hloGeU hloGe_w32, ?_, fun w => ?_⟩
  · rw [hr.1, hp4_l]; simp only [List.length_cons, List.length_nil]; clear * -; omega
  · have hz1 := hr.2 w; have hz2 := hp4_c w; have hz3 := hp3_c w; have hz4 := hp2_c w
    rw [hFW w]; rw [hz1, hz2, hz3, hz4]
    simp only [List.count_cons, List.count_nil]; clear * -; omega

end FusedStat

/-! ## `FoldState` Shape, Wire Pack, and Invariant -/

structure FoldShape where
  kf1        : List (Nat × Nat)
  kf2        : List (Nat × Nat)
  kf3        : List (Nat × Nat)
  kf4        : List (Nat × Nat)
  kf5        : List (Nat × Nat)
  propBanks  : Nat
  kPropBanks : List (Nat × Nat × Bool)
  propPos    : Nat
  normSt     : AndChainShape
  deriving DecidableEq, Repr

private def bkShF (ks : List BankEntry) : List (Nat × Nat) :=
  ks.map (fun e => (e.pos, e.bsz))

def foldStateShape (F : FoldState) : FoldShape :=
  ⟨bkShF F.kf1, bkShF F.kf2, bkShF F.kf3, bkShF F.kf4, bkShF F.kf5,
   F.propBanks, F.kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept)),
   F.propPos, andChainStateShape F.normSt.stHi⟩

def foldStateWires (F : FoldState) : List Wire :=
  [F.w0, F.w1_l, F.w2_l, F.b1, F.b2, F.b3, F.b4, F.b5,
   F.c22p, F.kF2, F.q32, F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] ++
  F.kf1.map BankEntry.kc ++ F.kf2.map BankEntry.kc ++ F.kf3.map BankEntry.kc ++
  F.kf4.map BankEntry.kc ++ F.kf5.map BankEntry.kc ++
  propBankWires F.kPropBanks ++
  fusedNormStWires F.normSt

def FoldInv (I : InterpRegs) (C : CascadeState) (F : FoldState) : Prop :=
  F.W_hi253.length = 253 ∧
  F.H.length = 256 ∧
  F.W_lo = F.w0 :: F.w1_l :: F.w2_l :: F.W_hi253 ∧
  F.Q = slice F.H 224 256 ++ [F.q32] ∧
  (∀ w, F.W_hi253.count w + F.H.count w ≤ (interpRegsWires I ++ cascadeStateWires C).count w) ∧
  AndChainInv (F.normSt.loGe :: slice F.W_lo 33 256) F.normSt.stHi ∧
  F.propPos ≤ 256 ∧
  PropBankRevInv [F.u66, F.bHi] F.kPropBanks.reverse ∧
  (∀ w, [F.curPropC].count w ≤ ([F.u66] ++ propBankWires F.kPropBanks).count w)

def foldProp2Cnt (propPos av34 : Nat) : Bool × Counts × Nat :=
  if propPos < 256 then
    let (okD, cD, avD) := dec1KbankCnt (256 - propPos) true av34
    (okD, (⟨0, 0, 256 - propPos⟩ : Counts) +ᶜ cD +ᶜ (⟨0, 0, 256 - propPos⟩ : Counts), avD)
  else (true, Counts.zero, av34)

def foldPropRevCnt (propPos : Nat) (kPbShRev : List (Nat × Nat × Bool)) (av5 : Nat) :
    Bool × Counts × Nat :=
  let (okDec, cDec, av8a) :=
    if propPos < 256 then dec1KbankCnt (256 - propPos) true av5
    else (true, Counts.zero, av5)
  let (okBkR, cBkR, avBkR) := propKbcRevLoopCnt kPbShRev av8a
  (okDec && okBkR, cDec +ᶜ cBkR, avBkR)

def toom4FoldFwdCnt (propBanks : Nat) (keepBlocks : Bool) (av : Nat) :
    Bool × Counts × FoldShape × Nat :=
  let (okf1, cf1, shf1, av2) := addKBCCnt 224 224 false true (av - 1)
  let (okf2, cf2, shf2, av4) := addKBCCnt 246 246 false true (av2 - 1)
  let (okf3, cf3, shf3, av6) := subKBCCnt 250 250 false true (av4 - 1)
  let (okf4, cf4, shf4, av8) := addKBCCnt 252 252 false true (av6 - 1)
  let (okf5, cf5, shf5, av11) := addKBCCnt 256 256 false true (av8 - 3 - 1)
  let (okSpB, cSpB, av12) := buildSPosV2Cnt av11
  let av16 := av12 - 2 + 33
  let av21 := av16 - 1
  let av27 := av21 - 7
  let (okP1, cP1, kPbSh, propPos, av34) := propKbcLoopCnt propBanks 66 av27
  let (okP2, cP2, av35) := foldProp2Cnt propPos av34
  let (okNorm, cNorm, shNorm, av44) := fusedBhiNormFwdCnt av35
  let ok :=
    decide (1 ≤ av) && okf1 && decide (1 ≤ av2) && okf2 && decide (1 ≤ av4) && okf3 &&
    decide (1 ≤ av6) && okf4 && decide (3 ≤ av8) && decide (1 ≤ av8 - 3) && okf5 &&
    okSpB && decide (13 ≤ av12) && decide (41 ≤ av21) && okP1 && okP2 && okNorm
  let cnt :=
    cf1 +ᶜ cf2 +ᶜ cf3 +ᶜ cf4 +ᶜ (⟨0, 0, 1⟩ : Counts) +ᶜ cf5 +ᶜ
    cSpB +ᶜ (addGidneyCnt 10 10 false true +ᶜ addGidneyCnt 0 12 true true) +ᶜ unbuildSPosV2Cnt +ᶜ
    addGidneyCnt 1 11 false false +ᶜ
    addGidneyCnt 33 34 false true +ᶜ addGidneyCnt 33 33 false true +ᶜ subGidneyCnt 33 33 false true +ᶜ
    addGidneyCnt 33 33 false true +ᶜ addGidneyCnt 33 33 false true +ᶜ
    (⟨1, 0, 6⟩ : Counts) +ᶜ addGidneyOptCnt v33Mask 33 false true +ᶜ (⟨0, 1, 4⟩ : Counts) +ᶜ
    cP1 +ᶜ cP2 +ᶜ cNorm
  (ok, cnt, ⟨shf1, shf2, shf3, shf4, shf5, propBanks, kPbSh, propPos, shNorm⟩, av44)

def toom4FoldRevCnt (sh : FoldShape) (av : Nat) : Bool × Counts × Nat :=
  let (okNormR, cNormR, av5) := fusedBhiNormRevCnt sh.normSt av
  let (okPropR, cPropR, av9) := foldPropRevCnt sh.propPos sh.kPropBanks.reverse av5
  let av19 := av9 + 7
  let av23 := av19 + 1
  let (okSpB, cSpB, av24) := buildSPosV2Cnt av23
  let av27 := av24 + 2 + 33
  let (okf5R, cf5R, av28) := addKBCRevCnt 256 256 sh.kf5 false true av27
  let (okf4R, cf4R, av30) := addKBCRevCnt 252 252 sh.kf4 false true (3 + (av28 + 1))
  let (okf3R, cf3R, av32) := subKBCRevCnt 250 250 sh.kf3 false true (av30 + 1)
  let (okf2R, cf2R, av34) := addKBCRevCnt 246 246 sh.kf2 false true (av32 + 1)
  let (okf1R, cf1R, av36) := addKBCRevCnt 224 224 sh.kf1 false true (av34 + 1)
  let ok :=
    okNormR && okPropR && decide (34 ≤ av9) && okSpB && decide (11 ≤ av24) &&
    okf5R && okf4R && okf3R && okf2R && okf1R
  let cnt :=
    cNormR +ᶜ cPropR +ᶜ
    (⟨1, 0, 4⟩ : Counts) +ᶜ subGidneyOptCnt v33Mask 33 false true +ᶜ (⟨0, 1, 6⟩ : Counts) +ᶜ
    subGidneyCnt 33 33 false true +ᶜ subGidneyCnt 33 33 false true +ᶜ addGidneyCnt 33 33 false true +ᶜ
    subGidneyCnt 33 33 false true +ᶜ subGidneyCnt 33 34 false true +ᶜ
    subGidneyCnt 1 11 false false +ᶜ
    cSpB +ᶜ (subGidneyCnt 0 12 true true +ᶜ subGidneyCnt 10 10 false true) +ᶜ unbuildSPosV2Cnt +ᶜ
    cf5R +ᶜ (⟨0, 0, 1⟩ : Counts) +ᶜ cf4R +ᶜ cf3R +ᶜ cf2R +ᶜ cf1R
  (ok, cnt, av36 + 1)

def buildToom4CoreCnt (av : Nat) (propBanks : Nat := 5) (keepBlocks : Bool := true) :
    Bool × Counts × Nat :=
  let (okLM, cLM, av1) := toom4LeavesMakeCnt av
  let (okIF, cIF, shIF, av2) := toom4InterpFwdCnt av1
  let (okCF, cCF, shCF, av3) := toom4CascadeFwdCnt av2
  let (okFF, cFF, shFF, av4) := toom4FoldFwdCnt propBanks keepBlocks av3
  let (okQp, cQp, _) := qprogTqCtrlCnt av4
  let (okFR, cFR, av6) := toom4FoldRevCnt shFF av4
  let (okCR, cCR, av7) := toom4CascadeRevCnt shCF av6
  let (okIR, cIR, av8) := toom4InterpRevCnt shIF av7
  let (okLC, cLC, av9) := toom4LeavesClearCnt av8
  let ok := okLM && okIF && okCF && okFF && okQp && okFR && okCR && okIR && okLC
  let cnt := cLM +ᶜ cIF +ᶜ cCF +ᶜ cFF +ᶜ cQp +ᶜ cFR +ᶜ cCR +ᶜ cIR +ᶜ cLC
  (ok, cnt, av9)

/-! ## Proofs for `toom4FoldFwd`, `toom4FoldRev`, and `buildToom4Core` -/

section Proofs

attribute [local irreducible]
  addKBC addKBCRev subKBC subKBCRev addGidney subGidney notReg
  buildSPosV2 unbuildSPosV2_0T buildU unbuildU carryOut3Bit propKbcLoop propKbcRevLoop
  dec1Kbank addFlagConstK subFlagConstK carryOutFlagConstK fusedBhiNormFwd fusedBhiNormRev
  qprogTqCtrl toom4LeavesMake toom4LeavesClear toom4InterpFwd toom4InterpRev
  toom4CascadeFwd toom4CascadeRev
  addKBCCnt addKBCRevCnt subKBCCnt subKBCRevCnt addGidneyCnt subGidneyCnt
  buildSPosV2Cnt unbuildSPosV2Cnt buildUCnt unbuildUCnt propKbcLoopCnt propKbcRevLoopCnt
  dec1KbankCnt addFlagConstKCnt subFlagConstKCnt carryOutFlagConstKCnt
  fusedBhiNormFwdCnt fusedBhiNormRevCnt qprogTqCtrlCnt
  toom4LeavesMakeCnt toom4LeavesClearCnt toom4InterpFwdCnt toom4InterpRevCnt
  toom4CascadeFwdCnt toom4CascadeRevCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount T4Challenge.gateSlots

private theorem foldProp2_stat {U : List Wire} (Wlo : List Wire) (propPos : Nat)
    (hposLe : propPos ≤ 256) (curPropC bHi : Wire) (p34 : Pool)
    (hctx : CtxOK U (Wlo ++ [curPropC, bHi] ++ p34)) (hW : Wlo.length = 256)
    (hok : (foldProp2Cnt propPos p34.length).1 = true) :
    let r := if propPos < 256 then
        let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
        (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
      else ([], p34)
    ProgStat U r.1 (foldProp2Cnt propPos p34.length).2.1 ∧
    r.2.length = (foldProp2Cnt propPos p34.length).2.2 ∧
    ∀ w, r.2.count w = p34.count w := by
  unfold foldProp2Cnt at hok ⊢
  by_cases hlt : propPos < 256
  · simp (config := { etaStruct := .none }) only [hlt, ↓reduceIte] at hok ⊢
    obtain ⟨_r, hs⟩ : ∃ z, dec1KbankCnt (256 - propPos) true p34.length = z := ⟨_, rfl⟩; rw [hs] at hok ⊢; rcases _r with ⟨okD, cD, avD⟩
    dsimp (config := { etaStruct := .none }) only at hok ⊢
    have hS : (slice Wlo propPos 256).length = 256 - propPos := slice_length_of_le Wlo propPos 256 (by clear * - hW; omega)
    have hD := dec1Kbank_stat (slice Wlo propPos 256) curPropC (some bHi) p34
      (hctx.of_count_le fun w => by
        have hz1 := count_slice_le Wlo propPos 256 w
        simp only [optL, List.count_append, List.count_cons, List.count_nil]; clear * - hz1; omega)
      (by rw [hS, Option.isSome_some, hs]; exact hok)
    rcases he : dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34 with ⟨pd, p34a⟩
    rw [he, hS, Option.isSome_some, hs] at hD; dsimp (config := { etaStruct := .none }) only at hD ⊢
    have hN := notReg_stat (slice Wlo propPos 256) (fun w hw => hctx.sub w (by
      simp [List.mem_of_mem_drop (List.mem_of_mem_take hw)]))
    rw [hS] at hN
    exact ⟨hN ++ˢ hD.1 ++ˢ hN, hD.2.1, hD.2.2⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨ProgStat.nil U, trivial, fun _ => trivial⟩

private theorem foldPropRev_stat {U : List Wire} (Wlo : List Wire)
    (bHi curPropC u66 : Wire) (propPos : Nat) (kPropBanks : List PropBank) (p5 : Pool)
    (hctx : CtxOK U (Wlo ++ [bHi, u66] ++ propBankWires kPropBanks ++ p5))
    (hW : Wlo.length = 256) (hPosLe : propPos ≤ 256)
    (hPbRevInv : PropBankRevInv [u66, bHi] kPropBanks.reverse)
    (hCurLe : ∀ w, [curPropC].count w ≤ ([u66] ++ propBankWires kPropBanks).count w)
    (hok : (foldPropRevCnt propPos (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse p5.length).1 = true) :
    let (pDec, p8a) :=
      if propPos < 256 then dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5
      else ([], p5)
    let (pBkR, p8b) := propKbcRevLoop Wlo kPropBanks.reverse p8a
    ProgStat U (pDec ++ pBkR) (foldPropRevCnt propPos (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse p5.length).2.1 ∧
    p8b.length = (foldPropRevCnt propPos (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse p5.length).2.2 ∧
    ∀ w, p8b.count w = (propBankWires kPropBanks).count w + p5.count w := by
  unfold foldPropRevCnt at hok ⊢
  obtain ⟨_r, hsDec⟩ : ∃ z, (if propPos < 256 then dec1KbankCnt (256 - propPos) true p5.length
    else (true, Counts.zero, p5.length)) = z := ⟨_, rfl⟩; rw [hsDec] at hok ⊢; rcases _r with ⟨okDec, cDec, av8a⟩
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsBkR⟩ : ∃ z, propKbcRevLoopCnt
    (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse av8a = z := ⟨_, rfl⟩; rw [hsBkR] at hok ⊢; rcases _r with ⟨okBkR, cBkR, avBkR⟩
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨okDec, okBkR⟩ := hok
  have hDec : ProgStat U (if propPos < 256 then dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5 else ([], p5)).1 cDec ∧
      (if propPos < 256 then dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5 else ([], p5)).2.length = av8a ∧
      ∀ w, (if propPos < 256 then dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5 else ([], p5)).2.count w = p5.count w := by
    by_cases hlt : propPos < 256
    · simp only [hlt, ↓reduceIte] at hsDec ⊢
      have hS : (slice Wlo propPos 256).length = 256 - propPos := slice_length_of_le Wlo propPos 256 (by clear * - hW; omega)
      have hD := dec1Kbank_stat (slice Wlo propPos 256) curPropC (some bHi) p5
        (hctx.of_count_le fun w => by
          have hz29 := hCurLe w; have hz30 := count_slice_le Wlo propPos 256 w
          simp only [optL, List.count_append, List.count_cons, List.count_nil] at *; clear * - hz29 hz30; omega)
        (by rw [hS, Option.isSome_some, hsDec]; exact okDec)
      rw [hS, Option.isSome_some, hsDec] at hD; exact hD
    · simp only [hlt, ↓reduceIte] at hsDec ⊢
      cases hsDec
      exact ⟨ProgStat.nil U, rfl, fun _ => trivial⟩
  rcases he1 : (if propPos < 256 then dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5 else ([], p5)) with ⟨pDec, p8a⟩
  rw [he1] at hDec; dsimp (config := { etaStruct := .none }) only at hDec ⊢
  have hmap : kPropBanks.reverse.map (fun b => (b.pos, b.bsz, b.isKept)) =
      (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse := List.map_reverse
  have hBkR := propKbcRevLoop_stat Wlo [u66, bHi] kPropBanks.reverse p8a
    (hctx.of_count_le fun w => by
      have hz31 := hDec.2.2 w; have hz32 := propBankWires_reverse_count kPropBanks w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; clear * - hz31 hz32; omega)
    hW hPbRevInv (by rw [hmap, hDec.2.1, hsBkR]; exact okBkR)
  rcases he2 : propKbcRevLoop Wlo kPropBanks.reverse p8a with ⟨pBkR, p8b⟩
  rw [he2, hmap, hDec.2.1, hsBkR] at hBkR; dsimp (config := { etaStruct := .none }) only at hBkR ⊢
  refine ⟨hDec.1 ++ˢ hBkR.1, hBkR.2.1, fun w => ?_⟩
  rw [hBkR.2.2 w, hDec.2.2 w, propBankWires_reverse_count kPropBanks w]

attribute [local irreducible]
  addGidneyOpt subGidneyOpt addGidneyOptCnt subGidneyOptCnt
  alloc alloc1 alloc2 alloc3 alloc5 release release1
  foldProp2Cnt foldPropRevCnt
private def FoldFwdPost (U : List Wire) (I : InterpRegs) (C : CascadeState) (pool : Pool)
    (res : Program × FoldState × Pool) (sh : Bool × Counts × FoldShape × Nat) : Prop :=
  ProgStat U res.1 sh.2.1 ∧
  foldStateShape res.2.1 = sh.2.2.1 ∧
  res.2.2.length = sh.2.2.2 ∧
  FoldInv I C res.2.1 ∧
  ∀ w, (foldStateWires res.2.1).count w + res.2.2.count w = pool.count w

private def FoldRevPost (U : List Wire) (F : FoldState) (pool : Pool)
    (res : Program × Pool) (sh : Bool × Counts × Nat) : Prop :=
  ProgStat U res.1 sh.2.1 ∧
  res.2.length = sh.2.2 ∧
  ∀ w, res.2.count w = (foldStateWires F).count w + pool.count w

private def CorePartsPost (U : List Wire) (pool : Pool)
    (pts : Toom4CoreParts) (sh : Bool × Counts × Nat) : Prop :=
  ProgStat U (pts.leavesMakeFull ++ pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
    pts.foldRev ++ pts.cascadeRev ++ pts.interpRev ++ pts.leavesClearFull) sh.2.1 ∧
  pts.finalPool.length = sh.2.2 ∧
  ∀ w, pts.finalPool.count w = pool.count w

private theorem count_cons2_split (a b : Wire) (l : List Wire) (w : Wire) :
    (a :: b :: l).count w = [a].count w + (b :: l).count w := by
  rw [show a :: b :: l = [a] ++ (b :: l) from rfl, List.count_append]

private theorem propKbcLoop_pos_le (Wlo : List Wire) :
    ∀ (n pos : Nat) (c bHi : Wire) (p : Pool), pos ≤ 256 →
      (propKbcLoop n Wlo pos c bHi p).2.2.1 ≤ 256 := by
  intro n; induction n with
  | zero => intro pos _ _ _ hp; unfold propKbcLoop; exact hp
  | succ m ih =>
    intro pos c bHi p hp
    unfold propKbcLoop; dsimp only
    split
    · exact Nat.le_refl _
    · exact ih _ _ _ _ (by omega)

theorem toom4FoldFwd_stat
    {U : List Wire} (I : InterpRegs) (C : CascadeState)
    (propBanks : Nat) (keepBlocks : Bool) (pool : Pool)
    (hctx : CtxOK U (interpRegsWires I ++ cascadeStateWires C ++ pool))
    (hI : InterpRegsLen I) (hC : CascadeInv I C)
    (hok : (toom4FoldFwdCnt propBanks keepBlocks pool.length).1 = true) :
    ProgStat U (toom4FoldFwd I C propBanks keepBlocks pool).1
      (toom4FoldFwdCnt propBanks keepBlocks pool.length).2.1 ∧
    foldStateShape (toom4FoldFwd I C propBanks keepBlocks pool).2.1 =
      (toom4FoldFwdCnt propBanks keepBlocks pool.length).2.2.1 ∧
    (toom4FoldFwd I C propBanks keepBlocks pool).2.2.length =
      (toom4FoldFwdCnt propBanks keepBlocks pool.length).2.2.2 ∧
    FoldInv I C (toom4FoldFwd I C propBanks keepBlocks pool).2.1 ∧
    ∀ w, (foldStateWires (toom4FoldFwd I C propBanks keepBlocks pool).2.1).count w +
      (toom4FoldFwd I C propBanks keepBlocks pool).2.2.count w = pool.count w := by
  change FoldFwdPost U I C pool (toom4FoldFwd I C propBanks keepBlocks pool)
    (toom4FoldFwdCnt propBanks keepBlocks pool.length)
  unfold toom4FoldFwdCnt at hok ⊢
  obtain ⟨_r, hsf1⟩ : ∃ z, addKBCCnt 224 224 false true (pool.length - 1) = z := ⟨_, rfl⟩; rw [hsf1] at hok ⊢; rcases _r with ⟨okf1, cf1, shf1, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf2⟩ : ∃ z, addKBCCnt 246 246 false true (av2 - 1) = z := ⟨_, rfl⟩; rw [hsf2] at hok ⊢; rcases _r with ⟨okf2, cf2, shf2, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf3⟩ : ∃ z, subKBCCnt 250 250 false true (av4 - 1) = z := ⟨_, rfl⟩; rw [hsf3] at hok ⊢; rcases _r with ⟨okf3, cf3, shf3, av6⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf4⟩ : ∃ z, addKBCCnt 252 252 false true (av6 - 1) = z := ⟨_, rfl⟩; rw [hsf4] at hok ⊢; rcases _r with ⟨okf4, cf4, shf4, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf5⟩ : ∃ z, addKBCCnt 256 256 false true (av8 - 3 - 1) = z := ⟨_, rfl⟩; rw [hsf5] at hok ⊢; rcases _r with ⟨okf5, cf5, shf5, av11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsSpB⟩ : ∃ z, buildSPosV2Cnt av11 = z := ⟨_, rfl⟩; rw [hsSpB] at hok ⊢; rcases _r with ⟨okSpB, cSpB, av12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsP1⟩ : ∃ z, propKbcLoopCnt propBanks 66 (av12 - 2 + 33 - 1 - 7) = z := ⟨_, rfl⟩; rw [hsP1] at hok ⊢; rcases _r with ⟨okP1, cP1, kPbSh, propPosS, av34⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsP2⟩ : ∃ z, foldProp2Cnt propPosS av34 = z := ⟨_, rfl⟩; rw [hsP2] at hok ⊢; rcases _r with ⟨okP2, cP2, av35⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsNorm⟩ : ∃ z, fusedBhiNormFwdCnt av35 = z := ⟨_, rfl⟩; rw [hsNorm] at hok ⊢; rcases _r with ⟨okNorm, cNorm, shNorm, av44⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, okf1⟩, ok3⟩, okf2⟩, ok5⟩, okf3⟩, ok7⟩, okf4⟩,
    ok9⟩, ok10⟩, okf5⟩, okSpB⟩, ok12⟩, ok21⟩, okP1⟩, okP2⟩, okNorm⟩ := hok
  generalize hav16 : av12 - 2 + 33 = av16 at hsP1 ok21
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hc6_l : C.c6.length = 128 := by rw [hC]; simp [hr6_l]
  unfold toom4FoldFwd
  dsimp (config := { etaStruct := .none }) only
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  have hWhi_l : Whi.length = 253 := by
    dsimp only [Whi]; simp only [List.length_append, List.length_singleton]
    rw [slice_length_of_le I.r0Hi 0 61 (by clear * - hr0_l; omega), slice_length_of_le I.c1Hi 0 63 (by clear * - hc1_l; omega),
        slice_length_of_le I.c2 0 64 (by clear * - hc2_l; omega), slice_length_of_le I.c3 0 64 (by clear * - hc3_l; omega)]
  have hH_l : H.length = 256 := by
    dsimp only [H]; simp only [List.length_append, List.length_singleton]
    rw [slice_length_of_le I.c4 0 64 (by clear * - hc4_l; omega), slice_length_of_le I.c5Hi 0 63 (by clear * - hc5_l; omega),
        slice_length_of_le C.c6 0 128 (by clear * - hc6_l; omega)]
  have hWH_le : ∀ w, Whi.count w + H.count w ≤ (interpRegsWires I ++ cascadeStateWires C).count w := fun w => by
    have hr0 := count_drop_headD_split (l := I.r0Hi) (k := 61) (by clear * - hr0_l; omega) w
    have hc4 := count_drop_headD_split (l := I.c4) (k := 64) (by clear * - hc4_l; omega) w
    have hs1 := count_slice_le I.c1Hi 0 63 w; have hs2 := count_slice_le I.c2 0 64 w
    have hs3 := count_slice_le I.c3 0 64 w; have hs5 := count_slice_le I.c5Hi 0 63 w
    have hs6 := count_slice_le C.c6 0 128 w
    have hc6c : C.c6.count w = [C.c6_0].count w + [C.c6_1].count w + I.r6Hi.count w := by
      rw [hC]; simp only [List.count_cons, List.count_nil]; clear * -; omega
    have h0eq : slice I.r0Hi 0 61 = I.r0Hi.take 61 := by simp [slice]
    have h4eq : slice I.c4 0 64 = I.c4.take 64 := by simp [slice]
    dsimp only [Whi, H]; rw [h0eq, h4eq]
    simp only [interpRegsWires, cascadeStateWires, List.count_append, List.count_cons, List.count_nil] at *
    clear * - hc4 hc6c hr0 hs1 hs2 hs3 hs5 hs6; omega
  have hctxWH : CtxOK U (Whi ++ H ++ pool) :=
    hctx.of_count_le fun w => by have hz := hWH_le w; simp only [List.count_append] at *; clear * - hz; omega
  clear_value Whi H
  -- Step F1: pf1..pf5
  have ha := alloc1_spec pool (of_decide_eq_true ok1)
  rcases he : alloc1 pool with ⟨b1, p1⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH1 : (slice H 0 224).length = 224 := slice_length_of_le H 0 224 (by clear * - hH_l; omega)
  have hW1 : (slice Whi 29 253).length = 224 := slice_length_of_le Whi 29 253 (by clear * - hWhi_l; omega)
  have hf1 := addKBC_stat (slice H 0 224) (slice Whi 29 253) none (some b1) p1
    (hctxWH.of_count_le fun w => by
      have hz1 := count_slice_le H 0 224 w; have hz2 := count_slice_le Whi 29 253 w; have hz3 := ha.2 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3; omega)
    (by rw [hH1, hW1, Option.isSome_none, Option.isSome_some, ha.1, hsf1]; exact okf1)
  rcases he : addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p1 with ⟨pf1, kf1, p2⟩
  rw [he, hH1, hW1, Option.isSome_none, Option.isSome_some, ha.1, hsf1] at hf1; dsimp (config := { etaStruct := .none }) only at hf1 ⊢; clear he
  have hp2_c : ∀ w, [b1].count w + (kf1.map BankEntry.kc).count w + p2.count w = pool.count w := fun w => by
    have hz1 := ha.2 w; have hz2 := hf1.2.2.2 w; clear * - hz1 hz2; omega
  obtain ⟨hPf1, hSf1, hp2_l, _⟩ := hf1; clear ha hH1 hW1 hsf1
  -- pf2
  have ha := alloc1_spec p2 (by rw [hp2_l]; exact of_decide_eq_true ok3)
  rcases he : alloc1 p2 with ⟨b2, p3⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH2 : (slice H 0 246).length = 246 := slice_length_of_le H 0 246 (by clear * - hH_l; omega)
  have hW2 : (slice Whi 7 253).length = 246 := slice_length_of_le Whi 7 253 (by clear * - hWhi_l; omega)
  have hf2 := addKBC_stat (slice H 0 246) (slice Whi 7 253) none (some b2) p3
    (hctxWH.of_count_le fun w => by
      have hz1 := count_slice_le H 0 246 w; have hz2 := count_slice_le Whi 7 253 w; have hz3 := hp2_c w; have hz4 := ha.2 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hH2, hW2, Option.isSome_none, Option.isSome_some, ha.1, hp2_l, hsf2]; exact okf2)
  rcases he : addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p3 with ⟨pf2, kf2, p4⟩
  rw [he, hH2, hW2, Option.isSome_none, Option.isSome_some, ha.1, hp2_l, hsf2] at hf2; dsimp (config := { etaStruct := .none }) only at hf2 ⊢; clear he
  have hp4_c : ∀ w, [b1].count w + [b2].count w + (kf1.map BankEntry.kc).count w + (kf2.map BankEntry.kc).count w + p4.count w = pool.count w := fun w => by
    have hz1 := hp2_c w; have hz2 := ha.2 w; have hz3 := hf2.2.2.2 w; clear * - hz1 hz2 hz3; omega
  obtain ⟨hPf2, hSf2, hp4_l, _⟩ := hf2; clear ha hH2 hW2 hp2_c hp2_l hsf2
  -- pf3
  have ha := alloc1_spec p4 (by rw [hp4_l]; exact of_decide_eq_true ok5)
  rcases he : alloc1 p4 with ⟨b3, p5⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH3 : (slice H 0 250).length = 250 := slice_length_of_le H 0 250 (by clear * - hH_l; omega)
  have hW3 : (slice Whi 3 253).length = 250 := slice_length_of_le Whi 3 253 (by clear * - hWhi_l; omega)
  have hf3 := subKBC_stat (slice H 0 250) (slice Whi 3 253) none (some b3) p5
    (hctxWH.of_count_le fun w => by
      have hz1 := count_slice_le H 0 250 w; have hz2 := count_slice_le Whi 3 253 w; have hz3 := hp4_c w; have hz4 := ha.2 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hH3, hW3, Option.isSome_none, Option.isSome_some, ha.1, hp4_l, hsf3]; exact okf3)
  rcases he : subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p5 with ⟨pf3, kf3, p6⟩
  rw [he, hH3, hW3, Option.isSome_none, Option.isSome_some, ha.1, hp4_l, hsf3] at hf3; dsimp (config := { etaStruct := .none }) only at hf3 ⊢; clear he
  have hp6_c : ∀ w, [b1].count w + [b2].count w + [b3].count w +
      (kf1.map BankEntry.kc).count w + (kf2.map BankEntry.kc).count w + (kf3.map BankEntry.kc).count w + p6.count w = pool.count w := fun w => by
    have hz1 := hp4_c w; have hz2 := ha.2 w; have hz3 := hf3.2.2.2 w; clear * - hz1 hz2 hz3; omega
  obtain ⟨hPf3, hSf3, hp6_l, _⟩ := hf3; clear ha hH3 hW3 hp4_c hp4_l hsf3
  -- pf4
  have ha := alloc1_spec p6 (by rw [hp6_l]; exact of_decide_eq_true ok7)
  rcases he : alloc1 p6 with ⟨b4, p7⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH4 : (slice H 0 252).length = 252 := slice_length_of_le H 0 252 (by clear * - hH_l; omega)
  have hW4 : (slice Whi 1 253).length = 252 := slice_length_of_le Whi 1 253 (by clear * - hWhi_l; omega)
  have hf4 := addKBC_stat (slice H 0 252) (slice Whi 1 253) none (some b4) p7
    (hctxWH.of_count_le fun w => by
      have hz1 := count_slice_le H 0 252 w; have hz2 := count_slice_le Whi 1 253 w; have hz3 := hp6_c w; have hz4 := ha.2 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hH4, hW4, Option.isSome_none, Option.isSome_some, ha.1, hp6_l, hsf4]; exact okf4)
  rcases he : addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p7 with ⟨pf4, kf4, p8⟩
  rw [he, hH4, hW4, Option.isSome_none, Option.isSome_some, ha.1, hp6_l, hsf4] at hf4; dsimp (config := { etaStruct := .none }) only at hf4 ⊢; clear he
  have hp8_c : ∀ w, [b1].count w + [b2].count w + [b3].count w + [b4].count w +
      (kf1.map BankEntry.kc).count w + (kf2.map BankEntry.kc).count w +
      (kf3.map BankEntry.kc).count w + (kf4.map BankEntry.kc).count w + p8.count w = pool.count w := fun w => by
    have hz1 := hp6_c w; have hz2 := ha.2 w; have hz3 := hf4.2.2.2 w; clear * - hz1 hz2 hz3; omega
  obtain ⟨hPf4, hSf4, hp8_l, _⟩ := hf4; clear ha hH4 hW4 hp6_c hp6_l hsf4
  -- w0, w1l, w2l, Wlo, b5, pf5
  have ha3 := alloc3_spec p8 (by rw [hp8_l]; exact of_decide_eq_true ok9)
  rcases he : alloc3 p8 with ⟨w0, w1l, w2l, p9⟩; rw [he] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear he
  set Wlo := w0 :: w1l :: w2l :: Whi
  have hWlo_eq : Wlo = w0 :: w1l :: w2l :: Whi := rfl
  have hWlo_l : Wlo.length = 256 := by simp [Wlo, hWhi_l]
  have hWlo_c : ∀ w, Wlo.count w = [w0].count w + [w1l].count w + [w2l].count w + Whi.count w := fun w => by
    simp only [Wlo, List.count_cons, List.count_nil]; clear * -; omega
  clear_value Wlo
  have hXw0 := ProgStat.X (a := w0) (hctxWH.mem_of_count_le fun w => by
    have hz1 := hp8_c w; have hz2 := ha3.2 w; simp only [List.count_append]; clear * - hz1 hz2; omega)
  have ha5 := alloc1_spec p9 (by rw [ha3.1, hp8_l]; exact of_decide_eq_true ok10)
  rcases he : alloc1 p9 with ⟨b5, p10⟩; rw [he] at ha5; dsimp (config := { etaStruct := .none }) only at ha5 ⊢; clear he
  have hH5 : (slice H 0 256).length = 256 := slice_length_of_le H 0 256 (by clear * - hH_l; omega)
  have hW5 : (slice Wlo 0 256).length = 256 := slice_length_of_le Wlo 0 256 (by clear * - hWlo_l; omega)
  have hf5 := addKBC_stat (slice H 0 256) (slice Wlo 0 256) none (some b5) p10
    (hctxWH.of_count_le fun w => by
      have hz1 := count_slice_le H 0 256 w; have hz2 := count_slice_le Wlo 0 256 w
      have hz3 := hWlo_c w; have hz4 := hp8_c w; have hz5 := ha3.2 w; have hz6 := ha5.2 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hH5, hW5, Option.isSome_none, Option.isSome_some, ha5.1, ha3.1, hp8_l, hsf5]; exact okf5)
  rcases he : addKBC (slice H 0 256) (slice Wlo 0 256) none (some b5) p10 with ⟨pf5, kf5, p11⟩
  rw [he, hH5, hW5, Option.isSome_none, Option.isSome_some, ha5.1, ha3.1, hp8_l, hsf5] at hf5; dsimp (config := { etaStruct := .none }) only at hf5 ⊢; clear he
  let kwF := fun w =>
    [w0].count w + [w1l].count w + [w2l].count w +
    [b1].count w + [b2].count w + [b3].count w + [b4].count w + [b5].count w +
    (kf1.map BankEntry.kc).count w + (kf2.map BankEntry.kc).count w +
    (kf3.map BankEntry.kc).count w + (kf4.map BankEntry.kc).count w +
    (kf5.map BankEntry.kc).count w
  have hp11_c : ∀ w, kwF w + p11.count w = pool.count w := fun w => by
    dsimp only [kwF]
    have hz1 := hp8_c w; have hz2 := ha3.2 w; have hz3 := ha5.2 w; have hz4 := hf5.2.2.2 w; clear * - hz1 hz2 hz3 hz4; omega
  obtain ⟨hPf5, hSf5, hp11_l, _⟩ := hf5; clear ha3 ha5 hH5 hW5 hp8_c hp8_l hsf5
  -- Step F2 v2
  have hSpB := buildSPosV2_stat H b1 b2 b3 b4 b5 p11
    (hctxWH.of_count_le fun w => by
      have hz := hp11_c w; dsimp only [kwF] at hz
      simp only [List.count_append, List.count_cons, List.count_nil] at *; clear * - hz; omega)
    hH_l (by rw [hp11_l, hsSpB]; exact okSpB)
  rcases he : buildSPosV2 H b1 b2 b3 b4 b5 p11 with ⟨pSpB, stSp, p12⟩
  rw [he, hp11_l, hsSpB] at hSpB; dsimp (config := { etaStruct := .none }) only at hSpB ⊢; clear he
  obtain ⟨hPSpB, hStU, hStV, hStW, hStSp, hp12_l, hp12_c0⟩ := hSpB; clear hsSpB
  have hav12_13 : 13 ≤ av12 := of_decide_eq_true ok12
  have ha13 := alloc1_spec p12 (by rw [hp12_l]; clear * - hav12_13; omega)
  rcases he : alloc1 p12 with ⟨c22p, p13⟩; rw [he] at ha13; dsimp (config := { etaStruct := .none }) only at ha13 ⊢; clear he
  have ha13a := alloc1_spec p13 (by rw [ha13.1, hp12_l]; clear * - hav12_13; omega)
  rcases he : alloc1 p13 with ⟨kF2, p13a⟩; rw [he] at ha13a; dsimp (config := { etaStruct := .none }) only at ha13a ⊢; clear he
  have ha13b := alloc_spec 9 p13a (by rw [ha13a.1, ha13.1, hp12_l]; clear * - hav12_13; omega)
  rcases he : alloc 9 p13a with ⟨cs9a, p13b⟩; rw [he] at ha13b; dsimp (config := { etaStruct := .none }) only at ha13b ⊢; clear he
  have hH224 : (slice H 224 234).length = 10 := slice_length_of_le H 224 234 (by clear * - hH_l; omega)
  have hH234 : (slice H 234 246).length = 12 := slice_length_of_le H 234 246 (by clear * - hH_l; omega)
  have hHsplit : ∀ w, (slice H 224 234).count w + (slice H 234 246).count w ≤ H.count w := fun w => by
    have h1 := count_slice_eq_split H 224 234 246 (by omega) (by omega) w
    have h2 := count_slice_le H 224 246 w; clear * - h1 h2; omega
  have hspc : ∀ w, stSp.sp.count w ≤ (sPosV2StWires stSp).count w := fun w => by
    simp only [sPosV2StWires, List.count_append]; clear * -; omega
  have hAddLo := addGidney_stat stSp.sp (slice H 224 234) cs9a none (some kF2)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp11_c w; have hz2 := hp12_c0 w; have hz3 := ha13.2 w; have hz4 := ha13a.2 w; have hz5 := ha13b.2.2 w
      have hz6 := hHsplit w; have hz7 := hspc w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil] at *; clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7; omega)
    (by rw [hH224, ha13b.1])
  rw [hStSp, hH224, Option.isSome_none, Option.isSome_some] at hAddLo
  have hr := release_spec cs9a p13b
  obtain ⟨p13c, he⟩ : ∃ z, release cs9a p13b = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp13c_l : p13c.length = av12 - 2 := by rw [hr.1, ha13b.1, ha13b.2.1, ha13a.1, ha13.1, hp12_l]; clear * - hav12_13; omega
  have hp13c_c : ∀ w, p13c.count w = p13a.count w := fun w => by rw [hr.2 w, ha13b.2.2 w]
  clear hr ha13b
  have ha14 := alloc_spec 11 p13c (by rw [hp13c_l]; clear * - hav12_13; omega)
  rcases he : alloc 11 p13c with ⟨cs11a, p14⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hAddHi := addGidney_stat [] (slice H 234 246) cs11a (some kF2) (some c22p)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp11_c w; have hz2 := hp12_c0 w; have hz3 := ha13.2 w; have hz4 := ha13a.2 w; have hz5 := ha14.2.2 w
      have hz6 := hHsplit w; have hz7 := hp13c_c w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil, List.nil_append] at *; clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7; omega)
    (by rw [hH234, ha14.1])
  rw [List.length_nil, hH234, Option.isSome_some] at hAddHi
  have hr15 := release_spec cs11a p14
  obtain ⟨p15, he⟩ : ∃ z, release cs11a p14 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have hp15_l : p15.length = av12 - 2 := by rw [hr15.1, ha14.1, ha14.2.1, hp13c_l]; clear * - hav12_13; omega
  have hp15_c : ∀ w, [c22p].count w + [kF2].count w + p15.count w = p12.count w := fun w => by
    have hz1 := ha13.2 w; have hz2 := ha13a.2 w; have hz3 := ha14.2.2 w; have hz4 := hr15.2 w; have hz5 := hp13c_c w
    clear * - hz1 hz2 hz3 hz4 hz5; omega
  clear ha13 ha13a ha14 hr15 hH224 hH234 hHsplit hspc hp13c_c hp13c_l
  have hSpU := unbuildSPosV2_stat H b1 b2 b3 b4 b5 stSp p15
    (hctxWH.of_count_le fun w => by
      have hz1 := hp11_c w; have hz2 := hp12_c0 w; have hz3 := hp15_c w; dsimp only [kwF] at hz1
      simp only [List.count_append, List.count_cons, List.count_nil] at *; clear * - hz1 hz2 hz3; omega)
    hH_l hStU hStV hStW hStSp
  rcases he : unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p15 with ⟨pSpU, p16⟩
  rw [he, hp15_l] at hSpU; dsimp (config := { etaStruct := .none }) only at hSpU ⊢; clear he
  obtain ⟨hPSpU, hp16_l, hp16_c0⟩ := hSpU
  rw [hav16] at hp16_l
  have hp16_c : ∀ w, kwF w + [c22p].count w + [kF2].count w + p16.count w = pool.count w := fun w => by
    have hz1 := hp11_c w; have hz2 := hp12_c0 w; have hz3 := hp15_c w; have hz4 := hp16_c0 w; clear * - hz1 hz2 hz3 hz4; omega
  clear hp12_c0 hp15_c hp16_c0 hp12_l hp15_l hStU hStV hStW hStSp
  have hav16_42 : 42 ≤ av16 := by have := of_decide_eq_true ok21; clear * - this; omega
  have ha17 := alloc1_spec p16 (by rw [hp16_l]; clear * - hav16_42; omega)
  rcases he : alloc1 p16 with ⟨q32, p17⟩; rw [he] at ha17; dsimp (config := { etaStruct := .none }) only at ha17 ⊢; clear he
  set Q := slice H 224 256 ++ [q32]
  have hQ_eq : Q = slice H 224 256 ++ [q32] := rfl
  have hQ_l : Q.length = 33 := by simp [Q, slice_length_of_le H 224 256 (by clear * - hH_l; omega)]
  have hQ_c : ∀ w, Q.count w ≤ H.count w + [q32].count w := fun w => by
    have h1 := count_slice_le H 224 256 w; simp only [Q, List.count_append]; clear * - h1; omega
  clear_value Q
  have hp17_l : p17.length = av16 - 1 := by rw [ha17.1, hp16_l]
  have ha18 := alloc_spec 10 p17 (by rw [hp17_l]; clear * - hav16_42; omega)
  rcases he : alloc 10 p17 with ⟨cs10, p18⟩; rw [he] at ha18; dsimp (config := { etaStruct := .none }) only at ha18 ⊢; clear he
  have hQ22 : (slice Q 22 33).length = 11 := slice_length_of_le Q 22 33 (by clear * - hQ_l; omega)
  have hQhi := addGidney_stat [c22p] (slice Q 22 33) cs10 none none
    (hctxWH.of_count_le fun w => by
      have hz1 := hp16_c w; have hz2 := ha17.2 w; have hz3 := ha18.2.2 w
      have hz4 := hQ_c w; have hz5 := count_slice_le Q 22 33 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (by rw [hQ22, ha18.1])
  rw [List.length_singleton, hQ22, Option.isSome_none] at hQhi
  have hr21 := release_spec cs10 p18
  obtain ⟨p21, he⟩ : ∃ z, release cs10 p18 = z := ⟨_, rfl⟩; rw [he] at hr21 ⊢; clear he
  have hp21_l : p21.length = av16 - 1 := by rw [hr21.1, ha18.1, ha18.2.1, hp17_l]; clear * - hav16_42; omega
  have hp21_c : ∀ w, kwF w + [c22p].count w + [kF2].count w + [q32].count w + p21.count w = pool.count w := fun w => by
    have hz1 := hp16_c w; have hz2 := ha17.2 w; have hz3 := ha18.2.2 w; have hz4 := hr21.2 w
    clear * - hz1 hz2 hz3 hz4; omega
  clear ha17 ha18 hr21 hp16_c hp16_l hp17_l hQ22
  -- Step F3a
  have hav21_41 : 41 ≤ av16 - 1 := of_decide_eq_true ok21
  have ha23 := alloc5_spec p21 (by rw [hp21_l]; clear * - hav21_41; omega)
  rcases he : alloc5 p21 with ⟨u1, u2, u3, u4, u5, p23⟩; rw [he] at ha23; dsimp (config := { etaStruct := .none }) only at ha23 ⊢; clear he
  have ha24 := alloc2_spec p23 (by rw [ha23.1, hp21_l]; clear * - hav21_41; omega)
  rcases he : alloc2 p23 with ⟨bHi, u66, p24⟩; rw [he] at ha24; dsimp (config := { etaStruct := .none }) only at ha24 ⊢; clear he
  have hp24_l : p24.length = av16 - 1 - 7 := by rw [ha24.1, ha23.1, hp21_l]; clear * - hav21_41; omega
  have ha25 := alloc_spec 33 p24 (by rw [hp24_l]; clear * - hav21_41; omega)
  rcases he : alloc 33 p24 with ⟨cs33, p25⟩; rw [he] at ha25; dsimp (config := { etaStruct := .none }) only at ha25 ⊢; clear he
  have ha26 := alloc1_spec p25 (by rw [ha25.2.1, hp24_l]; clear * - hav21_41; omega)
  rcases he : alloc1 p25 with ⟨neg, p26⟩; rw [he] at ha26; dsimp (config := { etaStruct := .none }) only at ha26 ⊢; clear he
  have hp26_c : ∀ w, kwF w + [c22p].count w + [kF2].count w + [q32].count w +
      [u1].count w + [u2].count w + [u3].count w + [u4].count w + [u5].count w +
      [bHi].count w + [u66].count w + cs33.count w + [neg].count w + p26.count w = pool.count w := fun w => by
    have hz1 := hp21_c w; have hz2 := ha23.2 w; have hz3 := ha24.2 w; have hz4 := ha25.2.2 w; have hz5 := ha26.2 w
    clear * - hz1 hz2 hz3 hz4 hz5; omega
  have hcs32_l : (cs33.take 32).length = 32 := by simp [ha25.1]
  have hS32_66 : (slice Wlo 32 66).length = 34 := slice_length_of_le Wlo 32 66 (by clear * - hWlo_l; omega)
  have hS10_43 : (slice Wlo 10 43).length = 33 := slice_length_of_le Wlo 10 43 (by clear * - hWlo_l; omega)
  have hS6_39  : (slice Wlo 6 39).length = 33 := slice_length_of_le Wlo 6 39 (by clear * - hWlo_l; omega)
  have hS4_37  : (slice Wlo 4 37).length = 33 := slice_length_of_le Wlo 4 37 (by clear * - hWlo_l; omega)
  have hS0_33  : (slice Wlo 0 33).length = 33 := slice_length_of_le Wlo 0 33 (by clear * - hWlo_l; omega)
  have hS33_66 : (slice Wlo 33 66).length = 33 := slice_length_of_le Wlo 33 66 (by clear * - hWlo_l; omega)
  have hPu1 := addGidney_stat Q (slice Wlo 32 66) cs33 none (some u1)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; have hz2 := hQ_c w; have hz3 := count_slice_le Wlo 32 66 w; have hz4 := hWlo_c w
      dsimp only [kwF] at hz1; simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4; omega)
    (by rw [hS32_66, ha25.1])
  rw [hQ_l, hS32_66, Option.isSome_none, Option.isSome_some] at hPu1
  have hPu2 := addGidney_stat Q (slice Wlo 10 43) (cs33.take 32) none (some u2)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; have hz2 := hQ_c w; have hz3 := count_slice_le Wlo 10 43 w; have hz4 := hWlo_c w
      have hz5 := count_take_le cs33 32 w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (by rw [hS10_43, hcs32_l])
  rw [hQ_l, hS10_43, Option.isSome_none, Option.isSome_some] at hPu2
  have hPu3 := subGidney_stat Q (slice Wlo 6 39) (cs33.take 32) none (some u3)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; have hz2 := hQ_c w; have hz3 := count_slice_le Wlo 6 39 w; have hz4 := hWlo_c w
      have hz5 := count_take_le cs33 32 w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (by rw [hS6_39, hcs32_l])
  rw [hQ_l, hS6_39, Option.isSome_none, Option.isSome_some] at hPu3
  have hPu4 := addGidney_stat Q (slice Wlo 4 37) (cs33.take 32) none (some u4)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; have hz2 := hQ_c w; have hz3 := count_slice_le Wlo 4 37 w; have hz4 := hWlo_c w
      have hz5 := count_take_le cs33 32 w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (by rw [hS4_37, hcs32_l])
  rw [hQ_l, hS4_37, Option.isSome_none, Option.isSome_some] at hPu4
  have hPu5 := addGidney_stat Q (slice Wlo 0 33) (cs33.take 32) none (some u5)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; have hz2 := hQ_c w; have hz3 := count_slice_le Wlo 0 33 w; have hz4 := hWlo_c w
      have hz5 := count_take_le cs33 32 w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (by rw [hS0_33, hcs32_l])
  rw [hQ_l, hS0_33, Option.isSome_none, Option.isSome_some] at hPu5
  have hctxU : CtxOK U [u1, u2, u3, u4, u5, u66, neg] :=
    hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; simp only [List.count_append, List.count_cons, List.count_nil] at hz1 ⊢; clear * - hz1; omega
  have hu1U := hctxU.sub u1 (by simp); have hu2U := hctxU.sub u2 (by simp)
  have hu3U := hctxU.sub u3 (by simp); have hu4U := hctxU.sub u4 (by simp)
  have hu5U := hctxU.sub u5 (by simp); have hu66U := hctxU.sub u66 (by simp); have hnegU := hctxU.sub neg (by simp)
  have h1_66 : u1 ≠ u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_3  : u2 ≠ u3  := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_n  : u2 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h3_n  : u3 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hn_66 : neg ≠ u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hPPre : ProgStat U [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2] ⟨1, 0, 6⟩ :=
    (ProgStat.CX hu1U hu66U h1_66 ++ˢ ProgStat.X hu2U ++ˢ ProgStat.CCX hu2U hu3U hnegU h2_3 h2_n h3_n ++ˢ
     ProgStat.X hu2U ++ˢ ProgStat.CX hnegU hu66U hn_66 ++ˢ ProgStat.CX hu3U hu2U h2_3.symm).of_eq rfl
  have hAddV := addGidneyOpt_stat (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) (cs33.take 32) none (some u66)
    (hctxWH.of_count_le fun w => by
      have hz1 := hp26_c w; have hz2 := count_slice_le Wlo 33 66 w; have hz3 := hWlo_c w
      have hz4 := count_take_le cs33 32 w; dsimp only [kwF] at hz1
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4; omega)
    (fun w hw => by
      have hm := v33OptWires_mem u2 u3 u4 u5 neg w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun w hw hmem => by
      have hm := v33OptWires_mem u2 u3 u4 u5 neg w hw
      have hndA : ([u2, u3, u4, u5, neg] ++ (slice Wlo 33 66 ++ cs33.take 32 ++
          optL none ++ optL (some u66))).Nodup :=
        (hctxWH.of_count_le fun x => by
          have hz1 := hp26_c x; have hz2 := count_slice_le Wlo 33 66 x; have hz3 := hWlo_c x
          have hz4 := count_take_le cs33 32 x; dsimp only [kwF] at hz1
          simp only [optL, List.count_append, List.count_cons, List.count_nil] at hz1 hz2 hz3 hz4 ⊢
          clear * - hz1 hz2 hz3 hz4; omega).nodup
      exact (List.nodup_append.mp hndA).2.2 w hm w hmem rfl)
    (by rw [hS33_66, hcs32_l])
  rw [v33OptWires_mask, hS33_66, Option.isSome_none, Option.isSome_some] at hAddV
  have hPPost : ProgStat U [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] ⟨0, 1, 4⟩ :=
    (ProgStat.CX hu3U hu2U h2_3.symm ++ˢ
     ProgStat.measureX hnegU (by simp [correctionWires])
       (fun w hw => by
         simp [correctionWires] at hw
         rcases hw with rfl | rfl | rfl <;> assumption)
       (by simp)
       (fun c hc => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
         rcases hc with rfl | rfl
         · trivial
         · exact h2_3)).of_eq rfl
  have hr26a := release1_spec neg p26
  obtain ⟨p26a, he⟩ : ∃ z, release1 neg p26 = z := ⟨_, rfl⟩; rw [he] at hr26a ⊢; clear he
  have hr27 := release_spec cs33 p26a
  obtain ⟨p27, he⟩ : ∃ z, release cs33 p26a = z := ⟨_, rfl⟩; rw [he] at hr27 ⊢; clear he
  have hp27_l : p27.length = av16 - 1 - 7 := by
    rw [hr27.1, ha25.1, hr26a.1, ha26.1, ha25.2.1, hp24_l]; clear * - hav21_41; omega
  have hp27_c : ∀ w, kwF w + [c22p].count w + [kF2].count w + [q32].count w +
      [u1].count w + [u2].count w + [u3].count w + [u4].count w + [u5].count w +
      [bHi].count w + [u66].count w + p27.count w = pool.count w := fun w => by
    rw [hr27.2 w, hr26a.2 w, ← Nat.add_assoc, ← Nat.add_assoc]; exact hp26_c w
  clear ha23 ha24 ha25 ha26 hr26a hr27 hp21_c hp21_l hp24_l hp26_c hcs32_l hS32_66 hS10_43 hS6_39 hS4_37 hS0_33 hS33_66
    hctxU hu1U hu2U hu3U hu4U hu5U hu66U hnegU h1_66 h2_3 h2_n h3_n hn_66
  -- Step F3b: propKbcLoop + foldProp2'
  have hP1 := propKbcLoop_stat propBanks Wlo 66 u66 bHi p27
    (hctxWH.of_count_le fun w => by
      have hz1 := hp27_c w; have hz2 := hWlo_c w; dsimp only [kwF] at hz1
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2; omega)
    hWlo_l (by decide) (by rw [hp27_l, hsP1]; exact okP1)
  have hPosLe : (propKbcLoop propBanks Wlo 66 u66 bHi p27).2.2.1 ≤ 256 :=
    propKbcLoop_pos_le Wlo propBanks 66 u66 bHi p27 (by decide)
  rcases he : propKbcLoop propBanks Wlo 66 u66 bHi p27 with ⟨pProp1, kPropBanks, propPos, curPropC, p34⟩
  rw [he] at hPosLe; rw [he, hp27_l, hsP1] at hP1; dsimp (config := { etaStruct := .none }) only at hP1 hPosLe ⊢; clear he
  obtain ⟨hPP1, hSP1, hPosEq, hp34_l, hPbInv, hCurLe, hp34_c0⟩ := hP1; clear hsP1
  have hP2 := foldProp2_stat Wlo propPos hPosLe curPropC bHi p34
    (hctxWH.of_count_le fun w => by
      have hz1 := hp27_c w; have hz2 := hp34_c0 w; have hz3 := hCurLe w; have hz4 := hWlo_c w; dsimp only [kwF] at hz1
      simp only [List.count_append, List.count_cons, List.count_nil] at *; clear * - hz1 hz2 hz3 hz4; omega)
    hWlo_l (by rw [hPosEq, hp34_l, hsP2]; exact okP2)
  rcases he : (if propPos < 256 then
        let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
        (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
      else ([], p34)) with ⟨pProp2, p35⟩
  rw [he]; rw [he, hPosEq, hp34_l, hsP2] at hP2; dsimp (config := { etaStruct := .none }) only at hP2 ⊢; clear he
  obtain ⟨hPP2, hp35_l, hp35_c0⟩ := hP2; clear hsP2
  have hp35_c : ∀ w, kwF w + [c22p].count w + [kF2].count w + [q32].count w +
      [u1].count w + [u2].count w + [u3].count w + [u4].count w + [u5].count w +
      [bHi].count w + [u66].count w + (propBankWires kPropBanks).count w + p35.count w = pool.count w := fun w => by
    rw [hp35_c0 w, Nat.add_assoc, hp34_c0 w]; exact hp27_c w
  clear hp27_c hp27_l hp34_c0 hp34_l hp35_c0
  -- Step F4: fused bHi + normalizeWloModP
  have hNorm := fusedBhiNormFwd_stat Wlo bHi p35
    (hctxWH.of_count_le fun w => by
      have hz1 := hp35_c w; have hz2 := hWlo_c w; dsimp only [kwF] at hz1
      simp only [List.count_append]; clear * - hz1 hz2; omega)
    hWlo_l (by rw [hp35_l, hsNorm]; exact okNorm)
  rcases he : fusedBhiNormFwd Wlo bHi p35 with ⟨pNorm, normSt, p44⟩
  rw [he, hp35_l, hsNorm] at hNorm; dsimp only [FusedFwdPost] at hNorm
  dsimp (config := { etaStruct := .none }) only at hNorm ⊢; clear he
  obtain ⟨hPNorm, hSNorm, hp44_l, hNormInv, hp44_c0⟩ := hNorm; clear hsNorm
  dsimp only [FoldFwdPost]
  refine ⟨?_, ?_, hp44_l,
    ⟨hWhi_l, hH_l, hWlo_eq, hQ_eq, hWH_le, hNormInv, hPosLe, hPbInv, hCurLe⟩, fun w => ?_⟩
  · exact (hPf1 ++ˢ hPf2 ++ˢ hPf3 ++ˢ hPf4 ++ˢ hXw0 ++ˢ hPf5 ++ˢ
      hPSpB ++ˢ (hAddLo ++ˢ hAddHi) ++ˢ hPSpU ++ˢ hQhi ++ˢ
      hPu1 ++ˢ hPu2 ++ˢ hPu3 ++ˢ hPu4 ++ˢ hPu5 ++ˢ hPPre ++ˢ hAddV ++ˢ hPPost ++ˢ
      hPP1 ++ˢ hPP2 ++ˢ hPNorm)
  · simp only [foldStateShape, bkShF, hSf1, hSf2, hSf3, hSf4, hSf5, hSP1, hPosEq, hSNorm]
  · simp only [foldStateWires, List.count_append, count_cons2_split]
    have hz1 := hp35_c w; have hz2 := hp44_c0 w; dsimp only [kwF] at hz1
    clear * - hz1 hz2; omega

theorem toom4FoldRev_stat
    {U : List Wire} (I : InterpRegs) (C : CascadeState) (F : FoldState) (pool : Pool)
    (hctx : CtxOK U (interpRegsWires I ++ cascadeStateWires C ++ foldStateWires F ++ pool))
    (hF : FoldInv I C F)
    (hok : (toom4FoldRevCnt (foldStateShape F) pool.length).1 = true) :
    ProgStat U (toom4FoldRev F pool).1 (toom4FoldRevCnt (foldStateShape F) pool.length).2.1 ∧
    (toom4FoldRev F pool).2.length = (toom4FoldRevCnt (foldStateShape F) pool.length).2.2 ∧
    ∀ w, (toom4FoldRev F pool).2.count w = (foldStateWires F).count w + pool.count w := by
  change FoldRevPost U F pool (toom4FoldRev F pool) (toom4FoldRevCnt (foldStateShape F) pool.length)
  unfold toom4FoldRevCnt at hok ⊢
  dsimp (config := { etaStruct := .none }) only [foldStateShape, bkShF] at hok ⊢
  obtain ⟨_r, hsNormR⟩ : ∃ z, fusedBhiNormRevCnt (andChainStateShape F.normSt.stHi) pool.length = z := ⟨_, rfl⟩; rw [hsNormR] at hok ⊢; rcases _r with ⟨okNormR, cNormR, av5⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsPropR⟩ : ∃ z, foldPropRevCnt F.propPos (F.kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse av5 = z := ⟨_, rfl⟩; rw [hsPropR] at hok ⊢; rcases _r with ⟨okPropR, cPropR, av9⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsSpB⟩ : ∃ z, buildSPosV2Cnt (av9 + 7 + 1) = z := ⟨_, rfl⟩; rw [hsSpB] at hok ⊢; rcases _r with ⟨okSpB, cSpB, av24⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf5R⟩ : ∃ z, addKBCRevCnt 256 256 (F.kf5.map fun e => (e.pos, e.bsz)) false true (av24 + 2 + 33) = z := ⟨_, rfl⟩; rw [hsf5R] at hok ⊢; rcases _r with ⟨okf5R, cf5R, av28⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf4R⟩ : ∃ z, addKBCRevCnt 252 252 (F.kf4.map fun e => (e.pos, e.bsz)) false true (3 + (av28 + 1)) = z := ⟨_, rfl⟩; rw [hsf4R] at hok ⊢; rcases _r with ⟨okf4R, cf4R, av30⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf3R⟩ : ∃ z, subKBCRevCnt 250 250 (F.kf3.map fun e => (e.pos, e.bsz)) false true (av30 + 1) = z := ⟨_, rfl⟩; rw [hsf3R] at hok ⊢; rcases _r with ⟨okf3R, cf3R, av32⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf2R⟩ : ∃ z, addKBCRevCnt 246 246 (F.kf2.map fun e => (e.pos, e.bsz)) false true (av32 + 1) = z := ⟨_, rfl⟩; rw [hsf2R] at hok ⊢; rcases _r with ⟨okf2R, cf2R, av34⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf1R⟩ : ∃ z, addKBCRevCnt 224 224 (F.kf1.map fun e => (e.pos, e.bsz)) false true (av34 + 1) = z := ⟨_, rfl⟩; rw [hsf1R] at hok ⊢; rcases _r with ⟨okf1R, cf1R, av36⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨okNormR, okPropR⟩, ok9⟩, okSpB⟩, ok24⟩, okf5R⟩, okf4R⟩, okf3R⟩, okf2R⟩, okf1R⟩ := hok
  obtain ⟨hWhi_l, hH_l, hWlo_eq, hQ_eq, hWH_le, hNormInv, hPosLe, hPbRevInv, hCurLe⟩ := hF
  have hWlo_l : F.W_lo.length = 256 := by rw [hWlo_eq]; simp [hWhi_l]
  have hQ_l : F.Q.length = 33 := by rw [hQ_eq]; simp [slice_length_of_le F.H 224 256 (by clear * - hH_l; omega)]
  have hWlo_c : ∀ w, F.W_lo.count w = [F.w0].count w + [F.w1_l].count w + [F.w2_l].count w + F.W_hi253.count w := fun w => by
    rw [hWlo_eq]; simp only [List.count_cons, List.count_nil]; clear * -; omega
  have hQ_c : ∀ w, F.Q.count w ≤ F.H.count w + [F.q32].count w := fun w => by
    rw [hQ_eq]; have h1 := count_slice_le F.H 224 256 w; simp only [List.count_append]; clear * - h1; omega
  have hctxBase : CtxOK U (F.W_hi253 ++ F.H ++ foldStateWires F ++ pool) :=
    hctx.of_count_le fun w => by have hz := hWH_le w; simp only [List.count_append] at *; clear * - hz; omega
  have hFW : ∀ w, (foldStateWires F).count w =
      [F.w0].count w + [F.w1_l].count w + [F.w2_l].count w +
      [F.b1].count w + [F.b2].count w + [F.b3].count w + [F.b4].count w + [F.b5].count w +
      [F.c22p].count w + [F.kF2].count w + [F.q32].count w +
      [F.u1].count w + [F.u2].count w + [F.u3].count w + [F.u4].count w + [F.u5].count w +
      [F.bHi].count w + [F.u66].count w +
      (F.kf1.map BankEntry.kc).count w + (F.kf2.map BankEntry.kc).count w +
      (F.kf3.map BankEntry.kc).count w + (F.kf4.map BankEntry.kc).count w +
      (F.kf5.map BankEntry.kc).count w +
      (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w := fun w => by
    simp only [foldStateWires, List.count_append, List.count_cons, List.count_nil]; clear * -; omega
  unfold toom4FoldRev
  dsimp (config := { etaStruct := .none }) only
  -- Step R4: fused rev
  have hNormR := fusedBhiNormRev_stat F.W_lo F.bHi F.normSt pool
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hFW w; simp only [List.count_append]; clear * - hz1 hz2; omega)
    hWlo_l hNormInv (by rw [hsNormR]; exact okNormR)
  rcases he : fusedBhiNormRev F.W_lo F.bHi F.normSt pool with ⟨pNormR, p5⟩
  rw [he, hsNormR] at hNormR; dsimp (config := { etaStruct := .none }) only at hNormR ⊢; clear he
  obtain ⟨hPNormR, hp5_l, hp5_c⟩ := hNormR; clear hsNormR
  -- Step R3b: foldPropRev'
  have hPropR := foldPropRev_stat F.W_lo F.bHi F.curPropC F.u66 F.propPos F.kPropBanks p5
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hFW w; have hz3 := hp5_c w
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3; omega)
    hWlo_l hPosLe hPbRevInv hCurLe (by rw [hp5_l, hsPropR]; exact okPropR)
  rcases he1 : (if F.propPos < 256 then dec1Kbank (slice F.W_lo F.propPos 256) F.curPropC (some F.bHi) p5 else ([], p5)) with ⟨pDec, p8a⟩
  rw [he1] at hPropR; dsimp (config := { etaStruct := .none }) only at hPropR ⊢; clear he1
  rcases he2 : propKbcRevLoop F.W_lo F.kPropBanks.reverse p8a with ⟨pBkR, p9⟩
  rw [he2, hp5_l, hsPropR] at hPropR; dsimp (config := { etaStruct := .none }) only at hPropR ⊢; clear he2
  obtain ⟨hPPropR, hp9_l, hp9_c0⟩ := hPropR; clear hsPropR
  have hp9_c : ∀ w, p9.count w = (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w + pool.count w := fun w => by
    have hz1 := hp9_c0 w; have hz2 := hp5_c w; clear * - hz1 hz2; omega
  clear hp5_l hp5_c hp9_c0
  -- Step R3a
  have hav9_34 : 34 ≤ av9 := of_decide_eq_true ok9
  have ha10 := alloc_spec 33 p9 (by rw [hp9_l]; clear * - hav9_34; omega)
  rcases he : alloc 33 p9 with ⟨cs33, p10⟩; rw [he] at ha10; dsimp (config := { etaStruct := .none }) only at ha10 ⊢; clear he
  have ha11 := alloc1_spec p10 (by rw [ha10.2.1, hp9_l]; clear * - hav9_34; omega)
  rcases he : alloc1 p10 with ⟨neg, p11⟩; rw [he] at ha11; dsimp (config := { etaStruct := .none }) only at ha11 ⊢; clear he
  have hp11_c : ∀ w, cs33.count w + [neg].count w + p11.count w =
      (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w + pool.count w := fun w => by
    have hz1 := hp9_c w; have hz2 := ha10.2.2 w; have hz3 := ha11.2 w; clear * - hz1 hz2 hz3; omega
  have hcs32_l : (cs33.take 32).length = 32 := by simp [ha10.1]
  have hS33_66 : (slice F.W_lo 33 66).length = 33 := slice_length_of_le F.W_lo 33 66 (by clear * - hWlo_l; omega)
  have hS0_33  : (slice F.W_lo 0 33).length = 33 := slice_length_of_le F.W_lo 0 33 (by clear * - hWlo_l; omega)
  have hS4_37  : (slice F.W_lo 4 37).length = 33 := slice_length_of_le F.W_lo 4 37 (by clear * - hWlo_l; omega)
  have hS6_39  : (slice F.W_lo 6 39).length = 33 := slice_length_of_le F.W_lo 6 39 (by clear * - hWlo_l; omega)
  have hS10_43 : (slice F.W_lo 10 43).length = 33 := slice_length_of_le F.W_lo 10 43 (by clear * - hWlo_l; omega)
  have hS32_66 : (slice F.W_lo 32 66).length = 34 := slice_length_of_le F.W_lo 32 66 (by clear * - hWlo_l; omega)
  have hctxU : CtxOK U [F.u1, F.u2, F.u3, F.u4, F.u5, F.u66, neg] :=
    hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp11_c w
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 ⊢; clear * - hz1 hz2; omega
  have hu1U := hctxU.sub F.u1 (by simp); have hu2U := hctxU.sub F.u2 (by simp)
  have hu3U := hctxU.sub F.u3 (by simp); have hu4U := hctxU.sub F.u4 (by simp)
  have hu5U := hctxU.sub F.u5 (by simp); have hu66U := hctxU.sub F.u66 (by simp); have hnegU := hctxU.sub neg (by simp)
  have h1_66 : F.u1 ≠ F.u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_3  : F.u2 ≠ F.u3  := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_n  : F.u2 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h3_n  : F.u3 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hn_66 : neg ≠ F.u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hPPreR : ProgStat U [.X F.u2, .CCX F.u2 F.u3 neg, .X F.u2, .CX F.u3 F.u2] ⟨1, 0, 4⟩ :=
    (ProgStat.X hu2U ++ˢ ProgStat.CCX hu2U hu3U hnegU h2_3 h2_n h3_n ++ˢ
     ProgStat.X hu2U ++ˢ ProgStat.CX hu3U hu2U h2_3.symm).of_eq rfl
  have hSubV := subGidneyOpt_stat (v33OptWires F.u2 F.u3 F.u4 F.u5 neg) (slice F.W_lo 33 66) (cs33.take 32) none (some F.u66)
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hFW w; have hz3 := hp11_c w; have hz4 := count_slice_le F.W_lo 33 66 w; have hz5 := count_take_le cs33 32 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (fun w hw => by
      have hm := v33OptWires_mem F.u2 F.u3 F.u4 F.u5 neg w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun w hw hmem => by
      have hm := v33OptWires_mem F.u2 F.u3 F.u4 F.u5 neg w hw
      have hndA : ([F.u2, F.u3, F.u4, F.u5, neg] ++ (slice F.W_lo 33 66 ++ cs33.take 32 ++
          optL none ++ optL (some F.u66))).Nodup :=
        (hctxBase.of_count_le fun x => by
          have hz1 := hWlo_c x; have hz2 := hFW x; have hz3 := hp11_c x; have hz4 := count_slice_le F.W_lo 33 66 x; have hz5 := count_take_le cs33 32 x
          simp only [optL, List.count_append, List.count_cons, List.count_nil] at hz1 hz2 hz3 hz4 hz5 ⊢
          clear * - hz1 hz2 hz3 hz4 hz5; omega).nodup
      exact (List.nodup_append.mp hndA).2.2 w hm w hmem rfl)
    (by rw [hS33_66, hcs32_l])
  rw [v33OptWires_mask, hS33_66, Option.isSome_none, Option.isSome_some] at hSubV
  have hPPostR : ProgStat U [.CX F.u3 F.u2, .CX neg F.u66, .CX F.u1 F.u66, .measureX neg [] [.Z F.u3, .CZ F.u2 F.u3]] ⟨0, 1, 6⟩ :=
    (ProgStat.CX hu3U hu2U h2_3.symm ++ˢ ProgStat.CX hnegU hu66U hn_66 ++ˢ ProgStat.CX hu1U hu66U h1_66 ++ˢ
     ProgStat.measureX hnegU (by simp [correctionWires])
       (fun w hw => by
         simp [correctionWires] at hw
         rcases hw with rfl | rfl | rfl <;> assumption)
       (by simp)
       (fun c hc => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
         rcases hc with rfl | rfl
         · trivial
         · exact h2_3)).of_eq rfl
  have hPu5R := subGidney_stat F.Q (slice F.W_lo 0 33) (cs33.take 32) none (some F.u5)
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hQ_c w; have hz3 := hFW w; have hz4 := hp11_c w; have hz5 := count_slice_le F.W_lo 0 33 w; have hz6 := count_take_le cs33 32 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hS0_33, hcs32_l])
  rw [hQ_l, hS0_33, Option.isSome_none, Option.isSome_some] at hPu5R
  have hPu4R := subGidney_stat F.Q (slice F.W_lo 4 37) (cs33.take 32) none (some F.u4)
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hQ_c w; have hz3 := hFW w; have hz4 := hp11_c w; have hz5 := count_slice_le F.W_lo 4 37 w; have hz6 := count_take_le cs33 32 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hS4_37, hcs32_l])
  rw [hQ_l, hS4_37, Option.isSome_none, Option.isSome_some] at hPu4R
  have hPu3R := addGidney_stat F.Q (slice F.W_lo 6 39) (cs33.take 32) none (some F.u3)
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hQ_c w; have hz3 := hFW w; have hz4 := hp11_c w; have hz5 := count_slice_le F.W_lo 6 39 w; have hz6 := count_take_le cs33 32 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hS6_39, hcs32_l])
  rw [hQ_l, hS6_39, Option.isSome_none, Option.isSome_some] at hPu3R
  have hPu2R := subGidney_stat F.Q (slice F.W_lo 10 43) (cs33.take 32) none (some F.u2)
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hQ_c w; have hz3 := hFW w; have hz4 := hp11_c w; have hz5 := count_slice_le F.W_lo 10 43 w; have hz6 := count_take_le cs33 32 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hS10_43, hcs32_l])
  rw [hQ_l, hS10_43, Option.isSome_none, Option.isSome_some] at hPu2R
  have hPu1R := subGidney_stat F.Q (slice F.W_lo 32 66) cs33 none (some F.u1)
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hQ_c w; have hz3 := hFW w; have hz4 := hp11_c w; have hz5 := count_slice_le F.W_lo 32 66 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    (by rw [hS32_66, ha10.1])
  rw [hQ_l, hS32_66, Option.isSome_none, Option.isSome_some] at hPu1R
  have hr11a := release1_spec neg p11
  obtain ⟨p11a, he⟩ : ∃ z, release1 neg p11 = z := ⟨_, rfl⟩; rw [he] at hr11a ⊢; clear he
  have hr11b := release_spec cs33 p11a
  obtain ⟨p11b, he⟩ : ∃ z, release cs33 p11a = z := ⟨_, rfl⟩; rw [he] at hr11b ⊢; clear he
  have hr19 := release_spec [F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] p11b
  obtain ⟨p19, he⟩ : ∃ z, release [F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] p11b = z := ⟨_, rfl⟩; rw [he] at hr19 ⊢; clear he
  have hp19_l : p19.length = av9 + 7 := by
    rw [hr19.1, hr11b.1, ha10.1, hr11a.1, ha11.1, ha10.2.1, hp9_l]; simp; clear * - hav9_34; omega
  have hp19_c : ∀ w, p19.count w = [F.u1].count w + [F.u2].count w + [F.u3].count w + [F.u4].count w + [F.u5].count w +
      [F.bHi].count w + [F.u66].count w + (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w + pool.count w := fun w => by
    have hz1 := hr19.2 w; have hz2 := hr11b.2 w; have hz3 := hr11a.2 w; have hz4 := hp11_c w
    simp only [List.count_cons, List.count_nil] at hz1 hz2 hz3 hz4 ⊢; clear * - hz1 hz2 hz3 hz4; omega
  clear ha10 ha11 hr11a hr11b hr19 hp9_l hp9_c hp11_c hcs32_l hS33_66 hS0_33 hS4_37 hS6_39 hS10_43 hS32_66
    hctxU hu1U hu2U hu3U hu4U hu5U hu66U hnegU h1_66 h2_3 h2_n h3_n hn_66
  -- Step R2
  have hav19_10 : 10 ≤ av9 + 7 := by clear * - hav9_34; omega
  have ha22 := alloc_spec 10 p19 (by rw [hp19_l]; clear * - hav19_10; omega)
  rcases he : alloc 10 p19 with ⟨cs10, p22⟩; rw [he] at ha22; dsimp (config := { etaStruct := .none }) only at ha22 ⊢; clear he
  have hQ22 : (slice F.Q 22 33).length = 11 := slice_length_of_le F.Q 22 33 (by clear * - hQ_l; omega)
  have hQhiR := subGidney_stat [F.c22p] (slice F.Q 22 33) cs10 none none
    (hctxBase.of_count_le fun w => by
      have hz1 := hQ_c w; have hz2 := hFW w; have hz3 := hp19_c w; have hz5 := ha22.2.2 w
      have hz6 := count_slice_le F.Q 22 33 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz5 hz6; omega)
    (by rw [hQ22, ha22.1])
  rw [List.length_singleton, hQ22, Option.isSome_none] at hQhiR
  have hr22a := release_spec cs10 p22
  obtain ⟨p22a, he⟩ : ∃ z, release cs10 p22 = z := ⟨_, rfl⟩; rw [he] at hr22a ⊢; clear he
  have hr23 := release1_spec F.q32 p22a
  obtain ⟨p23, he⟩ : ∃ z, release1 F.q32 p22a = z := ⟨_, rfl⟩; rw [he] at hr23 ⊢; clear he
  have hp23_l : p23.length = av9 + 7 + 1 := by rw [hr23.1, hr22a.1, ha22.1, ha22.2.1, hp19_l]; clear * - hav19_10; omega
  have hp23_c : ∀ w, p23.count w = [F.q32].count w + p19.count w := fun w => by
    have hz1 := hr23.2 w; have hz2 := hr22a.2 w; have hz3 := ha22.2.2 w; clear * - hz1 hz2 hz3; omega
  clear ha22 hr22a hr23 hQ22
  have hSpB := buildSPosV2_stat F.H F.b1 F.b2 F.b3 F.b4 F.b5 p23
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp19_c w; have hz3 := hp23_c w
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3; omega)
    hH_l (by rw [hp23_l, hsSpB]; exact okSpB)
  rcases he : buildSPosV2 F.H F.b1 F.b2 F.b3 F.b4 F.b5 p23 with ⟨pSpB, stSp, p24⟩
  rw [he, hp23_l, hsSpB] at hSpB; dsimp (config := { etaStruct := .none }) only at hSpB ⊢; clear he
  obtain ⟨hPSpB, hStU, hStV, hStW, hStSp, hp24_l, hp24_c0⟩ := hSpB; clear hsSpB
  have hav24_11 : 11 ≤ av24 := of_decide_eq_true ok24
  have hH224 : (slice F.H 224 234).length = 10 := slice_length_of_le F.H 224 234 (by clear * - hH_l; omega)
  have hH234 : (slice F.H 234 246).length = 12 := slice_length_of_le F.H 234 246 (by clear * - hH_l; omega)
  have hHsplit : ∀ w, (slice F.H 224 234).count w + (slice F.H 234 246).count w ≤ F.H.count w := fun w => by
    have h1 := count_slice_eq_split F.H 224 234 246 (by omega) (by omega) w
    have h2 := count_slice_le F.H 224 246 w; clear * - h1 h2; omega
  have hspc : ∀ w, stSp.sp.count w ≤ (sPosV2StWires stSp).count w := fun w => by
    simp only [sPosV2StWires, List.count_append]; clear * -; omega
  have ha25 := alloc_spec 11 p24 (by rw [hp24_l]; clear * - hav24_11; omega)
  rcases he : alloc 11 p24 with ⟨cs11b, p24a⟩; rw [he] at ha25; dsimp (config := { etaStruct := .none }) only at ha25 ⊢; clear he
  have hSubHi := subGidney_stat [] (slice F.H 234 246) cs11b (some F.kF2) (some F.c22p)
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp19_c w; have hz3 := hp23_c w; have hz4 := hp24_c0 w; have hz5 := ha25.2.2 w
      have hz6 := hHsplit w
      simp only [optL, List.count_append, List.count_nil, List.nil_append] at hz1 hz2 hz3 hz4 hz5 hz6 ⊢; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hH234, ha25.1])
  rw [List.length_nil, hH234, Option.isSome_some] at hSubHi
  have hr := release_spec cs11b p24a
  obtain ⟨p24b, he⟩ : ∃ z, release cs11b p24a = z := ⟨_, rfl⟩; rw [he] at hr ⊢; clear he
  have hp24b_l : p24b.length = av24 := by rw [hr.1, ha25.1, ha25.2.1, hp24_l]; clear * - hav24_11; omega
  have hp24b_c : ∀ w, p24b.count w = p24.count w := fun w => by rw [hr.2 w, ha25.2.2 w]
  clear hr ha25
  have ha26 := alloc_spec 9 p24b (by rw [hp24b_l]; clear * - hav24_11; omega)
  rcases he : alloc 9 p24b with ⟨cs9b, p25⟩; rw [he] at ha26; dsimp (config := { etaStruct := .none }) only at ha26 ⊢; clear he
  have hSubLo := subGidney_stat stSp.sp (slice F.H 224 234) cs9b none (some F.kF2)
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp19_c w; have hz3 := hp23_c w; have hz4 := hp24_c0 w; have hz5 := ha26.2.2 w
      have hz6 := hHsplit w; have hz7 := hspc w; have hz8 := hp24b_c w
      simp only [optL, List.count_append, List.count_nil] at hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 ⊢; clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8; omega)
    (by rw [hH224, ha26.1])
  rw [hStSp, hH224, Option.isSome_none, Option.isSome_some] at hSubLo
  have hr25a := release_spec cs9b p25
  obtain ⟨p25a, he⟩ : ∃ z, release cs9b p25 = z := ⟨_, rfl⟩; rw [he] at hr25a ⊢; clear he
  have hr25b := release1_spec F.kF2 p25a
  obtain ⟨p25b, he⟩ : ∃ z, release1 F.kF2 p25a = z := ⟨_, rfl⟩; rw [he] at hr25b ⊢; clear he
  have hr26 := release1_spec F.c22p p25b
  obtain ⟨p26, he⟩ : ∃ z, release1 F.c22p p25b = z := ⟨_, rfl⟩; rw [he] at hr26 ⊢; clear he
  have hp26_l : p26.length = av24 + 2 := by rw [hr26.1, hr25b.1, hr25a.1, ha26.1, ha26.2.1, hp24b_l]; clear * - hav24_11; omega
  have hp26_c : ∀ w, p26.count w = [F.c22p].count w + [F.kF2].count w + p24.count w := fun w => by
    have hz1 := hr26.2 w; have hz2 := hr25b.2 w; have hz3 := hr25a.2 w; have hz4 := ha26.2.2 w; have hz5 := hp24b_c w
    clear * - hz1 hz2 hz3 hz4 hz5; omega
  clear ha26 hr25a hr25b hr26 hH224 hH234 hHsplit hspc hp24b_c hp24b_l
  have hSpU := unbuildSPosV2_stat F.H F.b1 F.b2 F.b3 F.b4 F.b5 stSp p26
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp19_c w; have hz3 := hp23_c w; have hz4 := hp24_c0 w; have hz5 := hp26_c w
      simp only [List.count_append, List.count_cons, List.count_nil] at hz1 hz2 hz3 hz4 hz5 ⊢; clear * - hz1 hz2 hz3 hz4 hz5; omega)
    hH_l hStU hStV hStW hStSp
  rcases he : unbuildSPosV2_0T F.H F.b1 F.b2 F.b3 F.b4 F.b5 stSp p26 with ⟨pSpU, p27⟩
  rw [he, hp26_l] at hSpU; dsimp (config := { etaStruct := .none }) only at hSpU ⊢; clear he
  obtain ⟨hPSpU, hp27_l, hp27_c0⟩ := hSpU
  have hp27_c : ∀ w, p27.count w = [F.c22p].count w + [F.kF2].count w + [F.q32].count w + p19.count w := fun w => by
    have hz1 := hp27_c0 w; have hz2 := hp26_c w; have hz3 := hp24_c0 w; have hz4 := hp23_c w; clear * - hz1 hz2 hz3 hz4; omega
  clear hp23_l hp23_c hp24_l hp24_c0 hp26_l hp26_c hp27_c0 hStU hStV hStW hStSp
  -- Step R1: pf5R..pf1R
  have hH5 : (slice F.H 0 256).length = 256 := slice_length_of_le F.H 0 256 (by clear * - hH_l; omega)
  have hW5 : (slice F.W_lo 0 256).length = 256 := slice_length_of_le F.W_lo 0 256 (by clear * - hWlo_l; omega)
  have hf5R := addKBCRev_stat (slice F.H 0 256) (slice F.W_lo 0 256) F.kf5 none (some F.b5) p27
    (hctxBase.of_count_le fun w => by
      have hz1 := hWlo_c w; have hz2 := hFW w; have hz3 := hp27_c w; have hz4 := hp19_c w
      have hz5 := count_slice_le F.H 0 256 w; have hz6 := count_slice_le F.W_lo 0 256 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hH5, hW5, Option.isSome_none, Option.isSome_some, hp27_l, hsf5R]; exact okf5R)
  rcases he : addKBCRev (slice F.H 0 256) (slice F.W_lo 0 256) F.kf5 none (some F.b5) p27 with ⟨pf5R, p28⟩
  rw [he, hH5, hW5, Option.isSome_none, Option.isSome_some, hp27_l, hsf5R] at hf5R; dsimp (config := { etaStruct := .none }) only at hf5R ⊢; clear he
  obtain ⟨hPf5R, hp28_l, hp28_c0⟩ := hf5R; clear hH5 hW5 hsf5R
  have hXw0 := ProgStat.X (a := F.w0) (hctxBase.mem_of_count_le fun w => by
    have hz1 := hFW w; simp only [List.count_append]; clear * - hz1; omega)
  have hr28a := release1_spec F.b5 p28
  obtain ⟨p28a, he⟩ : ∃ z, release1 F.b5 p28 = z := ⟨_, rfl⟩; rw [he] at hr28a ⊢; clear he
  have hr29 := release_spec [F.w0, F.w1_l, F.w2_l] p28a
  obtain ⟨p29, he⟩ : ∃ z, release [F.w0, F.w1_l, F.w2_l] p28a = z := ⟨_, rfl⟩; rw [he] at hr29 ⊢; clear he
  have hp29_l : p29.length = 3 + (av28 + 1) := by rw [hr29.1, hr28a.1, hp28_l]; rfl
  have hp29_c : ∀ w, p29.count w = [F.w0].count w + [F.w1_l].count w + [F.w2_l].count w + [F.b5].count w +
      (F.kf5.map BankEntry.kc).count w + p27.count w := fun w => by
    have hz1 := hr29.2 w; have hz2 := hr28a.2 w; have hz3 := hp28_c0 w
    simp only [List.count_cons, List.count_nil] at hz1 hz2 hz3 ⊢; clear * - hz1 hz2 hz3; omega
  clear hr28a hr29 hp28_l hp28_c0
  -- pf4R
  have hH4 : (slice F.H 0 252).length = 252 := slice_length_of_le F.H 0 252 (by clear * - hH_l; omega)
  have hW4 : (slice F.W_hi253 1 253).length = 252 := slice_length_of_le F.W_hi253 1 253 (by clear * - hWhi_l; omega)
  have hf4R := addKBCRev_stat (slice F.H 0 252) (slice F.W_hi253 1 253) F.kf4 none (some F.b4) p29
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp29_c w; have hz3 := hp27_c w; have hz4 := hp19_c w
      have hz5 := count_slice_le F.H 0 252 w; have hz6 := count_slice_le F.W_hi253 1 253 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6; omega)
    (by rw [hH4, hW4, Option.isSome_none, Option.isSome_some, hp29_l, hsf4R]; exact okf4R)
  rcases he : addKBCRev (slice F.H 0 252) (slice F.W_hi253 1 253) F.kf4 none (some F.b4) p29 with ⟨pf4R, p30⟩
  rw [he, hH4, hW4, Option.isSome_none, Option.isSome_some, hp29_l, hsf4R] at hf4R; dsimp (config := { etaStruct := .none }) only at hf4R ⊢; clear he
  obtain ⟨hPf4R, hp30_l, hp30_c0⟩ := hf4R; clear hH4 hW4 hsf4R
  have hr31 := release1_spec F.b4 p30
  obtain ⟨p31, he⟩ : ∃ z, release1 F.b4 p30 = z := ⟨_, rfl⟩; rw [he] at hr31 ⊢; clear he
  have hp31_l : p31.length = av30 + 1 := by rw [hr31.1, hp30_l]
  have hp31_c : ∀ w, p31.count w = [F.b4].count w + (F.kf4.map BankEntry.kc).count w + p29.count w := fun w => by
    have hz1 := hr31.2 w; have hz2 := hp30_c0 w; clear * - hz1 hz2; omega
  clear hr31 hp30_l hp30_c0
  -- pf3R
  have hH3 : (slice F.H 0 250).length = 250 := slice_length_of_le F.H 0 250 (by clear * - hH_l; omega)
  have hW3 : (slice F.W_hi253 3 253).length = 250 := slice_length_of_le F.W_hi253 3 253 (by clear * - hWhi_l; omega)
  have hf3R := subKBCRev_stat (slice F.H 0 250) (slice F.W_hi253 3 253) F.kf3 none (some F.b3) p31
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp31_c w; have hz3 := hp29_c w; have hz4 := hp27_c w; have hz5 := hp19_c w
      have hz6 := count_slice_le F.H 0 250 w; have hz7 := count_slice_le F.W_hi253 3 253 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7; omega)
    (by rw [hH3, hW3, Option.isSome_none, Option.isSome_some, hp31_l, hsf3R]; exact okf3R)
  rcases he : subKBCRev (slice F.H 0 250) (slice F.W_hi253 3 253) F.kf3 none (some F.b3) p31 with ⟨pf3R, p32⟩
  rw [he, hH3, hW3, Option.isSome_none, Option.isSome_some, hp31_l, hsf3R] at hf3R; dsimp (config := { etaStruct := .none }) only at hf3R ⊢; clear he
  obtain ⟨hPf3R, hp32_l, hp32_c0⟩ := hf3R; clear hH3 hW3 hsf3R
  have hr33 := release1_spec F.b3 p32
  obtain ⟨p33, he⟩ : ∃ z, release1 F.b3 p32 = z := ⟨_, rfl⟩; rw [he] at hr33 ⊢; clear he
  have hp33_l : p33.length = av32 + 1 := by rw [hr33.1, hp32_l]
  have hp33_c : ∀ w, p33.count w = [F.b3].count w + (F.kf3.map BankEntry.kc).count w + p31.count w := fun w => by
    have hz1 := hr33.2 w; have hz2 := hp32_c0 w; clear * - hz1 hz2; omega
  clear hr33 hp32_l hp32_c0
  -- pf2R
  have hH2 : (slice F.H 0 246).length = 246 := slice_length_of_le F.H 0 246 (by clear * - hH_l; omega)
  have hW2 : (slice F.W_hi253 7 253).length = 246 := slice_length_of_le F.W_hi253 7 253 (by clear * - hWhi_l; omega)
  have hf2R := addKBCRev_stat (slice F.H 0 246) (slice F.W_hi253 7 253) F.kf2 none (some F.b2) p33
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp33_c w; have hz3 := hp31_c w; have hz4 := hp29_c w; have hz5 := hp27_c w; have hz6 := hp19_c w
      have hz7 := count_slice_le F.H 0 246 w; have hz8 := count_slice_le F.W_hi253 7 253 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8; omega)
    (by rw [hH2, hW2, Option.isSome_none, Option.isSome_some, hp33_l, hsf2R]; exact okf2R)
  rcases he : addKBCRev (slice F.H 0 246) (slice F.W_hi253 7 253) F.kf2 none (some F.b2) p33 with ⟨pf2R, p34⟩
  rw [he, hH2, hW2, Option.isSome_none, Option.isSome_some, hp33_l, hsf2R] at hf2R; dsimp (config := { etaStruct := .none }) only at hf2R ⊢; clear he
  obtain ⟨hPf2R, hp34_l, hp34_c0⟩ := hf2R; clear hH2 hW2 hsf2R
  have hr35 := release1_spec F.b2 p34
  obtain ⟨p35, he⟩ : ∃ z, release1 F.b2 p34 = z := ⟨_, rfl⟩; rw [he] at hr35 ⊢; clear he
  have hp35_l : p35.length = av34 + 1 := by rw [hr35.1, hp34_l]
  have hp35_c : ∀ w, p35.count w = [F.b2].count w + (F.kf2.map BankEntry.kc).count w + p33.count w := fun w => by
    have hz1 := hr35.2 w; have hz2 := hp34_c0 w; clear * - hz1 hz2; omega
  clear hr35 hp34_l hp34_c0
  -- pf1R
  have hH1 : (slice F.H 0 224).length = 224 := slice_length_of_le F.H 0 224 (by clear * - hH_l; omega)
  have hW1 : (slice F.W_hi253 29 253).length = 224 := slice_length_of_le F.W_hi253 29 253 (by clear * - hWhi_l; omega)
  have hf1R := addKBCRev_stat (slice F.H 0 224) (slice F.W_hi253 29 253) F.kf1 none (some F.b1) p35
    (hctxBase.of_count_le fun w => by
      have hz1 := hFW w; have hz2 := hp35_c w; have hz3 := hp33_c w; have hz4 := hp31_c w; have hz5 := hp29_c w; have hz6 := hp27_c w; have hz7 := hp19_c w
      have hz8 := count_slice_le F.H 0 224 w; have hz9 := count_slice_le F.W_hi253 29 253 w
      simp only [optL, List.count_append, List.count_nil]; clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9; omega)
    (by rw [hH1, hW1, Option.isSome_none, Option.isSome_some, hp35_l, hsf1R]; exact okf1R)
  rcases he : addKBCRev (slice F.H 0 224) (slice F.W_hi253 29 253) F.kf1 none (some F.b1) p35 with ⟨pf1R, p36⟩
  rw [he, hH1, hW1, Option.isSome_none, Option.isSome_some, hp35_l, hsf1R] at hf1R; dsimp (config := { etaStruct := .none }) only at hf1R ⊢; clear he
  obtain ⟨hPf1R, hp36_l, hp36_c0⟩ := hf1R; clear hH1 hW1 hsf1R
  have hr37 := release1_spec F.b1 p36
  dsimp only [FoldRevPost]
  have h0 := hPNormR ++ˢ hPPropR
  rw [← List.append_assoc] at h0
  refine ⟨h0 ++ˢ hPPreR ++ˢ hSubV ++ˢ hPPostR ++ˢ hPu5R ++ˢ hPu4R ++ˢ hPu3R ++ˢ hPu2R ++ˢ hPu1R ++ˢ
      hQhiR ++ˢ hPSpB ++ˢ (hSubHi ++ˢ hSubLo) ++ˢ hPSpU ++ˢ
      hPf5R ++ˢ hXw0 ++ˢ hPf4R ++ˢ hPf3R ++ˢ hPf2R ++ˢ hPf1R,
    by rw [hr37.1, hp36_l], fun w => ?_⟩
  have hz1 := hr37.2 w; have hz2 := hp36_c0 w; have hz3 := hp35_c w; have hz4 := hp33_c w
  have hz5 := hp31_c w; have hz6 := hp29_c w; have hz7 := hp27_c w; have hz8 := hp19_c w; have hz9 := hFW w
  clear * - hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9; omega

attribute [local irreducible] toom4FoldFwd toom4FoldRev toom4FoldFwdCnt toom4FoldRevCnt

theorem buildToom4Core_stat {U : List Wire} (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat) (keepBlocks : Bool)
    (hctx : CtxOK U (out ++ M ++ [G] ++ pool))
    (hOut : out.length = 256) (hM : M.length = 255)
    (hok : (buildToom4CoreCnt pool.length propBanks keepBlocks).1 = true) :
    ProgStat U (buildToom4Core out M G pool propBanks keepBlocks).1
      (buildToom4CoreCnt pool.length propBanks keepBlocks).2.1 ∧
    (buildToom4Core out M G pool propBanks keepBlocks).2.length =
      (buildToom4CoreCnt pool.length propBanks keepBlocks).2.2 ∧
    ∀ w, (buildToom4Core out M G pool propBanks keepBlocks).2.count w = pool.count w := by
  unfold buildToom4Core
  change CorePartsPost U pool (buildToom4CoreParts out M G pool propBanks keepBlocks)
    (buildToom4CoreCnt pool.length propBanks keepBlocks)
  unfold buildToom4CoreCnt at hok ⊢
  obtain ⟨_r, hsLM⟩ : ∃ z, toom4LeavesMakeCnt pool.length = z := ⟨_, rfl⟩; rw [hsLM] at hok ⊢; rcases _r with ⟨okLM, cLM, av1⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsIF⟩ : ∃ z, toom4InterpFwdCnt av1 = z := ⟨_, rfl⟩; rw [hsIF] at hok ⊢; rcases _r with ⟨okIF, cIF, shIF, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCF⟩ : ∃ z, toom4CascadeFwdCnt av2 = z := ⟨_, rfl⟩; rw [hsCF] at hok ⊢; rcases _r with ⟨okCF, cCF, shCF, av3⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFF⟩ : ∃ z, toom4FoldFwdCnt propBanks keepBlocks av3 = z := ⟨_, rfl⟩; rw [hsFF] at hok ⊢; rcases _r with ⟨okFF, cFF, shFF, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsQp⟩ : ∃ z, qprogTqCtrlCnt av4 = z := ⟨_, rfl⟩; rw [hsQp] at hok ⊢; rcases _r with ⟨okQp, cQp, av5⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFR⟩ : ∃ z, toom4FoldRevCnt shFF av4 = z := ⟨_, rfl⟩; rw [hsFR] at hok ⊢; rcases _r with ⟨okFR, cFR, av6⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCR⟩ : ∃ z, toom4CascadeRevCnt shCF av6 = z := ⟨_, rfl⟩; rw [hsCR] at hok ⊢; rcases _r with ⟨okCR, cCR, av7⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsIR⟩ : ∃ z, toom4InterpRevCnt shIF av7 = z := ⟨_, rfl⟩; rw [hsIR] at hok ⊢; rcases _r with ⟨okIR, cIR, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsLC⟩ : ∃ z, toom4LeavesClearCnt av8 = z := ⟨_, rfl⟩; rw [hsLC] at hok ⊢; rcases _r with ⟨okLC, cLC, av9⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨okLM, okIF⟩, okCF⟩, okFF⟩, okQp⟩, okFR⟩, okCR⟩, okIR⟩, okLC⟩ := hok
  unfold buildToom4CoreParts
  dsimp (config := { etaStruct := .none }) only
  set y3_0 := (M.drop 191).headD 0
  have hy3_le : ∀ w, [y3_0].count w ≤ M.count w := fun w =>
    count_drop_headD_le (l := M) (k := 191) (by (clear * - hM; omega)) w
  -- 1: LeavesMake
  have hLM := toom4LeavesMake_stat M pool
    (hctx.of_count_le fun w => by simp only [List.count_append]; (clear * -; omega)) hM (by rw [hsLM]; exact okLM)
  rcases he : toom4LeavesMake M pool with ⟨leavesMakeFull, leafProgs, leafRegs, p37⟩
  rw [he, hsLM] at hLM; dsimp (config := { etaStruct := .none }) only at hLM ⊢; clear he
  -- 2: InterpFwd
  have hIF := toom4InterpFwd_stat y3_0 leafRegs p37
    (hctx.of_count_le fun w => by
      have hz345 := hy3_le w; have hz346 := hLM.2.2.2 w; simp only [List.count_append]; (clear * - hz345 hz346; omega))
    hLM.2.1 (by rw [hLM.2.2.1, hsIF]; exact okIF)
  rcases he : toom4InterpFwd y3_0 leafRegs p37 with ⟨pInterpF, iRegs, iKept, p38⟩
  rw [he, hLM.2.2.1, hsIF] at hIF; dsimp (config := { etaStruct := .none }) only at hIF ⊢; clear he
  -- 3: CascadeFwd
  have hCF := toom4CascadeFwd_stat y3_0 iRegs p38
    (hctx.of_count_le fun w => by
      have hz347 := hy3_le w; have hz348 := hLM.2.2.2 w; have hz349 := hIF.2.2.2.2 w
      simp only [List.count_append]; (clear * - hz347 hz348 hz349; omega))
    hIF.2.1 (by rw [hIF.2.2.2.1, hsCF]; exact okCF)
  rcases he : toom4CascadeFwd y3_0 iRegs p38 with ⟨pCascF, cSt, p39⟩
  rw [he, hIF.2.2.2.1, hsCF] at hCF; dsimp (config := { etaStruct := .none }) only at hCF ⊢; clear he
  -- 4: FoldFwd
  have hFF := toom4FoldFwd_stat iRegs cSt propBanks keepBlocks p39
    (hctx.of_count_le fun w => by
      have hz350 := hLM.2.2.2 w; have hz351 := hIF.2.2.2.2 w; have hz352 := hCF.2.2.2.2 w
      simp only [List.count_append]; (clear * - hz350 hz351 hz352; omega))
    hIF.2.1 hCF.2.2.2.1 (by rw [hCF.2.2.1, hsFF]; exact okFF)
  rcases he : toom4FoldFwd iRegs cSt propBanks keepBlocks p39 with ⟨pFoldF, fSt, p40⟩
  rw [he, hCF.2.2.1, hsFF] at hFF; dsimp (config := { etaStruct := .none }) only at hFF ⊢; clear he
  -- 5: qprogTqCtrl
  have hWlo_l : fSt.W_lo.length = 256 := by
    rw [hFF.2.2.2.1.2.2.1]; simp [hFF.2.2.2.1.1]
  have hWlo_le : ∀ w, fSt.W_lo.count w ≤
      (interpRegsWires iRegs ++ cascadeStateWires cSt).count w + (foldStateWires fSt).count w := fun w => by
    rw [hFF.2.2.2.1.2.2.1]
    have hz353 := hFF.2.2.2.1.2.2.2.2.1 w
    simp only [foldStateWires, List.count_append, List.count_cons, List.count_nil] at *; (clear * - hz353; omega)
  have hQp := qprogTqCtrl_stat G fSt.W_lo out p40
    (hctx.of_count_le fun w => by
      have hz354 := hLM.2.2.2 w; have hz355 := hIF.2.2.2.2 w; have hz356 := hCF.2.2.2.2 w
      have hz357 := hFF.2.2.2.2 w; have hz358 := hWlo_le w
      simp only [List.count_append] at *; (clear * - hz354 hz355 hz356 hz357 hz358; omega))
    hWlo_l hOut (by rw [hFF.2.2.1, hsQp]; exact okQp)
  rcases he : qprogTqCtrl G fSt.W_lo out p40 with ⟨pQp, p41⟩
  rw [he, hFF.2.2.1, hsQp] at hQp; dsimp (config := { etaStruct := .none }) only at hQp ⊢; clear he
  -- 6: FoldRev
  have hFR := toom4FoldRev_stat iRegs cSt fSt p41
    (hctx.of_count_le fun w => by
      have hz359 := hLM.2.2.2 w; have hz360 := hIF.2.2.2.2 w; have hz361 := hCF.2.2.2.2 w
      have hz362 := hFF.2.2.2.2 w; have hz363 := hQp.2.2 w
      simp only [List.count_append]; (clear * - hz359 hz360 hz361 hz362 hz363; omega))
    hFF.2.2.2.1 (by rw [hFF.2.1, hQp.2.1, hsFR]; exact okFR)
  rcases he : toom4FoldRev fSt p41 with ⟨pFoldR, p42⟩
  rw [he, hFF.2.1, hQp.2.1, hsFR] at hFR; dsimp (config := { etaStruct := .none }) only at hFR ⊢; clear he
  -- 7: CascadeRev
  have hCR := toom4CascadeRev_stat y3_0 iRegs cSt p42
    (hctx.of_count_le fun w => by
      have hz364 := hy3_le w; have hz365 := hLM.2.2.2 w; have hz366 := hIF.2.2.2.2 w
      have hz367 := hCF.2.2.2.2 w; have hz368 := hFF.2.2.2.2 w; have hz369 := hQp.2.2 w; have hz370 := hFR.2.2 w
      simp only [List.count_append]; (clear * - hz364 hz365 hz366 hz367 hz368 hz369 hz370; omega))
    hIF.2.1 hCF.2.2.2.1 (by rw [hCF.2.1, hFR.2.1, hsCR]; exact okCR)
  rcases he : toom4CascadeRev y3_0 iRegs cSt p42 with ⟨pCascR, p43⟩
  rw [he, hCF.2.1, hFR.2.1, hsCR] at hCR; dsimp (config := { etaStruct := .none }) only at hCR ⊢; clear he
  -- 8: InterpRev
  have hIR := toom4InterpRev_stat y3_0 iRegs iKept p43
    (hctx.of_count_le fun w => by
      have hz371 := hy3_le w; have hz372 := hLM.2.2.2 w; have hz373 := hIF.2.2.2.2 w
      have hz374 := hCF.2.2.2.2 w; have hz375 := hFF.2.2.2.2 w; have hz376 := hQp.2.2 w
      have hz377 := hFR.2.2 w; have hz378 := hCR.2.2 w
      simp only [List.count_append]; (clear * - hz371 hz372 hz373 hz374 hz375 hz376 hz377 hz378; omega))
    hIF.2.1 (by rw [hIF.2.2.1, hCR.2.1, hsIR]; exact okIR)
  rcases he : toom4InterpRev y3_0 iRegs iKept p43 with ⟨pInterpR, leafRegsBack, p44⟩
  rw [he, hIF.2.2.1, hCR.2.1, hsIR] at hIR; dsimp (config := { etaStruct := .none }) only at hIR ⊢; clear he
  -- 9: LeavesClear
  have hLC := toom4LeavesClear_stat M leafRegsBack p44
    (hctx.of_count_le fun w => by
      have hz379 := hLM.2.2.2 w; have hz380 := hIF.2.2.2.2 w; have hz381 := hCF.2.2.2.2 w
      have hz382 := hFF.2.2.2.2 w; have hz383 := hQp.2.2 w; have hz384 := hFR.2.2 w
      have hz385 := hCR.2.2 w; have hz386 := hIR.2.2.2 w
      simp only [List.count_append]; (clear * - hz379 hz380 hz381 hz382 hz383 hz384 hz385 hz386; omega))
    hM hIR.2.1 (by rw [hIR.2.2.1, hsLC]; exact okLC)
  rcases he : toom4LeavesClear M leafRegsBack p44 with ⟨leavesClearFull, clearProgs, p45⟩
  rw [he, hIR.2.2.1, hsLC] at hLC; dsimp (config := { etaStruct := .none }) only at hLC ⊢; clear he
  dsimp only [CorePartsPost]
  refine ⟨hLM.1 ++ˢ hIF.1 ++ˢ hCF.1 ++ˢ hFF.1 ++ˢ hQp.1 ++ˢ hFR.1 ++ˢ hCR.1 ++ˢ hIR.1 ++ˢ hLC.1,
    hLC.2.1, fun w => ?_⟩
  have hz387 := hLM.2.2.2 w; have hz388 := hIF.2.2.2.2 w; have hz389 := hCF.2.2.2.2 w
  have hz390 := hFF.2.2.2.2 w; have hz391 := hQp.2.2 w; have hz392 := hFR.2.2 w
  have hz393 := hCR.2.2 w; have hz394 := hIR.2.2.2 w; have hz395 := hLC.2.2 w
  (clear * - hz387 hz388 hz389 hz390 hz391 hz392 hz393 hz394 hz395; omega)

end Proofs

end ECDSAAdd.Entrant.W4_Toom4_Square
end
